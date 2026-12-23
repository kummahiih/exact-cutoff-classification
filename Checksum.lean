import Std

/-! Majority-closed checksum classes on binary switches.
The covering list is the coordinate inventory. With no repeated entries,
unit weights give Hamming distance. A class can be any predicate on rows. -/
namespace Checksum

variable {I : Type}

abbrev Row (I : Type) := I → Bool

def vote (x y z : Row I) : Row I :=
  fun i => if x i = y i then x i else z i

def Closed (C : Row I → Prop) : Prop :=
  ∀ x y z, C x → C y → C z → C (vote x y z)

def Active (C : Row I → Prop) (i : I) : Prop :=
  ∃ x y, C x ∧ C y ∧ x i ≠ y i

/-- Boolean inequality is the relative XOR bit. Linked columns are
identical throughout the class or complementary throughout the class. -/
def Linked (C : Row I → Prop) (i j : I) : Prop :=
  ∀ x y, C x → C y → (x i != x j) = (y i != y j)

/-- Preserving a relative check bit forces both switches to change together. -/
theorem relative (a b c d : Bool) :
    (a != b) = (c != d) ↔ (a = c ↔ b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def cost (w : I → Nat) (x y : Row I) : List I → Nat
  | [] => 0
  | i :: is' => (if x i = y i then 0 else w i) + cost w x y is'

def dist (l : List I) (x y : Row I) : Nat := cost (fun _ => 1) x y l

theorem interval (l : List I) (x y z : Row I) :
    dist l x y = dist l x (vote x y z) + dist l (vote x y z) y := by
  unfold dist
  induction l with
  | nil => rfl
  | cons i l ih =>
    have step : ∀ a b c : Bool, (if a = b then 0 else 1 : Nat) =
        (if a = (if a = b then a else c) then 0 else 1) +
        (if (if a = b then a else c) = b then 0 else 1) := by decide
    simp only [cost, ih, step (x i) (y i) (z i)]
    unfold vote
    omega

theorem zero_on_list (l : List I) (x y : Row I) (h : dist l x y = 0) :
    ∀ j ∈ l, x j = y j := by
  unfold dist at h
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [cost] at h
    intro j hj
    rcases List.mem_cons.mp hj with eq | tail
    · subst j
      by_cases e : x i = y i
      · exact e
      · simp [e] at h
    · exact ih (by omega) j tail

theorem zero_eq (l : List I) (cover : ∀ i, i ∈ l) (x y : Row I)
    (h : dist l x y = 0) : x = y := by
  funext j
  exact zero_on_list l x y h j (cover j)

/-- Minimize over the pairs separating the chosen coordinate, rather than
over all pairs. The family need not be presented by an enumeration. -/
theorem nearest (l : List I) (C : Row I → Prop) (i : I) (hi : Active C i) :
    ∃ x y, C x ∧ C y ∧ x i ≠ y i ∧
      ∀ a b, C a → C b → a i ≠ b i → dist l x y ≤ dist l a b := by
  let P := fun n : Nat => ∃ a b, C a ∧ C b ∧ a i ≠ b i ∧ dist l a b = n
  obtain ⟨x,y,hx,hy,hxy⟩ := hi
  suffices ∃ n, P n ∧ ∀ m, P m → n ≤ m by
    obtain ⟨n,⟨a,b,ha,hb,hab,he⟩,minimal⟩ := this
    refine ⟨a,b,ha,hb,hab,?_⟩
    intro u v hu hv huv
    rw [he]
    exact minimal _ ⟨u,v,hu,hv,huv,rfl⟩
  have descend : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases smaller : ∃ m, m < n ∧ P m
      · obtain ⟨m,hm,hpm⟩ := smaller
        exact ih m hm hpm
      · refine ⟨n,hn,?_⟩
        intro m hm
        have hnot : ¬ m < n := fun lt => smaller ⟨m,lt,hm⟩
        omega
  exact descend (dist l x y) ⟨x,y,hx,hy,hxy,rfl⟩

/-- The lower-bound step. Every active switch belongs to a difference
support realized by two class members, exactly its linked columns. -/
theorem realized (l : List I) (cover : ∀ i, i ∈ l)
    (C : Row I → Prop) (closed : Closed C) (i : I) (hi : Active C i) :
    ∃ x y, C x ∧ C y ∧ x i ≠ y i ∧ ∀ j, x j ≠ y j ↔ Linked C i j := by
  obtain ⟨x,y,hx,hy,hxy,minimum⟩ := nearest l C i hi
  have endpoint : ∀ z, C z → vote x y z = x ∨ vote x y z = y := by
    intro z hz
    have hm := closed x y z hx hy hz
    have sum := interval l x y z
    by_cases h : x i = vote x y z i
    · have hmy : vote x y z i ≠ y i := fun e => hxy (h.trans e)
      have bound := minimum _ _ hm hy hmy
      exact Or.inl (zero_eq l cover _ _ (by omega)).symm
    · have bound := minimum _ _ hx hm h
      exact Or.inr (zero_eq l cover _ _ (by omega))
  refine ⟨x,y,hx,hy,hxy,?_⟩
  intro j
  constructor
  · intro hj
    have fixed : ∀ z, C z → (x i != x j) = (z i != z j) := by
      intro z hz
      apply (relative _ _ _ _).mpr
      rcases endpoint z hz with e | e
      · have ei : z i = x i := by simpa [vote,hxy] using congrFun e i
        have ej : z j = x j := by simpa [vote,hj] using congrFun e j
        simp [ei,ej]
      · have ei : z i = y i := by simpa [vote,hxy] using congrFun e i
        have ej : z j = y j := by simpa [vote,hj] using congrFun e j
        simp [ei,ej,hxy,hj]
    intro a b ha hb
    exact (fixed a ha).symm.trans (fixed b hb)
  · intro link heq
    exact hxy (((relative _ _ _ _).mp (link x y hx hy)).mpr heq)

/-- If distinct rows in a class have cost at least D, then each
active linked group has weight at least D, including for nonuniform costs. -/
theorem group_lower_bound (l : List I) (cover : ∀ i, i ∈ l)
    (C : Row I → Prop) (closed : Closed C) (i : I) (hi : Active C i)
    (w : I → Nat) (D : Nat)
    (separated : ∀ x y, C x → C y → x ≠ y → D ≤ cost w x y l) :
    ∃ x y, C x ∧ C y ∧ (∀ j, x j ≠ y j ↔ Linked C i j) ∧ D ≤ cost w x y l := by
  obtain ⟨x,y,hx,hy,hxy,support⟩ := realized l cover C closed i hi
  exact ⟨x,y,hx,hy,support,separated x y hx hy (fun e => hxy (congrFun e i))⟩

end Checksum
