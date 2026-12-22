import Std

/-! Independent finite assignment models and the arithmetic cutoff criterion.
Only the large-prime supply is an external hypothesis in the arithmetic result.
The reduction from unrestricted sieve fibres to these models is in the paper. -/
namespace Cutoff

/-- An eligible pair of parents for one named child. List order fixes child identity. -/
abbrev Pair := Nat × Nat
abbrev Row := List Nat

def rows : List Pair → List Row
  | [] => [[]]
  | (a,b) :: ps =>
    let tails := rows ps
    tails.map (a :: ·) ++ tails.map (b :: ·)

def scores (parents : List Nat) (r : Row) : List Nat :=
  parents.map (fun p => r.count p)

def fibre (parents : List Nat) (cols : List Pair) (r : Row) : List Row :=
  (rows cols).filter (fun x => scores parents x == scores parents r)

/-- On binary columns, incidence majority is the repeated parent.
All rows drawn from one table have the same length. -/
def vote : Row → Row → Row → Row
  | a :: as', b :: bs, c :: cs =>
    (if a == b then a else c) :: vote as' bs cs
  | _, _, _ => []

def width : Row → Row → Row → Nat
  | a :: as', b :: bs, c :: cs =>
    (if a == b && b == c then 0 else 1) + width as' bs cs
  | _, _, _ => 0

def obstructionAtMost (xs : List Row) (k : Nat) (a : Row) : Bool :=
  xs.any fun b => xs.any fun c =>
    decide (width a b c ≤ k) && !(xs.contains (vote a b c))

def exactWidth (xs : List Row) (k : Nat) : Bool :=
  xs.any (obstructionAtMost xs k) && !(xs.any (obstructionAtMost xs (k-1)))

def four : List Nat := [5,7,11,13]
-- Columns in increasing order of the composite label.
def six : List Pair := [(5,7),(5,11),(5,13),(7,11),(7,13),(11,13)]
def seven := six ++ [(5,7)]
def example169 := fibre four six [5,5,13,7,7,11]
def base175 : Row := [5,11,5,11,7,13,5]
def example175 := fibre four seven base175

set_option maxHeartbeats 4000000

theorem sharpTable :
    example169.length = 4 ∧ exactWidth example169 5 = true ∧
    example169.all (obstructionAtMost example169 5) = true := by decide +kernel

theorem gapTable :
    example175.length = 5 ∧ base175 ∈ example175 ∧
    exactWidth example175 4 = true ∧
    obstructionAtMost example175 5 base175 = true ∧
    obstructionAtMost example175 4 base175 = false := by decide +kernel

/-- The selected four-cycle, then its two diagonals. The first coordinate
is the base parent. Any pair may receive a seventh column, in either direction. -/
def skeleton : List Pair := [(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
def repeatedCheck (extra : Pair) : Bool :=
  let cols := skeleton ++ [extra]
  let xs := fibre [0,1,2,3] cols (cols.map Prod.fst)
  xs.any (obstructionAtMost xs 4)

/-- All twelve placements and orientations. No prescribed first row. -/
theorem repeatedPair :
    skeleton.all (fun e => repeatedCheck e && repeatedCheck (e.2,e.1)) = true := by
  decide +kernel


/-- Logical witness definition for tables of binary columns. -/
def HasObstruction (xs : List Row) (k : Nat) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, width a b c ≤ k ∧ vote a b c ∉ xs

def Minimum (xs : List Row) (k : Nat) : Prop :=
  HasObstruction xs k ∧ ¬ HasObstruction xs (k-1)

theorem reflects (xs : List Row) (k : Nat) :
    xs.any (obstructionAtMost xs k) = true ↔ HasObstruction xs k := by
  simp [obstructionAtMost, HasObstruction, List.any_eq_true]

theorem exactMinimum {xs : List Row} {k : Nat} (h : exactWidth xs k = true) :
    Minimum xs k := by
  unfold exactWidth at h
  rw [Bool.and_eq_true, Bool.not_eq_true] at h
  exact ⟨(reflects xs k).mp h.1, fun h' => by
    have contra := (reflects xs (k-1)).mpr h'
    simp [contra] at h⟩

/-- Prepending the same arbitrarily long fixed part to every row. -/
def pad (fixed : Row) (xs : List Row) := xs.map (fixed ++ ·)

theorem votePad (f a b c : Row) :
    vote (f ++ a) (f ++ b) (f ++ c) = f ++ vote a b c := by
  induction f with
  | nil => rfl
  | cons x l ih => simp [vote, ih]

theorem widthPad (f a b c : Row) :
    width (f ++ a) (f ++ b) (f ++ c) = width a b c := by
  induction f with
  | nil => rfl
  | cons x l ih => simp [width, ih]

theorem obstructionPad (f : Row) (xs : List Row) (k : Nat) :
    HasObstruction (pad f xs) k ↔ HasObstruction xs k := by
  unfold HasObstruction
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,hk,hv⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    rw [widthPad] at hk
    rw [votePad] at hv
    exact ⟨x,hx,y,hy,z,hz,hk,fun h => hv (List.mem_map.mpr ⟨_,h,rfl⟩)⟩
  · rintro ⟨x,hx,y,hy,z,hz,hk,hv⟩
    refine ⟨f ++ x,List.mem_map.mpr ⟨_,hx,rfl⟩,f ++ y,List.mem_map.mpr ⟨_,hy,rfl⟩,
      f ++ z,List.mem_map.mpr ⟨_,hz,rfl⟩,?_,?_⟩
    · rwa [widthPad]
    · rw [votePad]
      intro h
      obtain ⟨v,hv',he⟩ := List.mem_map.mp h
      have eq : v = vote x y z := List.append_cancel_left he
      exact hv (eq ▸ hv')

theorem minimumPad (f : Row) {xs : List Row} {k : Nat} (h : Minimum xs k) :
    Minimum (pad f xs) k := by
  unfold Minimum
  rw [obstructionPad, obstructionPad]
  exact h

theorem sharpWithFixed (f : Row) : Minimum (pad f example169) 5 :=
  minimumPad f (exactMinimum sharpTable.2.1)

theorem gapWithFixed (f : Row) : Minimum (pad f example175) 4 :=
  minimumPad f (exactMinimum gapTable.2.2.1)

/-- The closed example in Sections 16--17 of the tied-roots manuscript.
The five flexible children are 39, 117, 35, 77, 55 in that order. -/
def switches := fibre [3,13,5,7,11] [(3,13),(3,13),(5,7),(7,11),(5,11)] [3,13,5,7,11]

theorem switchTable :
    switches.length = 4 ∧ switches.any (obstructionAtMost switches 5) = false := by
  decide +kernel

/-- The two small local obstructions in the exclusion proof.
On one repeated pair the direction of the extra arc can be either way. -/
theorem shortTables :
    exactWidth (fibre [0,1] [(0,1),(0,1),(0,1)] [0,1,0]) 3 = true ∧
    exactWidth (fibre [0,1,2] [(0,1),(1,2),(2,0),(0,1)] [0,1,2,0]) 4 = true ∧
    exactWidth (fibre [0,1,2] [(0,1),(1,2),(2,0),(0,1)] [0,1,2,1]) 4 = true := by
  decide +kernel

/-- Trial division by every integer from 2 through n-1. -/
def prime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun i => decide (i < 2) || n % i != 0)

def Listed (n : Nat) : Prop :=
  (169 ≤ n ∧ n ≤ 174) ∨ 289 ≤ n

/-- Four active primes above 3 whose smallest repeated product exceeds n. -/
def Quartet (n : Nat) : Prop :=
  ∃ a b c d : Nat, prime a = true ∧ prime b = true ∧ prime c = true ∧
    prime d = true ∧ 5 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
    d*d ≤ n ∧ n < a*a*b

def FourInHalf (x : Nat) : Prop :=
  ∃ a b c d : Nat, prime a = true ∧ prime b = true ∧ prime c = true ∧
    prime d = true ∧ x < 2*a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ x

theorem smallPrime (p : Nat) (hp : prime p = true) (lo : 5 ≤ p) (hi : p < 17) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have table : ∀ i : Fin 17, prime i.val = true → 5 ≤ i.val →
      i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide +kernel
  exact table ⟨p,hi⟩ hp lo

theorem necessary {n : Nat} (q : Quartet n) : Listed n := by
  obtain ⟨a,b,c,d,pa,pb,pc,pd,lo,ab,bc,cd,active,limit⟩ := q
  by_cases h : 17 ≤ d
  · have hh := Nat.mul_le_mul h h
    exact Or.inr (by omega)
  have ha := smallPrime a pa lo (by omega)
  have hb := smallPrime b pb (by omega) (by omega)
  have hc := smallPrime c pc (by omega) (by omega)
  have hd := smallPrime d pd (by omega) (by omega)
  have ea : a = 5 := by omega
  have eb : b = 7 := by omega
  have ed : d = 13 := by omega
  subst a b d
  exact Or.inl (by constructor <;> omega)

theorem squareRootBounds (n : Nat) :
    ∃ x : Nat, x*x ≤ n ∧ n < (x+1)*(x+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨x,lo,hi⟩ := ih
    by_cases h : n+1 < (x+1)*(x+1)
    · exact ⟨x, by omega, h⟩
    · refine ⟨x+1, by omega, ?_⟩
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hi ⊢
      omega

theorem large {n x : Nat} (hx : 29 ≤ x) (lo : x*x ≤ n)
    (hi : n < (x+1)*(x+1)) (h : FourInHalf x) : Quartet n := by
  obtain ⟨a,b,c,d,pa,pb,pc,pd,half,ab,bc,cd,dx⟩ := h
  refine ⟨a,b,c,d,pa,pb,pc,pd,by omega,ab,bc,cd,
    Nat.le_trans (Nat.mul_le_mul dx dx) lo, ?_⟩
  have bound : x+1 ≤ 2*a := by omega
  calc
    n < (x+1)*(x+1) := hi
    _ ≤ (2*a)*(2*a) := Nat.mul_le_mul bound bound
    _ = a*a*(2*2) := by ac_rfl
    _ ≤ a*a*b := Nat.mul_le_mul_left _ (by omega)

/-- The only imported mathematical premise is the interval statement R4 = 29.
It is passed explicitly. The finite prefix needs no prime-distribution premise. -/
theorem initialRange {n : Nat} (hn : n < 841) (h : Listed n) : Quartet n := by
  unfold Listed at h
  rcases h with h | h
  · exact ⟨5,7,11,13,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by omega,by omega⟩
  by_cases h1 : n < 361
  · exact ⟨7,11,13,17,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by omega,by omega⟩
  by_cases h2 : n < 529
  · exact ⟨11,13,17,19,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by omega,by omega⟩
  exact ⟨13,17,19,23,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by omega,by omega⟩

theorem finiteCriterion {n : Nat} (hn : n < 841) : Quartet n ↔ Listed n :=
  ⟨necessary, initialRange hn⟩

theorem arithmeticCriterion (supply : ∀ x : Nat, 29 ≤ x → FourInHalf x)
    (n : Nat) : Quartet n ↔ Listed n := by
  refine ⟨necessary, fun h => ?_⟩
  by_cases hn : n < 841
  · exact initialRange hn h
  obtain ⟨x,lo,hi⟩ := squareRootBounds n
  have hx : 29 ≤ x := by
    apply Classical.byContradiction
    intro hsmall
    have le : x+1 ≤ 29 := by omega
    have sq := Nat.mul_le_mul le le
    omega
  exact large hx lo hi (supply x hx)

end Cutoff
