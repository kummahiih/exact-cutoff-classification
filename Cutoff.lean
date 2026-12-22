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
  rw [Bool.and_eq_true] at h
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

/-- The closed example at cutoff 169.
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


/-! A tied observation with a lost frame length. The sum through k includes
denominators 2,...,k+1, so at k = n the final term is zero. -/
set_option maxRecDepth 8192

def partialE (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialE n k + n / (k+2)

def edges (n : Nat) := partialE n n

theorem extendE (n i j : Nat) (h : i ≤ j) : partialE n i ≤ partialE n j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    by_cases h' : i ≤ k
    · have hh := ih h'
      rw [partialE]
      exact Nat.le_trans hh (Nat.le_add_right _ _)
    · have : i = k+1 := by omega
      subst i
      exact Nat.le_refl _

theorem partialSuper (m n k : Nat) :
    partialE m k + partialE n k ≤ partialE (m+n) k := by
  induction k with
  | zero => simp [partialE]
  | succ k ih =>
    have bound : m/(k+2) + n/(k+2) ≤ (m+n)/(k+2) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k+2)).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self m _) (Nat.div_mul_le_self n _)
    simp only [partialE]
    omega

theorem edgesSuper (m n : Nat) : edges m + edges n ≤ edges (m+n) := by
  exact Nat.le_trans (Nat.add_le_add (extendE m m (m+n) (by omega))
    (extendE n n (m+n) (by omega))) (partialSuper m n (m+n))

theorem edgesMono {m n : Nat} (h : m ≤ n) : edges m ≤ edges n := by
  have hh := edgesSuper m (n-m)
  rw [Nat.add_sub_of_le h] at hh
  omega

/-- Block form for arrival 19 and root 1/364. -/
def Tie19 (n : Nat) : Prop :=
  ∃ h : Nat, 1 ≤ h ∧ 38*h ≤ n ∧ n < 38*h+19 ∧ edges n = 182*h

/-- A whole block of strict misses excludes every subsequent block.
For a positive reading a/b take W=2n, u=2a and v=b. -/
theorem stoppingRule (W u v H : Nat) (positive : 0 < H)
    (test : ∀ i, H ≤ i → i < H+H → v*i < u*edges (W*i))
    (h : Nat) (start : H ≤ h) : v*h < u*edges (W*h) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases small : h < H+H
    · exact test h start small
    · have a := ih (h-H) (by omega) (by omega)
      have b := test H (Nat.le_refl H) (by omega)
      have sum := Nat.add_lt_add a b
      have tail := Nat.mul_le_mul_left u (edgesSuper (W*(h-H)) (W*H))
      rw [← Nat.mul_add W, Nat.sub_add_cancel start, Nat.mul_add u] at tail
      rw [← Nat.mul_add, Nat.sub_add_cancel start] at sum
      exact Nat.lt_of_lt_of_le sum tail

theorem tailBlocks (h : Nat) (start : 8 ≤ h) : 182*h < edges (38*h) := by
  have tests : ∀ i : Fin 16, 8 ≤ i.val → 182*i.val < edges (38*i.val) := by
    decide +kernel
  have test : ∀ i : Nat, 8 ≤ i → i < 8+8 → 182*i < 1 * edges (38*i) := by
    intro i lo hi
    rw [Nat.one_mul]
    exact tests ⟨i,hi⟩ lo
  simpa only [Nat.one_mul] using stoppingRule 38 1 182 8 (by decide) test h start

theorem edge55 : edges 55 = 176 := by decide +kernel
theorem edge56 : edges 56 = 183 := by decide +kernel
theorem edge94 : edges 94 = 349 := by decide +kernel
theorem edge132 : edges 132 = 539 := by decide +kernel
theorem edge168 : edges 168 = 726 := by decide +kernel
theorem edge169 : edges 169 = 728 := by decide +kernel
theorem edge170 : edges 170 = 735 := by decide +kernel
theorem edge203 : edges 203 = 907 := by decide +kernel
theorem edge204 : edges 204 = 918 := by decide +kernel
theorem edge235 : edges 235 = 1088 := by decide +kernel
theorem edge236 : edges 236 = 1093 := by decide +kernel
theorem edge267 : edges 267 = 1269 := by decide +kernel
theorem edge268 : edges 268 = 1274 := by decide +kernel
theorem edge269 : edges 269 = 1275 := by decide +kernel

theorem tiedInverse (n : Nat) : Tie19 n ↔ n = 169 ∨ n = 268 := by
  constructor
  · rintro ⟨h,pos,lo,hi,hit⟩
    have small : h < 8 := by
      by_cases huge : 8 ≤ h
      · have tail := tailBlocks h huge
        have mono := edgesMono lo
        omega
      · omega
    have upper55 : n ≤ 55 → edges n ≤ 176 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge55)
    have lower56 : 56 ≤ n → 183 ≤ edges n := fun l => Nat.le_trans (Nat.le_of_eq edge56.symm) (edgesMono l)
    have upper94 : n ≤ 94 → edges n ≤ 349 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge94)
    have upper132 : n ≤ 132 → edges n ≤ 539 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge132)
    have upper168 : n ≤ 168 → edges n ≤ 726 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge168)
    have lower170 : 170 ≤ n → 735 ≤ edges n := fun l => Nat.le_trans (Nat.le_of_eq edge170.symm) (edgesMono l)
    have upper203 : n ≤ 203 → edges n ≤ 907 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge203)
    have lower204 : 204 ≤ n → 918 ≤ edges n := fun l => Nat.le_trans (Nat.le_of_eq edge204.symm) (edgesMono l)
    have upper235 : n ≤ 235 → edges n ≤ 1088 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge235)
    have lower236 : 236 ≤ n → 1093 ≤ edges n := fun l => Nat.le_trans (Nat.le_of_eq edge236.symm) (edgesMono l)
    have upper267 : n ≤ 267 → edges n ≤ 1269 := fun l => Nat.le_trans (edgesMono l) (Nat.le_of_eq edge267)
    have lower269 : 269 ≤ n → 1275 ≤ edges n := fun l => Nat.le_trans (Nat.le_of_eq edge269.symm) (edgesMono l)
    have cases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases s : n ≤ 55
      · have := upper55 s
        omega
      · have := lower56 (by omega)
        omega
    · have := upper94 (by omega)
      omega
    · have := upper132 (by omega)
      omega
    · by_cases s : n ≤ 168
      · have := upper168 s
        omega
      · by_cases t : 170 ≤ n
        · have := lower170 t
          omega
        · omega
    · by_cases s : n ≤ 203
      · have := upper203 s
        omega
      · have := lower204 (by omega)
        omega
    · by_cases s : n ≤ 235
      · have := upper235 s
        omega
      · have := lower236 (by omega)
        omega
    · by_cases s : n ≤ 267
      · have := upper267 s
        omega
      · by_cases t : 269 ≤ n
        · have := lower269 t
          omega
        · omega
  · rintro (rfl | rfl)
    · exact ⟨4, by decide, by decide, by decide, edge169⟩
    · exact ⟨7, by decide, by decide, by decide, edge268⟩

/-- Filtering the complete tied list by the arithmetic condition. -/
theorem tiedAndQuartet (n : Nat) : Tie19 n ∧ Quartet n ↔ n = 169 := by
  rw [tiedInverse]
  constructor
  · rintro ⟨t,q⟩
    have h := necessary q
    unfold Listed at h
    omega
  · rintro rfl
    exact ⟨Or.inl rfl, initialRange (by decide) (Or.inl ⟨by decide,by decide⟩)⟩

/-- Original live-row and cross-multiplied reading, before block reduction. -/
def Reading19 (n : Nat) : Prop :=
  ∃ h : Nat, 0 < h ∧ n / 19 = 2*h ∧ 364*h = 2*edges n

theorem blockReduction (n : Nat) : Reading19 n ↔ Tie19 n := by
  unfold Reading19 Tie19
  apply exists_congr
  intro h
  omega

theorem recovery (n : Nat) : Reading19 n ∧ Quartet n ↔ n = 169 := by
  rw [blockReduction, tiedAndQuartet]

end Cutoff
