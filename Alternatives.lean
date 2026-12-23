import Window
import Checksum

/-! CCVIII. Rigidity at the puncturing bound and correction with an
unknown fault profile. Natural counts include the erased positions.
The hypotheses connecting these counts to supports are explicit. -/

namespace Alternatives
open Window

/-- On a full Boolean window, a majority-preserving incoming bit that
separates the endpoints of one edge must be a signed copy of its direction. -/
theorem signed_shift {ι : Type} (f : Checksum.Row ι → Bool)
    (median : ∀ x y z, f (Checksum.vote x y z) =
      (if f x = f y then f x else f z))
    (i : ι) (x y : Checksum.Row ι)
    (edge : ∀ j, j ≠ i → x j = y j) (diff : f x ≠ f y)
    (z : Checksum.Row ι) : (f z = f x ↔ z i = x i) := by
  have v := median x y z
  simp only [diff, ↓reduceIte] at v
  by_cases same : z i = x i
  · have eq : Checksum.vote x y z = x := by
      funext j
      by_cases ji : j = i
      · subst j
        simp [Checksum.vote, same]
      · simp [Checksum.vote, edge j ji]
    rw [eq] at v
    exact iff_of_true v.symm same
  · have eq : Checksum.vote x y z = y := by
      funext j
      by_cases ji : j = i
      · subst j
        have xi : x i ≠ y i := by
          intro h
          apply diff
          exact congrArg f (funext fun k => by
            by_cases ki : k = i
            · simpa [ki] using h
            · exact edge k ki)
        have zi : z i = y i := by
          revert same xi
          generalize x i = a
          generalize y i = b
          generalize z i = d
          cases a <;> cases b <;> cases d <;> decide
        simp [Checksum.vote, xi, zi]
      · simp [Checksum.vote, edge j ji]
    rw [eq] at v
    exact iff_of_false (fun h => diff (v.trans h).symm) same

/-- If each consecutive D positions see each color exactly once,
sliding by one forces the incoming and outgoing colors to agree. -/
theorem slide {α : Type} {D : Nat} (color : Nat → α)
    (cover : ∀ i j, ∃ d, d < D ∧ color (i + d) = color j)
    (unique : ∀ i a b, a < D → b < D → color (i + a) = color (i + b) → a = b)
    (i : Nat) : color (i + D) = color i := by
  obtain ⟨d, hd, heq⟩ := cover (i + 1) i
  have last : d + 1 = D := by
    by_cases h : d + 1 < D
    · have eq : color (i + (d+1)) = color (i+0) := by
        rw [show i + (d+1) = i + 1 + d by omega, Nat.add_zero]
        exact heq
      have := unique i (d+1) 0 h (by omega) eq
      omega
    · omega
  rw [show i + D = i + 1 + d by omega]
  exact heq

/-- A residue group of size n on a ring of length n*D is safe at
the puncturing bound precisely under the two arithmetic conditions. -/
theorem periodic_safe {q B t D n : Nat} (hd : 0 < D)
    (length : n * D = q * B + t + D) :
    q * ceilDiv B D + t < n ↔ (q = 0 ∨ D ∣ B) ∧ (t = 0 ∨ D = 1) := by
  have hB : B ≤ ceilDiv B D * D := (ceil_le hd).mp (Nat.le_refl _)
  have hq := Nat.mul_le_mul_left q hB
  have ht := Nat.mul_le_mul_left t (show 1 ≤ D by omega)
  rw [Nat.mul_one] at ht
  constructor
  · intro safe
    have cap := Nat.mul_le_mul_right D (show q * ceilDiv B D + t + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at cap
    constructor
    · by_cases h : q = 0
      · exact Or.inl h
      · have exactB : ceilDiv B D * D = B := by
          by_cases lt : B < ceilDiv B D * D
          · have := Nat.mul_lt_mul_of_pos_left lt (show 0 < q by omega)
            omega
          · omega
        exact Or.inr ⟨ceilDiv B D, by rw [Nat.mul_comm, exactB]⟩
    · by_cases h : t = 0
      · exact Or.inl h
      · right
        by_cases gt : 1 < D
        · have hv := Nat.mul_lt_mul_of_pos_left gt (show 0 < t by omega)
          rw [Nat.mul_one] at hv
          omega
        · omega
  · rintro ⟨hb, ht'⟩
    have eq1 : q * (ceilDiv B D * D) = q * B := by
      rcases hb with zero | ⟨k, hk⟩
      · simp [zero]
      · have u : ceilDiv B D ≤ k := (ceil_le hd).mpr (by rw [hk, Nat.mul_comm]; exact Nat.le_refl _)
        have v := Nat.mul_le_mul_right D u
        rw [Nat.mul_comm k D, ← hk] at v
        rw [Nat.le_antisymm v hB]
    have eq2 : t * D = t := by
      rcases ht' with zero | one
      · simp [zero]
      · simp [one]
    by_cases ok : q * ceilDiv B D + t < n
    · exact ok
    · have big := Nat.mul_le_mul_right D (show n ≤ q * ceilDiv B D + t by omega)
      rw [Nat.add_mul, Nat.mul_assoc, eq1, eq2] at big
      omega

/-- Two diagonal inequalities put a common bound on the mixed pair. -/
theorem average {a b e H c : Nat} (p : a+a+e ≤ H*c) (r : b+b+e ≤ H*c) :
    a+b+e ≤ H*c := by omega

/-- Test the ceiling for a candidate pair without division by a
pair-dependent denominator. M is c - Q*B and L is T+1. -/
theorem band {B M : Nat} (hb : 0 < B) (hm : 0 < M) (Q L k : Nat) :
    ceilDiv (L*B) M ≤ k ↔ L + Q*k ≤ k*(M+Q*B)/B := by
  rw [ceil_le hm, Nat.le_div_iff_mul_le hb, fit]

/-- At the higher ceiling the required group size strictly exceeds
the cutoff for all pairs with smaller ceilings. -/
theorem top {B M Q L k : Nat} (hb : 0 < B) (hm : 0 < M)
    (h : ceilDiv (L*B) M = k+1) :
    k*(M+Q*B)/B < L+Q*(k+1) := by
  have fail : ¬ L+Q*k ≤ k*(M+Q*B)/B := by rw [← band hb hm Q L k, h]; omega
  rw [Nat.mul_succ Q]
  omega

/-- Opposite leader guesses disagree on all survivors. The two
tests cannot pass for different profiles if one of the capacities
is strictly below the corresponding number of available slots. -/
theorem unique_guess {m s x y z w a b f g erCore erAll : Nat}
    (cores : m ≤ x + y + erCore) (totals : s ≤ z + w + erAll)
    (separate : a+b+erCore < m ∨ f+g+erAll < s)
    (first : x ≤ a ∧ z ≤ f) : ¬ (y ≤ b ∧ w ≤ g) := by omega

/-- Bounds for sums of counts assigned to a list of windows. -/
theorem sum_lower (xs : List Nat) (k : Nat) (h : ∀ a ∈ xs, k ≤ a) :
    xs.length * k ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := h a (by simp)
    have rest := ih (fun b hb => h b (by simp [hb]))
    rw [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem sum_upper (xs : List Nat) (k : Nat) (h : ∀ a ∈ xs, a ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := h a (by simp)
    have rest := ih (fun b hb => h b (by simp [hb]))
    rw [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Assign overlaps just once and take the q largest counts for errors.
Achieving the combined capacity forces at least the q-window capacity
in that first list. Either list may be empty. -/
theorem ordered_hits (first rest : List Nat) (k v : Nat)
    (sorted : ∀ a ∈ first, ∀ b ∈ rest, b ≤ a)
    (total : (first.length + rest.length) * k + min (first.length + rest.length) v ≤
      first.sum + rest.sum) :
    first.length * k + min first.length v ≤ first.sum := by
  rw [Nat.add_mul] at total
  by_cases h : ∀ a ∈ first, k + 1 ≤ a
  · have lower := sum_lower first (k+1) h
    rw [Nat.mul_succ] at lower
    omega
  · have upper : ∀ b ∈ rest, b ≤ k := by
      intro b hb
      by_cases good : b ≤ k
      · exact good
      · exfalso
        apply h
        intro a ha
        have := sorted a ha b hb
        omega
    have := sum_upper rest k upper
    omega

/-- On one realized switch, compare Hamming distances on the survivors.
Here x counts wrong survivors, y erasures and z correct survivors. -/
theorem strict_vote (x y z w : Nat) (size : w = x+y+z) :
    x < z ↔ x + (x+y) < w := by omega

/-- The arithmetic condition checked by the difference array. In the
band of possible sizes write w = m+v and b = (2q+e)k+2t+u.
These natural-number inequalities say m-b ≤ q and
m-b ≤ v ≤ 2q+e-(m-b), allowing a negative lower endpoint. -/
theorem interval_iff (m b q e v : Nat) :
    m + v ≤ b + min q v + min (q+e) v ↔
      m ≤ b+q ∧ m ≤ b+v ∧ m+v ≤ b+2*q+e := by omega

/-- In the infinite family the true word is farther than the other
endpoint once q exceeds two. At two they tie. -/
theorem nearest_gap (q z : Nat) (size : 2*q+z = 3*q+2) :
    (z < 2*q ↔ 2 < q) ∧ (z = 2*q ↔ q = 2) := by omega

end Alternatives
