import Std

/-! Circular checksums. A cumulative count p advances by m per turn of c
positions. The lower bound works for any such count. The construction uses
the ordered positions floor(k c / s) + i on the unrolled circle. -/
namespace Window

def ceilDiv (n d : Nat) := (n + (d - 1)) / d

theorem ceil_le {n d a : Nat} (hd : 0 < d) :
    ceilDiv n d ≤ a ↔ n ≤ a * d := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hd, Nat.add_le_add_iff_right, Nat.mul_comm d a]

/-- At least one length B window contains the ceiling of the average or
more. Taking c successive steps of length B makes exactly B full turns. -/
theorem dense {p : Nat → Nat} {c m : Nat} (hc : 0 < c)
    (period : ∀ a, p (a+c) = p a + m) (B : Nat) :
    ∃ a : Nat, p a + ceilDiv (B*m) c ≤ p (a+B) := by
  have turns : ∀ n : Nat, p (n*c) = p 0 + n*m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Nat.succ_mul, period, ih, Nat.add_assoc]
  apply Classical.byContradiction
  intro no
  have steps : ∀ n : Nat,
      p (n*B) + n ≤ p 0 + n * ceilDiv (B*m) c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have miss : ¬ p (n*B) + ceilDiv (B*m) c ≤ p (n*B+B) :=
        fun h => no ⟨n*B,h⟩
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
  have h := steps c
  rw [Nat.mul_comm c B, turns, Nat.mul_comm c (ceilDiv (B*m) c)] at h
  have bound := Nat.div_mul_le_self (B*m + (c-1)) c
  unfold ceilDiv at h
  omega

/-- Keeping M = c - qB fixed removes all truncated subtraction from
the induction over the number q of windows. -/
theorem fit (L B M q h : Nat) :
    (L + q*h)*B ≤ h*(M + q*B) ↔ L*B ≤ h*M := by
  rw [Nat.add_mul, Nat.mul_add h, Nat.mul_assoc q h B,
      Nat.mul_left_comm q h B, Nat.add_le_add_iff_right]

/-- Remove a dense window containing a members, then use the lower
bound for q further windows on the compressed circle. -/
theorem peel {L B M q m a : Nat} (hM : 0 < M)
    (density : m*B ≤ a*(M + (q+1)*B))
    (survivors : L + q * ceilDiv (L*B) M + a ≤ m) :
    L + (q+1) * ceilDiv (L*B) M ≤ m := by
  have enough : ceilDiv (L*B) M ≤ a := by
    by_cases ok : ceilDiv (L*B) M ≤ a
    · exact ok
    · have hq := Nat.mul_le_mul_left q (show a ≤ ceilDiv (L*B) M by omega)
      have small : L + (q+1)*a ≤ m := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      apply (ceil_le hM).mpr
      apply (fit L B M (q+1) a).mp
      exact Nat.le_trans (Nat.mul_le_mul_right B small) density
  rw [Nat.add_mul, Nat.one_mul]
  omega

def point (c s i k : Nat) := k*c/s + i

/-- Number of group i positions strictly below x on the unrolled circle. -/
def hits (c s i x : Nat) := (x*s + (c-1-i*s))/c

theorem before {c s i : Nat} (hc : 0 < c) (hs : 0 < s) (hi : i*s < c)
    (k x : Nat) : point c s i k < x ↔ k < hits c s i x := by
  unfold point hits
  rw [← Nat.add_mul_div_right _ i hs]
  change (k*c + i*s)/s < x ↔ Nat.succ k ≤ (x*s + (c-1-i*s))/c
  rw [Nat.div_lt_iff_lt_mul hs, Nat.le_div_iff_mul_le hc, Nat.succ_mul]
  omega

theorem period_hits {c : Nat} (hc : 0 < c) (s i x : Nat) :
    hits c s i (x+c) = hits c s i x + s := by
  unfold hits
  rw [Nat.add_mul, Nat.add_right_comm, Nat.add_mul_div_left _ _ hc]

/-- All indices in one layer precede all indices in every later layer. -/
theorem separated {c s g i k l : Nat} (hs : 0 < s) (capacity : g*s ≤ c)
    (hi : i < g) (order : k < l) (j : Nat) :
    point c s i k < point c s j l := by
  have step : k*c/s + g ≤ l*c/s := by
    rw [← Nat.add_mul_div_right _ g hs]
    apply Nat.div_le_div_right
    calc
      k*c + g*s ≤ k*c + c := Nat.add_le_add_left capacity _
      _ = (Nat.succ k)*c := (Nat.succ_mul k c).symm
      _ ≤ l*c := Nat.mul_le_mul_right c order
  unfold point
  omega

theorem lower {c : Nat} (hc : 0 < c) (s i x B : Nat) :
    hits c s i x + B*s/c ≤ hits c s i (x+B) := by
  unfold hits
  rw [Nat.add_mul, Nat.add_right_comm,
      ← Nat.add_mul_div_right _ (B*s/c) hc]
  exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)

theorem upper {c s B h : Nat} (hc : 0 < c) (budget : s*B ≤ h*c)
    (i x : Nat) : hits c s i (x+B) ≤ hits c s i x + h := by
  unfold hits
  rw [Nat.add_mul, Nat.add_right_comm, Nat.mul_comm B s,
      ← Nat.add_mul_div_right _ h hc]
  exact Nat.div_le_div_right (Nat.add_le_add_left budget _)

/-- The chosen group size limits the count in each circular window to h. -/
theorem construction {L B M : Nat} (hM : 0 < M) (q i x : Nat) :
    let h := ceilDiv (L*B) M
    let s := L + q*h
    let c := M + q*B
    hits c s i (x+B) ≤ hits c s i x + h := by
  dsimp only
  apply upper (c := M + q*B) (by omega)
  apply (fit L B M q _).mpr
  exact (ceil_le hM).mp (Nat.le_refl _)

end Window
