import OMAReductions.R_oeis_a186254_R1

-- Reduction oeis-a186254.R1.H1.R2 of step oeis-a186254.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a186254_R1_H1_R2

open OMA.S_oeis_a186254

/- A zero at b restarts the countdown at P = mb+m−1. For consecutive zeros
b,n measure the fraction (n−b−1)/P of the maximal possible duration.
The conjectural geometric asymptotic for the zeros would make these fractions
tend to 1. Only a lower bound on peaks and a bound on subsequent drops are used. -/

/-- Arbitrarily late countdowns use at least seven eighths of their budget. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ a c : ℕ,
  B ≤ a ∧ a < c ∧ u m a = 0 ∧ u m c = 0 ∧ (∀ k, a < k → k < c → u m k ≠ 0) ∧
  7 * (m*a+m-1) ≤ 8 * (c-a-1)

/-- Eventually the normalized duration never drops by more than one eighth
from any earlier value in the tail. Denominators are cleared. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ a c b n : ℕ,
  B ≤ a → a < c → u m a = 0 → u m c = 0 → (∀ k, a < k → k < c → u m k ≠ 0) →
  a ≤ b → b < n → u m b = 0 → u m n = 0 → (∀ k, b < k → k < n → u m k ≠ 0) →
  8 * (c-a-1) * (m*b+m-1) ≤ (8 * (n-b-1) + (m*b+m-1)) * (m*a+m-1)

lemma step (m k : ℕ) (hk : 1 ≤ k) : u m (k+1) =
    ((u m k : ℤ) - (Nat.gcd (u m k) (m*k+m-1) : ℤ)).natAbs := by
  obtain _ | k := k
  · omega
  rw [u, show m*(k+2) = m*(k+1)+m by ring]

/-- Generalizing the unit-run argument of #263131, allow even jumps as well.
The endpoint mk+m−1 + m u(k) is constant on a unit run (M. F. Hasler,
OEIS wiki on Rowland-Cloitre sequences, Proposition 1). A jump d ≥ 2
therefore ends a run of fewer than d ordinary steps. Each such completed
block takes at most two steps per three units of consumed budget. -/
lemma duration (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) (hz : u m b = 0)
    (n : ℕ) (hbn : b+1 ≤ n) (hpos : ∀ k, b < k → k < n → u m k ≠ 0) :
    n-b-1 + u m n ≤ m*b+m-1 ∧ ∃ r : ℕ,
      3*(n-b-1) + 2*u m n ≤ 2*(m*b+m-1) + r ∧
      ∀ i, 1 ≤ i → i ≤ r → ∀ d : ℕ, 1 < d → d ∣ u m n + i →
        ¬ d ∣ m*n+m-1 + m*u m n := by
  induction n, hbn using Nat.le_induction with
  | base =>
    have h : u m (b+1) = m*b+m-1 := by
      rw [step m b hb, hz, Nat.gcd_zero_left, Nat.cast_zero, zero_sub,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [h]
    refine ⟨by omega, 0, by omega, ?_⟩
    intro i hi hi'
    omega
  | succ k hk ih =>
    obtain ⟨hq, r, hc, hr⟩ := ih (fun j hj hjk => hpos j hj (by omega))
    let d := Nat.gcd (u m k) (m*k+m-1)
    have hu : 0 < u m k := Nat.pos_of_ne_zero (hpos k hk (by omega))
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hu
    have ha : d ∣ u m k := Nat.gcd_dvd_left _ _
    have hb' : d ∣ m*k+m-1 := Nat.gcd_dvd_right _ _
    have hsum : u m (k+1) + d = u m k := by
      rw [step m k (by omega), Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_dvd hu ha)]
      exact Nat.sub_add_cancel (Nat.le_of_dvd hu ha)
    refine ⟨by omega, ?_⟩
    by_cases h1 : d = 1
    · have he : m*(k+1)+m-1 + m*u m (k+1) = m*k+m-1 + m*u m k := by
        have hmul := congrArg (m * ·) hsum
        rw [h1, mul_add, mul_one] at hmul
        rw [mul_add m k, mul_one]
        omega
      refine ⟨r+1, by omega, ?_⟩
      intro i hi hit p hp hpu hpq
      rw [he] at hpq
      by_cases h : i = 1
      · rw [show u m (k+1) + i = u m k by omega] at hpu
        have hp' := (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd hpu m)).mpr hpq
        have hpd : p ∣ d := Nat.dvd_gcd hpu hp'
        have := Nat.le_of_dvd hd hpd
        omega
      · apply hr (i-1) (by omega) (by omega) p hp _ hpq
        rwa [show u m k + (i-1) = u m (k+1) + i by omega]
    · have hrd : r < d := by
        by_contra! h
        exact hr d hd h d (by omega) (dvd_add ha (dvd_refl d))
          (dvd_add hb' (Nat.dvd_mul_left_of_dvd ha m))
      refine ⟨0, by omega, ?_⟩
      intro i hi hi'
      omega

lemma budget_ge (m k : ℕ) (hm : 1 ≤ m) : k ≤ m*k+m-1 := by
  have h : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm
  omega

/-- A single long enough gap certifies a prime, uniformly in the multiplier. -/
lemma prime_of_spacing (m b n : ℕ) (hm : 1 ≤ m) (hb : 16*(2*m+1) ≤ b)
    (hbn : b < n) (hbz : u m b = 0) (hnz : u m n = 0)
    (hp : ∀ k, b < k → k < n → u m k ≠ 0)
    (hgap : 3*(m*b+m-1) ≤ 4*(n-b-1)) : (m*n+m-1).Prime := by
  obtain ⟨hq,r,hr,ht⟩ := duration m b hm (by omega) hbz n hbn hp
  rw [hnz] at hq hr ht
  let P := m*b+m-1
  have hP : b ≤ P := budget_ge m b hm
  have hN := budget_ge m n hm
  have hbig : 16*(2*m+1) ≤ P := hb.trans hP
  have hbound : m*n+m-1 ≤ (2*m+1)*P := by
    have hl : n ≤ b + 2*P := by dsimp [P] at *; omega
    have he : m*b+m-1 = P := rfl
    have ht := Nat.mul_le_mul_left m hl
    rw [mul_add] at ht
    rw [show (2*m+1)*P = m*(2*P)+P by ring]
    omega
  by_contra hc
  let p := (m*n+m-1).minFac
  have hps : p^2 ≤ (2*m+1)*P := (Nat.minFac_sq_le_self (by omega) hc).trans hbound
  have hpr : p ≤ r := by
    have hlen : P ≤ 4*r := by dsimp [P]; omega
    by_contra! hg
    have he : P < 4*p := by omega
    nlinarith [Nat.mul_self_lt_mul_self he, Nat.mul_le_mul_right P hbig]
  have hpp : 1 < p := (Nat.minFac_prime (by omega : m*n+m-1 ≠ 1)).one_lt
  exact ht p hpp.le hpr p hpp (by simp) (by simpa using Nat.minFac_dvd (m*n+m-1))

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H1 := by
  intro peak drop m hm
  obtain ⟨B, hB⟩ := drop m hm
  obtain ⟨a,c,ha,hac,haz,hcz,hac',hl⟩ := peak m hm (max B (16*(2*m+1)))
  obtain ⟨haB,ha'⟩ := max_le_iff.mp ha
  refine ⟨a, ?_⟩
  intro n hn hnz
  let b := Nat.findGreatest (fun k => u m k = 0) (n-1)
  have hab : a ≤ b := Nat.le_findGreatest (by omega) haz
  have hbz : u m b = 0 := Nat.findGreatest_spec (P := fun k => u m k = 0)
    (show a ≤ n-1 by omega) haz
  have hbn : b < n := Nat.lt_of_le_of_lt (Nat.findGreatest_le (P := fun k => u m k = 0)
    (n-1)) (by omega)
  have hp : ∀ k, b < k → k < n → u m k ≠ 0 := by
    intro k hk hkn
    exact Nat.findGreatest_is_greatest (P := fun k => u m k = 0) (n := n-1) hk (by omega)
  apply prime_of_spacing m b n hm (ha'.trans hab) hbn hbz hnz hp
  have h := (Nat.mul_le_mul_right (m*b+m-1) hl).trans
    (hB a c b n haB hac haz hcz hac' hab hbn hbz hnz hp)
  have hpos : 0 < m*a+m-1 := lt_of_lt_of_le (by omega) (budget_ge m a hm)
  rw [mul_right_comm 7] at h
  have h' := Nat.le_of_mul_le_mul_right h hpos
  omega

end OMA.R_oeis_a186254_R1_H1_R2
