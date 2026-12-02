import OMAReductions.R_ClassNumberProblem_class_number_problem_R1_H2_R1
import Mathlib

/-!
# Reduced forms with a prescribed leading coefficient

For an odd split prime `q` with `2q ≤ √p`, the largest odd lift of a square root
of `p` modulo `q` below `√p` gives a reduced form of discriminant `p` with leading
coefficient `q`.
-/

theorem OMA.solution : OMA.R_ClassNumberProblem_class_number_problem_R1_H2_R1.H1 := by
  intro p hp hp8 hred q hq hq3 hbound
  rintro ⟨r, hr⟩
  have hq_le_sqrt : 2 * q ≤ p.sqrt := Nat.le_sqrt'.mpr (by
    calc
      (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      _ ≤ p := by exact_mod_cast hbound)
  have hsqrt_sq : p.sqrt ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro h
    exact hp.prime.not_isSquare ⟨p.sqrt, by simpa [pow_two] using h.symm⟩
  let a : ℤ := q
  let n : ℤ := p.sqrt
  have ha : 0 < a := by
    dsimp only [a]
    exact_mod_cast hq.pos
  have han : 2 * a ≤ n := by
    dsimp only [a, n]
    exact_mod_cast hq_le_sqrt
  have hn_sq : n ^ 2 < (p : ℤ) := by
    dsimp only [n]
    exact_mod_cast hsqrt_sq
  have hn_succ_sq : (p : ℤ) < (n + 1) ^ 2 := by
    dsimp only [n]
    exact_mod_cast (show p < (p.sqrt + 1) ^ 2 from Nat.lt_succ_sqrt' p)

  -- The odd lift lies in the interval `(n - 2a, n]`.
  let b₀ := r + a * (1 - r)
  let b := n - (n - b₀) % (2 * a)
  have hrem_nonneg := Int.emod_nonneg (n - b₀) (show 2 * a ≠ 0 by omega)
  have hrem_lt := Int.emod_lt_of_pos (n - b₀) (show 0 < 2 * a by omega)
  have hb : 0 < b := by
    dsimp only [b]
    omega
  have hbn : b ≤ n := by
    dsimp only [b]
    omega
  have hnb : n + 1 ≤ b + 2 * a := by
    dsimp only [b]
    omega
  have hb_sq : b ^ 2 < (p : ℤ) := (pow_le_pow_left₀ hb.le hbn 2).trans_lt hn_sq
  have hadd_sq : (p : ℤ) < (b + 2 * a) ^ 2 :=
    hn_succ_sq.trans_le (pow_le_pow_left₀ (by omega) hnb 2)
  have hsub_sq : (2 * a - b) ^ 2 < (p : ℤ) := by
    refine lt_of_le_of_lt ?_ hn_sq
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ n by omega), abs_le]
    constructor <;> omega

  let j := (n - b₀) / (2 * a)
  have hbj : b = r + a * (1 - r + 2 * j) := by
    have h := Int.emod_add_mul_ediv (n - b₀) (2 * a)
    dsimp only [b, b₀, j] at h ⊢
    linear_combination -h
  have ha_odd : Odd a := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    refine ⟨(k : ℤ), ?_⟩
    dsimp only [a]
    exact_mod_cast hk
  have hb_odd : Odd b := by
    obtain ⟨k, hk⟩ := ha_odd
    exact ⟨k * (1 - r) + a * j, by linear_combination hbj + (1 - r) * hk⟩
  have hp_four : (p : ℤ) % 4 = 1 := by
    exact_mod_cast (show p % 4 = 1 by omega)
  have hb_four : (4 : ℤ) ∣ b ^ 2 - (p : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.sq_mod_four_eq_one_of_odd hb_odd, hp_four]
    rfl
  have hrb : Int.ModEq a r b :=
    Int.modEq_iff_dvd.mpr ⟨1 - r + 2 * j, by rw [hbj]; ring⟩
  have hpr : Int.ModEq a (p : ℤ) (r ^ 2) := Int.modEq_iff_dvd.mpr hr
  have hb_a : a ∣ b ^ 2 - (p : ℤ) := (hpr.trans (hrb.pow 2)).dvd
  have hcop : IsCoprime (4 : ℤ) a := by
    simpa using (Int.isCoprime_two_left.mpr ha_odd).pow_left (m := 2)
  obtain ⟨c, hc⟩ := hcop.mul_dvd hb_four hb_a
  have hdisc : b ^ 2 - 4 * a * c = (p : ℤ) := by linarith only [hc]
  have hc_neg : c < 0 := by
    have hprod : 4 * a * c < 0 := by
      rw [← hc]
      exact sub_neg.mpr hb_sq
    exact neg_of_mul_neg_right hprod (by positivity)
  obtain ⟨u, v, huv⟩ := hred a b c ha hb hc_neg hdisc hb_sq hadd_sq hsub_sq

  -- Complete the square as in @sobrien032's norm-coordinate identity for `R1.H1`.
  have hnorm : (2 * a * u + b * v) ^ 2 - (p : ℤ) * v ^ 2 =
      4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2) := by
    linear_combination v ^ 2 * hdisc
  refine ⟨2 * a * u + b * v, v, ?_⟩
  rw [hnorm]
  rcases huv with huv | huv
  · exact Or.inl (by rw [huv, mul_one])
  · exact Or.inr (by rw [huv]; ring)
