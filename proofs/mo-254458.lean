import OMAStatements.S_mo_254458
import Mathlib

/-! Proof: with t = 2^(1/3), the norm-one elements a + bt + ct² are closed under products and
contain u = 1 + t + t² and u⁻¹ = t - 1. A norm-one element η with 1 ≤ η < u has
4/η = (3a - η)² + 3(bt - ct²)², which bounds a, b, c to {0, 1}; a case check leaves η = 1.
Any norm-one ε is positive, and ε·u^(-n) lies in [1, u) for suitable n. The converse uses
linear independence of 1, t, t² over ℚ. -/

namespace MO254458

lemma no_rat_cube (q : ℚ) : (q : ℝ) ^ 3 ≠ 2 := by
  intro h
  have hirr : Irrational (q : ℝ) := by
    refine irrational_nrt_of_notint_nrt 3 2 (by rw [h]; norm_num) ?_ (by norm_num)
    rintro ⟨y, hy⟩
    rw [hy] at h
    have h' : y ^ 3 = 2 := by exact_mod_cast h
    rcases le_or_gt y 1 with h1 | h1
    · have : y ^ 3 ≤ 1 := by
        rcases le_or_gt y 0 with h0 | h0
        · nlinarith [sq_nonneg y]
        · have : y = 1 := by omega
          subst this; norm_num
      omega
    · have : 2 ≤ y := by omega
      nlinarith [sq_nonneg y]
  exact Rat.not_irrational q hirr

variable {t : ℝ}

lemma lin_indep (ht : t ^ 3 = 2) (a b c : ℤ) (h : (a : ℝ) + b * t + c * t ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : t * ((a : ℝ) * c - b ^ 2) = a * b - 2 * c ^ 2 := by
    linear_combination ((c : ℝ) * t - b) * h - (c : ℝ) ^ 2 * ht
  by_cases hd : (a : ℝ) * c - b ^ 2 = 0
  · have e2 : (a : ℝ) * b - 2 * c ^ 2 = 0 := by rw [← e, hd, mul_zero]
    have hac : a * c = b ^ 2 := by
      have : ((a * c : ℤ) : ℝ) = ((b ^ 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hab : a * b = 2 * c ^ 2 := by
      have : ((a * b : ℤ) : ℝ) = ((2 * c ^ 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hb3 : b ^ 3 = 2 * c ^ 3 := by linear_combination (-b) * hac + c * hab
    have hc : c = 0 := by
      by_contra hc
      apply no_rat_cube ((b : ℚ) / c)
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have : ((b : ℝ)) ^ 3 = 2 * (c : ℝ) ^ 3 := by exact_mod_cast hb3
      push_cast
      rw [div_pow, this]
      field_simp
    subst hc
    have hb : b = 0 := by
      have : b ^ 3 = 0 := by simpa using hb3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst hb
    refine ⟨?_, rfl, rfl⟩
    have : (a : ℝ) = 0 := by simpa using h
    exact_mod_cast this
  · exfalso
    apply no_rat_cube (((a * b - 2 * c ^ 2 : ℤ) : ℚ) / ((a * c - b ^ 2 : ℤ) : ℚ))
    have ht' : t = ((a : ℝ) * b - 2 * c ^ 2) / ((a : ℝ) * c - b ^ 2) := by
      rw [eq_div_iff hd, e]
    push_cast
    rw [← ht', ht]


lemma t_bounds (ht : t ^ 3 = 2) (ht0 : 0 < t) : 1.259 < t ∧ t < 1.26 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_pos ht0 ht0]
  · by_contra h; push Not at h; nlinarith [mul_pos ht0 ht0]

lemma key (ht : t ^ 3 = 2) (ht0 : 0 < t) (a b c : ℤ)
    (hN : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1)
    (h1 : 1 ≤ (a : ℝ) + b * t + c * t ^ 2) (h2 : (a : ℝ) + b * t + c * t ^ 2 < 1 + t + t ^ 2) :
    (a : ℝ) + b * t + c * t ^ 2 = 1 := by
  obtain ⟨tl, tu⟩ := t_bounds ht ht0
  have hN' : (a : ℝ) ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 := by exact_mod_cast hN
  set η : ℝ := (a : ℝ) + b * t + c * t ^ 2 with hη
  set P : ℝ := ((a : ℝ) ^ 2 - 2 * b * c) + (2 * c ^ 2 - a * b) * t + (b ^ 2 - a * c) * t ^ 2 with hPd
  have hP : η * P = 1 := by
    rw [hη, hPd, ← hN']
    linear_combination ((b : ℝ) ^ 3 + 2 * c ^ 3 - 2 * a * b * c + (b ^ 2 * c - a * c ^ 2) * t) * ht
  have hP4 : 4 * P = (2 * a - b * t - c * t ^ 2) ^ 2 + 3 * (b * t - c * t ^ 2) ^ 2 := by
    rw [hPd]
    linear_combination (-(4 * (c : ℝ) ^ 2 * t - 4 * b * c)) * ht
  have hPle : P ≤ 1 := by nlinarith
  set s := 2 * (a : ℝ) - b * t - c * t ^ 2 with hs
  set d := (b : ℝ) * t - c * t ^ 2 with hd
  have hs2 : s ^ 2 ≤ 4 := by nlinarith [sq_nonneg d]
  have hd2 : d ^ 2 ≤ 4 / 3 := by nlinarith [sq_nonneg s]
  have hsu : s ≤ 2 := by nlinarith
  have hsl : -2 ≤ s := by nlinarith
  have hdu : d < 1.155 := by nlinarith
  have hdl : -1.155 < d := by nlinarith
  have hs3 : s = 3 * a - η := by rw [hs, hη]; ring
  have hbt : 2 * (b * t) = η - a + d := by rw [hd, hη]; ring
  have hct : 2 * (c * t ^ 2) = η - a - d := by rw [hd, hη]; ring
  have hu : 1 + t + t ^ 2 < 3.8476 := by nlinarith
  have ha1 : a ≤ 1 := by
    have : (a : ℝ) < 2 := by linarith
    exact_mod_cast (show a < 2 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
  have ha0 : 0 ≤ a := by
    have : (-1 : ℝ) < a := by linarith
    have : (-1 : ℤ) < a := by exact_mod_cast this
    omega
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb1 : b ≤ 1 := by
    by_contra hb; push Not at hb
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith [mul_le_mul_of_nonneg_right this ht0.le]
  have hb0 : 0 ≤ b := by
    by_contra hb; push Not at hb
    have : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right this ht0.le]
  have ht2 : 1.585 < t ^ 2 := by nlinarith
  have hc1 : c ≤ 1 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  have hc0 : 0 ≤ c := by
    by_contra hc; push Not at hc
    have : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  rw [hη] at h2 ⊢
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | (norm_num at hN; done) | (norm_num at h2; done) | norm_num


def Good (t : ℝ) (x : ℝ) : Prop :=
  ∃ a b c : ℤ, a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 ∧ x = a + b * t + c * t ^ 2

lemma good_mul (ht : t ^ 3 = 2) {x y : ℝ} (hx : Good t x) (hy : Good t y) : Good t (x * y) := by
  obtain ⟨a, b, c, hN, rfl⟩ := hx
  obtain ⟨d, e, f, hM, rfl⟩ := hy
  refine ⟨a * d + 2 * (b * f + c * e), a * e + b * d + 2 * c * f, a * f + b * e + c * d, ?_, ?_⟩
  · calc _ = (a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) *
          (d ^ 3 + 2 * e ^ 3 + 4 * f ^ 3 - 6 * d * e * f) := by ring
      _ = 1 := by rw [hN, hM]; norm_num
  · push_cast
    linear_combination ((b : ℝ) * f + c * e + c * f * t) * ht

lemma good_zpow (ht : t ^ 3 = 2) (ht0 : 0 < t) (n : ℤ) : Good t ((1 + t + t ^ 2) ^ n) := by
  have hu0 : (1 + t + t ^ 2) ≠ 0 := by positivity
  have hinv : (1 + t + t ^ 2)⁻¹ = -1 + t := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination ht)
  refine Int.induction_on n ?_ ?_ ?_
  · exact ⟨1, 0, 0, by norm_num, by simp⟩
  · intro i ih
    rw [zpow_add_one₀ hu0]
    exact good_mul ht ih ⟨1, 1, 1, by norm_num, by push_cast; ring⟩
  · intro i ih
    rw [zpow_sub_one₀ hu0]
    exact good_mul ht ih ⟨-1, 1, 0, by norm_num, by rw [hinv]; push_cast; ring⟩

theorem core (ht : t ^ 3 = 2) (ht0 : 0 < t) (a b c : ℤ) :
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 ↔
      ∃ n : ℤ, (a : ℝ) + b * t + c * t ^ 2 = (1 + t + t ^ 2) ^ n := by
  constructor
  · intro hN
    have hN' : (a : ℝ) ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 := by exact_mod_cast hN
    set ε : ℝ := (a : ℝ) + b * t + c * t ^ 2 with hε
    set P : ℝ := ((a : ℝ) ^ 2 - 2 * b * c) + (2 * c ^ 2 - a * b) * t + (b ^ 2 - a * c) * t ^ 2
      with hPd
    have hP : ε * P = 1 := by
      rw [hε, hPd, ← hN']
      linear_combination ((b : ℝ) ^ 3 + 2 * c ^ 3 - 2 * a * b * c + (b ^ 2 * c - a * c ^ 2) * t) * ht
    have hP4 : 4 * P = (2 * a - b * t - c * t ^ 2) ^ 2 + 3 * (b * t - c * t ^ 2) ^ 2 := by
      rw [hPd]
      linear_combination (-(4 * (c : ℝ) ^ 2 * t - 4 * b * c)) * ht
    have hP0 : 0 ≤ P := by
      nlinarith [sq_nonneg (2 * (a : ℝ) - b * t - c * t ^ 2), sq_nonneg ((b : ℝ) * t - c * t ^ 2)]
    have hεpos : 0 < ε := by
      by_contra h
      push Not at h
      nlinarith [h, hP0]
    have hu1 : 1 < 1 + t + t ^ 2 := by nlinarith [sq_nonneg t]
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hεpos hu1
    refine ⟨n, ?_⟩
    have hpos : 0 < (1 + t + t ^ 2) ^ n := zpow_pos (by positivity) n
    obtain ⟨a', b', c', hN2, hη⟩ :=
      good_mul ht ⟨a, b, c, hN, rfl⟩ (good_zpow ht ht0 (-n))
    rw [zpow_neg] at hη
    have h1 : 1 ≤ ε * ((1 + t + t ^ 2) ^ n)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos, one_mul]; exact hn1
    have h2 : ε * ((1 + t + t ^ 2) ^ n)⁻¹ < 1 + t + t ^ 2 := by
      rw [mul_inv_lt_iff₀ hpos, mul_comm, ← zpow_add_one₀ (by positivity)]; exact hn2
    rw [hη] at h1 h2
    have := key ht ht0 a' b' c' hN2 h1 h2
    rw [← hη] at this
    field_simp at this
    linarith
  · rintro ⟨n, hn⟩
    obtain ⟨a', b', c', hN', he⟩ := good_zpow ht ht0 n
    rw [he] at hn
    obtain ⟨h1, h2, h3⟩ := lin_indep ht (a - a') (b - b') (c - c') (by push_cast; linarith)
    have : a = a' := by omega
    have : b = b' := by omega
    have : c = c' := by omega
    subst a' b' c'
    exact hN'

theorem final : ∀ a b c : ℤ,
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 ↔
    ∃ n : ℤ, (a : ℝ) + b * (2 : ℝ) ^ ((1 : ℝ) / 3) + c * (4 : ℝ) ^ ((1 : ℝ) / 3) =
      (1 + (2 : ℝ) ^ ((1 : ℝ) / 3) + (4 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
  intro a b c
  have ht0 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have ht : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]
  exact core ht ht0 a b c

end MO254458

theorem OMA.solution : type_of% @OMA.S_mo_254458.main := MO254458.final
