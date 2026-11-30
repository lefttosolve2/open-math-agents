import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The recurrence `x (k + 2) = a x (k + 1) - q x k` with `x 0 = 1`, `x 1 = a` is solved by
`x k = ∑_{j ≤ k} α^j β^(k - j)` where `α, β` are the complex roots of `T^2 - a T + q`.
If `a^2 ≤ 4 q` the roots are conjugate with `|α|^2 = q ≤ q^2`; otherwise they are real with
the sign of `a`, so `|α|, |β| ≤ |a| ≤ q`. Each of the `k + 1` terms is at most `q^k`.
Adapted from the merged proof `HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1` (@yhay81).
-/

namespace A5Rec

lemma seq_eq_sum_roots {u : ℕ → ℝ} {a q : ℝ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        rw [hrec m]; push_cast; ring
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

lemma roots_exist {a q : ℝ} (hq : 1 ≤ q) (ha : |a| ≤ q) :
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ q ∧ ‖β‖ ≤ q := by
  by_cases hdisc : a ^ 2 ≤ 4 * q
  · have hd_sq : Real.sqrt (4 * q - a ^ 2) ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
    set d : ℝ := Real.sqrt (4 * q - a ^ 2) with hd
    have hnα : ‖(⟨a / 2, d / 2⟩ : ℂ)‖ ^ 2 = q := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hd_sq]
    have hnβ : ‖(⟨a / 2, -(d / 2)⟩ : ℂ)‖ ^ 2 = q := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hd_sq]
    refine ⟨⟨a / 2, d / 2⟩, ⟨a / 2, -(d / 2)⟩, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp
    · apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]
        nlinarith [hd_sq]
      · simp only [Complex.mul_im, Complex.ofReal_im]
        ring
    · nlinarith [norm_nonneg (⟨a / 2, d / 2⟩ : ℂ)]
    · nlinarith [norm_nonneg (⟨a / 2, -(d / 2)⟩ : ℂ)]
  · push Not at hdisc
    have hd_sq : Real.sqrt (a ^ 2 - 4 * q) ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    have hd_nn : 0 ≤ Real.sqrt (a ^ 2 - 4 * q) := Real.sqrt_nonneg _
    set d : ℝ := Real.sqrt (a ^ 2 - 4 * q) with hd
    have hd_le : d ≤ |a| := by
      have hsq : d ^ 2 ≤ |a| ^ 2 := by
        rw [sq_abs, hd_sq]; linarith
      nlinarith [abs_nonneg a]
    have hαR : |(a + d) / 2| ≤ q := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have hβR : |(a - d) / 2| ≤ q := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have hprodR : (a + d) / 2 * ((a - d) / 2) = q := by nlinarith [hd_sq]
    refine ⟨(((a + d) / 2 : ℝ) : ℂ), (((a - d) / 2 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_add]; congr 1; ring
    · rw [← Complex.ofReal_mul, hprodR]
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hαR
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hβR

theorem bound (a q : ℝ) (x : ℕ → ℝ) (hq : 1 ≤ q) (ha : |a| ≤ q) (h0 : x 0 = 1) (h1 : x 1 = a)
    (hrec : ∀ k, x (k + 2) = a * x (k + 1) - q * x k) (k : ℕ) :
    |x k| ≤ (k + 1) * q ^ k := by
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := roots_exist hq ha
  have hf := seq_eq_sum_roots h0 h1 hrec hs hp k
  have hn : |x k| = ‖(x k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hf]
  calc ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), q ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ j * ‖β‖ ^ (k - j) ≤ q ^ j * q ^ (k - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
          _ = q ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    _ = (k + 1) * q ^ k := by simp

end A5Rec

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro a q x hq ha h0 h1 hrec k
  exact A5Rec.bound a q x hq ha h0 h1 hrec k
