import OMAStatements.S_mo_322463

open OMA.S_mo_322463
open Complex Real

lemma mo322463_term (n : ℤ) (σ : ℂ) :
    cexp (π * I * (n : ℂ) ^ 2 * (σ - 1)) = jacobiTheta₂_term n (1 / 2) σ := by
  unfold jacobiTheta₂_term
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  refine ⟨-k, ?_⟩
  have hk' : (n : ℂ) * (n + 1) = k + k := by exact_mod_cast hk
  push_cast
  have : (n : ℂ) ^ 2 = (k + k) - n := by linear_combination hk'
  rw [this]
  ring

lemma mo322463_theta (σ : ℂ) : jacobiTheta (σ - 1) = jacobiTheta₂ (1 / 2) σ := by
  unfold jacobiTheta jacobiTheta₂
  exact tsum_congr (fun n => mo322463_term n σ)

lemma mo322463_hasSumZ {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2))
      (cexp (π * I * τ / 4) * jacobiTheta₂ (-τ / 2) τ) := by
  have h1 := (hasSum_jacobiTheta₂_term (-τ / 2) hτ).mul_left (cexp (π * I * τ / 4))
  have hf : (fun n : ℤ => cexp (π * I * τ * (((n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2)) =
      fun i : ℤ => cexp (π * I * τ / 4) * jacobiTheta₂_term i (-τ / 2) τ := by
    funext n
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : HasSum (fun n : ℤ => cexp (π * I * τ * (((n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2))
      (cexp (π * I * τ / 4) * jacobiTheta₂ (-τ / 2) τ) := by
    rw [hf]
    exact h1
  exact (Equiv.subRight (1 : ℤ)).hasSum_iff.mp h2

lemma mo322463_hasSumN {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => 2 * cexp (2 * π * I * τ * (((2 * n + 1 : ℕ) : ℂ) ^ 2 / 8)))
      (cexp (π * I * τ / 4) * jacobiTheta₂ (-τ / 2) τ) := by
  set h : ℤ → ℂ := fun n => cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) with hh
  have hz := mo322463_hasSumZ hτ
  have hsum : Summable h := hz.summable
  have hs1 : Summable (fun n : ℕ => h n) :=
    hsum.comp_injective Nat.cast_injective
  have hsym : ∀ n : ℕ, h (-((n : ℤ) + 1)) = h n := by
    intro n
    simp only [hh]
    congr 2
    push_cast
    ring
  have hs2 : HasSum (fun n : ℕ => h (-((n : ℤ) + 1))) (∑' n : ℕ, h n) := by
    simp_rw [hsym]
    exact hs1.hasSum
  have hall : HasSum h ((∑' n : ℕ, h n) + ∑' n : ℕ, h n) :=
    HasSum.of_nat_of_neg_add_one hs1.hasSum hs2
  have heq : (cexp (π * I * τ / 4) * jacobiTheta₂ (-τ / 2) τ) = (∑' n : ℕ, h n) + ∑' n : ℕ, h n :=
    hz.unique hall
  have h3 := hs1.hasSum.mul_left 2
  have hf : (fun n : ℕ => 2 * cexp (2 * π * I * τ * (((2 * n + 1 : ℕ) : ℂ) ^ 2 / 8))) =
      fun i : ℕ => 2 * h (i : ℤ) := by
    funext n
    simp only [hh]
    congr 2
    push_cast
    ring
  have hv : (∑' n : ℕ, h n) + ∑' n : ℕ, h n = 2 * ∑' n : ℕ, h n := by ring
  rw [heq, hf, hv]
  exact h3

theorem OMA.solution : type_of% @OMA.S_mo_322463.main := by
  intro τ hτ
  have hτ0 : τ ≠ 0 := by
    intro h
    rw [h] at hτ
    simp at hτ
  set σ : ℂ := -1 / τ with hσ
  have hσim : 0 < σ.im := by
    rw [hσ, neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.mpr hτ0)
  have hσ0 : σ ≠ 0 := by
    rw [hσ]; exact div_ne_zero (by norm_num) hτ0
  have e1 : -(τ + 1) / τ = σ - 1 := by
    rw [hσ]; field_simp; ring
  have e2 : -1 / σ = τ := by
    rw [hσ]; field_simp
  have e3 : (1 / 2 : ℂ) / σ = -τ / 2 := by
    rw [hσ]; field_simp
  have e4 : -π * I * (1 / 2 : ℂ) ^ 2 / σ = π * I * τ / 4 := by
    rw [hσ]; field_simp; ring
  have FE := jacobiTheta₂_functional_equation (1 / 2 : ℂ) σ
  rw [e2, e3, e4] at FE
  set w : ℂ := -I * τ with hw
  have hwre : 0 < w.re := by
    rw [hw]
    simpa only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg] using hτ
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hwre; simp at hwre
  have hwarg : w.arg ≠ π := by
    intro h
    exact absurd (Complex.arg_eq_pi_iff.mp h).1 (not_lt.mpr hwre.le)
  have e5 : -I * σ = w⁻¹ := by
    rw [hσ, hw]
    field_simp
    simp
  have hcp : (w ^ (1 / 2 : ℂ)) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hw0
  rw [e5, Complex.inv_cpow w _ hwarg] at FE
  have hmain := mo322463_hasSumN hτ
  rw [e1, mo322463_theta, FE]
  convert hmain using 1
  field_simp
