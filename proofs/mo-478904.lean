import OMAStatements.S_mo_478904

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex
open OMA.S_mo_478904
open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm CongruenceSubgroup MatrixGroups

private def gamma : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two]⟩

private lemma gamma_i : gamma • I = tau := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply]
  norm_num [gamma, tau]
  apply (div_eq_iff _).mpr
  · linear_combination -(1/2) * Complex.I_sq
  · intro h
    simpa using congrArg Complex.im h

private lemma denom_gamma : denom gamma I = Complex.I + 1 := by
  change (((1 : ℤ) : ℝ) : ℂ) * Complex.I + (((1 : ℤ) : ℝ) : ℂ) = _
  norm_num

private lemma weight {k : ℤ} (f : ModularForm 𝒮ℒ k) (g : SL(2, ℤ)) :
    f (g • I) = (denom g I) ^ k * f I := by
  exact slash_action_eqn'' f (show Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ from ⟨g, rfl⟩) I

private lemma e6_i : E₆ I = 0 := by
  have h := weight E₆ S
  have hS : S • I = I := by rw [modular_S_smul, UpperHalfPlane.ext_iff]; simp
  rw [hS, denom_S] at h
  norm_num [show Complex.I ^ 6 = -1 by rw [show 6 = 4 + 2 by decide, pow_add,
    Complex.I_pow_four, Complex.I_sq]; ring] at h
  linear_combination h / 2

private lemma e6_tau : E₆ tau = 0 := by
  rw [← gamma_i, weight, e6_i, mul_zero]

private lemma e4_tau : E₄ tau = -4 * E₄ I := by
  rw [← gamma_i, weight, denom_gamma]
  have h : (Complex.I + 1) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
  rw [show (Complex.I + 1) ^ (4 : ℤ) = ((Complex.I + 1) ^ 2) ^ 2 by norm_num; ring, h, mul_pow, Complex.I_sq]
  ring

private lemma cube (z : ℍ) (h : E₆ z = 0) :
    E₄ z ^ 3 = 1728 * discriminant z := by
  have hd := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [h] at hd
  linear_combination -1728 * hd

private lemma j_eval (z : ℍ) (h : E₆ z = 0) : j z = 1728 := by
  rw [j, div_pow, ← pow_mul, cube z h]
  exact mul_div_cancel_right₀ _ (discriminant_ne_zero z)

private lemma alpha_eval {z : ℍ} (h : j z = 1728) : alpha z = 1 / 2 := by
  norm_num [alpha, h]

private lemma first_eq {F : ℂ → ℂ} {z : ℍ} (h : j z = 1728) (hf : First F z) :
    E₄ z ^ 3 = F (1 / 2) ^ 12 := by
  rw [First, alpha_eval h, j, div_pow, div_pow, ← pow_mul, ← pow_mul] at hf
  exact (div_left_inj' (discriminant_ne_zero z)).mp hf

private lemma no_first (F : ℂ → ℂ) : ¬ (First F I ∧ First F tau) := by
  rintro ⟨hi, ht⟩
  have he := (first_eq (j_eval I e6_i) hi).trans (first_eq (j_eval tau e6_tau) ht).symm
  rw [e4_tau, mul_pow, cube I e6_i] at he
  apply discriminant_ne_zero I
  linear_combination he / 112320

private lemma no_second (F : ℂ → ℂ) (hf : F (1 / 2) ≠ 0) : ¬ Second F tau := by
  intro h
  rw [Second, alpha_eval (j_eval tau e6_tau), show (1 : ℂ) - 1 / 2 = 1 / 2 by ring,
    div_self hf] at h
  have hRe := congrArg Complex.re h
  norm_num [tau, Complex.div_re, Complex.div_im, sq] at hRe

private lemma poch_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x ∧ (ascPochhammer ℝ n).eval x ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm ((n : ℝ) + 1)]
    exact ⟨mul_nonneg ih.1 (by positivity), mul_le_mul ih.2 (by linarith)
      (by positivity) (by positivity)⟩

private lemma coeff_bound (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  have ha := poch_bound (1 / 6) (by norm_num) (by norm_num) n
  have hb := poch_bound (5 / 6) (by norm_num) (by norm_num) n
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold coeff
  refine ⟨div_nonneg (mul_nonneg ha.1 hb.1) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity), one_mul, sq]
  exact mul_le_mul ha.2 hb.2 hb.1 hf.le

private lemma converges : Summable (fun n : ℕ => coeff n * (1 / 2 : ℝ) ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (coeff_bound n).1 (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (coeff_bound n).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma gauss_pos : 0 < (gauss (1 / 2)).re := by
  have h : gauss (1 / 2) = ((∑' n : ℕ, coeff n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
    simp [gauss, Complex.ofReal_tsum]
  rw [h, Complex.ofReal_re]
  exact converges.tsum_pos (fun n => mul_nonneg (coeff_bound n).1 (by positivity)) 0
    (by norm_num [coeff])

theorem OMA.solution : type_of% @OMA.S_mo_478904.main := by
  have hi := j_eval I e6_i
  have ht := j_eval tau e6_tau
  have hne : gauss (1 / 2) ≠ 0 := by
    intro h
    have hp := gauss_pos
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact ⟨hi, ht, alpha_eval hi, alpha_eval ht, no_first, no_second, converges, gauss_pos, hne,
    no_first gauss, no_second gauss hne⟩
