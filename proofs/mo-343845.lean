import OMAStatements.S_mo_343845

open OMA.S_mo_343845
open MvPolynomial

lemma mono_form (n : Fin 2 →₀ ℕ) (d : ℂ) :
    (monomial n d : MvPolynomial (Fin 2) ℂ) = C d * (X 0 ^ n 0 * X 1 ^ n 1) := by
  rw [monomial_eq]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two]

lemma act_monomial (t : ℂ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    act t (monomial m c) = monomial m (c * t ^ (m 0) * t⁻¹ ^ (m 1)) := by
  rw [mono_form, mono_form]
  simp [act, C_mul, C_pow, mul_pow]
  rw [← map_pow (C : ℂ →+* MvPolynomial (Fin 2) ℂ) t⁻¹ (m 1)]
  ring

lemma coeff_act (t : ℂ) (a : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (act t a) = t ^ (m 0) * t⁻¹ ^ (m 1) * coeff m a := by
  induction a using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [act_monomial]
    by_cases h : u = m
    · subst h
      simp only [coeff_monomial, if_true]
      ring
    · simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]
    ring

lemma pow_two_eq (j k : ℕ) (h : (2 : ℂ) ^ j * ((2 : ℂ)⁻¹) ^ k = 1) : j = k := by
  have h2 : (2 : ℂ) ^ j = 2 ^ k := by
    have h3 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [inv_pow] at h
    field_simp at h
    exact h
  have h4 : ((2 ^ j : ℕ) : ℂ) = ((2 ^ k : ℕ) : ℂ) := by push_cast; exact h2
  have h5 : 2 ^ j = 2 ^ k := Nat.cast_injective h4
  exact Nat.pow_right_injective (le_refl 2) h5

lemma supp_plus (a : MvPolynomial (Fin 2) ℂ) (h : ∀ t : ℂ, t ≠ 0 → C t * act t a = a) :
    ∀ m, coeff m a ≠ 0 → m 1 = m 0 + 1 := by
  intro m hm
  have h1 := congrArg (coeff m) (h 2 (by norm_num))
  rw [coeff_C_mul, coeff_act] at h1
  have h2 : ((2 : ℂ) ^ (m 0 + 1) * ((2 : ℂ)⁻¹) ^ (m 1) - 1) * coeff m a = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact (pow_two_eq _ _ (sub_eq_zero.mp h3)).symm
  · exact absurd h3 hm

lemma supp_minus (a : MvPolynomial (Fin 2) ℂ) (h : ∀ t : ℂ, t ≠ 0 → C t⁻¹ * act t a = a) :
    ∀ m, coeff m a ≠ 0 → m 0 = m 1 + 1 := by
  intro m hm
  have h1 := congrArg (coeff m) (h 2 (by norm_num))
  rw [coeff_C_mul, coeff_act] at h1
  have h2 : ((2 : ℂ) ^ (m 0) * ((2 : ℂ)⁻¹) ^ (m 1 + 1) - 1) * coeff m a = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact pow_two_eq _ _ (sub_eq_zero.mp h3)
  · exact absurd h3 hm

lemma fin2_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

lemma mono_eq_y (m : Fin 2 →₀ ℕ) (c : ℂ) (h : m 1 = m 0 + 1) :
    monomial m c = X 1 * pull (Polynomial.C c * Polynomial.X ^ (m 0)) := by
  rw [fin2_eq m, h]
  simp only [pull, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow, algebraMap_eq,
    monomial_eq]
  simp
  ring

lemma mono_eq_x (m : Fin 2 →₀ ℕ) (c : ℂ) (h : m 0 = m 1 + 1) :
    monomial m c = X 0 * pull (Polynomial.C c * Polynomial.X ^ (m 1)) := by
  rw [fin2_eq m, h]
  simp only [pull, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow, algebraMap_eq,
    monomial_eq]
  simp
  ring

lemma form_y (a : MvPolynomial (Fin 2) ℂ) (h : ∀ m, coeff m a ≠ 0 → m 1 = m 0 + 1) :
    ∃ f : Polynomial ℂ, a = X 1 * pull f := by
  refine ⟨∑ m ∈ a.support, Polynomial.C (coeff m a) * Polynomial.X ^ (m 0), ?_⟩
  conv_lhs => rw [a.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  exact mono_eq_y m _ (h m (mem_support_iff.mp hm))

lemma form_x (a : MvPolynomial (Fin 2) ℂ) (h : ∀ m, coeff m a ≠ 0 → m 0 = m 1 + 1) :
    ∃ f : Polynomial ℂ, a = X 0 * pull f := by
  refine ⟨∑ m ∈ a.support, Polynomial.C (coeff m a) * Polynomial.X ^ (m 1), ?_⟩
  conv_lhs => rw [a.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  exact mono_eq_x m _ (h m (mem_support_iff.mp hm))

lemma C_mul_inv' (t : ℂ) (ht : t ≠ 0) : (C t * C t⁻¹ : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [← C_mul, mul_inv_cancel₀ ht, C_1]

lemma act_pull (t : ℂ) (ht : t ≠ 0) (f : Polynomial ℂ) : act t (pull f) = pull f := by
  have h : act t (X 0 * X 1) = X 0 * X 1 := by
    simp only [act, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) * C_mul_inv' t ht
  unfold pull
  rw [← Polynomial.aeval_algHom_apply, h]

lemma act_X0 (t : ℂ) : act t (X 0) = C t * X 0 := by simp [act]

lemma act_X1 (t : ℂ) : act t (X 1) = C t⁻¹ * X 1 := by simp [act]

lemma pull_inj : Function.Injective pull := by
  let r : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, 1]
  have hr : r.comp pull = AlgHom.id ℂ _ := Polynomial.algHom_ext (by simp [pull, r])
  intro f g h
  have h1 : r (pull f) = r (pull g) := by rw [h]
  have h2 := AlgHom.congr_fun hr f
  have h3 := AlgHom.congr_fun hr g
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2 h3
  rw [← h2, ← h3, h1]

lemma form_iff (a b : MvPolynomial (Fin 2) ℂ) : IsInvForm a b ↔
    ∃ f g : Polynomial ℂ, a = X 1 * pull f ∧ b = X 0 * pull g := by
  constructor
  · intro hinv
    obtain ⟨f, hf⟩ := form_y a (supp_plus a (fun t ht => (hinv t ht).1))
    obtain ⟨g, hg⟩ := form_x b (supp_minus b (fun t ht => (hinv t ht).2))
    exact ⟨f, g, hf, hg⟩
  · rintro ⟨f, g, rfl, rfl⟩ t ht
    constructor
    · rw [map_mul, act_pull t ht, act_X1]
      calc C t * (C t⁻¹ * X 1 * pull f) = (C t * C t⁻¹) * X 1 * pull f := by ring
        _ = _ := by rw [C_mul_inv' t ht, one_mul]
    · rw [map_mul, act_pull t ht, act_X0]
      calc C t⁻¹ * (C t * X 0 * pull g) = (C t * C t⁻¹) * X 0 * pull g := by ring
        _ = _ := by rw [C_mul_inv' t ht, one_mul]

lemma field_iff (u v : MvPolynomial (Fin 2) ℂ) : IsInvField u v ↔
    ∃ f g : Polynomial ℂ, u = X 0 * pull f ∧ v = X 1 * pull g := by
  constructor
  · intro hinv
    obtain ⟨f, hf⟩ := form_x u (supp_minus u (fun t ht => (hinv t ht).1))
    obtain ⟨g, hg⟩ := form_y v (supp_plus v (fun t ht => (hinv t ht).2))
    exact ⟨f, g, hf, hg⟩
  · rintro ⟨f, g, rfl, rfl⟩ t ht
    constructor
    · rw [map_mul, act_pull t ht, act_X0]
      calc C t⁻¹ * (C t * X 0 * pull f) = (C t * C t⁻¹) * X 0 * pull f := by ring
        _ = _ := by rw [C_mul_inv' t ht, one_mul]
    · rw [map_mul, act_pull t ht, act_X1]
      calc C t * (C t⁻¹ * X 1 * pull g) = (C t * C t⁻¹) * X 1 * pull g := by ring
        _ = _ := by rw [C_mul_inv' t ht, one_mul]

lemma pull_X : pull Polynomial.X = X 0 * X 1 := by simp [pull]

theorem OMA.solution : type_of% @OMA.S_mo_343845.main := by
  refine ⟨form_iff, ?_, field_iff, ?_⟩
  · intro hall
    have hinv : IsInvForm 0 (X 0) := (form_iff 0 (X 0)).mpr ⟨0, 1, by simp, by simp⟩
    obtain ⟨f, h1, h2⟩ := hall 0 (X 0) hinv
    have h3 : pull f = 0 := by
      have hy : (X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := X_ne_zero 1
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h hy
      · exact h
    have h4 : pull f = 1 := by
      have hx : (X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := X_ne_zero 0
      apply mul_left_cancel₀ hx
      rw [mul_one]
      exact h2.symm
    rw [h3] at h4
    exact zero_ne_one h4
  · intro h
    constructor
    · rintro ⟨u, v, huv, he⟩
      obtain ⟨f, g, rfl, rfl⟩ := (field_iff u v).mp huv
      have : pull h = pull (Polynomial.X * (f + g)) := by
        rw [← he, map_mul, pull_X, map_add]
        ring
      have h5 := pull_inj this
      rw [h5]
      exact Dvd.intro _ rfl
    · rintro ⟨h', rfl⟩
      refine ⟨X 0 * pull h', 0, (field_iff _ _).mpr ⟨h', 0, rfl, by simp⟩, ?_⟩
      rw [map_mul, pull_X]
      ring
