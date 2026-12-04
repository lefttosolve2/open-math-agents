import OMAStatements.S_mo_295032
import Mathlib

namespace OMA.P295032

open Complex

/-- The open set where both coordinates are nonzero. -/
def U : Set (ℂ × ℂ) := {p | p.1 ≠ 0} ∩ {p | p.2 ≠ 0}

/-- The linear flow with irrational ratio of weights `1 : √2`. -/
noncomputable def φ (t : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (exp t * p.1, exp (((Real.sqrt 2 : ℝ) : ℂ) * t) * p.2)

lemma U_open : IsOpen U :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

lemma hol : OMA.S_mo_295032.IsHolAction U φ := by
  refine ⟨fun x _ => ?_, fun s t x _ => ?_, fun t x hx => ?_, ?_⟩
  · simp [φ]
  · simp only [φ, Prod.mk.injEq]
    constructor
    · rw [exp_add]; ring
    · rw [mul_add, exp_add]; ring
  · exact ⟨mul_ne_zero (exp_ne_zero _) hx.1, mul_ne_zero (exp_ne_zero _) hx.2⟩
  · apply Differentiable.differentiableOn
    unfold φ
    fun_prop

lemma no_root (n : ℤ) :
    exp (((Real.sqrt 2 : ℝ) : ℂ) * (n * (2 * Real.pi * I))) ≠ -1 := by
  intro h
  have h2 : exp (2 * (((Real.sqrt 2 : ℝ) : ℂ) * (n * (2 * Real.pi * I)))) = 1 := by
    rw [two_mul, exp_add, h]; norm_num
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h2
  have hc : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (n : ℂ) = (k : ℂ) := by
    have hne := two_pi_I_ne_zero
    apply mul_right_cancel₀ hne
    rw [← hk]; ring
  have hr : (2 : ℝ) * Real.sqrt 2 * n = k := by exact_mod_cast hc
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    norm_num at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two k (2 * n)
    all_goals first
      | omega
      | (push_cast; rw [eq_div_iff (mul_ne_zero two_ne_zero hn')]; linarith)

lemma in_closure (y : ℂ × ℂ) :
    (y.1, -y.2) ∈ closure (OMA.S_mo_295032.orbit φ y) := by
  set a : ℝ := 2 * Real.pi * Real.sqrt 2
  set b : ℝ := 2 * Real.pi
  have hd : Dense (AddSubgroup.closure {a, b} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have : a / b = Real.sqrt 2 := by
      simp only [a, b]; field_simp
    rw [this]; exact irrational_sqrt_two
  let h : ℝ → ℂ × ℂ := fun s => (y.1, exp (I * (s : ℂ)) * y.2)
  have hcont : Continuous h := by fun_prop
  have hmaps : Set.MapsTo h (AddSubgroup.closure {a, b} : Set ℝ)
      (OMA.S_mo_295032.orbit φ y) := by
    intro g hg
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hg
    refine ⟨m * (2 * Real.pi * I), ?_⟩
    simp only [φ, h, Prod.mk.injEq]
    constructor
    · rw [exp_int_mul_two_pi_mul_I, one_mul]
    · congr 1
      have e1 : I * (((m • a + n • b : ℝ)) : ℂ) =
          ((Real.sqrt 2 : ℝ) : ℂ) * (m * (2 * Real.pi * I)) + n * (2 * Real.pi * I) := by
        simp only [zsmul_eq_mul, a, b]
        push_cast
        ring
      rw [e1, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hpi : Real.pi ∈ closure (AddSubgroup.closure {a, b} : Set ℝ) := by
    rw [hd.closure_eq]; trivial
  have := map_mem_closure hcont hpi hmaps
  have hval : h Real.pi = (y.1, -y.2) := by
    simp only [h, Prod.mk.injEq, true_and]
    rw [mul_comm I, exp_pi_mul_I]; ring
  rwa [hval] at this

end OMA.P295032

open OMA.P295032 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295032.main) := by
  intro hmain
  obtain ⟨y, hyU, _, hcl⟩ := hmain U U_open φ hol (1, 1) ⟨one_ne_zero, one_ne_zero⟩
  have hqU : (y.1, -y.2) ∈ U := ⟨hyU.1, neg_ne_zero.mpr hyU.2⟩
  obtain ⟨t, ht⟩ := hcl ⟨in_closure y, hqU⟩
  simp only [φ, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  have he1 : Complex.exp t = 1 := by
    have : Complex.exp t * y.1 = 1 * y.1 := by rw [h1, one_mul]
    exact mul_right_cancel₀ hyU.1 this
  have he2 : Complex.exp (((Real.sqrt 2 : ℝ) : ℂ) * t) = -1 := by
    have : Complex.exp (((Real.sqrt 2 : ℝ) : ℂ) * t) * y.2 = (-1) * y.2 := by rw [h2]; ring
    exact mul_right_cancel₀ hyU.2 this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he1
  rw [hn] at he2
  exact no_root n he2
