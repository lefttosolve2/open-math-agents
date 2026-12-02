import OMAStatements.S_mo_56638
import Mathlib

namespace OMA.P272d

open Complex

noncomputable def evf (z : ℂ) : ℕ → ℂ := fun n => z ^ n / ((Real.sqrt (n.factorial) : ℝ) : ℂ)

theorem evf_mem (z : ℂ) : Memℓp (evf z) 2 := by
  refine memℓp_gen ?_
  have := Real.summable_pow_div_factorial (‖z‖ ^ 2)
  refine this.congr fun n => ?_
  simp only [evf, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show ENNReal.toReal 2 = ((2:ℕ):ℝ) by simp,
    Real.rpow_natCast, div_pow, Real.sq_sqrt (by positivity)]
  ring

noncomputable def ev (z : ℂ) : lp (fun _ : ℕ => ℂ) 2 := ⟨evf z, evf_mem z⟩

theorem inner_ev (z w : ℂ) : inner ℂ (ev z) (ev w) = Complex.exp (starRingEnd ℂ z * w) := by
  rw [lp.inner_eq_tsum, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  congr 1
  funext n
  simp only [ev, evf]
  change inner ℂ (z ^ n / ((Real.sqrt (n.factorial) : ℝ) : ℂ)) (w ^ n / ((Real.sqrt (n.factorial) : ℝ) : ℂ)) = _
  rw [RCLike.inner_apply]
  have h1 : (0:ℝ) < Real.sqrt (n.factorial) := Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)
  have h2 : ((Real.sqrt (n.factorial) : ℝ) : ℂ) * ((Real.sqrt (n.factorial) : ℝ) : ℂ) = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have h3 : ((Real.sqrt (n.factorial) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  simp only [map_div₀, map_pow, Complex.conj_ofReal, mul_pow]
  rw [← h2]
  field_simp

theorem ev_li : LinearIndependent ℂ ev := by
  let L : Module.End ℂ (ℕ → ℂ) :=
    { toFun := fun x n => x (n + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hu : LinearIndependent ℂ (fun z : ℂ => fun n : ℕ => z ^ n) := by
    refine L.eigenvectors_linearIndependent' (fun z => z) (fun _ _ h => h) _ fun z => ?_
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext n; simp [L, pow_succ, mul_comm]
    · intro h
      have := congr_fun h 0
      simp at this
  let Φ : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun x n => x n * ((Real.sqrt (n.factorial) : ℝ) : ℂ)
      map_add' := fun x y => by funext n; simp [add_mul]
      map_smul' := fun c x => by funext n; simp [mul_assoc] }
  refine LinearIndependent.of_comp Φ ?_
  convert hu using 1
  funext z n
  simp only [Function.comp, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  change evf z n * _ = _
  simp only [evf]
  have h1 : (0:ℝ) < Real.sqrt (n.factorial) := Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)
  have h3 : ((Real.sqrt (n.factorial) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  field_simp


noncomputable abbrev W := Submodule.span ℂ (Set.range ev)

noncomputable def bas : Module.Basis ℂ ℂ W := Module.Basis.span ev_li

theorem inner_bas (z w : ℂ) : inner ℂ (bas z) (bas w) = Complex.exp (starRingEnd ℂ z * w) := by
  rw [Submodule.coe_inner]
  simp only [bas, Module.Basis.span_apply]
  exact inner_ev z w

theorem inner_smul_bas_left (c z w : ℂ) :
    inner ℂ (c • bas z) (bas w) = starRingEnd ℂ c * Complex.exp (starRingEnd ℂ z * w) := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left]
  simp only [bas, Module.Basis.span_apply]
  rw [inner_ev]

theorem inner_smul_bas_right (c z w : ℂ) :
    inner ℂ (bas z) (c • bas w) = c * Complex.exp (starRingEnd ℂ z * w) := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
  simp only [bas, Module.Basis.span_apply]
  rw [inner_ev]

noncomputable def Dgen (s : ℂ) (k : ℂ → ℂ) : W →ₗ[ℂ] W := bas.constr ℂ (fun z => k z • bas (z + s))

theorem Dgen_bas (s : ℂ) (k : ℂ → ℂ) (z : ℂ) : Dgen s k (bas z) = k z • bas (z + s) :=
  bas.constr_basis ℂ _ z

theorem Dgen_symm (s : ℂ) (k : ℂ → ℂ)
    (h : ∀ z w, starRingEnd ℂ (k z) * Complex.exp (starRingEnd ℂ (z + s) * w) =
      k w * Complex.exp (starRingEnd ℂ z * (w + s))) (x y : W) :
    inner ℂ (Dgen s k x) y = inner ℂ x (Dgen s k y) := by
  have := LinearMap.ext_basis bas bas (B := (innerₛₗ ℂ).comp (Dgen s k))
    (B' := (innerₛₗ ℂ).compl₂ (Dgen s k)) (fun i j => by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, innerₛₗ_apply_apply, Dgen_bas,
        inner_smul_bas_left, inner_smul_bas_right]
      exact h i j)
  exact LinearMap.congr_fun₂ this x y

noncomputable def tt : ℂ := Complex.I * (Real.pi : ℂ) / 4

noncomputable def D : W →ₗ[ℂ] W := Dgen 1 (fun z => Complex.exp (z - 1 / 2))

noncomputable def D' : W →ₗ[ℂ] W := Dgen tt (fun z => Complex.exp (-tt * z - (Real.pi : ℂ) ^ 2 / 32))

theorem D_symm (x y : W) : inner ℂ (D x) y = inner ℂ x (D y) := by
  refine Dgen_symm _ _ (fun z w => ?_) x y
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_add, map_one, map_div₀, map_ofNat]
  ring

theorem conj_tt : starRingEnd ℂ tt = -tt := by
  simp only [tt, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem D'_symm (x y : W) : inner ℂ (D' x) y = inner ℂ x (D' y) := by
  refine Dgen_symm _ _ (fun z w => ?_) x y
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_add, map_neg, map_mul, map_div₀, map_pow, map_ofNat, conj_tt,
    Complex.conj_ofReal]
  ring

theorem pos_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : ∀ x y : E, inner ℂ (T x) y = inner ℂ x (T y)) (v : E) :
    ∃ r : ℝ, 0 ≤ r ∧ inner ℂ ((T ∘ₗ T) v) v = (r : ℂ) := by
  refine ⟨‖T v‖ ^ 2, by positivity, ?_⟩
  rw [LinearMap.comp_apply, hT, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem neg_val : inner ℂ ((D ∘ₗ D) ((D' ∘ₗ D') (bas 0))) (bas 0) = ((-1 : ℝ) : ℂ) := by
    have hAB : (D ∘ₗ D) ((D' ∘ₗ D') (bas 0)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) • bas (0 + tt + tt + 1 + 1) := by
      simp only [LinearMap.comp_apply, D, D', Dgen_bas, map_smul, smul_smul]
      congr 1
      simp only [← Complex.exp_add]
      congr 1
      simp only [tt]
      linear_combination (-(Real.pi : ℂ) ^ 2 / 16) * Complex.I_sq
    rw [hAB, Complex.exp_pi_mul_I, inner_smul_bas_left]
    simp

end OMA.P272d

open OMA.P272d in
theorem OMA.solution : type_of% @OMA.S_mo_56638.main := by
  refine ⟨W, inferInstance, inferInstance, ?_, D ∘ₗ D, D' ∘ₗ D', pos_sq D D_symm,
    pos_sq D' D'_symm, ?_, ?_⟩
  · intro hfin
    have := Module.Finite.finite_basis bas
    exact not_finite ℂ
  · have : (D ∘ₗ D) ∘ₗ (D' ∘ₗ D') = (D' ∘ₗ D') ∘ₗ (D ∘ₗ D) := by
      refine bas.ext fun z => ?_
      simp only [LinearMap.comp_apply, D, D', Dgen_bas, map_smul, smul_smul]
      rw [show z + tt + tt + 1 + 1 = z + 1 + 1 + tt + tt by ring]
      congr 1
      simp only [← Complex.exp_add]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by simp only [tt]; push_cast; ring⟩
    intro v
    exact LinearMap.congr_fun this v
  · exact ⟨bas 0, -1, by norm_num, neg_val⟩
