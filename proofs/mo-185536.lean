import OMAStatements.S_mo_185536

namespace OMA.P_mo_185536

private lemma exp_eq_cfc_exp {A : Type} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    NormedSpace.exp a = cfc Real.exp a := by
  let K := spectrum ℝ a
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (spectrum.isCompact a)
  let f : C(K, ℝ) := ⟨fun x => (x : ℝ), continuous_subtype_val⟩
  let g : C(K, ℝ) := ⟨fun x => Real.exp (x : ℝ), Real.continuous_exp.comp continuous_subtype_val⟩
  let t : ℕ → C(K, ℝ) := fun n => (n.factorial : ℝ)⁻¹ • f ^ n
  have hnorm_pow : ∀ n : ℕ, ‖f ^ n‖ ≤ ‖f‖ ^ n := by
    intro n
    rw [ContinuousMap.norm_le _ (pow_nonneg (norm_nonneg f) n)]
    intro x
    change ‖(f x) ^ n‖ ≤ ‖f‖ ^ n
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) n
  have hsumm_norm : Summable (fun n : ℕ => ‖t n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_pow_div_factorial ‖f‖)
    dsimp only [t]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hnorm_pow n) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsumm : Summable t := hsumm_norm.of_norm
  have htsum : ∑' n, t n = g := by
    ext x
    have h1 : (∑' n, t n) x = ∑' n, (t n) x := by
      have hhas := hsumm.hasSum
      have hev := (ContinuousMap.evalCLM ℝ x).hasSum hhas
      exact hev.tsum_eq.symm
    rw [h1]
    change ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (x : ℝ) ^ n = Real.exp (x : ℝ)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    rfl
  have hhas_C : HasSum t g := htsum ▸ hsumm.hasSum
  have hhas_A : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • a ^ n) (cfcHom ha g) := by
    let φ : C(K, ℝ) →+ A := (cfcHom ha).toAddMonoidHom
    have hcont : Continuous φ := cfcHom_continuous ha
    have hmap := hhas_C.map φ hcont
    refine hmap.congr_fun fun n => ?_
    symm
    change cfcHom ha ((n.factorial : ℝ)⁻¹ • f ^ n) = (n.factorial : ℝ)⁻¹ • a ^ n
    rw [map_smul, map_pow]
    have hf : cfcHom ha f = a := cfcHom_id ha
    rw [hf]
  have hexp_eq : NormedSpace.exp a = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  rw [hexp_eq, hhas_A.tsum_eq, cfc_apply Real.exp a]
  rfl

private lemma cfc_log_exp {A : Type} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    cfc Real.log (NormedSpace.exp a) = a := by
  rw [exp_eq_cfc_exp ha]
  have hcont_log : ContinuousOn Real.log (Real.exp '' spectrum ℝ a) := by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨x, _, rfl⟩
    exact (Real.exp_pos x).ne'
  rw [← cfc_comp Real.log Real.exp a ha hcont_log Real.continuous_exp.continuousOn]
  have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [hcomp, cfc_id ℝ a]

end OMA.P_mo_185536

theorem OMA.solution : type_of% @OMA.S_mo_185536.main := by
  intro A _ a b ha hb hne heq
  apply hne
  rw [← OMA.P_mo_185536.cfc_log_exp ha, ← OMA.P_mo_185536.cfc_log_exp hb, heq]
