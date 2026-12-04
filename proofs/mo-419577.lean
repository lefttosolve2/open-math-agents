import OMAStatements.S_mo_419577

open OMA.S_mo_419577 MeasureTheory Filter Set
open scoped ENNReal Topology
set_option maxHeartbeats 850000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419577.main) := by
  classical
  intro claim
  let w (x : ℝ) := Real.exp (-|x⁻¹|)
  have wp (x : ℝ) : 0<w x := Real.exp_pos _
  have wm : Measurable w := by dsimp [w]; fun_prop
  let J : (ℝ → ℝ) ≃ₗ[ℝ] (ℝ → ℝ) := {
    toFun := fun f x => w x*f x
    invFun := fun f x => f x/w x
    left_inv := fun f => by ext x; exact mul_div_cancel_left₀ (f x) (wp x).ne'
    right_inv := fun f => by ext x; change w x*(f x/w x)=f x; field_simp [(wp x).ne']
    map_add' := fun f g => by ext x; exact mul_add _ _ _
    map_smul' := fun c f => by ext x; change w x*(c*f x)=c*(w x*f x); ring }
  let X := {f | MemLp (J f) ⊤ μ01}
  let N (f : ℝ → ℝ) := (eLpNorm (J f) ⊤ μ01).toReal
  have oneX : (fun _ : ℝ => (1:ℝ))∈X := by
    apply memLp_top_of_bound (C := 1)
    · simpa [J] using wm.aestronglyMeasurable (μ := μ01)
    · apply Eventually.of_forall; intro x
      change ‖w x*1‖≤1
      rw [mul_one,Real.norm_eq_abs,abs_of_pos (wp x)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have plus {f g : ℝ → ℝ} (hf : f∈X) (hg : g∈X) : f+g∈X := by
    change MemLp (J (f+g)) ⊤ μ01; rw [map_add]; exact MemLp.add hf hg
  have scalar (c : ℝ) {f : ℝ → ℝ} (hf : f∈X) : c • f∈X := by
    change MemLp (J (c • f)) ⊤ μ01; rw [map_smul]; exact MemLp.const_smul hf c
  let pt {f : ℝ → ℝ} (hf : f∈X) := (hf : MemLp (J f) ⊤ μ01).toLp (J f)
  have distN {f g : ℝ → ℝ} (hf : f∈X) (hg : g∈X) : N (f-g)=dist (pt hf) (pt hg) := by
    rw [dist_eq_norm]; dsimp only [N]; rw [map_sub]
    exact (Lp.norm_toLp _ ((show MemLp (J f) ⊤ μ01 from hf).sub hg)).symm
  have space : IsQBFS X N := by
    refine ⟨?_,?_,fun _ hf _ hg => plus hf hg,fun c _ hf => scalar c hf,fun _ _ => ENNReal.toReal_nonneg,?_,?_,?_,?_,?_,oneX⟩
    · intro f hf
      have h : AEStronglyMeasurable (J f) μ01 := (show MemLp (J f) ⊤ μ01 from hf).1
      have he : f=fun x => J f x/w x := by ext x; exact (mul_div_cancel_left₀ _ (wp x).ne').symm
      exact (show AEStronglyMeasurable (fun x => J f x/w x) μ01 by convert h.mul wm.inv.aestronglyMeasurable using 1; funext x; exact div_eq_mul_inv _ _).congr (Filter.EventuallyEq.of_eq he.symm)
    · change MemLp (J 0) ⊤ μ01; rw [map_zero]; exact MemLp.zero
    · intro f hf
      have hf' : MemLp (J f) ⊤ μ01 := hf
      simp only [N,ENNReal.toReal_eq_zero_iff,hf'.2.ne,or_false,eLpNorm_eq_zero_iff hf'.1 ENNReal.top_ne_zero]
      exact ⟨fun he => he.mono fun x h => (mul_eq_zero.mp h).resolve_left (wp x).ne',fun he => he.mono fun x h => by change w x*f x=0; rw [h]; simp⟩
    · intro c f _
      dsimp only [N]; rw [map_smul,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs]
    · refine ⟨1,le_rfl,?_⟩
      intro f hf g hg
      have hf' : MemLp (J f) ⊤ μ01 := hf
      have hg' : MemLp (J g) ⊤ μ01 := hg
      simp only [N,map_add,one_mul,←ENNReal.toReal_add hf'.2.ne hg'.2.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf'.2.ne,hg'.2.ne⟩) (eLpNorm_add_le hf'.1 hg'.1 (by simp))
    · intro f hf g hg le
      have hf' : MemLp (J f) ⊤ μ01 := hf
      have m : AEStronglyMeasurable (J g) μ01 := wm.aestronglyMeasurable.mul hg
      have b : ∀ᵐ x ∂μ01,‖J g x‖≤‖J f x‖ := le.mono fun x hx => by
        change |w x*g x|≤|w x*f x|; rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      exact ⟨hf'.of_le m b,ENNReal.toReal_mono hf'.2.ne (eLpNorm_mono_ae b)⟩
    · intro u hu cauchy
      let v (n : ℕ) := pt (hu n)
      have hc : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨M,hM⟩ := cauchy ε hε
        exact ⟨M,fun m hm n hn => (distN (hu m) (hu n)) ▸ hM m hm n hn⟩
      obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
      let g := J.symm (b : ℝ → ℝ)
      have jg : J g=(b : ℝ → ℝ) := J.apply_symm_apply _
      have hg : g∈X := by change MemLp (J g) ⊤ μ01; rw [jg]; exact Lp.memLp b
      have ep : pt hg=b := by
        apply Lp.ext; exact (show MemLp (J g) ⊤ μ01 from hg).coeFn_toLp.trans (Filter.EventuallyEq.of_eq jg)
      refine ⟨g,hg,?_⟩
      simp_rw [distN (hu _) hg,ep]
      exact tendsto_iff_dist_tendsto_zero.mp hb
  obtain ⟨p,hp,all⟩ := claim X N space
  let f (x : ℝ) := Real.exp |x⁻¹|
  have jf : J f=fun _ => (1:ℝ) := by ext x; change Real.exp (-|x⁻¹|)*Real.exp |x⁻¹|=1; rw [←Real.exp_add]; simp
  have fx : f∈X := by change MemLp (J f) ⊤ μ01; rw [jf]; exact memLp_const _
  have ip := (all f fx).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at ip
  have bad : Integrable (fun x : ℝ => x⁻¹) μ01 := by
    apply (ip.const_mul (1/p)).mono' (by fun_prop)
    apply Eventually.of_forall; intro x
    change |x⁻¹|≤1/p*‖Real.exp |x⁻¹|‖^p
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_mul]
    have h := Real.add_one_le_exp (|x⁻¹| * p)
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ hp]; linarith
  have imp : IntegrableOn (fun x : ℝ => x^(-1:ℝ)) (Ioo 0 1) := by
    simpa only [Real.rpow_neg_one] using (show IntegrableOn (fun x : ℝ => x⁻¹) (Icc 0 1) volume from bad).mono_set (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc 0 1)
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mp imp
  linarith
