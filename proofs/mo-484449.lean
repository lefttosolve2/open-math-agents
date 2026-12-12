import OMAStatements.S_mo_484449

/-
Crux. For all real vector spaces X and Y, every real seminormed space Z, all
linear maps A : X →ₗ[ℝ] Y and B : X →ₗ[ℝ] Z, and each f in the range of A,
there exists a linear map L : Y →ₗ[ℝ] ℝ such that
  (∀ x : X, ‖L (A x)‖ ≤ ‖B x‖) ∧
  (∀ t : ℝ, (∀ x : X, A x = f → t ≤ ‖B x‖) → t ≤ L f).
-/

open MeasureTheory OMA.S_mo_484449
open scoped ENNReal ContDiff
noncomputable section

private theorem trace_support
    {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →ₗ[ℝ] Y) (B : X →ₗ[ℝ] Z) {f : Y} (hf : f ∈ A.range) :
    ∃ L : Y →ₗ[ℝ] ℝ, (∀ x : X, ‖L (A x)‖ ≤ ‖B x‖) ∧
      (∀ t : ℝ, (∀ x : X, A x = f → t ≤ ‖B x‖) → t ≤ L f) := by
  obtain ⟨x₀, rfl⟩ := hf
  let W : Submodule ℝ Z := A.ker.map B
  obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℝ (W.mkQ (B x₀))
  let T : X →ₗ[ℝ] ℝ := φ.toLinearMap.comp (W.mkQ.comp B)
  have hker : A.ker ≤ T.ker := by
    intro x hx
    have hmem : B x ∈ W := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    have hzero : W.mkQ (B x) = 0 := by
      change Submodule.Quotient.mk (B x) = Submodule.Quotient.mk (0 : Z)
      exact (Submodule.Quotient.eq W).mpr (by simpa using hmem)
    change φ (W.mkQ (B x)) = 0
    rw [hzero, map_zero]
  let F : A.range →ₗ[ℝ] ℝ := (A.ker.liftQ T hker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hExt⟩ := F.exists_extend
  have hL (x : X) : L (A x) = T x := by
    let y : A.range := ⟨A x, ⟨x, rfl⟩⟩
    calc
      L (A x) = F y := DFunLike.congr_fun hExt y
      _ = T x := by
        change (A.ker.liftQ T hker) (A.quotKerEquivRange.symm ⟨A x, _⟩) = T x
        exact (congrArg (A.ker.liftQ T hker)
          (A.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)).trans
            (Submodule.liftQ_apply A.ker T x)
  refine ⟨L, ?_, ?_⟩
  · intro x
    rw [hL]
    change ‖φ (W.mkQ (B x))‖ ≤ ‖B x‖
    calc
      ‖φ (W.mkQ (B x))‖ ≤ ‖φ‖ * ‖W.mkQ (B x)‖ := φ.le_opNorm _
      _ ≤ 1 * ‖W.mkQ (B x)‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ ≤ ‖B x‖ := by simpa only [one_mul, Submodule.mkQ_apply] using
        Submodule.Quotient.norm_mk_le W (B x)
  · intro t ht
    rw [hL x₀]
    change t ≤ φ (W.mkQ (B x₀))
    rw [hφx]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨z, hz, hzn⟩ := Submodule.Quotient.norm_mk_lt (W.mkQ (B x₀)) hε
    obtain ⟨v, hv, hvB⟩ := Submodule.mem_map.mp ((Submodule.Quotient.eq W).mp hz)
    have hA : A (v + x₀) = A x₀ := by simp [LinearMap.mem_ker.mp hv]
    have hB : B (v + x₀) = z := by rw [map_add, hvB, sub_add_cancel]
    calc
      t ≤ ‖B (v + x₀)‖ := ht _ hA
      _ = ‖z‖ := congrArg norm hB
      _ ≤ ‖W.mkQ (B x₀)‖ + ε := hzn.le

variable {n : ℕ} {k : WithTop ℕ∞}

private theorem first_deriv_smooth (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ 1 (fderiv ℝ g) :=
  hg.fderiv_right (by
    convert hk using 1
    rfl)

private theorem hess_continuous (hk : 2 ≤ k) {g : E n → ℝ} (hg : ContDiff ℝ k g) :
    Continuous (hess g) := by
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    ((first_deriv_smooth hk hg).fderiv_right (m := 0) (by simp)).continuous
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n => ℝ)).comp
  exact continuous_pi fun _ => (h₂.clm_apply continuous_const).clm_apply continuous_const

private theorem hess_add (hk : 2 ≤ k) {g h : E n → ℝ}
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) :
    hess (g + h) = hess g + hess h := by
  have hk₀ : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hk)
  have hadd : fderiv ℝ (g + h) = fderiv ℝ g + fderiv ℝ h := by
    funext x
    exact fderiv_add ((hg.differentiable hk₀) x) ((hh.differentiable hk₀) x)
  funext x
  unfold hess
  rw [hadd, fderiv_add ((first_deriv_smooth hk hg).differentiable one_ne_zero x)
    ((first_deriv_smooth hk hh).differentiable one_ne_zero x)]
  rfl

private theorem hess_smul (c : ℝ) (g : E n → ℝ) : hess (c • g) = c • hess g := by
  funext x
  unfold hess
  rw [fderiv_const_smul_field c,
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ g) c) x]
  rfl

private theorem hess_zero : hess (0 : E n → ℝ) = 0 := by
  simpa only [zero_smul] using hess_smul 0 (0 : E n → ℝ)

private theorem energy_eLpNorm (μ : Measure (E n)) (g : E n → ℝ) :
    energy μ g = (eLpNorm (hess g) 2 μ) ^ 2 := by
  unfold energy
  calc
    _ = ∫⁻ x, ‖hess g x‖ₑ ^ 2 ∂μ := by
      congr 1
      funext x
      have hsq : (∑ ij, (hess g x ij) ^ 2) = ‖hess g x‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (hess g x)).symm
      calc
        _ = ENNReal.ofReal (‖hess g x‖ ^ 2) := congrArg ENNReal.ofReal hsq
        _ = (ENNReal.ofReal ‖hess g x‖) ^ 2 := ENNReal.ofReal_pow (norm_nonneg _) 2
        _ = _ := congrArg (fun v : ℝ≥0∞ => v ^ 2) (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (hess g x)))
    _ = _ := by
      simpa [ENNReal.rpow_two] using
        (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := hess g) (p := 2) (by norm_num)).symm

private def finiteSmooth (μ : Measure (E n)) (k : WithTop ℕ∞) (hk : 2 ≤ k) :
    Submodule ℝ (E n → ℝ) where
  carrier := {g | ContDiff ℝ k g ∧ MemLp (hess g) 2 μ}
  zero_mem' := by
    exact ⟨contDiff_const, hess_zero.symm ▸ MemLp.zero⟩
  add_mem' := by
    rintro g h ⟨hg, hgLp⟩ ⟨hh, hhLp⟩
    exact ⟨hg.add hh, (hess_add hk hg hh).symm ▸ hgLp.add hhLp⟩
  smul_mem' := by
    rintro c g ⟨hg, hgLp⟩
    exact ⟨hg.const_smul c, (hess_smul c g).symm ▸ hgLp.const_smul c⟩

private def traceMap (M : Set (E n)) (μ : Measure (E n)) (k : WithTop ℕ∞) (hk : 2 ≤ k) :
    finiteSmooth μ k hk →ₗ[ℝ] (M → ℝ) where
  toFun g x := g.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem hess_memLp (μ : Measure (E n)) (hk : 2 ≤ k) {g : E n → ℝ}
    (hg : ContDiff ℝ k g) (hfin : energy μ g < ⊤) : MemLp (hess g) 2 μ := by
  refine ⟨(hess_continuous hk hg).aestronglyMeasurable, ?_⟩
  rwa [energy_eLpNorm, ENNReal.pow_lt_top_iff, or_iff_left (by norm_num)] at hfin

private theorem toLp_congr_eq {μ : Measure (E n)} {a b : E n → Mat n} (h : a = b)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) : ha.toLp a = hb.toLp b := by
  subst b
  rfl

private def hessMap (μ : Measure (E n)) (k : WithTop ℕ∞) (hk : 2 ≤ k) :
    finiteSmooth μ k hk →ₗ[ℝ] Lp (Mat n) 2 μ where
  toFun g := g.property.2.toLp (hess g.val)
  map_add' g h := by
    exact (toLp_congr_eq (hess_add hk g.property.1 h.property.1) _ _).trans
      (g.property.2.toLp_add h.property.2)
  map_smul' c g := by
    exact (toLp_congr_eq (hess_smul c g.val) _ _).trans
      (MemLp.toLp_const_smul c g.property.2)

private theorem energy_hessMap {μ : Measure (E n)} {hk : 2 ≤ k} (x : finiteSmooth μ k hk) :
    energy μ x.val = ENNReal.ofReal (‖hessMap μ k hk x‖ ^ 2) := by
  have he : eLpNorm (hess x.val) 2 μ = ‖hessMap μ k hk x‖ₑ :=
    (eLpNorm_congr_ae (MemLp.coeFn_toLp x.property.2)).symm.trans (Lp.enorm_def _).symm
  calc
    _ = (eLpNorm (hess x.val) 2 μ) ^ 2 := energy_eLpNorm μ x.val
    _ = ‖hessMap μ k hk x‖ₑ ^ 2 := congrArg (fun v : ℝ≥0∞ => v ^ 2) he
    _ = (ENNReal.ofReal ‖hessMap μ k hk x‖) ^ 2 :=
      congrArg (fun v : ℝ≥0∞ => v ^ 2) (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (hessMap μ k hk x))).symm
    _ = _ := (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

private theorem test_of_bound {M : Set (E n)} {μ : Measure (E n)} {hk : 2 ≤ k}
    {L : (M → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ x : finiteSmooth μ k hk, ‖L (traceMap M μ k hk x)‖ ≤ ‖hessMap μ k hk x‖) :
    test M μ k L := by
  intro g hg
  by_cases hfin : energy μ g < ⊤
  · let x : finiteSmooth μ k hk := ⟨g, hg, hess_memLp μ hk hg hfin⟩
    change ENNReal.ofReal ((L (traceMap M μ k hk x)) ^ 2) ≤ energy μ x.val
    rw [energy_hessMap x]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hL x)
  · rw [show energy μ g = ⊤ from top_unique (le_of_not_gt hfin)]
    exact le_top

theorem OMA.solution : type_of% @OMA.S_mo_484449.main := by
  intro n M μ k hk f
  apply le_antisymm
  · let A := traceMap M μ k hk
    let B := hessMap μ k hk
    by_cases hf : f ∈ A.range
    · obtain ⟨L, hbound, hsupport⟩ := trace_support A B hf
      have htest : test M μ k L := test_of_bound hbound
      let I := ⨅ g : E n → ℝ, ⨅ _ : ContDiff ℝ k g, ⨅ _ : (fun x : M => g x) = f, energy μ g
      have hI (x : finiteSmooth μ k hk) (hx : A x = f) :
          I ≤ ENNReal.ofReal (‖B x‖ ^ 2) := by
        change I ≤ ENNReal.ofReal (‖hessMap μ k hk x‖ ^ 2)
        rw [← energy_hessMap x]
        exact iInf_le_of_le x.val (iInf_le_of_le x.property.1 (iInf_le _ hx))
      have hItop : I ≠ ⊤ := by
        obtain ⟨x, hx⟩ := hf
        exact ne_of_lt ((hI x hx).trans_lt ENNReal.ofReal_lt_top)
      have hq : Real.sqrt I.toReal ≤ L f := hsupport _ fun x hx =>
        Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hI x hx)⟩
      have hI' : I ≤ ENNReal.ofReal ((L f) ^ 2) := by
        rw [← ENNReal.ofReal_toReal (a := I) hItop, ← Real.sq_sqrt ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hq)).2 hq)
      exact hI'.trans (le_iSup_of_le L (le_iSup_of_le htest le_rfl))
    · refine le_trans le_top ?_
      rw [← ENNReal.iSup_natCast]
      apply iSup_le
      intro m
      obtain ⟨L, hL, hLf⟩ := (0 : A.range →ₗ[ℝ] ℝ).exists_extend_of_notMem hf (Real.sqrt (m : ℝ))
      have htest : test M μ k L := test_of_bound (hk := hk) fun x => by
        have hzero : L (A x) = 0 := DFunLike.congr_fun hL (⟨A x, ⟨x, rfl⟩⟩ : A.range)
        change ‖L (A x)‖ ≤ ‖B x‖
        rw [hzero, norm_zero]
        exact norm_nonneg _
      rw [← ENNReal.ofReal_natCast m, ← Real.sq_sqrt (Nat.cast_nonneg m), ← hLf]
      exact le_iSup_of_le L (le_iSup_of_le htest le_rfl)
  · refine iSup_le fun L => iSup_le fun hL => le_iInf fun g => le_iInf fun hg => le_iInf fun heq => ?_
    rw [← heq]
    exact hL g hg
