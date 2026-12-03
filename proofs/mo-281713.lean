import OMAStatements.S_mo_281713

namespace OMA.P_mo_281713

open Matrix OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

private lemma posSemidef_isClosed (n : ℕ) :
    IsClosed {M : Mat n | (0 : Mat n) ≤ M} := by
  have heq : {M : Mat n | (0 : Mat n) ≤ M} =
      {M : Mat n | Mᴴ = M} ∩
      ⋂ x : Fin n → ℂ, {M : Mat n | 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re ∧ (star x ⬝ᵥ (M *ᵥ x)).im = 0} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.le_def,
      Complex.zero_re, Complex.zero_im]
    constructor
    · rintro ⟨hH, hpos⟩
      exact ⟨hH, fun x => ⟨(hpos x).1, (hpos x).2.symm⟩⟩
    · rintro ⟨hH, hpos⟩
      exact ⟨hH, fun x => ⟨(hpos x).1, (hpos x).2.symm⟩⟩
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · have hct : Continuous (fun M : Mat n => Mᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq hct continuous_id
  · have hcont : Continuous (fun M : Mat n => star x ⬝ᵥ (M *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp (continuous_apply i) : Continuous fun M : Mat n => M i j).mul
            continuous_const)
    exact IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

private lemma scales_isClosed {n : ℕ} (X Y : Mat n) : IsClosed (scales X Y) := by
  have heq : scales X Y = Set.Ici (1 : ℝ) ∩ (fun c : ℝ => c • Y - X) ⁻¹' {M : Mat n | 0 ≤ M} := by
    ext c
    simp only [scales, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      sub_nonneg]
  rw [heq]
  refine isClosed_Ici.inter ((posSemidef_isClosed n).preimage ?_)
  exact (continuous_id.smul continuous_const).sub continuous_const

private lemma smul_le_smul_of_nonneg {n : ℕ} {X Y : Mat n} {c : ℝ} (hc : 0 ≤ c) (h : X ≤ Y) :
    c • X ≤ c • Y := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by
    rw [Complex.le_def]; simp [hc]
  have : (c • (Y - X) : Mat n) = (c : ℂ) • (Y - X) := by
    ext i j; simp [Complex.real_smul]
  rw [this]
  exact h.smul hc'

private lemma smul_le_smul_left {n : ℕ} {X : Mat n} {a b : ℝ} (hab : a ≤ b) (hX : 0 ≤ X) :
    a • X ≤ b • X := by
  rw [Matrix.le_iff, ← sub_smul]
  have hba : (0 : ℂ) ≤ ((b - a : ℝ) : ℂ) := by
    rw [Complex.le_def]; simp [sub_nonneg.mpr hab]
  have : ((b - a) • X : Mat n) = ((b - a : ℝ) : ℂ) • X := by
    ext i j; simp [Complex.real_smul]
  rw [this]
  exact (Matrix.nonneg_iff_posSemidef.mp hX).smul hba

private lemma conj_diagonal_le {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (d₁ d₂ : Fin n → ℝ) (h : ∀ i, d₁ i ≤ d₂ i) :
    (U : Mat n) * diagonal (fun i => (d₁ i : ℂ)) * (U : Mat n)ᴴ ≤
      (U : Mat n) * diagonal (fun i => (d₂ i : ℂ)) * (U : Mat n)ᴴ := by
  rw [Matrix.le_iff]
  have hsub : (U : Mat n) * diagonal (fun i => (d₂ i : ℂ)) * (U : Mat n)ᴴ -
      (U : Mat n) * diagonal (fun i => (d₁ i : ℂ)) * (U : Mat n)ᴴ =
      (U : Mat n) * diagonal (fun i => ((d₂ i - d₁ i : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  have hdiag : (diagonal (fun i => ((d₂ i - d₁ i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.le_def]
    simp [sub_nonneg.mpr (h i)]
  exact hdiag.mul_mul_conjTranspose_same (U : Mat n)

private lemma spectral_bounds {n : ℕ} (A : Mat n) (hA0 : 0 ≤ A) (hAnorm : ‖A‖ < 1) (t : ℕ) :
    (1 : Mat n) ≤ partialSum A t ∧
    partialSum A t ≤ totalSum A ∧
    (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ partialSum A t ∧
    totalSum A ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := by
  have hApsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA0
  have hAherm : A.IsHermitian := hApsd.isHermitian
  let U := hAherm.eigenvectorUnitary
  let ev : Fin n → ℝ := hAherm.eigenvalues
  have hspec : A = (U : Mat n) * diagonal (fun i => (ev i : ℂ)) * (U : Mat n)ᴴ := by
    have hs := hAherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hU_mul : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hU_mul' : (U : Mat n) * (U : Mat n)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have hev_nonneg : ∀ i, 0 ≤ ev i := hApsd.eigenvalues_nonneg
  have hev_le : ∀ i, ev i ≤ ‖A‖ := by
    intro i
    let v : EuclideanSpace ℂ (Fin n) := (WithLp.equiv 2 (Fin n → ℂ)).symm (fun j => (U : Mat n) j i)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hent := congrFun (congrFun hU_mul i) i
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hent
        have hre := congrArg Complex.re hent
        simp only [Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add] at hre
        convert hre using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ‖v.ofLp j‖ ^ 2 = ‖(U : Mat n) j i‖ ^ 2 := rfl
        rw [h1, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [norm_nonneg v]
    have hAv : Matrix.toEuclideanLin A v = (ev i : ℂ) • v := by
      ext j
      change (A *ᵥ (fun k => (U : Mat n) k i)) j = (ev i : ℂ) * (U : Mat n) j i
      have h1 : A *ᵥ (fun k => (U : Mat n) k i) =
          (U : Mat n) *ᵥ (diagonal (fun l => (ev l : ℂ)) *ᵥ ((U : Mat n)ᴴ *ᵥ (fun k => (U : Mat n) k i))) := by
        rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [h1]
      have h2 : (U : Mat n)ᴴ *ᵥ (fun k => (U : Mat n) k i) = Pi.single i 1 := by
        ext l
        have hent := congrFun (congrFun hU_mul l) i
        rw [Matrix.mul_apply] at hent
        simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hent
      rw [h2]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
      simp [mul_comm]
    have hbound : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
      exact Matrix.l2_opNorm_mulVec A v
    rw [hAv, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hev_nonneg i)] at hbound
    exact hbound
  have hpow : ∀ k : ℕ, A ^ k = (U : Mat n) * diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one]
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul']
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc (U : Mat n) * diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * (U : Mat n)ᴴ *
            ((U : Mat n) * diagonal (fun i => (ev i : ℂ)) * (U : Mat n)ᴴ)
          = (U : Mat n) * diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) * ((U : Mat n)ᴴ * (U : Mat n)) *
              diagonal (fun i => (ev i : ℂ)) * (U : Mat n)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Mat n) * (diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)) *
              diagonal (fun i => (ev i : ℂ))) * (U : Mat n)ᴴ := by
                rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U : Mat n) * diagonal (fun i => ((ev i ^ (k + 1) : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
              congr 2; ext i j
              by_cases hij : i = j <;> simp [Matrix.diagonal_mul_diagonal, hij, pow_succ]
  have hpart : partialSum A t =
      (U : Mat n) * diagonal (fun i => ((∑ k ∈ Finset.range (t + 1), ev i ^ k : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
    unfold partialSum
    simp_rw [hpow]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have htot : totalSum A =
      (U : Mat n) * diagonal (fun i => (((1 - ev i)⁻¹ : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
    unfold totalSum
    have hhs : HasSum (fun k : ℕ => A ^ k)
        ((U : Mat n) * diagonal (fun i => (((1 - ev i)⁻¹ : ℝ) : ℂ)) * (U : Mat n)ᴴ) := by
      have hdiag_hs : HasSum (fun k : ℕ => diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)))
          (diagonal (fun i => (((1 - ev i)⁻¹ : ℝ) : ℂ))) := by
        rw [HasSum]
        refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
        have hsum_fn : ∀ s : Finset ℕ,
            (∑ k ∈ s, diagonal (fun l => ((ev l ^ k : ℝ) : ℂ))) i j =
              ∑ k ∈ s, diagonal (fun l => ((ev l ^ k : ℝ) : ℂ)) i j := fun s => by
          simp [Matrix.sum_apply]
        simp_rw [hsum_fn]
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          have hgeom := hasSum_geometric_of_lt_one (hev_nonneg i) (lt_of_le_of_lt (hev_le i) hAnorm)
          exact Complex.ofRealCLM.hasSum hgeom
        · simp only [Matrix.diagonal_apply_ne _ hij]
          exact hasSum_zero
      have hmul1 : HasSum (fun k : ℕ => (U : Mat n) * diagonal (fun i => ((ev i ^ k : ℝ) : ℂ)))
          ((U : Mat n) * diagonal (fun i => (((1 - ev i)⁻¹ : ℝ) : ℂ))) :=
        hdiag_hs.map (AddMonoidHom.mulLeft (U : Mat n)) (continuous_const.mul continuous_id)
      have hmul2 := hmul1.map (AddMonoidHom.mulRight (U : Mat n)ᴴ) (continuous_id.mul continuous_const)
      simpa only [Function.comp_def, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft, ← hpow] using hmul2
    exact hhs.tsum_eq
  have h1_eq : (1 : Mat n) = (U : Mat n) * diagonal (fun _ => ((1 : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
    simp [Matrix.diagonal_one, hU_mul']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1_eq, hpart]
    refine conj_diagonal_le U _ _ fun i => ?_
    have h0mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    calc (1 : ℝ) = ev i ^ 0 := (pow_zero _).symm
      _ ≤ ∑ k ∈ Finset.range (t + 1), ev i ^ k :=
        Finset.single_le_sum (fun k _ => pow_nonneg (hev_nonneg i) k) h0mem
  · rw [hpart, htot]
    refine conj_diagonal_le U _ _ fun i => ?_
    have hlt : ev i < 1 := lt_of_le_of_lt (hev_le i) hAnorm
    have hsum_eq : ∑ k ∈ Finset.range (t + 1), ev i ^ k = (1 - ev i ^ (t + 1)) / (1 - ev i) := by
      have hne : ev i ≠ 1 := hlt.ne
      have := geom_sum_eq hne (t + 1)
      rw [this]
      have h1 : ev i - 1 = -(1 - ev i) := by ring
      have h2 : ev i ^ (t + 1) - 1 = -(1 - ev i ^ (t + 1)) := by ring
      rw [h1, h2, neg_div_neg_eq]
    rw [hsum_eq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [pow_nonneg (hev_nonneg i) (t + 1)])
  · rw [hpart, htot]
    have hsmul : (1 - ‖A‖ ^ (t + 1)) • ((U : Mat n) * diagonal (fun i => (((1 - ev i)⁻¹ : ℝ) : ℂ)) * (U : Mat n)ᴴ) =
        (U : Mat n) * diagonal (fun i => (((1 - ‖A‖ ^ (t + 1)) * (1 - ev i)⁻¹ : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsmul]
    refine conj_diagonal_le U _ _ fun i => ?_
    have hlt : ev i < 1 := lt_of_le_of_lt (hev_le i) hAnorm
    have hsum_eq : ∑ k ∈ Finset.range (t + 1), ev i ^ k = (1 - ev i ^ (t + 1)) * (1 - ev i)⁻¹ := by
      have hne : ev i ≠ 1 := hlt.ne
      rw [geom_sum_eq hne (t + 1), div_eq_mul_inv]
      have h1 : ev i - 1 = -(1 - ev i) := by ring
      have h2 : ev i ^ (t + 1) - 1 = -(1 - ev i ^ (t + 1)) := by ring
      rw [h1, h2, inv_neg, mul_neg, neg_mul, neg_neg]
    rw [hsum_eq]
    have hpow_le : ev i ^ (t + 1) ≤ ‖A‖ ^ (t + 1) :=
      pow_le_pow_left₀ (hev_nonneg i) (hev_le i) (t + 1)
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by linarith))
  · rw [htot, h1_eq]
    have hsmul : (1 - ‖A‖)⁻¹ • ((U : Mat n) * diagonal (fun _ => ((1 : ℝ) : ℂ)) * (U : Mat n)ᴴ) =
        (U : Mat n) * diagonal (fun _ => (((1 - ‖A‖)⁻¹ : ℝ) : ℂ)) * (U : Mat n)ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsmul]
    refine conj_diagonal_le U _ _ fun i => ?_
    exact inv_anti₀ (by linarith) (by linarith [hev_le i])

theorem solution : type_of% @OMA.S_mo_281713.main := by
  intro n A B ε hA0 hB0 hAnorm hBnorm _ _ _ _ t
  dsimp only
  obtain ⟨hA_one, hA_le_tot, hA_low, hA_up⟩ := spectral_bounds A hA0 hAnorm t
  obtain ⟨hB_one, hB_le_tot, hB_low, _⟩ := spectral_bounds B hB0 hBnorm t
  have hA_pow_lt : ‖A‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg A) hAnorm (Nat.succ_ne_zero t)
  have hB_pow_lt : ‖B‖ ^ (t + 1) < 1 := pow_lt_one₀ (norm_nonneg B) hBnorm (Nat.succ_ne_zero t)
  have hA_fac_pos : 0 < 1 - ‖A‖ ^ (t + 1) := by linarith
  have hB_fac_pos : 0 < 1 - ‖B‖ ^ (t + 1) := by linarith
  have hA_fac_le : 1 - ‖A‖ ^ (t + 1) ≤ 1 := by linarith [pow_nonneg (norm_nonneg A) (t + 1)]
  have hB_fac_le : 1 - ‖B‖ ^ (t + 1) ≤ 1 := by linarith [pow_nonneg (norm_nonneg B) (t + 1)]
  have h1_pos : (0 : Mat n) ≤ 1 := Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one
  have hB_part_nonneg : 0 ≤ partialSum B t := le_trans h1_pos hB_one
  have hB_tot_nonneg : 0 ≤ totalSum B := le_trans hB_part_nonneg hB_le_tot
  have htot_nonempty : (scales (totalSum A) (totalSum B)).Nonempty := by
    let c : ℝ := max 1 (1 - ‖A‖)⁻¹
    refine ⟨c, le_max_left _ _, ?_⟩
    have hc_pos : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
    calc totalSum A ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := hA_up
      _ ≤ c • (1 : Mat n) := smul_le_smul_left (le_max_right _ _) h1_pos
      _ ≤ c • totalSum B := smul_le_smul_of_nonneg hc_pos (le_trans hB_one hB_le_tot)
  have hpart_nonempty : (scales (partialSum A t) (partialSum B t)).Nonempty := by
    let c : ℝ := max 1 (1 - ‖A‖)⁻¹
    refine ⟨c, le_max_left _ _, ?_⟩
    have hc_pos : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
    calc partialSum A t ≤ totalSum A := hA_le_tot
      _ ≤ (1 - ‖A‖)⁻¹ • (1 : Mat n) := hA_up
      _ ≤ c • (1 : Mat n) := smul_le_smul_left (le_max_right _ _) h1_pos
      _ ≤ c • partialSum B t := smul_le_smul_of_nonneg hc_pos hB_one
  have hpart_bdd : BddBelow (scales (partialSum A t) (partialSum B t)) := ⟨1, fun _ hc => hc.1⟩
  have htot_bdd : BddBelow (scales (totalSum A) (totalSum B)) := ⟨1, fun _ hc => hc.1⟩
  have hg_least : IsLeast (scales (partialSum A t) (partialSum B t)) (gamma (partialSum A t) (partialSum B t)) := by
    refine ⟨(scales_isClosed _ _).csInf_mem hpart_nonempty hpart_bdd, fun c hc => csInf_le hpart_bdd hc⟩
  have hgTop_least : IsLeast (scales (totalSum A) (totalSum B)) (gamma (totalSum A) (totalSum B)) := by
    refine ⟨(scales_isClosed _ _).csInf_mem htot_nonempty htot_bdd, fun c hc => csInf_le htot_bdd hc⟩
  refine ⟨hg_least, hgTop_least, ?_, ?_⟩
  · -- `(1 - ‖A‖^(t+1)) * gTop ≤ g`
    set g := gamma (partialSum A t) (partialSum B t)
    set gTop := gamma (totalSum A) (totalSum B)
    have hg_ge1 : 1 ≤ g := hg_least.1.1
    have hg_le : partialSum A t ≤ g • partialSum B t := hg_least.1.2
    have hmem : g / (1 - ‖A‖ ^ (t + 1)) ∈ scales (totalSum A) (totalSum B) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hA_fac_pos]; linarith
      · have h1 : (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ g • totalSum B :=
          le_trans hA_low (le_trans hg_le (smul_le_smul_of_nonneg (by linarith) hB_le_tot))
        have h2 := smul_le_smul_of_nonneg (inv_nonneg.mpr hA_fac_pos.le) h1
        rw [smul_smul, inv_mul_cancel₀ hA_fac_pos.ne', one_smul, smul_smul, ← div_eq_inv_mul] at h2
        exact h2
    have hle : gTop ≤ g / (1 - ‖A‖ ^ (t + 1)) := hgTop_least.2 hmem
    rw [le_div_iff₀ hA_fac_pos] at hle
    linarith
  · -- `g ≤ gTop / (1 - ‖B‖^(t+1))`
    set g := gamma (partialSum A t) (partialSum B t)
    set gTop := gamma (totalSum A) (totalSum B)
    have hgTop_ge1 : 1 ≤ gTop := hgTop_least.1.1
    have hgTop_le : totalSum A ≤ gTop • totalSum B := hgTop_least.1.2
    have hmem : gTop / (1 - ‖B‖ ^ (t + 1)) ∈ scales (partialSum A t) (partialSum B t) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hB_fac_pos]; linarith
      · have hB_inv : totalSum B ≤ (1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t := by
          have h1 := smul_le_smul_of_nonneg (inv_nonneg.mpr hB_fac_pos.le) hB_low
          rwa [smul_smul, inv_mul_cancel₀ hB_fac_pos.ne', one_smul] at h1
        calc partialSum A t ≤ totalSum A := hA_le_tot
          _ ≤ gTop • totalSum B := hgTop_le
          _ ≤ gTop • ((1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t) :=
                smul_le_smul_of_nonneg (by linarith) hB_inv
          _ = (gTop / (1 - ‖B‖ ^ (t + 1))) • partialSum B t := by
                rw [smul_smul, div_eq_mul_inv]
    exact hg_least.2 hmem

end OMA.P_mo_281713

theorem OMA.solution : type_of% @OMA.S_mo_281713.main :=
  OMA.P_mo_281713.solution
