import OMAStatements.S_mo_42815
import Mathlib.NumberTheory.ModularForms.NormTrace

open Asymptotics Filter Function Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Pointwise Topology

noncomputable section

namespace OMA.S_mo_42815

private abbrev SLZ := SL(2, ℤ)
private abbrev GLR := GL (Fin 2) ℝ
private abbrev imageSL (Γ : Subgroup SLZ) : Subgroup GLR := Γ
private abbrev slToGL : SLZ →* GLR := SpecialLinearGroup.mapGL ℝ

private lemma relIndex_image (Γ : Subgroup SLZ) :
    (imageSL Γ).relIndex 𝒮ℒ = Γ.index := by
  rw [← Subgroup.index_comap, show (imageSL Γ).comap slToGL = Γ from
    Subgroup.comap_map_eq_self_of_injective SpecialLinearGroup.mapGL_injective Γ]

private lemma width_le_index (Γ : Subgroup SLZ) [Γ.FiniteIndex] :
    (imageSL Γ).strictWidthInfty ≤ Γ.index := by
  let H := imageSL Γ
  have hp : 0 < H.strictWidthInfty := H.strictWidthInfty_pos
  obtain ⟨m, hm, hmd, hT⟩ := Γ.exists_pow_mem_of_index_ne_zero (inferInstance : Γ.FiniteIndex).index_ne_zero ModularGroup.T
  have hmper : (m : ℝ) ∈ H.strictPeriods := by
    rw [H.mem_strictPeriods_iff]
    refine ⟨ModularGroup.T ^ m, hT, ?_⟩
    apply Units.ext
    change (ModularGroup.T ^ m).val.map (algebraMap ℤ ℝ) =
      (GeneralLinearGroup.upperRightHom (m : ℝ)).val
    have hmat : (ModularGroup.T ^ m).val = !![1, (m : ℤ); 0, 1] := by
      simpa only [zpow_natCast] using ModularGroup.coe_T_zpow (m : ℤ)
    rw [hmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.upperRightHom]
  rw [H.strictPeriods_eq_zmultiples_strictWidthInfty, AddSubgroup.mem_zmultiples_iff] at hmper
  obtain ⟨a, ha⟩ := hmper
  rw [zsmul_eq_mul] at ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have haR : (0 : ℝ) < a := by
    by_contra! han
    exact hmR.not_ge (ha ▸ mul_nonpos_of_nonpos_of_nonneg han hp.le)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by exact_mod_cast haR)
  calc
    H.strictWidthInfty ≤ (a : ℝ) * H.strictWidthInfty := le_mul_of_one_le_left hp.le ha1
    _ = m := ha
    _ ≤ Γ.index := by exact_mod_cast hmd

private lemma index_gamma_two : (CongruenceSubgroup.Gamma 2).index ≤ 16 := by
  unfold CongruenceSubgroup.Gamma
  rw [Subgroup.index_ker]
  have h := Nat.card_le_card_of_injective
    (fun x : (SpecialLinearGroup.map (Int.castRingHom (ZMod 2))).range ↦
      (x.val.val : Matrix (Fin 2) (Fin 2) (ZMod 2)))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  refine h.trans ?_
  change Nat.card (Fin 2 → Fin 2 → ZMod 2) ≤ 16
  simp [Nat.card_eq_fintype_card]

private def doubling : GLR :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]⟩

private lemma doubling_det : doubling.det.val = 2 := by
  change (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 2
  norm_num [Matrix.det_fin_two]

private lemma doubling_denom (z : ℂ) : denom doubling z = 1 := by
  simp [denom, doubling]

private lemma doubling_coe (z : ℍ) : ((doubling • z : ℍ) : ℂ) = 2 * z := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [doubling_det]; norm_num), doubling_denom]
  simp [num, doubling]

private lemma doubling_im (z : ℍ) : (doubling • z).im = 2 * z.im := by
  simpa using congrArg Complex.im (doubling_coe z)

private lemma doubling_tendsto : Tendsto (fun z : ℍ ↦ doubling • z) atImInfty atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  simpa only [Function.comp_def, doubling_im, atImInfty] using
    (show Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop from tendsto_comap).const_mul_atTop
      (show (0 : ℝ) < 2 by norm_num)

private lemma gamma_two_le_conjugate :
    imageSL (CongruenceSubgroup.Gamma 2) ≤ ConjAct.toConjAct doubling⁻¹ • 𝒮ℒ := by
  rintro _ ⟨x, hx, rfl⟩
  have hc : (2 : ℤ) ∣ x 1 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma_mem.mp hx).2.2.1
  obtain ⟨c, hc⟩ := hc
  let y : SLZ := ⟨!![x 0 0, 2 * x 0 1; c, x 1 1], by
    have hd := x.property
    rw [Matrix.det_fin_two, hc] at hd
    simpa [Matrix.det_fin_two, mul_assoc, mul_left_comm, mul_comm] using hd⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨y, ?_⟩
  simp only [← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change y.val.map (algebraMap ℤ ℝ) * !![2, 0; 0, 1] =
    !![2, 0; 0, 1] * x.val.map (algebraMap ℤ ℝ)
  have hy : y.val = !![x 0 0, 2 * x 0 1; c, x 1 1] := rfl
  rw [hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, Int.cast_mul, mul_comm]

private lemma restrictForm {G H : Subgroup GLR} {k : ℤ} (h : H ≤ G) (f : ModularForm G k) :
    ∃ g : ModularForm H k, (g : ℍ → ℂ) = (f : ℍ → ℂ) :=
  ⟨{ toFun := f
     slash_action_eq' := fun γ hγ ↦ f.slash_action_eq' γ (h hγ)
     holo' := f.holo'
     bdd_at_cusps' := fun hc ↦ f.bdd_at_cusps' (hc.mono h) }, rfl⟩

private lemma taylor {G : Subgroup GLR} {k : ℤ} (f : ModularForm G k) {h : ℝ}
    (hh : 0 < h) (hp : h ∈ G.strictPeriods) :
    HasFPowerSeriesAt (cuspFunction h f) (qExpansionFormalMultilinearSeries h f) 0 := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f hh hp
  simpa [qExpansionFormalMultilinearSeries, qExpansion_coeff, div_eq_mul_inv, mul_comm]
    using hf.hasFPowerSeriesAt

private lemma decay_of_coeff_zero {G : Subgroup GLR} [G.IsArithmetic] {k : ℤ}
    (f : ModularForm G k) {h : ℝ} (hh : 0 < h) (hhG : h ∈ G.strictPeriods)
    {B : ℕ} (hz : ∀ n : ℕ, 1 ≤ n → n ≤ B → (qExpansion h f).coeff n = 0) :
    (fun z : ℍ ↦ f z - (qExpansion h f).coeff 0)
      =O[atImInfty] fun z : ℍ ↦ ‖Periodic.qParam h z‖ ^ (B + 1) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex f hhG
  have ht := taylor f hh hhG
  have hsum (z : ℂ) :
      (qExpansionFormalMultilinearSeries h f).partialSum (B + 1) z =
        (qExpansion h f).coeff 0 := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_eq_single 0]
    · simp [qExpansionFormalMultilinearSeries, FormalMultilinearSeries.ofScalars]
    · intro i hi hi0
      have hin : i < B + 1 := Finset.mem_range.mp hi
      simp [qExpansionFormalMultilinearSeries, FormalMultilinearSeries.ofScalars,
        hz i (by omega) (by omega)]
    · simp
  have ht' := (ht.isBigO_sub_partialSum_pow (B + 1)).comp_tendsto (qParam_tendsto_atImInfty hh)
  simpa only [Function.comp_def, zero_add, hsum, eq_cuspFunction _ hh.ne' hp] using ht'

private lemma cusp_decay {k : ℤ} {F : ModularForm 𝒮ℒ k} {m : ℕ} (hm : 0 < m)
    (hd : (F : ℍ → ℂ) =O[atImInfty] fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) :
    cuspFunction 1 F =O[𝓝 0] fun w : ℂ ↦ ‖w‖ ^ m := by
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hper : (1 : ℝ) ∈ (𝒮ℒ : Subgroup GLR).strictPeriods := by
    simp [Subgroup.strictPeriods_SL2Z]
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F hper
  have ht := taylor F hh hper
  let liftQ : ℂ → ℍ := ofComplex ∘ Periodic.invQParam 1
  have hl : Tendsto liftQ (𝓝[≠] 0) atImInfty :=
    tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh)
  have he : ∀ᶠ w : ℂ in 𝓝[≠] 0, Periodic.qParam 1 (liftQ w : ℂ) = w := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hh)] with w hw hw'
    have hwNorm : ‖w‖ < 1 := by simpa only [dist_zero_right] using Metric.mem_ball.mp hw'
    have hi := Periodic.im_invQParam_pos_of_norm_lt_one hh hwNorm hw
    simpa only [liftQ, Function.comp_apply, ofComplex_apply_of_im_pos hi, coe_mk]
      using Periodic.qParam_right_inv one_ne_zero hw
  have hnear : cuspFunction 1 F =O[𝓝[≠] 0] fun w : ℂ ↦ ‖w‖ ^ m :=
    (hd.comp_tendsto hl).congr' (he.mono fun w hw ↦ by
      change F (liftQ w) = cuspFunction 1 F w
      rw [← eq_cuspFunction (liftQ w) one_ne_zero hp, hw])
      (he.mono fun w hw ↦ by simp only [Function.comp_apply, hw])
  obtain ⟨C, hC, hineq⟩ := hnear.exists_pos
  have hend : cuspFunction 1 F 0 = 0 := by
    have hlim : Tendsto (fun w : ℂ ↦ ‖w‖ ^ m) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ ‖w‖ ^ m) := by fun_prop
      simpa [zero_pow hm.ne'] using
        (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hnear.trans_tendsto hlim)
  have hall : cuspFunction 1 F =O[𝓝 0] fun w : ℂ ↦ ‖w‖ ^ m := by
    refine IsBigO.of_bound C ?_
    rw [← nhdsNE_sup_pure, eventually_sup]
    exact ⟨hineq.bound, by simp [hend, zero_pow hm.ne']⟩
  exact hall

private lemma norm_decay {G : Subgroup GLR} [G.IsArithmetic] {k : ℤ} (f : ModularForm G k)
    {b : ℍ → ℝ} (h : (f : ℍ → ℂ) =O[atImInfty] b) :
    (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =O[atImInfty] b := by
  classical
  let Q := (𝒮ℒ : Subgroup GLR) ⧸ G.subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  let q₀ : Q := QuotientGroup.mk 1
  have hq₀ : SlashInvariantForm.quotientFunc f q₀ = (f : ℍ → ℂ) := by simp [q₀]
  have hb (q : Q) : SlashInvariantForm.quotientFunc f q =O[atImInfty] (1 : ℍ → ℝ) := by
    induction q using Quotient.inductionOn with
    | h q =>
      rw [SlashInvariantForm.quotientFunc_mk]
      obtain ⟨γ, hγ⟩ := q.property
      have ht := ModularFormClass.bdd_at_infty_slash f γ⁻¹
      change ((f : ℍ → ℂ) ∣[k] q.val⁻¹) =O[atImInfty] (1 : ℍ → ℝ)
      rw [← hγ, ← map_inv]
      change ((f : ℍ → ℂ) ∣[k] γ⁻¹) =O[atImInfty] (1 : ℍ → ℝ)
      exact ht
  have hprod : (fun z ↦ ∏ q ∈ (Finset.univ : Finset Q).erase q₀,
      SlashInvariantForm.quotientFunc f q z) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
    simpa only [Finset.prod_apply, Pi.one_apply, Finset.prod_const_one] using
      IsBigO.finsetProd (s := (Finset.univ : Finset Q).erase q₀) (fun q _ ↦ hb q)
  have hp := hprod.mul h
  simp only [one_mul] at hp
  refine hp.congr (fun z ↦ ?_) (fun _ ↦ rfl)
  rw [ModularForm.coe_norm, ← congrFun hq₀ z]
  simpa only [Finset.prod_apply] using
    Finset.prod_erase_mul Finset.univ (fun q : Q ↦ SlashInvariantForm.quotientFunc f q z)
      (Finset.mem_univ q₀)

private lemma conjugate_index (Γ : Subgroup SLZ) [Γ.FiniteIndex] :
    let A : Subgroup GLR := 𝒮ℒ
    let H := ConjAct.toConjAct doubling⁻¹ • imageSL Γ
    H.relIndex A ≠ 0 ∧ H.relIndex A ≤ 16 * Γ.index := by
  dsimp only
  let A : Subgroup GLR := 𝒮ℒ
  let B := ConjAct.toConjAct doubling⁻¹ • A
  let H := ConjAct.toConjAct doubling⁻¹ • imageSL Γ
  have hfinite : (imageSL (CongruenceSubgroup.Gamma 2)).relIndex A ≠ 0 := by
    rw [relIndex_image]
    exact (inferInstance : (CongruenceSubgroup.Gamma 2).FiniteIndex).index_ne_zero
  have hBA : B.relIndex A ≠ 0 :=
    fun h ↦ hfinite (Subgroup.relIndex_eq_zero_of_le_left gamma_two_le_conjugate h)
  have hBAle : B.relIndex A ≤ 16 :=
    (Subgroup.relIndex_le_of_le_left gamma_two_le_conjugate hfinite).trans
      (by rw [relIndex_image]; exact index_gamma_two)
  have hHB : H.relIndex B = Γ.index := by
    change (ConjAct.toConjAct doubling⁻¹ • imageSL Γ).relIndex
      (ConjAct.toConjAct doubling⁻¹ • 𝒮ℒ) = Γ.index
    rw [Subgroup.relIndex_pointwise_smul, relIndex_image]
  have hHBA : H.relIndex (B ⊓ A) ≠ 0 :=
    fun h ↦ (hHB.trans_ne (inferInstance : Γ.FiniteIndex).index_ne_zero) (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  have hHBAle : H.relIndex (B ⊓ A) ≤ Γ.index := by
    rw [← hHB]
    exact Subgroup.relIndex_le_of_le_right inf_le_left (hHB.trans_ne (inferInstance : Γ.FiniteIndex).index_ne_zero)
  have heq : H.relIndex (B ⊓ A) * B.relIndex A = H.relIndex A := by
    rw [Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (Subgroup.map_le_range _ _)
  rw [← heq]
  exact ⟨mul_ne_zero hHBA hBA, mul_comm Γ.index 16 ▸ Nat.mul_le_mul hHBAle hBAle⟩

private lemma constant_form_zero {Γ : Subgroup SLZ}
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) {k : ℕ} (hk : 0 < k)
    (f : ModularForm (imageSL Γ) (k : ℤ)) {c : ℂ} (hc : ∀ z, f z = c) : f = 0 := by
  obtain ⟨N, hN, hsub⟩ := hΓ
  let γ : SLZ := ⟨!![1, 0; (N : ℤ), 1], by norm_num [Matrix.det_fin_two]⟩
  have hγ : γ ∈ Γ := hsub (CongruenceSubgroup.Gamma_mem.mpr (by simp [γ]))
  have h := SlashInvariantForm.slash_action_eqn_SL'' f hγ UpperHalfPlane.I
  change f (γ • UpperHalfPlane.I) =
    denom (slToGL γ) UpperHalfPlane.I ^ (k : ℤ) * f UpperHalfPlane.I at h
  have hden : denom (slToGL γ) UpperHalfPlane.I = (N : ℂ) * Complex.I + 1 := by
    let A := γ.val.map (algebraMap ℤ ℝ)
    change (A 1 0 : ℂ) * Complex.I + (A 1 1 : ℂ) = _
    simp [A, γ]
  rw [hc, hc, hden, zpow_natCast] at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hn : 1 < ‖(N : ℂ) * Complex.I + 1‖ := by
    have hsq : ‖(N : ℂ) * Complex.I + 1‖ ^ 2 = 1 + (N : ℝ) ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, add_comm, pow_two]
    nlinarith [norm_nonneg ((N : ℂ) * Complex.I + 1), sq_pos_of_pos hNpos]
  have hpow : (1 : ℝ) < ‖(N : ℂ) * Complex.I + 1‖ ^ k :=
    one_lt_pow₀ hn hk.ne'
  have hzero : c = 0 := by
    by_contra hc0
    have he := congrArg norm h
    simp only [norm_mul, norm_pow] at he
    have hcp := norm_pos_iff.mpr hc0
    nlinarith [mul_pos hcp (sub_pos.mpr hpow)]
  ext z
  simp [hc z, hzero]

private lemma constant_of_doubling {f : ℍ → ℂ} {c : ℂ}
    (h : ∀ z : ℍ, f z = f (doubling • z)) (ht : Tendsto f atImInfty (𝓝 c)) :
    ∀ z : ℍ, f z = c := by
  intro z
  have he (n : ℕ) : f (doubling ^ n • z) = f z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ← h, ih]
  have hi (n : ℕ) : (doubling ^ n • z).im = (2 : ℝ) ^ n * z.im := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, doubling_im, ih, pow_succ', mul_assoc]
  have hz : Tendsto (fun n : ℕ ↦ doubling ^ n • z) atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simpa only [Function.comp_def, hi] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const z.im_pos
  have hc : Tendsto (fun _ : ℕ ↦ f z) atTop (𝓝 c) := by
    simpa only [Function.comp_def, he] using ht.comp hz
  exact (tendsto_nhds_unique hc tendsto_const_nhds).symm

private lemma decay_change_period {h : ℝ} {m B : ℕ}
    (hh : 0 < h) (hmB : (m : ℝ) * h ≤ B + 1) :
    (fun z : ℍ ↦ ‖Periodic.qParam h z‖ ^ (B + 1)) =O[atImInfty] (fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
  simp only [one_mul, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_one]
  have hmB' := (le_div_iff₀ hh).mpr hmB
  have hp : 0 ≤ 2 * Real.pi * z.im := by positivity
  calc
    ((B : ℝ) + 1) * (-2 * Real.pi * z.im / h)
        = - (2 * Real.pi * z.im) * (((B : ℝ) + 1) / h) := by ring
    _ ≤ - (2 * Real.pi * z.im) * (m : ℝ) := mul_le_mul_of_nonpos_left hmB' (neg_nonpos.mpr hp)
    _ = (m : ℝ) * (-2 * Real.pi * z.im) := by ring

private lemma decay_doubling (m : ℕ) :
    (fun z : ℍ ↦ ‖Periodic.qParam 1 (doubling • z : ℍ)‖ ^ m) =O[atImInfty]
      (fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
  simp only [one_mul, Periodic.norm_qParam, coe_im, div_one, doubling_im, ← Real.exp_nat_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hp : 0 ≤ (m : ℝ) * Real.pi * z.im := by positivity
  nlinarith only [hp]

private lemma exp_ratio_le_inv (y : ℝ) (hy : (1 / 4 : ℝ) ≤ y) :
    Real.exp (-2 * Real.pi * y / 1) / Real.exp (-Real.pi / 2) ≤ (4 * y)⁻¹ := by
  have h : 4 * y ≤ Real.exp (2 * Real.pi * (y - 1 / 4)) := calc
    4 * y = 4 * (y - 1 / 4) + 1 := by ring
    _ ≤ 2 * Real.pi * (y - 1 / 4) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) (sub_nonneg.mpr hy))
        le_rfl
    _ ≤ _ := Real.add_one_le_exp _
  rw [← Real.exp_sub, show -2 * Real.pi * y / 1 - (-Real.pi / 2) =
    -(2 * Real.pi * (y - 1 / 4)) by ring, Real.exp_neg]
  exact inv_anti₀ (by linarith) h

private lemma norm_le_of_decay_on_disk {φ : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    {R M : ℝ} (hR : 0 < R) (hdiff : DifferentiableOn ℂ φ (Metric.closedBall 0 R))
    (hM : ∀ w ∈ Metric.closedBall 0 R, ‖φ w‖ ≤ M)
    (hφ : φ =O[𝓝 0] fun w : ℂ ↦ ‖w‖ ^ m)
    {q : ℂ} (hq : q ∈ Metric.ball 0 R) (hq0 : q ≠ 0) :
    ‖φ q‖ ≤ M * (‖q‖ / R) ^ m := by
  let ψ : ℂ → ℂ := fun w ↦ φ w / w ^ m
  let Ψ := update ψ 0 (limUnder (𝓝[≠] 0) ψ)
  obtain ⟨C, hC⟩ := hφ.bound
  have hbound : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (norm ∘ ψ) := by
    refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with w hw hw0
    have hwpos : 0 < ‖w‖ ^ m := pow_pos (norm_pos_iff.mpr hw0) _
    change ‖φ w / w ^ m‖ ≤ C
    rw [norm_div, norm_pow, div_le_iff₀ hwpos]
    simpa only [Real.norm_of_nonneg hwpos.le] using hw
  have hψ0 : ψ 0 = 0 := by simp [ψ, zero_pow hm.ne']
  have hΨdiff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 R) := by
    apply Complex.differentiableOn_update_limUnder_of_isLittleO (Metric.closedBall_mem_nhds _ hR)
    · exact (hdiff.mono Set.sdiff_subset).div (by fun_prop) (fun w hw ↦ pow_ne_zero _ hw.2)
    · simpa only [hψ0, sub_zero] using hbound.isLittleO_sub_self_inv
  have hmax : ‖Ψ q‖ ≤ M / R ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hΨdiff.diffContOnCl_ball subset_rfl) ?_ (subset_closure hq)
    intro w hw
    have hwr : ‖w‖ = R := by
      simpa only [dist_zero_right] using
        Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hw)
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hwr
      exact hR.ne' hwr.symm
    have hle := hM w (Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hw))
    simpa only [Ψ, update_of_ne hw0, ψ, norm_div, norm_pow, hwr] using
      div_le_div_of_nonneg_right hle (pow_nonneg hR.le m)
  have hqpos : 0 < ‖q‖ ^ m := pow_pos (norm_pos_iff.mpr hq0) m
  have hnorm : ‖φ q‖ / ‖q‖ ^ m ≤ M / R ^ m := by
    simpa only [Ψ, update_of_ne hq0, ψ, norm_div, norm_pow] using hmax
  calc
    ‖φ q‖ = (‖φ q‖ / ‖q‖ ^ m) * ‖q‖ ^ m := (div_mul_cancel₀ _ hqpos.ne').symm
    _ ≤ (M / R ^ m) * ‖q‖ ^ m := mul_le_mul_of_nonneg_right hnorm hqpos.le
    _ = M * (‖q‖ / R) ^ m := by rw [div_pow]; ring

-- On the circle corresponding to height 1/4, use the modular group to move
-- a maximum into the region of height at least 1/2. The Schwarz bound
-- forces decay there faster than the slash action can compensate.
private lemma levelOne_zero_of_decay {K : ℕ} (F : ModularForm 𝒮ℒ (K : ℤ)) {m : ℕ}
    (hm : 0 < m) (hKm : K ≤ m)
    (hd : (F : ℍ → ℂ) =O[atImInfty] fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) : F = 0 := by
  let R := Real.exp (-Real.pi / 2)
  let φ := cuspFunction 1 F
  have hR : 0 < R := Real.exp_pos _
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hφdec : φ =O[𝓝 0] fun w : ℂ ↦ ‖w‖ ^ m := cusp_decay hm hd
  have hdiff : DifferentiableOn ℂ φ (Metric.closedBall 0 R) := by
    intro q hq
    have hqn : ‖q‖ ≤ R := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp hq
    exact (ModularFormClass.differentiableAt_cuspFunction F zero_lt_one
      one_mem_strictPeriods_SL (hqn.trans_lt hR1)).differentiableWithinAt
  obtain ⟨q, hq, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)) (Metric.nonempty_ball.mpr hR)
    (hdiff.diffContOnCl_ball subset_rfl)
  have hqr : ‖q‖ = R := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hq)
  let M := ‖φ q‖
  have hφle (w : ℂ) (hw : w ∈ Metric.closedBall 0 R) : ‖φ w‖ ≤ M :=
    isMaxOn_iff.mp hmax w (by rwa [closure_ball _ hR.ne'])
  have hq_ne : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hqr
    exact hR.ne' hqr.symm
  let z : ℍ := ⟨Periodic.invQParam 1 q,
    Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one (hqr.trans_lt hR1) hq_ne⟩
  have hqz : Periodic.qParam 1 z = q := Periodic.qParam_right_inv one_ne_zero hq_ne
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  have hφeq (τ : ℍ) : φ (Periodic.qParam 1 τ) = F τ :=
    eq_cuspFunction τ one_ne_zero hper
  have hzM : ‖F z‖ = M := by rw [← hφeq z, hqz]
  have hzy : z.im = 1 / 4 := by
    have h := hqr
    rw [← hqz, Periodic.norm_qParam, coe_im] at h
    change Real.exp (-2 * Real.pi * z.im / 1) = Real.exp (-Real.pi / 2) at h
    have h' := Real.exp_injective h
    have hz : Real.pi * (z.im - 1 / 4) = 0 := by linarith only [h']
    have hdiff := (mul_eq_zero.mp hz).resolve_left Real.pi_ne_zero
    linarith only [hdiff]
  have hqsmall (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
      Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball 0 R := by
    apply Metric.mem_ball.mpr
    simp only [dist_zero_right, Periodic.norm_qParam, coe_im, R, Real.exp_lt_exp, div_one]
    linarith [mul_le_mul_of_nonneg_left hτ Real.pi_pos.le, Real.pi_pos]
  have hSchwarz (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
      ‖F τ‖ ≤ M * (‖Periodic.qParam 1 τ‖ / R) ^ m := by
    rw [← hφeq τ]
    exact norm_le_of_decay_on_disk hm hR hdiff hφle hφdec (hqsmall τ hτ)
      (Periodic.qParam_ne_zero _)
  have hinvariant (γ : SLZ) (τ : ℍ) :
      ‖F (γ • τ)‖ = ‖denom (γ : GLR) τ‖ ^ K * ‖F τ‖ := by
    have hmem : γ ∈ (⊤ : Subgroup SLZ) := Subgroup.mem_top _
    have hF : ModularFormClass (ModularForm 𝒮ℒ (K : ℤ))
        (imageSL (⊤ : Subgroup SLZ)) (K : ℤ) := by
      rw [show imageSL (⊤ : Subgroup SLZ) = 𝒮ℒ from (MonoidHom.range_eq_map _).symm]
      infer_instance
    simpa only [zpow_natCast, norm_mul, norm_pow] using
      congrArg norm (SlashInvariantForm.slash_action_eqn_SL'' F hmem τ)
  have hM : M = 0 := by
    by_contra hM
    have hMpos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (fun h ↦ hM h.symm)
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
    let y := (γ • z).im
    let D := ‖denom (γ : GLR) z‖
    have hy : (1 / 2 : ℝ) ≤ y := hγ
    have hypos : 0 < y := (γ • z : ℍ).im_pos
    have hD2 : D ^ 2 = (4 * y)⁻¹ := by
      have hgeom := ModularGroup.im_smul_eq_div_normSq (g := γ) (z := z)
      rw [hzy, ← Complex.sq_norm] at hgeom
      change y = (1 / 4 : ℝ) / D ^ 2 at hgeom
      have hne : D ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (denom_ne_zero _ _))
      have he := (eq_div_iff hne).mp hgeom
      have hy4 : (4 * y : ℝ) ≠ 0 := by positivity
      rw [← one_div]
      apply (eq_div_iff hy4).mpr
      nlinarith only [he]
    have hDpos : 0 < D := norm_pos_iff.mpr (denom_ne_zero _ _)
    have hDlt : D < 1 := by
      have hD2lt : D ^ 2 < 1 := by
        rw [hD2]
        simpa only [inv_one] using inv_strictAnti₀ (show (0 : ℝ) < 1 by norm_num)
          (show 1 < 4 * y by linarith)
      nlinarith
    have hrD : ‖Periodic.qParam 1 (γ • z : ℍ)‖ / R < D := by
      rw [Periodic.norm_qParam, coe_im]
      change Real.exp (-2 * Real.pi * y / 1) / R < D
      have he := exp_ratio_le_inv y (by linarith)
      exact (he.trans_eq hD2.symm).trans_lt (by nlinarith [mul_pos hDpos (sub_pos.mpr hDlt)])
    have hp : (‖Periodic.qParam 1 (γ • z : ℍ)‖ / R) ^ m < D ^ K :=
      (pow_lt_pow_left₀ hrD (by positivity) hm.ne').trans_le
        (pow_le_pow_of_le_one hDpos.le hDlt.le hKm)
    have hbound := hSchwarz (γ • z) hγ
    rw [hinvariant, hzM] at hbound
    exact (not_lt_of_ge hbound) (by simpa only [mul_comm] using mul_lt_mul_of_pos_left hp hMpos)
  ext τ
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul τ
  have hle := hφle _ (Metric.ball_subset_closedBall (hqsmall (γ • τ) hγ))
  rw [hφeq, hM, hinvariant] at hle
  have hz : ‖F τ‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (pow_pos (norm_pos_iff.mpr (denom_ne_zero _ _)) _))
      (norm_nonneg _)
  simpa using norm_eq_zero.mp hz

private lemma answer :
    type_of% @OMA.S_mo_42815.main := by
  intro Γ hΓ k hk f hz
  let : Γ.FiniteIndex := hΓ.finiteIndex
  let G := imageSL Γ
  let H := ConjAct.toConjAct doubling⁻¹ • G
  let J := G ⊓ H
  let d := Γ.index
  let m := 16 * k * d ^ 2
  let B := 16 * k * d ^ 3
  let h := G.strictWidthInfty
  let c := (qExpansion h f).coeff 0
  have hh : 0 < h := G.strictWidthInfty_pos
  have hm : 0 < m := by have := Nat.pos_of_ne_zero (inferInstance : Γ.FiniteIndex).index_ne_zero; positivity
  have hB : (m : ℝ) * h ≤ (B : ℝ) + 1 := by
    have hw : h ≤ (d : ℝ) := width_le_index Γ
    have hb : m * d = B := by dsimp [m, B]; ring
    have hbR : (m : ℝ) * d = B := by exact_mod_cast hb
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ (m : ℝ) by positivity)]
  have hf :
      (fun z : ℍ ↦ f z - c) =O[atImInfty] (fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) :=
    (decay_of_coeff_zero f hh G.strictWidthInfty_mem_strictPeriods hz).trans
      (decay_change_period hh hB)
  have hff := ((hf.comp_tendsto doubling_tendsto).trans (decay_doubling m))
  -- Subtracting the normalized translate cancels the constant term.
  obtain ⟨f₁, hf₁⟩ := restrictForm (H := J) inf_le_left f
  obtain ⟨f₂, hf₂⟩ := restrictForm (H := J) inf_le_right (ModularForm.translate f doubling)
  let g := f₁ - ((2 : ℂ) ^ ((k : ℤ) - 1))⁻¹ • f₂
  have hg (z : ℍ) : g z = f z - f (doubling • z) := by
    have h₂ := congrFun hf₂ z
    rw [ModularForm.coe_translate, ModularForm.slash_apply, doubling_det, doubling_denom] at h₂
    have hx := congrFun hf₁ z
    change f₁ z = f z at hx
    change (f₁ - ((2 : ℂ) ^ ((k : ℤ) - 1))⁻¹ • f₂) z = _
    simp only [_root_.sub_apply, _root_.smul_apply, hx, h₂, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      _root_.one_zpow, mul_one, Complex.ofReal_ofNat, smul_eq_mul]
    rw [UpperHalfPlane.σ, doubling_det, if_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [ContinuousAlgEquiv.refl_apply, sub_right_inj]
    rw [mul_left_comm, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_one]
  have hgdec : (g : ℍ → ℂ) =O[atImInfty] (fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) :=
    (hf.sub hff).congr (fun z ↦ by simp only [Function.comp_apply, hg, sub_sub_sub_cancel_right])
      (fun _ ↦ rfl)
  have hGA : G.relIndex 𝒮ℒ = d := relIndex_image Γ
  have hH := conjugate_index Γ
  change H.relIndex 𝒮ℒ ≠ 0 ∧ H.relIndex 𝒮ℒ ≤ 16 * d at hH
  have hJ : J.relIndex 𝒮ℒ ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (hGA.trans_ne (inferInstance : Γ.FiniteIndex).index_ne_zero) hH.1
  have hJA : J ≤ 𝒮ℒ := inf_le_left.trans (Subgroup.map_le_range _ _)
  let : J.IsArithmetic := ⟨⟨hJ, by rw [Subgroup.relIndex_eq_one.mpr hJA]; decide⟩⟩
  have hJle : J.relIndex 𝒮ℒ ≤ 16 * d ^ 2 :=
    (Subgroup.relIndex_inf_le (H := G) (K := H) (L := 𝒮ℒ)).trans (by
      rw [hGA]
      simpa only [pow_two, mul_left_comm] using Nat.mul_le_mul_left d hH.2)
  have hweight : (k * J.relIndex 𝒮ℒ) ≤ m := by
    simpa only [m, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left k hJle
  -- The other factors in the norm are bounded at infinity.
  have hnorm := norm_decay g hgdec
  have hweightCast : (k : ℤ) * (J.relIndex 𝒮ℒ : ℕ) = ((k * J.relIndex 𝒮ℒ : ℕ) : ℤ) := by
    exact (Int.natCast_mul _ _).symm
  have hzNorm : ModularForm.norm 𝒮ℒ g = 0 := by
    apply (ModularForm.mcast_eq_zero_iff hweightCast rfl (ModularForm.norm 𝒮ℒ g)).mp
    exact levelOne_zero_of_decay _ hm hweight hnorm
  have hg0 : (g : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ g).mp hzNorm
  have hsame (z : ℍ) : f z = f (doubling • z) := by
    apply sub_eq_zero.mp
    rw [← hg z]
    exact congrFun hg0 z
  have htR : Tendsto (fun z : ℍ ↦ ‖Periodic.qParam 1 z‖ ^ m) atImInfty (𝓝 0) := by
    simpa [zero_pow hm.ne'] using (qParam_tendsto_atImInfty (h := 1) zero_lt_one).norm.pow m
  have ht : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 c) := by
    simpa using (hf.trans_tendsto htR).add (tendsto_const_nhds (x := c))
  exact constant_form_zero hΓ (by omega) f (constant_of_doubling hsame ht)

end OMA.S_mo_42815

theorem OMA.solution : type_of% @OMA.S_mo_42815.main := OMA.S_mo_42815.answer
