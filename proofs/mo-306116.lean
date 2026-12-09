import OMAStatements.S_mo_306116

/-!
# Solution of MO 306116: A cohomology associated to a symplectic manifold

Source: https://mathoverflow.net/questions/306116

Proves that `H^k_ω(M)` depends on the choice of symplectic structure `ω` on `M`.
Witness: the connected smooth 4-manifold `U4 = (ℝ² \ {0}) × (ℝ² \ {0}) ⊆ ℝ⁴`
(diffeomorphic to the cotangent bundle `T* T²`) equipped with:
1. the exact symplectic form `ω₁ = dx₀ ∧ dx₁ + dx₂ ∧ dx₃ = d(x₀ dx₁ + x₂ dx₃)`,
   for which the constant 0-form `1` defines a nonzero class in `H^0_{ω₁}(U4)`, and
2. the non-exact symplectic form `ω₂ = ρ₁ ∧ ρ₂ + η₁ ∧ η₂`, for which integration
   over the embedded 2-torus `(cos t, sin t, cos s, sin s)` via 1D FTC and Fubini
   shows `c • ω₂` is exact only for `c = 0`, forcing `H^0_{ω₂}(U4) = 0`.
-/

open TopologicalSpace Manifold MeasureTheory
open scoped Manifold Topology

namespace MO306116Proof

open OMA.S_mo_306116

abbrev E4 : Type := Fin 4 → ℝ

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

/-! ### Part 1: The connected smooth 4-manifold `U = (ℝ² \ {0}) × (ℝ² \ {0})` -/

private def r1 (y : E4) : ℝ := y 0 ^ 2 + y 1 ^ 2
private def r2 (y : E4) : ℝ := y 2 ^ 2 + y 3 ^ 2

private lemma continuous_r1 : Continuous r1 :=
  ((continuous_apply (0 : Fin 4)).pow 2).add ((continuous_apply (1 : Fin 4)).pow 2)

private lemma continuous_r2 : Continuous r2 :=
  ((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2)

private def U4 : Opens E4 :=
  ⟨{ y : E4 | r1 y ≠ 0 ∧ r2 y ≠ 0 },
    (continuous_r1.isOpen_preimage _ isOpen_ne).inter
      (continuous_r2.isOpen_preimage _ isOpen_ne)⟩

private def basePtVal : E4 := ![1, 0, 1, 0]

private lemma basePtVal_mem : basePtVal ∈ (U4 : Set E4) := by
  refine ⟨?_, ?_⟩ <;> simp [r1, r2, basePtVal]

private def basePt : U4 := ⟨basePtVal, basePtVal_mem⟩

private lemma r1_pos {y : E4} (hy : y ∈ (U4 : Set E4)) : 0 < r1 y :=
  lt_of_le_of_ne (by dsimp [r1]; positivity) hy.1.symm

private lemma r2_pos {y : E4} (hy : y ∈ (U4 : Set E4)) : 0 < r2 y :=
  lt_of_le_of_ne (by dsimp [r2]; positivity) hy.2.symm

/-- Continuous path in `ℝ² \ {0}` from `(a, b)` to `(1, 0)` on `[0, 1]`. -/
private noncomputable def seg2D (a b : ℝ) (t : ℝ) : ℝ × ℝ :=
  if a < 0 ∧ b = 0 then
    if t ≤ (1 / 2 : ℝ) then
      ((1 - 2 * t) * a, 2 * t)
    else
      (2 * t - 1, 2 - 2 * t)
  else
    ((1 - t) * a + t, (1 - t) * b)

private lemma continuous_seg2D (a b : ℝ) : Continuous (seg2D a b) := by
  unfold seg2D
  split_ifs
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        continuous_const).prodMk (continuous_const.mul continuous_id)
    · exact ((continuous_const.mul continuous_id).sub continuous_const).prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))
    · intro t ht
      rw [ht]
      ext <;> norm_num
  · exact (((continuous_const.sub continuous_id).mul continuous_const).add
      continuous_id).prodMk ((continuous_const.sub continuous_id).mul continuous_const)

private lemma seg2D_zero (a b : ℝ) : seg2D a b 0 = (a, b) := by
  unfold seg2D
  split_ifs with h hhalf
  · ext
    · norm_num
    · dsimp; linarith [h.2]
  · exfalso; norm_num at hhalf
  · ext <;> norm_num

private lemma seg2D_one (a b : ℝ) : seg2D a b 1 = (1, 0) := by
  unfold seg2D
  split_ifs with h hhalf
  · exfalso; norm_num at hhalf
  · ext <;> norm_num
  · ext <;> norm_num

private lemma seg2D_ne_zero {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (seg2D a b t).1 ^ 2 + (seg2D a b t).2 ^ 2 ≠ 0 := by
  unfold seg2D
  split_ifs with h hhalf
  · intro hz
    have h1 : (1 - 2 * t) * a = 0 := by nlinarith
    have h2 : 2 * t = 0 := by nlinarith
    have ht : t = 0 := by linarith
    rw [ht] at h1
    linarith [h.1]
  · intro hz
    have h1 : 2 * t - 1 = 0 := by nlinarith
    have h2 : 2 - 2 * t = 0 := by nlinarith
    linarith
  · intro hz
    have h1 : (1 - t) * a + t = 0 := by nlinarith
    have h2 : (1 - t) * b = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with h1t | hb0
    · have ht : t = 1 := by linarith
      rw [ht] at h1
      norm_num at h1
    · have ha0 : 0 ≤ a := not_lt.mp (fun ha => h ⟨ha, hb0⟩)
      have ha_pos : 0 < a := lt_of_le_of_ne ha0
        (fun hae => hab (by rw [← hae, hb0]; norm_num))
      have hmul : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt ha_pos)
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · linarith

private lemma isPathConnected_U4 : IsPathConnected (U4 : Set E4) := by
  refine ⟨basePtVal, basePtVal_mem, fun y hy => ?_⟩
  let γ : ℝ → E4 := fun t =>
    ![(seg2D (y 0) (y 1) (1 - t)).1, (seg2D (y 0) (y 1) (1 - t)).2,
      (seg2D (y 2) (y 3) (1 - t)).1, (seg2D (y 2) (y 3) (1 - t)).2]
  have hcont : Continuous γ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_fst.comp (continuous_seg2D (y 0) (y 1))).comp
        (continuous_const.sub continuous_id)
    · exact (continuous_snd.comp (continuous_seg2D (y 0) (y 1))).comp
        (continuous_const.sub continuous_id)
    · exact (continuous_fst.comp (continuous_seg2D (y 2) (y 3))).comp
        (continuous_const.sub continuous_id)
    · exact (continuous_snd.comp (continuous_seg2D (y 2) (y 3))).comp
        (continuous_const.sub continuous_id)
  refine ⟨⟨⟨fun t : unitInterval => γ t.1, hcont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [γ, basePtVal, seg2D_one]
  · ext i
    fin_cases i <;> simp [γ, seg2D_zero]
  · intro t
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have ht1 : 1 - (t : ℝ) ≤ 1 := sub_le_self 1 t.2.1
    exact ⟨seg2D_ne_zero hy.1 ht0 ht1, seg2D_ne_zero hy.2 ht0 ht1⟩

private lemma connectedSpace_U4 : ConnectedSpace U4 :=
  Subtype.connectedSpace isPathConnected_U4.isConnected

/-! ### Part 2: Chart pullback and exterior derivative simplification on `U4` -/

private lemma chartAt_U4_apply (x : U4) : chartAt E4 x x = x.val := rfl

private lemma chartAt_U4_target (x : U4) : (chartAt E4 x).target = (U4 : Set E4) := by
  ext y
  change y ∈ ((OpenPartialHomeomorph.refl E4).subtypeRestr ⟨x⟩).target ↔ y ∈ (U4 : Set E4)
  simp [OpenPartialHomeomorph.subtypeRestr]

private lemma chartAt_U4_symm_val (x : U4) {y : E4} (hy : y ∈ (U4 : Set E4)) :
    ((chartAt E4 x).symm y).val = y := by
  have hy' : y ∈ (chartAt E4 x).target := by rw [chartAt_U4_target]; exact hy
  exact ((OpenPartialHomeomorph.refl E4).subtypeRestr_symm_eqOn ⟨x⟩ hy').symm

private lemma mfderiv_chartAt_U4 (x : U4) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartAt E4 x) x = ContinuousLinearMap.id ℝ E4 := by
  have hcont : ContinuousAt (chartAt E4 x) x :=
    (chartAt E4 x).continuousAt (mem_chart_source E4 x)
  have hev : writtenInExtChartAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) x (chartAt E4 x) =ᶠ[𝓝 x.val] id := by
    filter_upwards [U4.2.mem_nhds x.2] with y hy
    have hy' : y ∈ (chartAt E4 x).target := by rw [chartAt_U4_target]; exact hy
    exact (chartAt E4 x).right_inv hy'
  have hfd : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) x (chartAt E4 x))
      (ContinuousLinearMap.id ℝ E4) (Set.range 𝓘(ℝ, E4))
      (extChartAt 𝓘(ℝ, E4) x x) := by
    have h1 : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) x (chartAt E4 x))
        (ContinuousLinearMap.id ℝ E4) x.val :=
      (hasFDerivAt_id x.val).congr_of_eventuallyEq hev
    exact h1.hasFDerivWithinAt
  have hmf : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartAt E4 x) x
      (ContinuousLinearMap.id ℝ E4) := ⟨hcont, hfd⟩
  exact hmf.mfderiv

private lemma mfderiv_chartAt_U4_symm (x : U4) {y : E4} (hy : y ∈ (U4 : Set E4)) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartAt E4 x).symm y = ContinuousLinearMap.id ℝ E4 := by
  have hy' : y ∈ (chartAt E4 x).target := by rw [chartAt_U4_target]; exact hy
  have hcont : ContinuousAt (chartAt E4 x).symm y :=
    (chartAt E4 x).symm.continuousAt hy'
  have hev : writtenInExtChartAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) y (chartAt E4 x).symm =ᶠ[𝓝 y] id := by
    filter_upwards [U4.2.mem_nhds hy] with z hz
    exact chartAt_U4_symm_val x hz
  have hfd : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) y (chartAt E4 x).symm)
      (ContinuousLinearMap.id ℝ E4) (Set.range 𝓘(ℝ, E4))
      (extChartAt 𝓘(ℝ, E4) y y) :=
    ((hasFDerivAt_id y).congr_of_eventuallyEq hev).hasFDerivWithinAt
  have hmf : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartAt E4 x).symm y
      (ContinuousLinearMap.id ℝ E4) := ⟨hcont, hfd⟩
  exact hmf.mfderiv

private lemma chartPullback_U4_eqOn {k : ℕ} (x : U4) (α : Form 4 k U4) :
    Set.EqOn (chartPullback (chartAt E4 x) α)
      (fun y => α ((chartAt E4 x).symm y)) (U4 : Set E4) := by
  intro y hy
  dsimp only [chartPullback]
  rw [mfderiv_chartAt_U4_symm x hy]
  ext v
  rfl

private lemma chartPullback_U4_of_global {k : ℕ} (x : U4)
    (A : E4 → E4 [⋀^Fin k]→L[ℝ] ℝ) :
    Set.EqOn (chartPullback (chartAt E4 x) (fun z : U4 => A z.val)) A (U4 : Set E4) := by
  intro y hy
  rw [chartPullback_U4_eqOn x (fun z : U4 => A z.val) hy]
  dsimp only
  rw [chartAt_U4_symm_val x hy]

private lemma isSmoothForm_U4_iff_global {k : ℕ}
    (A : E4 → E4 [⋀^Fin k]→L[ℝ] ℝ) :
    IsSmoothForm (fun z : U4 => A z.val) ↔ ContDiffOn ℝ (⊤ : ℕ∞) A (U4 : Set E4) := by
  constructor
  · intro h
    have h0 := h (chartAt E4 basePt) (chart_mem_atlas E4 basePt)
    rw [chartAt_U4_target] at h0
    exact h0.congr (fun y hy => (chartPullback_U4_of_global basePt A hy).symm)
  · intro h e he
    rcases Opens.chart_eq ⟨basePt⟩ he with ⟨x, rfl⟩
    change ContDiffOn ℝ (⊤ : ℕ∞) (chartPullback (chartAt E4 x) (fun z : U4 => A z.val))
      (chartAt E4 x).target
    rw [chartAt_U4_target]
    exact h.congr (chartPullback_U4_of_global x A)

private lemma extDerivM_U4_eq {k : ℕ} (α : Form 4 k U4) (x : U4) :
    extDerivM α x = extDeriv (chartPullback (chartAt E4 x) α) x.val := by
  dsimp only [extDerivM]
  rw [mfderiv_chartAt_U4 x, chartAt_U4_apply x]
  ext v
  rfl

private lemma extDerivM_U4_of_global {k : ℕ}
    (A : E4 → E4 [⋀^Fin k]→L[ℝ] ℝ) (x : U4) :
    extDerivM (fun z : U4 => A z.val) x = extDeriv A x.val := by
  rw [extDerivM_U4_eq]
  have hev : chartPullback (chartAt E4 x) (fun z : U4 => A z.val) =ᶠ[𝓝 x.val] A :=
    Filter.eventuallyEq_of_mem (U4.2.mem_nhds x.2) (chartPullback_U4_of_global x A)
  rw [← extDerivWithin_univ, ← extDerivWithin_univ]
  exact (hev.filter_mono nhdsWithin_le_nhds).extDerivWithin_eq hev.eq_of_nhds

/-! ### Part 3: Standard basis 1-forms and 2-forms on `E4` -/

private noncomputable def dx (i : Fin 4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (proj4 i)

private lemma dx_apply (i : Fin 4) (v : Fin 1 → E4) : dx i v = v 0 i := rfl

private noncomputable def dx2Alt (i j : Fin 4) : E4 [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := v 0 i * v 1 j - v 1 i * v 0 j
  map_update_add' := by
    intro _ m k x y
    fin_cases k <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro _ m k c x
    fin_cases k <;> simp [Function.update] <;> ring
  map_eq_zero_of_eq' := by
    intro v a b hv hab
    fin_cases a <;> fin_cases b <;> simp_all

private noncomputable def dx2 (i j : Fin 4) : E4 [⋀^Fin 2]→L[ℝ] ℝ :=
  (dx2Alt i j).mkContinuous 2 (by
    intro v
    have h0i : |v 0 i| ≤ ‖v 0‖ := norm_le_pi_norm (v 0) i
    have h1j : |v 1 j| ≤ ‖v 1‖ := norm_le_pi_norm (v 1) j
    have h1i : |v 1 i| ≤ ‖v 1‖ := norm_le_pi_norm (v 1) i
    have h0j : |v 0 j| ≤ ‖v 0‖ := norm_le_pi_norm (v 0) j
    rw [Fin.prod_univ_two, Real.norm_eq_abs]
    change |v 0 i * v 1 j - v 1 i * v 0 j| ≤ 2 * (‖v 0‖ * ‖v 1‖)
    calc |v 0 i * v 1 j - v 1 i * v 0 j|
        ≤ |v 0 i * v 1 j| + |v 1 i * v 0 j| := abs_sub _ _
      _ = |v 0 i| * |v 1 j| + |v 1 i| * |v 0 j| := by rw [abs_mul, abs_mul]
      _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 1‖ * ‖v 0‖ :=
          add_le_add (mul_le_mul h0i h1j (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul h1i h0j (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (‖v 0‖ * ‖v 1‖) := by ring)

private lemma dx2_apply (i j : Fin 4) (v : Fin 2 → E4) :
    dx2 i j v = v 0 i * v 1 j - v 1 i * v 0 j := rfl

private lemma wedgeAlt_zero_two {m : ℕ}
    (a : (Fin m → ℝ) [⋀^Fin 0]→ₗ[ℝ] ℝ)
    (b : (Fin m → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    wedgeAlt a b = (a ![]) • b := by
  ext v
  have hsub : Subsingleton (Equiv.Perm.ModSumCongr (Fin 0) (Fin 2)) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quotient.inductionOn with
    | h σ =>
      induction y using Quotient.inductionOn with
      | h τ =>
        rw [QuotientGroup.eq]
        let e : Fin 0 ⊕ Fin 2 ≃ Fin 2 := Equiv.emptySum (Fin 0) (Fin 2)
        refine ⟨(1, e.symm.trans ((σ⁻¹ * τ).trans e)), ?_⟩
        ext s
        cases s with
        | inl k => exact k.elim0
        | inr j =>
          simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            Equiv.trans_apply]
          have hsym : e.symm j = Sum.inr j := rfl
          rw [hsym]
          cases h : (σ⁻¹ * τ) (Sum.inr j) with
          | inl k => exact k.elim0
          | inr k => rfl
  have huniv : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 0) (Fin 2))) =
      {Quotient.mk'' (1 : Equiv.Perm (Fin 0 ⊕ Fin 2))} := by
    ext x
    simp [Subsingleton.elim x (Quotient.mk'' 1)]
  dsimp only [wedgeAlt, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.smul_apply, smul_eq_mul]
  change (LinearMap.mul' ℝ ℝ) ((a.domCoprod b).toMultilinearMap (v ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_coe, _root_.sum_apply, huniv, Finset.sum_singleton]
  simp only [AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
    MultilinearMap.domDomCongr_apply, Equiv.Perm.coe_one, id_eq,
    MultilinearMap.domCoprod_apply, LinearMap.mul'_apply]
  have ha : a (fun i : Fin 0 => v (finSumFinEquiv (Sum.inl i))) = a ![] :=
    congrArg a (by ext i; exact i.elim0)
  have hb : b (fun j : Fin 2 => v (finSumFinEquiv (Sum.inr j))) = b v :=
    congrArg b (by ext j; simp [finSumFinEquiv])
  change (a (fun i : Fin 0 => v (finSumFinEquiv (Sum.inl i)))) *
      (b (fun j : Fin 2 => v (finSumFinEquiv (Sum.inr j)))) = a ![] * b v
  rw [ha, hb]

/-! ### Part 4: Symplectic form `ω₁` (exact) and nontriviality of `H^0_{ω₁}(U4)` -/

private noncomputable def A1 (_ : E4) : E4 [⋀^Fin 2]→L[ℝ] ℝ := dx2 0 1 + dx2 2 3
private noncomputable abbrev ω1 : Form 4 2 U4 := fun x => A1 x.val

private lemma isSymplectic_ω1 : IsSymplecticForm ω1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSmoothForm_U4_iff_global]
    exact contDiffOn_const
  · ext x v
    rw [extDerivM_U4_of_global A1 x]
    change extDeriv (fun _ : E4 => dx2 0 1 + dx2 2 3) x.val v = 0
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro x v h
    have h0 := h (Pi.single 1 1)
    have h1 := h (Pi.single 0 1)
    have h2 := h (Pi.single 3 1)
    have h3 := h (Pi.single 2 1)
    simp only [ω1, A1, ContinuousAlternatingMap.add_apply, dx2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h0 h1 h2 h3
    ext i
    fin_cases i <;> dsimp <;> linarith

private noncomputable def B1 (y : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  y 0 • dx 1 + y 2 • dx 3

private noncomputable abbrev β1 : Form 4 1 U4 := fun x => B1 x.val

private lemma hasFDerivAt_B1 (y : E4) :
    HasFDerivAt B1
      ((proj4 0).smulRight (dx 1) + (proj4 2).smulRight (dx 3)) y :=
  ((proj4 0).hasFDerivAt.smul_const (dx 1)).add
    ((proj4 2).hasFDerivAt.smul_const (dx 3))

private lemma extDeriv_B1 (y : E4) : extDeriv B1 y = A1 y := by
  ext v
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    (hasFDerivAt_B1 y).fderiv, add_apply, ContinuousLinearMap.smulRight_apply, proj4,
    ContinuousLinearMap.proj_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, dx_apply, dx2_apply, A1, smul_eq_mul]
  change (∑ x : Fin 2, (-1 : ℤ) ^ x.val •
      (v x 0 * x.removeNth v 0 1 + v x 2 * x.removeNth v 0 3)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  change (v 0 0 * v 1 1 + v 0 2 * v 1 3) + -(v 1 0 * v 0 1 + v 1 2 * v 0 3) =
    (v 0 0 * v 1 1 - v 1 0 * v 0 1) + (v 0 2 * v 1 3 - v 1 2 * v 0 3)
  ring

private noncomputable abbrev oneForm : Form 4 0 U4 :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (1 : ℝ)

private lemma oneForm_isCocycle_ω1 : IsCocycleW ω1 oneForm := by
  refine ⟨⟨?_, β1, ?_, ?_⟩, ?_⟩
  · exact (isSmoothForm_U4_iff_global
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) 1)).mpr contDiffOn_const
  · rw [isSmoothForm_U4_iff_global]
    exact (((proj4 0).contDiff.smul contDiff_const).add
      ((proj4 2).contDiff.smul contDiff_const)).contDiffOn
  · intro x
    rw [extDerivM_U4_of_global B1 x, extDeriv_B1 x.val]
    rw [wedgeAlt_zero_two]
    have h1 : (oneForm x).toAlternatingMap ![] = 1 := rfl
    rw [h1, one_smul]
  · ext x v
    rw [extDerivM_U4_of_global (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) 1) x]
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private lemma coboundarySubmodule_zero_eq_bot (ω : Form 4 2 U4) :
    coboundarySubmodule ω 0 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  change (z : RawForm 4 0 U4) ∈ Submodule.span ℝ
    { α : RawForm 4 0 U4 | ∃ α' : Form 4 0 U4, toRawForm α' = α ∧ α' = 0 } at hz
  have hsub : { α : RawForm 4 0 U4 | ∃ α' : Form 4 0 U4, toRawForm α' = α ∧ α' = 0 } ⊆
      {(0 : RawForm 4 0 U4)} := by
    rintro α ⟨α', rfl, rfl⟩
    rfl
  have hz' := Submodule.span_mono hsub hz
  rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hz'
  exact Subtype.ext hz'

private lemma nontrivial_H0_ω1 : Nontrivial (SympCohomology ω1 0) := by
  let z : cocycleSubmodule ω1 0 :=
    ⟨toRawForm oneForm, Submodule.subset_span ⟨oneForm, rfl, oneForm_isCocycle_ω1⟩⟩
  refine ⟨⟨Submodule.Quotient.mk z, 0, ?_⟩⟩
  intro h
  have hmem : z ∈ coboundarySubmodule ω1 0 := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [coboundarySubmodule_zero_eq_bot, Submodule.mem_bot] at hmem
  have hval : (toRawForm oneForm) basePt ![] = (0 : RawForm 4 0 U4) basePt ![] :=
    congrArg (fun q : cocycleSubmodule ω1 0 => (q : RawForm 4 0 U4) basePt ![]) hmem
  exact one_ne_zero hval

/-! ### Part 5: Symplectic form `ω₂` (non-exact) and vanishing of `H^0_{ω₂}(U4)` -/

private noncomputable def Pfun (y : E4) : ℝ :=
  (y 0 * y 2 + y 1 * y 3) / (r1 y * r2 y)

private noncomputable def Qfun (y : E4) : ℝ :=
  (y 0 * y 3 - y 1 * y 2) / (r1 y * r2 y)

private noncomputable def A2 (y : E4) : E4 [⋀^Fin 2]→L[ℝ] ℝ :=
  Pfun y • (dx2 0 2 + dx2 1 3) + Qfun y • (dx2 0 3 - dx2 1 2)

private noncomputable abbrev ω2 : Form 4 2 U4 := fun x => A2 x.val

private lemma contDiffOn_r1 : ContDiffOn ℝ (⊤ : ℕ∞) r1 (U4 : Set E4) :=
  (((proj4 0).contDiff.pow 2).add ((proj4 1).contDiff.pow 2)).contDiffOn

private lemma contDiffOn_r2 : ContDiffOn ℝ (⊤ : ℕ∞) r2 (U4 : Set E4) :=
  (((proj4 2).contDiff.pow 2).add ((proj4 3).contDiff.pow 2)).contDiffOn

private lemma contDiffOn_Pfun : ContDiffOn ℝ (⊤ : ℕ∞) Pfun (U4 : Set E4) := by
  refine ContDiffOn.div ?_ (contDiffOn_r1.mul contDiffOn_r2) (fun y hy => mul_ne_zero hy.1 hy.2)
  exact (((proj4 0).contDiff.mul (proj4 2).contDiff).add
    ((proj4 1).contDiff.mul (proj4 3).contDiff)).contDiffOn

private lemma contDiffOn_Qfun : ContDiffOn ℝ (⊤ : ℕ∞) Qfun (U4 : Set E4) := by
  refine ContDiffOn.div ?_ (contDiffOn_r1.mul contDiffOn_r2) (fun y hy => mul_ne_zero hy.1 hy.2)
  exact (((proj4 0).contDiff.mul (proj4 3).contDiff).sub
    ((proj4 1).contDiff.mul (proj4 2).contDiff)).contDiffOn

private lemma hasDerivAt_coord_r1 {y : E4} (v : E4) :
    HasDerivAt (fun t : ℝ => r1 (y + t • v)) (2 * y 0 * v 0 + 2 * y 1 * v 1) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (y + t • v) 0) (v 0) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (y 0)
  have h1 : HasDerivAt (fun t : ℝ => (y + t • v) 1) (v 1) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (y 1)
  exact ((h0.pow 2).add (h1.pow 2)).congr_deriv (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one])

private lemma hasDerivAt_coord_r2 {y : E4} (v : E4) :
    HasDerivAt (fun t : ℝ => r2 (y + t • v)) (2 * y 2 * v 2 + 2 * y 3 * v 3) 0 := by
  have h2 : HasDerivAt (fun t : ℝ => (y + t • v) 2) (v 2) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (y 2)
  have h3 : HasDerivAt (fun t : ℝ => (y + t • v) 3) (v 3) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)).const_add (y 3)
  exact ((h2.pow 2).add (h3.pow 2)).congr_deriv (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one])

private lemma fderiv_Pfun_apply {y : E4} (hy : y ∈ (U4 : Set E4)) (v : E4) :
    fderiv ℝ Pfun y v =
      (((v 0 * y 2 + y 0 * v 2 + v 1 * y 3 + y 1 * v 3) * (r1 y * r2 y) -
        (y 0 * y 2 + y 1 * y 3) *
          ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3))) /
        (r1 y * r2 y) ^ 2) := by
  have hd : DifferentiableAt ℝ Pfun y :=
    (contDiffOn_Pfun.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds hy)
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hcomp : HasDerivAt (fun t : ℝ => Pfun (y + t • v)) (fderiv ℝ Pfun y v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hc : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (y + t • v) i) (v i) 0 := fun i => by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
  have hnum : HasDerivAt (fun t : ℝ => (y + t • v) 0 * (y + t • v) 2 +
      (y + t • v) 1 * (y + t • v) 3)
      (v 0 * y 2 + y 0 * v 2 + v 1 * y 3 + y 1 * v 3) 0 :=
    (((hc 0).mul (hc 2)).add ((hc 1).mul (hc 3))).congr_deriv (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
      ring)
  have hden : HasDerivAt (fun t : ℝ => r1 (y + t • v) * r2 (y + t • v))
      ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3)) 0 :=
    ((hasDerivAt_coord_r1 (y := y) v).mul (hasDerivAt_coord_r2 (y := y) v)).congr_deriv (by
      simp only [zero_smul, add_zero])
  have hdiv := hnum.div hden (by simpa using mul_ne_zero hy.1 hy.2)
  have hdiv' : HasDerivAt (fun t : ℝ => Pfun (y + t • v))
      (((v 0 * y 2 + y 0 * v 2 + v 1 * y 3 + y 1 * v 3) * (r1 y * r2 y) -
        (y 0 * y 2 + y 1 * y 3) *
          ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3))) /
        (r1 y * r2 y) ^ 2) 0 :=
    hdiv.congr_deriv (by
      simp only [zero_smul, add_zero])
  exact hcomp.unique hdiv'

private lemma fderiv_Qfun_apply {y : E4} (hy : y ∈ (U4 : Set E4)) (v : E4) :
    fderiv ℝ Qfun y v =
      (((v 0 * y 3 + y 0 * v 3 - v 1 * y 2 - y 1 * v 2) * (r1 y * r2 y) -
        (y 0 * y 3 - y 1 * y 2) *
          ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3))) /
        (r1 y * r2 y) ^ 2) := by
  have hd : DifferentiableAt ℝ Qfun y :=
    (contDiffOn_Qfun.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds hy)
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hcomp : HasDerivAt (fun t : ℝ => Qfun (y + t • v)) (fderiv ℝ Qfun y v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hc : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (y + t • v) i) (v i) 0 := fun i => by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
  have hnum : HasDerivAt (fun t : ℝ => (y + t • v) 0 * (y + t • v) 3 -
      (y + t • v) 1 * (y + t • v) 2)
      (v 0 * y 3 + y 0 * v 3 - v 1 * y 2 - y 1 * v 2) 0 :=
    (((hc 0).mul (hc 3)).sub ((hc 1).mul (hc 2))).congr_deriv (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
      ring)
  have hden : HasDerivAt (fun t : ℝ => r1 (y + t • v) * r2 (y + t • v))
      ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3)) 0 :=
    ((hasDerivAt_coord_r1 (y := y) v).mul (hasDerivAt_coord_r2 (y := y) v)).congr_deriv (by
      simp only [zero_smul, add_zero])
  have hdiv := hnum.div hden (by simpa using mul_ne_zero hy.1 hy.2)
  have hdiv' : HasDerivAt (fun t : ℝ => Qfun (y + t • v))
      (((v 0 * y 3 + y 0 * v 3 - v 1 * y 2 - y 1 * v 2) * (r1 y * r2 y) -
        (y 0 * y 3 - y 1 * y 2) *
          ((2 * y 0 * v 0 + 2 * y 1 * v 1) * r2 y + r1 y * (2 * y 2 * v 2 + 2 * y 3 * v 3))) /
        (r1 y * r2 y) ^ 2) 0 :=
    hdiv.congr_deriv (by
      simp only [zero_smul, add_zero])
  exact hcomp.unique hdiv'

private lemma extDeriv_A2 {y : E4} (hy : y ∈ (U4 : Set E4)) : extDeriv A2 y = 0 := by
  have hdP : DifferentiableAt ℝ Pfun y :=
    (contDiffOn_Pfun.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds hy)
  have hdQ : DifferentiableAt ℝ Qfun y :=
    (contDiffOn_Qfun.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds hy)
  have hA2 : HasFDerivAt A2
      ((fderiv ℝ Pfun y).smulRight (dx2 0 2 + dx2 1 3) +
       (fderiv ℝ Qfun y).smulRight (dx2 0 3 - dx2 1 2)) y :=
    (hdP.hasFDerivAt.smul_const (dx2 0 2 + dx2 1 3)).add
      (hdQ.hasFDerivAt.smul_const (dx2 0 3 - dx2 1 2))
  ext v
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hA2.fderiv,
    add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, dx2_apply, smul_eq_mul,
    fderiv_Pfun_apply hy, fderiv_Qfun_apply hy]
  change (∑ x : Fin 3, (-1 : ℤ) ^ x.val •
    ((((v x 0 * y 2 + y 0 * v x 2 + v x 1 * y 3 + y 1 * v x 3) * (r1 y * r2 y) -
      (y 0 * y 2 + y 1 * y 3) *
        ((2 * y 0 * v x 0 + 2 * y 1 * v x 1) * r2 y +
          r1 y * (2 * y 2 * v x 2 + 2 * y 3 * v x 3))) / (r1 y * r2 y) ^ 2) *
      ((x.removeNth v 0 0 * x.removeNth v 1 2 - x.removeNth v 1 0 * x.removeNth v 0 2) +
       (x.removeNth v 0 1 * x.removeNth v 1 3 - x.removeNth v 1 1 * x.removeNth v 0 3)) +
    (((v x 0 * y 3 + y 0 * v x 3 - v x 1 * y 2 - y 1 * v x 2) * (r1 y * r2 y) -
      (y 0 * y 3 - y 1 * y 2) *
        ((2 * y 0 * v x 0 + 2 * y 1 * v x 1) * r2 y +
          r1 y * (2 * y 2 * v x 2 + 2 * y 3 * v x 3))) / (r1 y * r2 y) ^ 2) *
      ((x.removeNth v 0 0 * x.removeNth v 1 3 - x.removeNth v 1 0 * x.removeNth v 0 3) -
       (x.removeNth v 0 1 * x.removeNth v 1 2 - x.removeNth v 1 1 * x.removeNth v 0 2)))) = 0
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two]
  have hr00 : Fin.removeNth (0 : Fin 3) v 0 = v 1 := rfl
  have hr01 : Fin.removeNth (0 : Fin 3) v 1 = v 2 := rfl
  have hr10 : Fin.removeNth (1 : Fin 3) v 0 = v 0 := rfl
  have hr11 : Fin.removeNth (1 : Fin 3) v 1 = v 2 := rfl
  have hr20 : Fin.removeNth (2 : Fin 3) v 0 = v 0 := rfl
  have hr21 : Fin.removeNth (2 : Fin 3) v 1 = v 1 := rfl
  have hsq1 : ((-1 : ℤ) ^ 2 : ℤ) = 1 := rfl
  rw [hr00, hr01, hr10, hr11, hr20, hr21, hsq1, one_smul]
  have hne : (r1 y * r2 y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hy.1 hy.2)
  field_simp [hne]
  dsimp only [r1, r2]
  ring

private lemma isSymplectic_ω2 : IsSymplecticForm ω2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSmoothForm_U4_iff_global]
    exact (contDiffOn_Pfun.smul contDiffOn_const).add (contDiffOn_Qfun.smul contDiffOn_const)
  · ext x v
    rw [extDerivM_U4_of_global A2 x, extDeriv_A2 x.2]
    rfl
  · intro x v h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    have h2 := h (Pi.single 2 1)
    have h3 := h (Pi.single 3 1)
    simp only [ω2, A2, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, dx2_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h0 h1 h2 h3
    have hPQ : Pfun x.val ^ 2 + Qfun x.val ^ 2 = 1 / (r1 x.val * r2 x.val) := by
      have hne : r1 x.val * r2 x.val ≠ 0 := mul_ne_zero x.2.1 x.2.2
      dsimp only [Pfun, Qfun]
      rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hne) hne]
      dsimp only [r1, r2]
      ring
    have hPQ_ne : Pfun x.val ^ 2 + Qfun x.val ^ 2 ≠ 0 :=
      ne_of_gt (hPQ ▸ div_pos one_pos (mul_pos (r1_pos x.2) (r2_pos x.2)))
    have hv0 : (Pfun x.val ^ 2 + Qfun x.val ^ 2) * v 0 = 0 := by
      linear_combination Pfun x.val * h2 + Qfun x.val * h3
    have hv1 : (Pfun x.val ^ 2 + Qfun x.val ^ 2) * v 1 = 0 := by
      linear_combination -Qfun x.val * h2 + Pfun x.val * h3
    have hv2 : (Pfun x.val ^ 2 + Qfun x.val ^ 2) * v 2 = 0 := by
      linear_combination -Pfun x.val * h0 + Qfun x.val * h1
    have hv3 : (Pfun x.val ^ 2 + Qfun x.val ^ 2) * v 3 = 0 := by
      linear_combination -Qfun x.val * h0 - Pfun x.val * h1
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp hv0).resolve_left hPQ_ne
    · exact (mul_eq_zero.mp hv1).resolve_left hPQ_ne
    · exact (mul_eq_zero.mp hv2).resolve_left hPQ_ne
    · exact (mul_eq_zero.mp hv3).resolve_left hPQ_ne

/-! ### Part 6: Non-exactness of `c • ω₂` via 2-torus integration (`FTC + Fubini`) -/

private noncomputable def torusMap (t s : ℝ) : E4 :=
  ![Real.cos t, Real.sin t, Real.cos s, Real.sin s]

private noncomputable def dTorusT (t : ℝ) : E4 :=
  ![-Real.sin t, Real.cos t, 0, 0]

private noncomputable def dTorusS (s : ℝ) : E4 :=
  ![0, 0, -Real.sin s, Real.cos s]

private lemma torusMap_mem (t s : ℝ) : torusMap t s ∈ (U4 : Set E4) := by
  refine ⟨?_, ?_⟩
  · simp [r1, torusMap, Real.cos_sq_add_sin_sq]
  · simp [r2, torusMap, Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_torusMap_t (t s : ℝ) :
    HasDerivAt (fun u => torusMap u s) (dTorusT t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (Real.cos s)
  · exact hasDerivAt_const t (Real.sin s)

private lemma hasDerivAt_torusMap_s (t s : ℝ) :
    HasDerivAt (fun u => torusMap t u) (dTorusS s) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const s (Real.cos t)
  · exact hasDerivAt_const s (Real.sin t)
  · exact Real.hasDerivAt_cos s
  · exact Real.hasDerivAt_sin s

private lemma A2_torusMap_eq_one (t s : ℝ) :
    A2 (torusMap t s) ![dTorusT t, dTorusS s] = 1 := by
  have hr1 : r1 (torusMap t s) = 1 := by
    simp [r1, torusMap, Real.cos_sq_add_sin_sq]
  have hr2 : r2 (torusMap t s) = 1 := by
    simp [r2, torusMap, Real.cos_sq_add_sin_sq]
  simp only [A2, Pfun, Qfun, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, dx2_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hr1, hr2, mul_one, div_one, div_one]
  have h1 := Real.cos_sq_add_sin_sq t
  have h2 := Real.cos_sq_add_sin_sq s
  change (Real.cos t * Real.cos s + Real.sin t * Real.sin s) *
      (-Real.sin t * -Real.sin s - 0 * 0 + (Real.cos t * Real.cos s - 0 * 0)) +
    (Real.cos t * Real.sin s - Real.sin t * Real.cos s) *
      (-Real.sin t * Real.cos s - 0 * 0 - (Real.cos t * -Real.sin s - 0 * 0)) = 1
  nlinarith

private noncomputable def eval1CLM (v : E4) : (E4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma eval1CLM_apply (v : E4) (η : E4 [⋀^Fin 1]→L[ℝ] ℝ) :
    eval1CLM v η = η ![v] := by
  change (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
    (0 : Fin 1)).symm η v = η ![v]
  exact congrArg (fun g => g ![v])
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
      (0 : Fin 1)).apply_symm_apply η)

private lemma c_eq_zero_of_exact_ω2 (c : ℝ) (β : Form 4 1 U4) (hβ : IsSmoothForm β)
    (heq : ∀ x : U4, extDerivM β x = c • ω2 x) : c = 0 := by
  let B : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ := chartPullback (chartAt E4 basePt) β
  have hBsmooth : ContDiffOn ℝ (⊤ : ℕ∞) B (U4 : Set E4) := by
    have h0 := hβ (chartAt E4 basePt) (chart_mem_atlas E4 basePt)
    rwa [chartAt_U4_target] at h0
  have hBdiff : ∀ {y : E4}, y ∈ (U4 : Set E4) → DifferentiableAt ℝ B y := fun hy =>
    (hBsmooth.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds hy)
  have hBext : ∀ x : U4, extDeriv B x.val = c • A2 x.val := by
    intro x
    have h0 := heq x
    rw [extDerivM_U4_eq] at h0
    have hev : chartPullback (chartAt E4 x) β =ᶠ[𝓝 x.val] B := by
      filter_upwards [U4.2.mem_nhds x.2] with y hy
      dsimp only [B]
      rw [chartPullback_U4_eqOn x β hy, chartPullback_U4_eqOn basePt β hy]
      dsimp only
      congr 1
    have hex : extDeriv (chartPullback (chartAt E4 x) β) x.val = extDeriv B x.val := by
      rw [← extDerivWithin_univ, ← extDerivWithin_univ]
      exact (hev.filter_mono nhdsWithin_le_nhds).extDerivWithin_eq hev.eq_of_nhds
    rw [← hex]
    exact h0
  let b1 : ℝ → ℝ → ℝ := fun t s => B (torusMap t s) ![dTorusT t]
  let b2 : ℝ → ℝ → ℝ := fun t s => B (torusMap t s) ![dTorusS s]
  have hb2_deriv : ∀ t s : ℝ,
      HasDerivAt (fun u => b2 u s) (fderiv ℝ B (torusMap t s) (dTorusT t) ![dTorusS s]) t := by
    intro t s
    have hBγ : HasDerivAt (fun u => B (torusMap u s)) (fderiv ℝ B (torusMap t s) (dTorusT t)) t :=
      (hBdiff (torusMap_mem t s)).hasFDerivAt.comp_hasDerivAt_of_eq t
        (hasDerivAt_torusMap_t t s) rfl
    have hcomp := (eval1CLM (dTorusS s)).hasFDerivAt.comp_hasDerivAt_of_eq t hBγ rfl
    simpa only [Function.comp_def, eval1CLM_apply] using hcomp
  have hb1_deriv : ∀ t s : ℝ,
      HasDerivAt (fun u => b1 t u) (fderiv ℝ B (torusMap t s) (dTorusS s) ![dTorusT t]) s := by
    intro t s
    have hBγ : HasDerivAt (fun u => B (torusMap t u)) (fderiv ℝ B (torusMap t s) (dTorusS s)) s :=
      (hBdiff (torusMap_mem t s)).hasFDerivAt.comp_hasDerivAt_of_eq s
        (hasDerivAt_torusMap_s t s) rfl
    have hcomp := (eval1CLM (dTorusT t)).hasFDerivAt.comp_hasDerivAt_of_eq s hBγ rfl
    simpa only [Function.comp_def, eval1CLM_apply] using hcomp
  let g2 : ℝ → ℝ → ℝ := fun t s => fderiv ℝ B (torusMap t s) (dTorusT t) ![dTorusS s]
  let g1 : ℝ → ℝ → ℝ := fun t s => fderiv ℝ B (torusMap t s) (dTorusS s) ![dTorusT t]
  have hdiff_eq : ∀ t s : ℝ, g2 t s - g1 t s = c := by
    intro t s
    have h := congrArg (fun η : E4 [⋀^Fin 2]→L[ℝ] ℝ => η ![dTorusT t, dTorusS s])
      (hBext ⟨torusMap t s, torusMap_mem t s⟩)
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, A2_torusMap_eq_one, mul_one] at h
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      (fderiv ℝ B (torusMap t s) (![dTorusT t, dTorusS s] i))
        (i.removeNth ![dTorusT t, dTorusS s])) = c at h
    rw [Fin.sum_univ_two] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hrem0 : Fin.removeNth (0 : Fin 2) ![dTorusT t, dTorusS s] = ![dTorusS s] := by
      ext i; fin_cases i; rfl
    have hrem1 : Fin.removeNth (1 : Fin 2) ![dTorusT t, dTorusS s] = ![dTorusT t] := by
      ext i; fin_cases i; rfl
    rw [hrem0, hrem1] at h
    change g2 t s + -g1 t s = c at h
    linarith
  have hcont_fderiv : ContinuousOn (fderiv ℝ B) (U4 : Set E4) :=
    hBsmooth.continuousOn_fderiv_of_isOpen U4.2 (by simp)
  have hcont_torus : Continuous (fun p : ℝ × ℝ => torusMap p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp continuous_fst
    · exact Real.continuous_sin.comp continuous_fst
    · exact Real.continuous_cos.comp continuous_snd
    · exact Real.continuous_sin.comp continuous_snd
  have hcont_dT : Continuous (fun p : ℝ × ℝ => dTorusT p.1) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_sin.neg).comp continuous_fst
    · exact Real.continuous_cos.comp continuous_fst
    · exact continuous_const
    · exact continuous_const
  have hcont_dS : Continuous (fun p : ℝ × ℝ => dTorusS p.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact (Real.continuous_sin.neg).comp continuous_snd
    · exact Real.continuous_cos.comp continuous_snd
  have hcont_fB : Continuous (fun p : ℝ × ℝ => fderiv ℝ B (torusMap p.1 p.2)) :=
    hcont_fderiv.comp_continuous hcont_torus (fun p => torusMap_mem p.1 p.2)
  have hcont_g2 : Continuous (Function.uncurry g2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (fderiv ℝ B (torusMap p.1 p.2)) (dTorusT p.1)) :=
      isBoundedBilinearMap_apply.continuous.comp (hcont_fB.prodMk hcont_dT)
    have h1' : Continuous (fun p : ℝ × ℝ =>
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
          (0 : Fin 1)).symm ((fderiv ℝ B (torusMap p.1 p.2)) (dTorusT p.1))) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
        (0 : Fin 1)).symm.continuous.comp h1
    have h2 : Continuous (fun p : ℝ × ℝ =>
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
          (0 : Fin 1)).symm ((fderiv ℝ B (torusMap p.1 p.2)) (dTorusT p.1))) (dTorusS p.2)) :=
      isBoundedBilinearMap_apply.continuous.comp (h1'.prodMk hcont_dS)
    convert h2 using 1
    ext p
    exact (eval1CLM_apply (dTorusS p.2) _).symm
  have hcont_g1 : Continuous (Function.uncurry g1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (fderiv ℝ B (torusMap p.1 p.2)) (dTorusS p.2)) :=
      isBoundedBilinearMap_apply.continuous.comp (hcont_fB.prodMk hcont_dS)
    have h1' : Continuous (fun p : ℝ × ℝ =>
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
          (0 : Fin 1)).symm ((fderiv ℝ B (torusMap p.1 p.2)) (dTorusS p.2))) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
        (0 : Fin 1)).symm.continuous.comp h1
    have h2 : Continuous (fun p : ℝ × ℝ =>
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
          (0 : Fin 1)).symm ((fderiv ℝ B (torusMap p.1 p.2)) (dTorusS p.2))) (dTorusT p.1)) :=
      isBoundedBilinearMap_apply.continuous.comp (h1'.prodMk hcont_dT)
    convert h2 using 1
    ext p
    exact (eval1CLM_apply (dTorusT p.1) _).symm
  have hinner2 : ∀ s : ℝ, ∫ t in (0 : ℝ)..(2 * Real.pi), g2 t s = 0 := fun s => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => b2 u s) (f' := fun u => g2 u s) (a := 0) (b := 2 * Real.pi)
      (fun t _ => hb2_deriv t s)
      ((hcont_g2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    rw [hftc]
    have hper : b2 (2 * Real.pi) s = b2 0 s := by
      simp [b2, torusMap, Real.cos_two_pi, Real.sin_two_pi]
    linarith
  have hI1 : ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), g1 t s = 0 := by
    have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le h2pi_nonneg]
    have hint : Integrable (fun p : ℝ × ℝ => g1 p.2 p.1)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
          (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      have hc : IntegrableOn (fun p : ℝ × ℝ => g1 p.2 p.1)
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
        (hcont_g1.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      exact hc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint]
    have hinner : ∀ t : ℝ, ∫ s in Set.Ioc (0 : ℝ) (2 * Real.pi), g1 t s = 0 := fun t => by
      rw [← intervalIntegral.integral_of_le h2pi_nonneg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => b1 t u) (f' := fun u => g1 t u) (a := 0) (b := 2 * Real.pi)
        (fun s _ => hb1_deriv t s)
        ((hcont_g1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      rw [hftc]
      have hper : b1 t (2 * Real.pi) = b1 t 0 := by
        simp [b1, torusMap, Real.cos_two_pi, Real.sin_two_pi]
      linarith
    simp [hinner]
  have hIsub : ∫ s in (0 : ℝ)..(2 * Real.pi),
      ∫ t in (0 : ℝ)..(2 * Real.pi), (g2 t s - g1 t s) = 0 := by
    have hsub1 : ∀ s : ℝ, ∫ t in (0 : ℝ)..(2 * Real.pi), (g2 t s - g1 t s) =
        -(∫ t in (0 : ℝ)..(2 * Real.pi), g1 t s) := fun s => by
      have hi2 : IntervalIntegrable (fun t => g2 t s) volume 0 (2 * Real.pi) :=
        (hcont_g2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun t => g1 t s) volume 0 (2 * Real.pi) :=
        (hcont_g1.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi2 hi1, hinner2 s, zero_sub]
    simp_rw [hsub1]
    rw [intervalIntegral.integral_neg, hI1, neg_zero]
  simp_rw [hdiff_eq] at hIsub
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hIsub
  have hpi : (2 * Real.pi) * ((2 * Real.pi) * c) = 0 := hIsub
  have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hpi).resolve_left hpi_ne)).resolve_left hpi_ne

/-! ### Part 7: Every closed smooth 0-form on `U4` is constant, hence `H^0_{ω₂}(U4) = 0` -/

private lemma isConst_of_fderiv_zero_on_U4 {f : E4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (U4 : Set E4))
    (hd : ∀ y ∈ (U4 : Set E4), fderiv ℝ f y = 0)
    {y : E4} (hy : y ∈ (U4 : Set E4)) : f y = f basePtVal := by
  have hseg : ∀ {p q : E4}, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ (U4 : Set E4)) →
      f p = f q := by
    intro p q hmem
    let γ : ℝ → E4 := fun t => (1 - t) • p + t • q
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hfd : DifferentiableAt ℝ f (γ t) :=
        (hf.differentiableOn (by simp)).differentiableAt (U4.2.mem_nhds (hmem t ht))
      have hγ : HasDerivAt γ (q - p) t := by
        have h1 : HasDerivAt (fun u : ℝ => (1 - u) • p) ((0 - 1 : ℝ) • p) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
        have h2 : HasDerivAt (fun u : ℝ => u • q) ((1 : ℝ) • q) t :=
          (hasDerivAt_id t).smul_const q
        exact (h1.add h2).congr_deriv (by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring)
      have hc := hfd.hasFDerivAt.comp_hasDerivAt_of_eq t hγ rfl
      rw [hd (γ t) (hmem t ht)] at hc
      simpa using hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f ∘ γ) (f' := fun _ => (0 : ℝ)) (a := 0) (b := 1) hderiv
      (intervalIntegrable_const)
    simp only [intervalIntegral.integral_const, smul_zero, Function.comp_apply] at hftc
    have h0 : γ 0 = p := by simp [γ]
    have h1 : γ 1 = q := by simp [γ]
    rw [h0, h1] at hftc
    linarith
  have hstep1 : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 ≠ 0 → c ^ 2 + d ^ 2 ≠ 0 →
      f ![a, b, c, d] = f ![1, 0, c, d] := by
    intro a b c d hab hcd
    by_cases hneg : a < 0 ∧ b = 0
    · let m : E4 := ![0, 1, c, d]
      have h1 : f ![a, b, c, d] = f m := hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz
          have ha : (1 - t) * a = 0 := by nlinarith
          have hb : t = 0 := by
            have : (1 - t) * b + t * 1 = 0 := by nlinarith
            rw [hneg.2] at this; linarith
          rw [hb] at ha; linarith [hneg.1]
        · dsimp [r2, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hc1 : (1 - t) * c + t * c = c := by ring
          have hd1 : (1 - t) * d + t * d = d := by ring
          simpa [hc1, hd1] using hcd)
      have h2 : f m = f ![1, 0, c, d] := hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz; nlinarith
        · dsimp [r2, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hc1 : (1 - t) * c + t * c = c := by ring
          have hd1 : (1 - t) * d + t * d = d := by ring
          simpa [hc1, hd1] using hcd)
      exact h1.trans h2
    · exact hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz
          have h1 : (1 - t) * a + t = 0 := by nlinarith
          have h2 : (1 - t) * b = 0 := by nlinarith
          rcases mul_eq_zero.mp h2 with h1t | hb0
          · have : t = 1 := by linarith
            rw [this] at h1; norm_num at h1
          · have ha0 : 0 ≤ a := not_lt.mp (fun ha => hneg ⟨ha, hb0⟩)
            have ha_pos : 0 < a := lt_of_le_of_ne ha0
              (fun hae => hab (by rw [← hae, hb0]; norm_num))
            have hmul : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt ha_pos)
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · linarith
            · linarith
        · dsimp [r2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hc1 : (1 - t) * c + t * c = c := by ring
          have hd1 : (1 - t) * d + t * d = d := by ring
          simpa [hc1, hd1] using hcd)
  have hstep2 : ∀ c d : ℝ, c ^ 2 + d ^ 2 ≠ 0 →
      f ![1, 0, c, d] = f ![1, 0, 1, 0] := by
    intro c d hcd
    by_cases hneg : c < 0 ∧ d = 0
    · let m : E4 := ![1, 0, 0, 1]
      have h1 : f ![1, 0, c, d] = f m := hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
        · dsimp [r2, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz
          have hc : (1 - t) * c = 0 := by nlinarith
          have hd' : t = 0 := by
            have : (1 - t) * d + t * 1 = 0 := by nlinarith
            rw [hneg.2] at this; linarith
          rw [hd'] at hc; linarith [hneg.1])
      have h2 : f m = f ![1, 0, 1, 0] := hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
        · dsimp [r2, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz; nlinarith)
      exact h1.trans h2
    · exact hseg (fun t ht => by
        refine ⟨?_, ?_⟩
        · dsimp [r1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
        · dsimp [r2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          intro hz
          have h1 : (1 - t) * c + t = 0 := by nlinarith
          have h2 : (1 - t) * d = 0 := by nlinarith
          rcases mul_eq_zero.mp h2 with h1t | hd0
          · have : t = 1 := by linarith
            rw [this] at h1; norm_num at h1
          · have hc0 : 0 ≤ c := not_lt.mp (fun hc => hneg ⟨hc, hd0⟩)
            have hc_pos : 0 < c := lt_of_le_of_ne hc0
              (fun hce => hcd (by rw [← hce, hd0]; norm_num))
            have hmul : 0 ≤ (1 - t) * c := mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hc_pos)
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · linarith
            · linarith)
  have hy_eq : y = ![y 0, y 1, y 2, y 3] := by ext i; fin_cases i <;> rfl
  rw [hy_eq]
  exact (hstep1 (y 0) (y 1) (y 2) (y 3) hy.1 hy.2).trans (hstep2 (y 2) (y 3) hy.2)

private lemma isCocycle_ω2_zero_eq_zero (α : Form 4 0 U4) (hα : IsCocycleW ω2 α) : α = 0 := by
  rcases hα with ⟨⟨hsmooth, β, hβsmooth, hβeq⟩, hdα⟩
  let A : E4 → E4 [⋀^Fin 0]→L[ℝ] ℝ := chartPullback (chartAt E4 basePt) α
  have hAsmooth : ContDiffOn ℝ (⊤ : ℕ∞) A (U4 : Set E4) := by
    have h0 := hsmooth (chartAt E4 basePt) (chart_mem_atlas E4 basePt)
    rwa [chartAt_U4_target] at h0
  let e0 : ℝ ≃ₗᵢ[ℝ] (E4 [⋀^Fin 0]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E4) (F := ℝ) (ι := Fin 0)
  let f : E4 → ℝ := fun y => e0.symm (A y)
  have hfsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f (U4 : Set E4) :=
    e0.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hAsmooth
  have hf_val : ∀ x : U4, α x ![] = f x.val := by
    intro x
    have hA : A x.val = α x := by
      dsimp only [A]
      rw [chartPullback_U4_eqOn basePt α x.2]
      dsimp only
      congr 1
      apply Subtype.ext
      exact chartAt_U4_symm_val basePt x.2
    have h2 := congrArg (fun g => g ![]) (e0.apply_symm_apply (A x.val))
    change f x.val = A x.val ![] at h2
    rw [hA] at h2
    exact h2.symm
  have hfd_zero : ∀ y ∈ (U4 : Set E4), fderiv ℝ f y = 0 := by
    intro y hy
    let x : U4 := ⟨y, hy⟩
    have h0 : extDerivM α x = 0 := congrFun hdα x
    rw [extDerivM_U4_eq] at h0
    have hev : chartPullback (chartAt E4 x) α =ᶠ[𝓝 y]
        fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (f z) := by
      filter_upwards [U4.2.mem_nhds hy] with z hz
      rw [chartPullback_U4_eqOn x α hz]
      dsimp only
      ext v
      have hzv : v = ![] := by ext i; exact i.elim0
      rw [hzv]
      have hzx : (chartAt E4 x).symm z = ⟨z, hz⟩ := Subtype.ext (chartAt_U4_symm_val x hz)
      rw [hzx, hf_val ⟨z, hz⟩]
      rfl
    have hex : extDeriv (chartPullback (chartAt E4 x) α) y =
        extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (f z)) y := by
      rw [← extDerivWithin_univ, ← extDerivWithin_univ]
      exact (hev.filter_mono nhdsWithin_le_nhds).extDerivWithin_eq hev.eq_of_nhds
    rw [hex, extDeriv_constOfIsEmpty] at h0
    ext v
    have hv := congrArg (fun g => g ![v]) h0
    exact hv
  let c : ℝ := f basePtVal
  have hconst : ∀ x : U4, α x ![] = c := fun x =>
    (hf_val x).trans (isConst_of_fderiv_zero_on_U4 hfsmooth hfd_zero x.2)
  have hc_zero : c = 0 := by
    refine c_eq_zero_of_exact_ω2 c β hβsmooth (fun x => ?_)
    ext v
    have h1 := congrArg (fun g => g v) (hβeq x)
    rw [wedgeAlt_zero_two] at h1
    change (extDerivM β x).toAlternatingMap v = (c • ω2 x) v
    rw [h1]
    change (α x ![]) * (ω2 x v) = c * (ω2 x v)
    rw [hconst x]
  ext x v
  have hv : v = ![] := by ext i; exact i.elim0
  rw [hv, hconst x, hc_zero]
  rfl

private lemma subsingleton_H0_ω2 : Subsingleton (SympCohomology ω2 0) := by
  have hbot : cocycleSubmodule ω2 0 = ⊥ := by
    rw [cocycleSubmodule, Submodule.span_eq_bot]
    rintro α ⟨α', rfl, hα'⟩
    rw [isCocycle_ω2_zero_eq_zero α' hα']
    rfl
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      have hx : x = 0 := Subtype.ext (by
        have hx' : (x : RawForm 4 0 U4) ∈ (⊥ : Submodule ℝ (RawForm 4 0 U4)) := hbot ▸ x.2
        exact (Submodule.mem_bot ℝ).mp hx')
      have hy : y = 0 := Subtype.ext (by
        have hy' : (y : RawForm 4 0 U4) ∈ (⊥ : Submodule ℝ (RawForm 4 0 U4)) := hbot ▸ y.2
        exact (Submodule.mem_bot ℝ).mp hy')
      rw [hx, hy]

/-! ### Part 8: Main theorem -/

end MO306116Proof

theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  refine ⟨4, MO306116Proof.U4, inferInstance, inferInstance, inferInstance,
    MO306116Proof.connectedSpace_U4, inferInstance, inferInstance,
    MO306116Proof.ω1, MO306116Proof.ω2,
    MO306116Proof.isSymplectic_ω1, MO306116Proof.isSymplectic_ω2, 0, ?_⟩
  rintro ⟨e⟩
  have := MO306116Proof.subsingleton_H0_ω2
  rcases MO306116Proof.nontrivial_H0_ω1.exists_pair_ne with ⟨a, b, hab⟩
  exact hab (e.injective (Subsingleton.elim (e a) (e b)))
