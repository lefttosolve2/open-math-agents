import OMAStatements.S_mo_303340
import Mathlib

namespace OMA.MO303340

open MeasureTheory Filter Topology
open scoped ENNReal

abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)
abbrev H0 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The function representing `T x`: on the block `⌊t⌋₊ = k` it takes the value `x 0 + x (k+1)`. -/
noncomputable def F (x : H0) : E1 → ℝ := fun v => x 0 + x (⌊v 0⌋₊ + 1)

theorem cont_proj : Continuous (fun v : E1 => v 0) := by fun_prop

theorem F_meas (x : H0) : Measurable (F x) := by
  have h1 : Measurable (fun v : E1 => ⌊v 0⌋₊) := Nat.measurable_floor.comp cont_proj.measurable
  have h2 : Measurable (fun n : ℕ => x (n + 1)) := measurable_from_nat
  exact measurable_const.add (h2.comp h1)

/-- The vectors `e_0 + e_{k+1}`. -/
noncomputable def u (k : ℕ) : H0 := lp.single 2 0 (1 : ℝ) + lp.single 2 (k + 1) (1 : ℝ)

/-- The vector `e_0`. -/
noncomputable def e0 : H0 := lp.single 2 0 (1 : ℝ)

theorem inner_u (k : ℕ) (x : H0) : inner ℝ (u k) x = x 0 + x (k + 1) := by
  unfold u
  rw [inner_add_left, lp.inner_single_left, lp.inner_single_left]
  simp

theorem norm_u (k : ℕ) : ‖u k‖ = Real.sqrt 2 := by
  have h : ‖u k‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_u]
    unfold u
    simp [lp.single_apply]
    norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_e0 : ‖e0‖ = 1 := by
  unfold e0
  rw [lp.norm_single (by norm_num)]
  simp

theorem F_bound (x : H0) (v : E1) : |F x v| ≤ Real.sqrt 2 * ‖x‖ := by
  have h := abs_real_inner_le_norm (u ⌊v 0⌋₊) x
  rw [inner_u, norm_u] at h
  exact h

theorem F_memLp (x : H0) : MemLp (F x) ⊤ (volume : Measure E1) :=
  memLp_top_of_bound (F_meas x).aestronglyMeasurable (Real.sqrt 2 * ‖x‖)
    (ae_of_all _ (fun v => by rw [Real.norm_eq_abs]; exact F_bound x v))

/-- The operator as a linear map. -/
noncomputable def Tlin : H0 →ₗ[ℝ] Lp ℝ ⊤ (volume : Measure E1) where
  toFun x := (F_memLp x).toLp (F x)
  map_add' x y := by
    rw [← MemLp.toLp_add (F_memLp x) (F_memLp y)]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall (fun v => ?_))
    simp only [F, Pi.add_apply, lp.coeFn_add]
    ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (F_memLp x)]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall (fun v => ?_))
    simp only [F, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul]
    ring

theorem Tlin_norm (x : H0) : ‖Tlin x‖ = (eLpNormEssSup (F x) (volume : Measure E1)).toReal := by
  show ‖(F_memLp x).toLp (F x)‖ = _
  rw [Lp.norm_toLp, eLpNorm_exponent_top]

theorem Tlin_le (x : H0) (C : ℝ) (hC : 0 ≤ C) (h : ∀ v, |F x v| ≤ C) : ‖Tlin x‖ ≤ C := by
  rw [Tlin_norm]
  apply ENNReal.toReal_le_of_le_ofReal hC
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ (fun v => by rw [Real.norm_eq_abs]; exact h v))

theorem Tlin_ge (x : H0) (k : ℕ) : |x 0 + x (k + 1)| ≤ ‖Tlin x‖ := by
  rw [Tlin_norm]
  have hae : ∀ᵐ v ∂(volume : Measure E1), ‖F x v‖ₑ ≤ eLpNormEssSup (F x) volume :=
    ae_le_eLpNormEssSup
  have hd := Measure.dense_of_ae hae
  have hopen : IsOpen {v : E1 | (k : ℝ) < v 0 ∧ v 0 < k + 1} :=
    (isOpen_lt continuous_const cont_proj).inter (isOpen_lt cont_proj continuous_const)
  have hne : {v : E1 | (k : ℝ) < v 0 ∧ v 0 < k + 1}.Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin 1) ((k : ℝ) + 1 / 2), ?_⟩
    simp
    norm_num
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open hopen hne
  have hfl : ⌊v 0⌋₊ = k := by
    rw [Nat.floor_eq_iff (by have := hvU.1; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
    exact ⟨hvU.1.le, hvU.2⟩
  have hFv : F x v = x 0 + x (k + 1) := by simp only [F, hfl]
  have hfin : eLpNormEssSup (F x) (volume : Measure E1) ≠ ⊤ := by
    have := (F_memLp x).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top] at this
  have h1 : ‖F x v‖ₑ ≤ eLpNormEssSup (F x) volume := hv
  have h2 := ENNReal.toReal_mono hfin h1
  rw [toReal_enorm, hFv, Real.norm_eq_abs] at h2
  exact h2

/-- The operator. -/
noncomputable def T : H0 →L[ℝ] Lp ℝ ⊤ (volume : Measure E1) :=
  Tlin.mkContinuous (Real.sqrt 2) (fun x => Tlin_le x _ (by positivity) (F_bound x))

theorem T_apply (x : H0) : T x = Tlin x := rfl

theorem T_norm_le : ‖T‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem T_u_ge (k : ℕ) : 2 ≤ ‖T (u k)‖ := by
  have h := Tlin_ge (u k) k
  rw [← inner_u k (u k), real_inner_self_eq_norm_sq, norm_u, Real.sq_sqrt (by norm_num)] at h
  rw [T_apply]
  have : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  linarith

theorem T_norm : ‖T‖ = Real.sqrt 2 := by
  apply le_antisymm T_norm_le
  have h1 := T_u_ge 0
  have h2 := T.le_opNorm (u 0)
  rw [norm_u] at h2
  have h3 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h4 := sqrt2_sq
  nlinarith

theorem u_mem (k : ℕ) : ‖T (u k)‖ = ‖T‖ * ‖u k‖ := by
  apply le_antisymm (T.le_opNorm (u k))
  rw [T_norm, norm_u, sqrt2_sq]
  exact T_u_ge k

theorem e0_not_mem : ‖T e0‖ ≠ ‖T‖ * ‖e0‖ := by
  have h1 : ‖T e0‖ ≤ 1 := by
    rw [T_apply]
    apply Tlin_le e0 1 zero_le_one
    intro v
    simp [F, e0, lp.single_apply]
  rw [T_norm, norm_e0, mul_one]
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem coord_tendsto (g : H0) : Tendsto (fun k : ℕ => g (k + 1)) atTop (𝓝 0) := by
  have hs : Summable (fun i : ℕ => inner ℝ (g i) (g i)) := lp.summable_inner g g
  have h0 := hs.tendsto_atTop_zero
  have h1 : Tendsto (fun i : ℕ => g i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h2 : Tendsto (fun i : ℕ => Real.sqrt (inner ℝ (g i) (g i))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at h
      exact h
    refine h2.congr (fun i => ?_)
    show Real.sqrt (inner ℝ (g i) (g i)) = |g i|
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  exact h1.comp (tendsto_add_atTop_nat 1)

theorem weak_tendsto :
    Tendsto (fun k : ℕ => toWeakSpace ℝ H0 (u k)) atTop (𝓝 (toWeakSpace ℝ H0 e0)) := by
  have hind : IsInducing (fun (x : WeakSpace ℝ H0) (y : StrongDual ℝ H0) =>
      (topDualPairing ℝ H0).flip x y) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  intro φ
  show Tendsto (fun k : ℕ => φ (u k)) atTop (𝓝 (φ e0))
  have hφ : ∀ x : H0, φ x = inner ℝ ((InnerProductSpace.toDual ℝ H0).symm φ) x :=
    fun x => (InnerProductSpace.toDual_symm_apply).symm
  set g : H0 := (InnerProductSpace.toDual ℝ H0).symm φ with hg
  have h1 : ∀ k : ℕ, φ (u k) = φ e0 + g (k + 1) := by
    intro k
    unfold u e0
    rw [map_add, hφ (lp.single 2 (k + 1) (1 : ℝ)), lp.inner_single_right]
    simp
  simp only [h1]
  have := (coord_tendsto g).const_add (φ e0)
  simpa using this

theorem separable_H0 : TopologicalSpace.SeparableSpace H0 := by
  let b : HilbertBasis ℕ ℝ H0 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H0)
  have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have h2 := (h1.span (R := ℝ)).closure
  have h3 : closure (Submodule.span ℝ (Set.range b) : Set H0) = Set.univ := by
    have h4 : ((Submodule.span ℝ (Set.range b)).topologicalClosure : Set H0) = Set.univ := by
      rw [b.dense_span]; rfl
    rw [Submodule.topologicalClosure_coe] at h4
    exact h4
  rw [h3] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

end OMA.MO303340

open OMA.MO303340 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  haveI := separable_H0
  have hcl := h H0 1 ⊤ one_pos le_top T
  have hmem := hcl.mem_of_tendsto weak_tendsto
    (Filter.Eventually.of_forall (fun k => ⟨u k, u_mem k, rfl⟩))
  obtain ⟨f, hf, hfe⟩ := hmem
  have : f = e0 := (toWeakSpace ℝ H0).injective hfe
  rw [this] at hf
  exact e0_not_mem hf
