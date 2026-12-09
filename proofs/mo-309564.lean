import OMAStatements.S_mo_309564
import Mathlib

-- Problem: Cyclic vectors for regular representations
-- Statement: statements/mo-309564.lean (declaration OMA.S_mo_309564.main)
-- Credit: @mjkang-estrella

open MeasureTheory

namespace OMA.S_mo_309564

section Part1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

noncomputable def tr (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) where
  toFun f := f.comp (ContinuousMap.mulLeft g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.compRightContinuousMap ℂ (ContinuousMap.mulLeft g⁻¹)).continuous

@[simp] lemma tr_apply (g : G) (f : C(G, ℂ)) (x : G) : tr g f x = f (g⁻¹ * x) := rfl

lemma tr_tr (g k : G) (f : C(G, ℂ)) : tr g (tr k f) = tr (g * k) f := by
  ext x; simp [mul_assoc]

lemma norm_tr_le (g : G) (f : C(G, ℂ)) : ‖tr g f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
    rw [tr_apply]; exact f.norm_coe_le_norm _

lemma continuous_tr (f : C(G, ℂ)) : Continuous fun g : G => tr g f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  show Continuous fun p : G × G => f (p.1⁻¹ * p.2)
  fun_prop

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

noncomputable abbrev J : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ

lemma inner_J (f f' : C(G, ℂ)) :
    inner ℂ (J μ f) (J μ f') = ∫ x, f' x * (starRingEnd ℂ) (f x) ∂μ :=
  ContinuousMap.inner_toLp μ f f'

lemma inner_J_tr (g : G) (a b : C(G, ℂ)) :
    inner ℂ (J μ (tr g a)) (J μ (tr g b)) = inner ℂ (J μ a) (J μ b) := by
  rw [inner_J, inner_J]
  simp only [tr_apply]
  exact integral_mul_left_eq_self (fun x => b x * (starRingEnd ℂ) (a x)) g⁻¹

lemma norm_J_tr_le (g : G) (f : C(G, ℂ)) : ‖J μ (tr g f)‖ ≤ ‖J μ‖ * ‖f‖ :=
  ((J μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_tr_le g f) (norm_nonneg _))

noncomputable def V (f : C(G, ℂ)) : C(G, ℂ) where
  toFun k := inner ℂ (J μ (tr k f)) (J μ f)
  continuous_toFun := ((J μ).continuous.comp (continuous_tr f)).inner continuous_const

lemma V_apply (f : C(G, ℂ)) (k : G) : V μ f k = inner ℂ (J μ (tr k f)) (J μ f) := rfl

lemma tr_V (f : C(G, ℂ)) (g h : G) :
    tr g (V μ f) h = inner ℂ (J μ (tr h f)) (J μ (tr g f)) := by
  rw [tr_apply, V_apply, ← inner_J_tr μ g, tr_tr, mul_inv_cancel_left]

lemma norm_V_le (f : C(G, ℂ)) : ‖V μ f‖ ≤ ‖J μ‖ ^ 2 * ‖f‖ ^ 2 := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
  rw [V_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := norm_J_tr_le μ k f
  have h2 : ‖J μ f‖ ≤ ‖J μ‖ * ‖f‖ := (J μ).le_opNorm f
  calc ‖J μ (tr k f)‖ * ‖J μ f‖ ≤ (‖J μ‖ * ‖f‖) * (‖J μ‖ * ‖f‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖J μ‖ ^ 2 * ‖f‖ ^ 2 := by ring

end Part1

section Seq

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]

noncomputable def φs : ℕ → C(G, ℂ) := TopologicalSpace.denseSeq C(G, ℂ)

noncomputable def ψ (n : ℕ) : C(G, ℂ) where
  toFun x := (starRingEnd ℂ) (φs G n x⁻¹)
  continuous_toFun := Complex.continuous_conj.comp ((φs G n).continuous.comp continuous_inv)

lemma ψ_inv (n : ℕ) (x : G) : ψ G n x⁻¹ = (starRingEnd ℂ) (φs G n x) := by
  simp [ψ]

noncomputable def w (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ‖ψ G n‖ ^ 2)

lemma w_pos (n : ℕ) : 0 < (w G n : ℝ) := by
  unfold w; positivity

lemma w_mul_le (n : ℕ) : w G n * ‖ψ G n‖ ^ 2 ≤ (1 / 2) ^ n := by
  unfold w
  have h : 0 < 1 + ‖ψ G n‖ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  have : (0:ℝ) ≤ (1 / 2) ^ n := by positivity
  nlinarith

end Seq

section Part1b

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [SecondCountableTopology G] [T2Space G]

lemma summable_wV : Summable fun n : ℕ => ((w G n : ℝ) : ℂ) • V μ (ψ G n) := by
  refine Summable.of_norm_bounded ((summable_geometric_two).mul_left (‖J μ‖ ^ 2)) fun n => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (w_pos (G := G) n).le]
  calc w G n * ‖V μ (ψ G n)‖ ≤ w G n * (‖J μ‖ ^ 2 * ‖ψ G n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_V_le μ _) (w_pos (G := G) n).le
    _ = ‖J μ‖ ^ 2 * (w G n * ‖ψ G n‖ ^ 2) := by ring
    _ ≤ ‖J μ‖ ^ 2 * (1 / 2) ^ n := mul_le_mul_of_nonneg_left (w_mul_le (G := G) n) (by positivity)

noncomputable def v : C(G, ℂ) := ∑' n : ℕ, ((w G n : ℝ) : ℂ) • V μ (ψ G n)

lemma hasSum_v : HasSum (fun n : ℕ => ((w G n : ℝ) : ℂ) • V μ (ψ G n)) (v μ) :=
  (summable_wV μ).hasSum

/-- pointwise formula for the translates of `v` -/
lemma hasSum_tr_v (g h : G) :
    HasSum (fun n : ℕ => ((w G n : ℝ) : ℂ) *
      inner ℂ (J μ (tr h (ψ G n))) (J μ (tr g (ψ G n)))) (tr g (v μ) h) := by
  have := (hasSum_v μ).mapL ((ContinuousMap.evalCLM ℂ h).comp (tr g))
  have e : (fun n : ℕ => ((w G n : ℝ) : ℂ) *
      inner ℂ (J μ (tr h (ψ G n))) (J μ (tr g (ψ G n)))) =
      fun n => ((ContinuousMap.evalCLM ℂ h).comp (tr g)) (((w G n : ℝ) : ℂ) • V μ (ψ G n)) := by
    funext n
    simp only [ContinuousLinearMap.comp_apply, map_smul, ContinuousMap.evalCLM_apply,
      ContinuousMap.smul_apply, smul_eq_mul, tr_V]
  rw [e]; exact this

end Part1b

section Part2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [SecondCountableTopology G] [T2Space G]

lemma eq_zero_of_dense (L : C(G, ℂ) →L[ℂ] ℂ) (h : ∀ n, L (φs G n) = 0)
    (f : C(G, ℂ)) : L f = 0 := by
  have hd := TopologicalSpace.denseRange_denseSeq C(G, ℂ)
  have hcl : IsClosed {f : C(G, ℂ) | L f = 0} := isClosed_eq L.continuous continuous_const
  have hsub : Set.range (TopologicalSpace.denseSeq C(G, ℂ)) ⊆ {f | L f = 0} := by
    rintro _ ⟨n, rfl⟩; exact h n
  exact hcl.closure_subset_iff.2 hsub (hd f)

lemma indep (s : Finset G) (c : G → ℂ)
    (hs : ∑ i ∈ s, c i • tr i (v μ) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  have hpt : ∀ x, ∑ i ∈ s, c i * tr i (v μ) x = 0 := by
    intro x
    have := congrArg (ContinuousMap.evalCLM ℂ x) hs
    simpa only [map_sum, map_smul, ContinuousMap.evalCLM_apply, smul_eq_mul, map_zero] using this
  have H : HasSum (fun n : ℕ => ∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i *
      (((w G n : ℝ) : ℂ) * inner ℂ (J μ (tr j (ψ G n))) (J μ (tr i (ψ G n)))))
      (∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i * tr i (v μ) j) := by
    refine hasSum_sum fun j _ => hasSum_sum fun i _ => ?_
    exact (hasSum_tr_v μ i j).mul_left _
  have H0 : (∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i * tr i (v μ) j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    calc _ = (starRingEnd ℂ) (c j) * ∑ i ∈ s, c i * tr i (v μ) j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hpt j, mul_zero]
  have Hterm : ∀ n : ℕ, (∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i *
      (((w G n : ℝ) : ℂ) * inner ℂ (J μ (tr j (ψ G n))) (J μ (tr i (ψ G n))))) =
      (((w G n * ‖∑ i ∈ s, c i • J μ (tr i (ψ G n))‖ ^ 2 : ℝ)) : ℂ) := by
    intro n
    have e : inner ℂ (∑ i ∈ s, c i • J μ (tr i (ψ G n))) (∑ i ∈ s, c i • J μ (tr i (ψ G n))) =
        ((‖∑ i ∈ s, c i • J μ (tr i (ψ G n))‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ s, c i • J μ (tr i (ψ G n)))
    rw [Complex.ofReal_mul, ← e]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have H2 : HasSum (fun n : ℕ => ((w G n * ‖∑ i ∈ s, c i • J μ (tr i (ψ G n))‖ ^ 2 : ℝ) : ℂ))
      ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, ← H0]
    convert H using 1
    funext n
    exact (Hterm n).symm
  rw [Complex.hasSum_ofReal, hasSum_zero_iff_of_nonneg (fun n => mul_nonneg (w_pos (G := G) n).le (sq_nonneg _))] at H2
  have hΦ : ∀ n, ∑ i ∈ s, c i • tr i (ψ G n) = 0 := by
    intro n
    have h1 := congrFun H2 n
    simp only [Pi.zero_apply] at h1
    have h2 : ‖∑ i ∈ s, c i • J μ (tr i (ψ G n))‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (w_pos (G := G) n).ne'
      · exact h
    have h3 : J μ (∑ i ∈ s, c i • tr i (ψ G n)) = J μ 0 := by
      rw [map_sum, map_zero]
      simp only [map_smul]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    exact ContinuousMap.toLp_injective (E := ℂ) (p := 2) (𝕜 := ℂ) μ h3
  have hφ : ∀ n, ∑ i ∈ s, (starRingEnd ℂ) (c i) * φs G n i = 0 := by
    intro n
    have h1 := congrArg (ContinuousMap.evalCLM ℂ (1 : G)) (hΦ n)
    simp only [map_sum, map_smul, ContinuousMap.evalCLM_apply, map_zero, tr_apply, mul_one,
      ψ_inv, smul_eq_mul] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    simpa only [map_sum, map_mul, Complex.conj_conj, map_zero] using h2
  let L : C(G, ℂ) →L[ℂ] ℂ := ∑ i ∈ s, (starRingEnd ℂ) (c i) • ContinuousMap.evalCLM ℂ i
  have hL : ∀ f : C(G, ℂ), L f = ∑ i ∈ s, (starRingEnd ℂ) (c i) * f i := by
    intro f
    simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul]
  have hL0 : ∀ f, L f = 0 := eq_zero_of_dense L (fun n => by rw [hL]; exact hφ n)
  intro k hk
  obtain ⟨r, hr0, hr1, -⟩ := exists_continuous_zero_one_of_isClosed
    (s := ((s.erase k : Finset G) : Set G)) (t := {k}) (s.erase k).finite_toSet.isClosed
    isClosed_singleton (by rw [Set.disjoint_singleton_right]; simp)
  let f : C(G, ℂ) := ⟨fun x => (r x : ℂ), Complex.continuous_ofReal.comp r.continuous⟩
  have hfk : f k = 1 := by
    show ((r k : ℝ) : ℂ) = 1
    rw [hr1 (Set.mem_singleton k)]; simp
  have hfi : ∀ i ∈ s, i ≠ k → f i = 0 := by
    intro i hi hik
    show ((r i : ℝ) : ℂ) = 0
    rw [hr0 (by simp [hi, hik] : i ∈ ((s.erase k : Finset G) : Set G))]; simp
  have h1 := hL0 f
  rw [hL, Finset.sum_eq_single k (fun i hi hik => by rw [hfi i hi hik, mul_zero])
    (fun hk' => absurd hk hk'), hfk, mul_one] at h1
  simpa using h1

end Part2

section Part3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [SecondCountableTopology G] [T2Space G]

noncomputable def Mfun (u : Lp ℂ 2 μ) (F : C(G, ℂ)) : C(G, ℂ) where
  toFun g := inner ℂ u (J μ (tr g F))
  continuous_toFun := continuous_const.inner ((J μ).continuous.comp (continuous_tr F))

noncomputable def M (u : Lp ℂ 2 μ) : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := Mfun μ u
      map_add' := fun F F' => by
        ext g
        simp only [Mfun, ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add, inner_add_right]
      map_smul' := fun c F => by
        ext g
        simp only [Mfun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul,
          inner_smul_right, smul_eq_mul, RingHom.id_apply] }
    (‖u‖ * ‖J μ‖) (fun F => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun g => ?_
      show ‖inner ℂ u (J μ (tr g F))‖ ≤ _
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_J_tr_le μ g F) (norm_nonneg _))

lemma M_apply (u : Lp ℂ 2 μ) (F : C(G, ℂ)) (g : G) : M μ u F g = inner ℂ u (J μ (tr g F)) := rfl

lemma integrable_u (u : Lp ℂ 2 μ) : Integrable (u : G → ℂ) μ :=
  (Lp.memLp u).integrable one_le_two

lemma integrable_smul_tr (u : Lp ℂ 2 μ) (f : C(G, ℂ)) :
    Integrable (fun h => (u : G → ℂ) h • tr h f) μ :=
  (integrable_u μ u).smul_of_top_left (memLp_top_of_bound (continuous_tr f).aestronglyMeasurable
    ‖f‖ (Filter.Eventually.of_forall fun h => norm_tr_le h f))

lemma integrable_smul_J_tr (u : Lp ℂ 2 μ) (f : C(G, ℂ)) :
    Integrable (fun h => (u : G → ℂ) h • J μ (tr h f)) μ :=
  (integrable_u μ u).smul_of_top_left (memLp_top_of_bound
    ((J μ).continuous.comp (continuous_tr f)).aestronglyMeasurable
    (‖J μ‖ * ‖f‖) (Filter.Eventually.of_forall fun h => norm_J_tr_le μ h f))

noncomputable def Ψ (u : Lp ℂ 2 μ) (f : C(G, ℂ)) : C(G, ℂ) := ∫ h, (u : G → ℂ) h • tr h f ∂μ

lemma J_Ψ (u : Lp ℂ 2 μ) (f : C(G, ℂ)) :
    J μ (Ψ μ u f) = ∫ h, (u : G → ℂ) h • J μ (tr h f) ∂μ := by
  rw [Ψ, ← (J μ).integral_comp_comm (integrable_smul_tr μ u f)]
  simp only [map_smul]

lemma Ψ_one (u : Lp ℂ 2 μ) (f : C(G, ℂ)) :
    Ψ μ u f 1 = ∫ h, (u : G → ℂ) h * f h⁻¹ ∂μ := by
  have := (ContinuousMap.evalCLM ℂ (1 : G)).integral_comp_comm (integrable_smul_tr μ u f)
  rw [show Ψ μ u f 1 = ContinuousMap.evalCLM ℂ (1 : G) (Ψ μ u f) from rfl, Ψ, ← this]
  simp only [map_smul, ContinuousMap.evalCLM_apply, tr_apply, mul_one, smul_eq_mul]

lemma inner_u_J (u : Lp ℂ 2 μ) (F : C(G, ℂ)) :
    inner ℂ u (J μ F) = ∫ x, (starRingEnd ℂ) ((u : G → ℂ) x) * F x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F] with x hx
  rw [hx]
  simp [mul_comm]

lemma integral_inner_left' {f : G → Lp ℂ 2 μ} (hf : Integrable f μ) (c : Lp ℂ 2 μ) :
    ∫ x, inner ℂ (f x) c ∂μ = inner ℂ (∫ x, f x ∂μ) c := by
  calc ∫ x, inner ℂ (f x) c ∂μ = ∫ x, (starRingEnd ℂ) (inner ℂ c (f x)) ∂μ := by
        simp_rw [inner_conj_symm]
    _ = (starRingEnd ℂ) (∫ x, inner ℂ c (f x) ∂μ) := integral_conj
    _ = (starRingEnd ℂ) (inner ℂ c (∫ x, f x ∂μ)) := by rw [integral_inner hf]
    _ = inner ℂ (∫ x, f x ∂μ) c := inner_conj_symm _ _

lemma M_V (u : Lp ℂ 2 μ) (f : C(G, ℂ)) (g : G) :
    M μ u (V μ f) g = inner ℂ (J μ (Ψ μ u f)) (J μ (tr g f)) := by
  rw [M_apply, inner_u_J, J_Ψ, ← integral_inner_left' μ (integrable_smul_J_tr μ u f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [tr_V, inner_smul_left]

lemma conj_inner_star (u : Lp ℂ 2 μ) (f : C(G, ℂ)) :
    (starRingEnd ℂ) (inner ℂ u (J μ (star (M μ u (V μ f))))) =
      inner ℂ (J μ (Ψ μ u f)) (J μ (Ψ μ u f)) := by
  rw [inner_u_J, ← integral_conj]
  conv_rhs => rw [J_Ψ μ u f]
  rw [← integral_inner (integrable_smul_J_tr μ u f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ContinuousMap.star_apply, M_V, inner_smul_right, map_mul, Complex.conj_conj,
    RCLike.star_def]
  rw [← J_Ψ]

lemma cyclic (u : Lp ℂ 2 μ) (hu : ∀ g, inner ℂ u (J μ (tr g (v μ))) = 0) : u = 0 := by
  have h1 : HasSum (fun n : ℕ => ((w G n : ℝ) : ℂ) • M μ u (V μ (ψ G n))) 0 := by
    have := (hasSum_v μ).mapL (M μ u)
    have hM : M μ u (v μ) = 0 := by ext g; exact hu g
    simpa only [map_smul, hM] using this
  have h4 := ((h1.star).mapL ((innerSL ℂ u).comp (J μ))).star
  have hterm : ∀ n : ℕ, star (((innerSL ℂ u).comp (J μ))
      (star (((w G n : ℝ) : ℂ) • M μ u (V μ (ψ G n))))) =
      (((w G n * ‖J μ (Ψ μ u (ψ G n))‖ ^ 2 : ℝ)) : ℂ) := by
    intro n
    rw [star_smul, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, inner_smul_right]
    rw [star_mul', RCLike.star_def, conj_inner_star, Complex.conj_conj]
    have e : inner ℂ (J μ (Ψ μ u (ψ G n))) (J μ (Ψ μ u (ψ G n))) =
        ((‖J μ (Ψ μ u (ψ G n))‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J μ (Ψ μ u (ψ G n)))
    rw [e, Complex.ofReal_mul]
  simp only [hterm, star_zero, map_zero] at h4
  rw [← Complex.ofReal_zero, Complex.hasSum_ofReal,
    hasSum_zero_iff_of_nonneg (fun n => mul_nonneg (w_pos (G := G) n).le (sq_nonneg _))] at h4
  have hΨ : ∀ n, Ψ μ u (ψ G n) = 0 := by
    intro n
    have h1 := congrFun h4 n
    simp only [Pi.zero_apply] at h1
    have h2 : ‖J μ (Ψ μ u (ψ G n))‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (w_pos (G := G) n).ne'
      · exact h
    have h3 : J μ (Ψ μ u (ψ G n)) = J μ 0 := by
      rw [map_zero]; exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    exact ContinuousMap.toLp_injective (E := ℂ) (p := 2) (𝕜 := ℂ) μ h3
  have hφ : ∀ n, inner ℂ (J μ (φs G n)) u = 0 := by
    intro n
    have h1 : Ψ μ u (ψ G n) 1 = 0 := by rw [hΨ n]; rfl
    rw [Ψ_one] at h1
    rw [← inner_conj_symm, inner_u_J, ← integral_conj]
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ψ_inv, map_mul, Complex.conj_conj]
  have hd : DenseRange (J μ ∘ φs G) :=
    (ContinuousMap.toLp_denseRange (E := ℂ) (μ := μ) (𝕜 := ℂ) (p := 2) (by norm_num)).comp
      (TopologicalSpace.denseRange_denseSeq C(G, ℂ)) (J μ).continuous
  have hcl : IsClosed {y : Lp ℂ 2 μ | inner ℂ y u = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : Set.range (J μ ∘ φs G) ⊆ {y | inner ℂ y u = 0} := by
    rintro _ ⟨n, rfl⟩; exact hφ n
  have huu : inner ℂ u u = 0 := hcl.closure_subset_iff.2 hsub (hd u)
  exact inner_self_eq_zero.1 huu

end Part3

theorem main_proof :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure],
    ∃ v : Lp ℂ 2 μ,
      LinearIndependent ℂ (fun k : G =>
        Lp.compMeasurePreserving (fun g : G => k⁻¹ * g) (measurePreserving_mul_left μ k⁻¹) v) ∧
      Dense (Submodule.span ℂ (Set.range (fun k : G =>
        Lp.compMeasurePreserving (fun g : G => k⁻¹ * g) (measurePreserving_mul_left μ k⁻¹) v)) :
          Set (Lp ℂ 2 μ)) := by
  intro G _ _ _ _ _ _ _ _ μ _
  refine ⟨J μ (v μ), ?_⟩
  have hA : (fun k : G => Lp.compMeasurePreserving (fun g : G => k⁻¹ * g)
      (measurePreserving_mul_left μ k⁻¹) (J μ (v μ))) = fun k => J μ (tr k (v μ)) := by
    funext k
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    refine ((measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (v μ))).trans ?_
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (tr k (v μ))).symm
  rw [hA]
  constructor
  · rw [linearIndependent_iff']
    intro s c hsum
    apply indep μ s c
    apply ContinuousMap.toLp_injective (E := ℂ) (p := 2) (𝕜 := ℂ) μ
    rw [map_sum, map_zero]
    simpa only [map_smul] using hsum
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro u hu
    apply cyclic μ u
    intro g
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self g)) hu

end OMA.S_mo_309564

theorem OMA.solution : type_of% @OMA.S_mo_309564.main := OMA.S_mo_309564.main_proof
