import OMAReductions.R_arxiv_2304_04329_R1_H2_R1

/-
Diagonal auxiliary diffusion with nonnegative finite-entropy initial data.
The component fluxes have coefficient one plus the opposite component.
The solution supplies a starting residual for the sum and difference system,
including the vanishing component case and the required time slices.
-/

section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section Representation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem represent_relation (R : H → ℝ → Prop)
    (hz : R 0 0)
    (ha : ∀ {x y : H} {a b : ℝ}, R x a → R y b → R (x+y) (a+b))
    (hs : ∀ (c : ℝ) {x : H} {a : ℝ}, R x a → R (c • x) (c * a))
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ {x : H} {a : ℝ}, R x a → |a| ≤ C * ‖x‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ {x : H} {a : ℝ}, R x a → ⟪u,x⟫ = a := by
  let S : Submodule ℝ H := {
    carrier := {x | ∃ a, R x a}
    zero_mem' := ⟨0, hz⟩
    add_mem' := by
      rintro x y ⟨a, h⟩ ⟨b, h'⟩
      exact ⟨a+b, ha h h'⟩
    smul_mem' := by
      rintro c x ⟨a, h⟩
      exact ⟨c*a, hs c h⟩ }
  have unique {x : H} {a b : ℝ} (h : R x a) (h' : R x b) : a = b := by
    have h₀ := hb (ha h (hs (-1) h'))
    apply sub_eq_zero.mp
    simpa [← sub_eq_add_neg] using h₀
  choose f hf using (show ∀ x : S, ∃ a, R x a from fun x => x.property)
  let l : S →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => unique (hf (x+y)) (ha (hf x) (hf y))
    map_smul' := fun c x => unique (hf (c • x)) (hs c (hf x)) }
  have bound (x : S) : ‖l x‖ ≤ C * ‖x‖ := by
    rw [Real.norm_eq_abs]
    exact hb (hf x)
  let L := l.mkContinuous C bound
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq S L
  let u := (InnerProductSpace.toDual ℝ H).symm g
  have hu : InnerProductSpace.toDual ℝ H u = g :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply g
  refine ⟨u, ?_, ?_⟩
  · rw [← (InnerProductSpace.toDual ℝ H).norm_map u, hu, hn]
    exact L.opNorm_le_bound hc bound
  · intro x a h
    let y : S := ⟨x, a, h⟩
    change InnerProductSpace.toDual ℝ H u y = a
    rw [hu, hg]
    exact unique (hf y) h
omit [CompleteSpace H] in
theorem estimate_data {δ W D e : ℝ} (hδ : 0 < δ) (hw : 0 ≤ W)
    (hd : 0 ≤ D) (he : 0 ≤ e) {x y : H} {a : ℝ}
    (hx : ‖x‖ ^ 2 ≤ W ^ 2 * e)
    (hxy : δ * e ≤ ⟪x,y⟫) (ha : a ^ 2 ≤ D * e) :
    |a| ≤ (W / δ * Real.sqrt D) * ‖y‖ := by
  have hx' : ‖x‖ ≤ W * Real.sqrt e := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt he]
  have ha' : |a| ≤ Real.sqrt D * Real.sqrt e := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs, mul_pow, Real.sq_sqrt he, Real.sq_sqrt hd]
  have he' : Real.sqrt e ≤ W / δ * ‖y‖ := by
    rcases he.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]
      positivity
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 h)
    apply le_of_mul_le_mul_left _ hδ
    calc
      _ = δ * e := by rw [Real.mul_self_sqrt he]
      _ ≤ ‖x‖ * ‖y‖ := hxy.trans (real_inner_le_norm x y)
      _ ≤ W * Real.sqrt e * ‖y‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
      _ = _ := by field_simp
  exact ha'.trans ((mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg D)).trans_eq (by ring))
theorem transposition {ι : Type*} (K : Submodule ℝ H) (Y : ι → H) (l : ι → ℝ)
    (hz : ∃ v, Y v = 0 ∧ l v = 0)
    (ha : ∀ v w, ∃ t, Y t = Y v + Y w ∧ l t = l v + l w)
    (hs : ∀ (c : ℝ) v, ∃ t, Y t = c • Y v ∧ l t = c * l v)
    {δ W D : ℝ} (hδ : 0 < δ) (hw : 0 ≤ W) (hd : 0 ≤ D)
    (coercive : ∀ t, ∃ x ∈ K, ∃ e : ℝ, 0 ≤ e ∧ ‖x‖ ^ 2 ≤ W ^ 2 * e ∧
      δ * e ≤ ⟪x,Y t⟫ ∧ l t ^ 2 ≤ D * e) :
    ∃ u ∈ K.topologicalClosure, ‖u‖ ≤ W / δ * Real.sqrt D ∧ ∀ t, ⟪u,Y t⟫ = l t := by
  let R (y : H) (a : ℝ) := ∃ t, ∃ z ∈ Kᗮ, y = Y t + z ∧ a = l t
  obtain ⟨v, hv, hv'⟩ := hz
  have hR (z : H) (h : z ∈ Kᗮ) : R z 0 :=
    ⟨v, z, h, by rw [hv, zero_add], hv'.symm⟩
  have hadd : ∀ {x y : H} {a b : ℝ}, R x a → R y b → R (x+y) (a+b) := by
    rintro _ _ _ _ ⟨s,z,hz,rfl,rfl⟩ ⟨t,w,hw,rfl,rfl⟩
    obtain ⟨p, hp, hp'⟩ := ha s t
    exact ⟨p, z+w, Kᗮ.add_mem hz hw, by rw [hp]; abel, hp'.symm⟩
  have hsmul : ∀ (c : ℝ) {x : H} {a : ℝ}, R x a → R (c • x) (c*a) := by
    rintro c _ _ ⟨s,z,hz,rfl,rfl⟩
    obtain ⟨p, hp, hp'⟩ := hs c s
    exact ⟨p, c • z, Kᗮ.smul_mem c hz, by rw [hp, smul_add], hp'.symm⟩
  have bound : ∀ {x : H} {a : ℝ}, R x a → |a| ≤ W / δ * Real.sqrt D * ‖x‖ := by
    rintro _ _ ⟨t,z,hz,rfl,rfl⟩
    obtain ⟨x,hx,e,he,he',hxy,hl⟩ := coercive t
    apply estimate_data hδ hw hd he he' _ hl
    rwa [inner_add_right, (K.mem_orthogonal z).mp hz x hx, add_zero]
  obtain ⟨u, hu, hh⟩ := represent_relation R (hR 0 Kᗮ.zero_mem)
    hadd hsmul (by positivity) bound
  refine ⟨u, ?_, hu, fun t => hh ⟨t, 0, Kᗮ.zero_mem, (add_zero _).symm, rfl⟩⟩
  rw [← K.orthogonal_orthogonal_eq_closure, Kᗮ.mem_orthogonal']
  exact fun z hz => hh (hR z hz)
end Representation
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
def InGraph (Ω : Set (E (N+1))) (T : ℝ)
    (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (spaceTime Ω T)) ∧
  (∀ i, MemLp (fun p => g p i) 2 (volume.restrict (spaceTime Ω T))) ∧
  ∃ φ : ℕ → E (N+1) × ℝ → ℝ, (∀ j, ContDiff ℝ 1 (φ j)) ∧
    Tendsto (fun j => ∫ p in spaceTime Ω T, (φ j p - u p)^2) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => ∫ p in spaceTime Ω T, (partialX (φ j) p i - g p i)^2) atTop (𝓝 0)
def Neumann (Ω : Set (E (N+1))) (T : ℝ) (u₀ : E (N+1) → ℝ)
    (u : E (N+1) × ℝ → ℝ) (F : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  ∀ φ : E (N+1) × ℝ → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
    (∫ p in spaceTime Ω T, u p * partialT φ p) =
      (∫ p in spaceTime Ω T, ∑ i, F p i * partialX φ p i) - (∫ x in Ω, u₀ x * φ (x,0))
section L2Calculus
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
def asL2 (μ : Measure α) (f : α → ℝ) : Lp ℝ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0
lemma asL2_eq (hf : MemLp f 2 μ) : asL2 μ f = hf.toLp f := by
  simp [asL2, hf]
lemma asL2_coe (x : Lp ℝ 2 μ) : asL2 μ x = x := by
  rw [asL2_eq (Lp.memLp x), Lp.toLp_coeFn]
@[simp] lemma asL2_zero (μ : Measure α) : asL2 μ 0 = 0 := by
  rw [asL2_eq (MemLp.zero : MemLp (0 : α → ℝ) 2 μ), MemLp.toLp_zero]
lemma asL2_add (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    asL2 μ (f+h) = asL2 μ f + asL2 μ h := by
  rw [asL2_eq (hf.add hh), asL2_eq hf, asL2_eq hh, MemLp.toLp_add]
lemma asL2_sub (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    asL2 μ (f-h) = asL2 μ f - asL2 μ h := by
  rw [asL2_eq (hf.sub hh), asL2_eq hf, asL2_eq hh, MemLp.toLp_sub]
lemma asL2_smul (c : ℝ) (hf : MemLp f 2 μ) : asL2 μ (c • f) = c • asL2 μ f := by
  rw [asL2_eq (hf.const_smul c), asL2_eq hf, MemLp.toLp_const_smul]
lemma asL2_inner (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    ⟪asL2 μ f, asL2 μ h⟫ = ∫ x, f x * h x ∂μ := by
  rw [asL2_eq hf, asL2_eq hh, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]
lemma asL2_norm_sq (hf : MemLp f 2 μ) :
    ‖asL2 μ f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, asL2_inner hf hf]
  simp only [sq]
lemma asL2_tendsto_iff (F : ℕ → α → ℝ) (hF : ∀ n, MemLp (F n) 2 μ)
    (hf : MemLp f 2 μ) :
    Tendsto (fun n => asL2 μ (F n)) atTop (𝓝 (asL2 μ f)) ↔
      Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have eq (n : ℕ) : (∫ x, (F n x - f x) ^ 2 ∂μ) =
      ‖asL2 μ (F n) - asL2 μ f‖ ^ 2 := by
    rw [← asL2_sub (hF n) hf, asL2_norm_sq ((hF n).sub hf)]
    rfl
  simp_rw [eq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    simpa using h.pow 2
  · intro h
    simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
lemma asL2_pair_limit {F : ℕ → α → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (ht : Tendsto (fun n => ∫ x, (F n x - f x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * h x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ)) := by
  have hl := ((asL2_tendsto_iff F hF hf).mpr ht).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := asL2 μ h))
  simpa only [asL2_inner (hF _) hh, asL2_inner hf hh] using hl
lemma memL2_mul {b : α → ℝ} {C : ℝ} (hb : AEStronglyMeasurable b μ)
    (hb' : ∀ᵐ x ∂μ, |b x| ≤ C) (hf : MemLp f 2 μ) :
    MemLp (fun x => b x * f x) 2 μ := by
  refine hf.of_le_mul (hb.mul hf.aestronglyMeasurable) (c := C) ?_
  filter_upwards [hb'] with x hx
  rw [norm_mul, Real.norm_eq_abs (b x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
lemma memL2_continuous [MetricSpace α] [ProperSpace α] [OpensMeasurableSpace α]
    [IsFiniteMeasureOnCompacts μ] {s : Set α} (hs : Bornology.IsBounded s) (hf : Continuous f) :
    MemLp f 2 (μ.restrict s) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact ((hf.pow 2).continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
    subset_closure
end L2Calculus
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
abbrev cylinder (Ω : Set (E (N+1))) (T : ℝ) : Measure (E (N+1) × ℝ) :=
  volume.restrict (spaceTime Ω T)
lemma cylinder_bounded (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    Bornology.IsBounded (spaceTime Ω T) := hΩ.prod (Metric.isBounded_Ioo 0 T)
lemma memL2_cyl (hΩ : Bornology.IsBounded Ω) (hφ : Continuous φ) :
    MemLp φ 2 (cylinder Ω T) := memL2_continuous (cylinder_bounded hΩ T) hφ
lemma continuous_partialT (hφ : ContDiff ℝ 1 φ) : Continuous (partialT φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma continuous_partialX (hφ : ContDiff ℝ 1 φ) (i : Fin (N+1)) :
    Continuous (fun p => partialX φ p i) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma memL2_dx (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ) (i : Fin (N+1)) :
    MemLp (fun p => partialX φ p i) 2 (cylinder Ω T) :=
  memL2_cyl hΩ (continuous_partialX hφ i)
lemma memL2_trace (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    MemLp (fun x => φ (x,t)) 2 (volume.restrict Ω) :=
  memL2_continuous hΩ (hφ.continuous.comp (continuous_id.prodMk continuous_const))
lemma partialT_add (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (p : E (N+1) × ℝ) :
    partialT (φ+ψ) p = partialT φ p + partialT ψ p := by
  rw [partialT, fderiv_add (hφ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p)]
  rfl
lemma partialX_add (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (φ+ψ) p i = partialX φ p i + partialX ψ p i := by
  rw [partialX, fderiv_add (hφ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p)]
  rfl
lemma partialX_smul (c : ℝ) (φ : E (N+1) × ℝ → ℝ)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (c • φ) p i = c * partialX φ p i := by
  rw [partialX, fderiv_const_smul_field c]
  rfl
lemma partialT_smul (c : ℝ) (φ : E (N+1) × ℝ → ℝ) (p : E (N+1) × ℝ) :
    partialT (c • φ) p = c * partialT φ p := by
  rw [partialT, fderiv_const_smul_field c]
  rfl
lemma smooth_spatial_ibp (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ spaceTime Ω T) (i : Fin (N+1)) :
    (∫ p in spaceTime Ω T, φ p * partialX ψ p i) =
      - ∫ p in spaceTime Ω T, partialX φ p i * ψ p := by
  have hψ' : HasCompactSupport (fun p => partialX ψ p i) :=
    (hc.fderiv ℝ).comp_left (g := fun f : E (N+1) × ℝ →L[ℝ] ℝ =>
      f (EuclideanSpace.single i 1, 0)) rfl
  have hz (p) (hp : p ∉ spaceTime Ω T) : ψ p = 0 :=
    not_ne_iff.mp (fun hn => hp (hs (subset_tsupport ψ hn)))
  have hz' (p) (hp : p ∉ spaceTime Ω T) : partialX ψ p i = 0 := by
    have h : fderiv ℝ ψ p = 0 := not_ne_iff.mp
      (fun hn => hp (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
    rw [partialX, h]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => φ p * partialX ψ p i) (fun p hp => by rw [hz' p hp, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => partialX φ p i * ψ p) (fun p hp => by rw [hz p hp, mul_zero])]
  have hH : (volume : Measure (E (N+1) × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure (E (N+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := (EuclideanSpace.single i 1, 0)) (f := φ) (g := ψ)
    (((continuous_partialX hφ i).mul hψ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun p => partialX φ p i)))
    ((hφ.continuous.mul (continuous_partialX hψ i)).integrable_of_hasCompactSupport
      (hψ'.mul_left (f := φ)))
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := φ)))
    (fun p _ => hφ.differentiable one_ne_zero p) (fun p _ => hψ.differentiable one_ne_zero p)
theorem InGraph.weak (h : InGraph Ω T u g) (hΩ : Bornology.IsBounded Ω) :
    HasWeakSpatialGrad Ω T u g := by
  obtain ⟨hu, hg, f, hf, hf', hdf⟩ := h
  have : IsFiniteMeasure (volume.restrict (spaceTime Ω T)) :=
    isFiniteMeasure_restrict.mpr (cylinder_bounded hΩ T).measure_lt_top.ne
  refine ⟨hu.integrable (by norm_num), fun i => (hg i).integrable (by norm_num), ?_⟩
  intro i ψ hψ hc hs
  have hl := asL2_pair_limit (F := f)
    (fun n => memL2_cyl hΩ (hf n).continuous) hu (memL2_dx hΩ hψ i) hf'
  have hr := asL2_pair_limit (F := fun n p => partialX (f n) p i)
    (fun n => memL2_dx hΩ (hf n) i) (hg i) (memL2_cyl hΩ hψ.continuous) (hdf i)
  exact tendsto_nhds_unique hl
    (hr.neg.congr ( fun n => (smooth_spatial_ibp (hf n) hψ hc hs i).symm))
section Jets
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {n : ℕ}
    {f f' : α → ℝ} {v v' : β → Fin n → ℝ}
abbrev JetSpace (μ : Measure α) (ν : Measure β) (n : ℕ) :=
  WithLp 2 (Lp ℝ 2 μ × PiLp 2 (fun _ : Fin n => Lp ℝ 2 ν))
def jet (μ : Measure α) (ν : Measure β) (f : α → ℝ) (v : β → Fin n → ℝ) :
    JetSpace μ ν n :=
  WithLp.toLp 2 (asL2 μ f, WithLp.toLp 2 (fun i => asL2 ν (fun x => v x i)))
lemma jet_ext {X Y : JetSpace μ ν n} (h : X.fst = Y.fst) (h' : ∀ i, X.snd i = Y.snd i) :
    X = Y := (WithLp.ofLp_injective 2) (Prod.ext h (PiLp.ext h'))
lemma jet_rep (X : JetSpace μ ν n) :
    jet μ ν X.fst (fun x i => X.snd i x) = X :=
  jet_ext (asL2_coe _) (fun _ => asL2_coe _)
lemma jet_zero (μ : Measure α) (ν : Measure β) :
    jet (n := n) μ ν 0 0 = 0 := jet_ext (asL2_zero μ) (fun _ => asL2_zero ν)
lemma jet_add (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 ν) (hv' : ∀ i, MemLp (fun x => v' x i) 2 ν) :
    jet μ ν (f+f') (v+v') = jet μ ν f v + jet μ ν f' v' :=
  jet_ext (asL2_add hf hf') (fun i => asL2_add (hv i) (hv' i))
lemma jet_smul (c : ℝ) (hf : MemLp f 2 μ) (hv : ∀ i, MemLp (fun x => v x i) 2 ν) :
    jet μ ν (c • f) (c • v) = c • jet μ ν f v :=
  jet_ext (asL2_smul c hf) (fun i => asL2_smul c (hv i))
lemma jet_inner (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 ν) (hv' : ∀ i, MemLp (fun x => v' x i) 2 ν) :
    ⟪jet μ ν f v, jet μ ν f' v'⟫ =
      (∫ x, f x * f' x ∂μ) + ∑ i, ∫ x, v x i * v' x i ∂ν := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  exact congrArg₂ (· + ·) (asL2_inner hf hf')
    (Finset.sum_congr rfl fun i _ => asL2_inner (hv i) (hv' i))
lemma jet_norm_sq (hf : MemLp f 2 μ) (hv : ∀ i, MemLp (fun x => v x i) 2 ν) :
    ‖jet μ ν f v‖ ^ 2 = (∫ x, f x ^ 2 ∂μ) + ∑ i, ∫ x, v x i ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, jet_inner hf hf hv hv]
  simp only [sq]
lemma jet_limit {F : ℕ → α → ℝ} {V : ℕ → β → Fin n → ℝ}
    (hF : ∀ j, MemLp (F j) 2 μ) (hV : ∀ j i, MemLp (fun x => V j x i) 2 ν)
    (hf : MemLp f 2 μ) (hv : ∀ i, MemLp (fun x => v x i) 2 ν)
    (hl : Tendsto (fun j => jet μ ν (F j) (V j)) atTop (𝓝 (jet μ ν f v))) :
    Tendsto (fun j => ∫ x, (F j x - f x)^2 ∂μ) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => ∫ x, (V j x i - v x i)^2 ∂ν) atTop (𝓝 0) := by
  constructor
  · apply (asL2_tendsto_iff F hF hf).mp
    exact ((WithLp.continuous_fst 2 _ _).tendsto _).comp hl
  intro i
  apply (asL2_tendsto_iff _ (fun j => hV j i) (hv i)).mp
  exact (((PiLp.continuous_apply 2 _ i).comp
    (WithLp.continuous_snd 2 _ _)).tendsto _).comp hl
end Jets
abbrev TrialSpace (Ω : Set (E (N+1))) (T : ℝ) :=
  JetSpace (cylinder Ω T) (cylinder Ω T) (N+1)
def smoothJet (Ω : Set (E (N+1))) (T : ℝ) (φ : E (N+1) × ℝ → ℝ) :
    TrialSpace Ω T := jet (cylinder Ω T) (cylinder Ω T) φ (partialX φ)
lemma partialX_zero : partialX (N := N) 0 = 0 := by
  funext p i
  simp [partialX]
lemma partialT_zero : partialT (N := N) 0 = 0 := by
  funext p
  simp [partialT]
def smoothGraph (hΩ : Bornology.IsBounded Ω) (T : ℝ) : Submodule ℝ (TrialSpace Ω T) where
  carrier := {X | ∃ φ, ContDiff ℝ 1 φ ∧ smoothJet Ω T φ = X}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_⟩
    rw [smoothJet, partialX_zero, jet_zero]
  add_mem' := by
    rintro _ _ ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
    refine ⟨φ+ψ, hφ.add hψ, ?_⟩
    have he : partialX (φ+ψ) = partialX φ + partialX ψ :=
      funext fun p => funext fun i => partialX_add hφ hψ p i
    unfold smoothJet
    rw [he]
    exact jet_add (memL2_cyl hΩ hφ.continuous) (memL2_cyl hΩ hψ.continuous)
      (memL2_dx hΩ hφ) (memL2_dx hΩ hψ)
  smul_mem' := by
    rintro c _ ⟨φ,hφ,rfl⟩
    refine ⟨c • φ, contDiff_const.smul hφ, ?_⟩
    have he : partialX (c • φ) = c • partialX φ :=
      funext fun p => funext fun i => partialX_smul c φ p i
    unfold smoothJet
    rw [he]
    exact jet_smul c (memL2_cyl hΩ hφ.continuous) (memL2_dx hΩ hφ)
theorem graph_of_closure (hΩ : Bornology.IsBounded Ω) {X : TrialSpace Ω T}
    (h : X ∈ (smoothGraph hΩ T).topologicalClosure) :
    InGraph Ω T X.fst (fun p i => X.snd i p) := by
  obtain ⟨F,hF,hl⟩ := mem_closure_iff_seq_limit.mp
    (show X ∈ closure (smoothGraph hΩ T : Set (TrialSpace Ω T)) from h)
  choose φ hφ he using (show ∀ j, ∃ φ, ContDiff ℝ 1 φ ∧ smoothJet Ω T φ = F j from hF)
  refine ⟨Lp.memLp _, fun i => Lp.memLp _, φ, hφ, ?_⟩
  apply jet_limit (F := φ) (V := fun j => partialX (φ j))
    (fun j => memL2_cyl hΩ (hφ j).continuous) (fun j => memL2_dx hΩ (hφ j))
    (Lp.memLp X.fst) (fun i => Lp.memLp (X.snd i))
  rw [jet_rep X]
  exact hl.congr (fun j => (he j).symm)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
structure Elliptic {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : α → ℝ)
    (κ Λ : ℝ) : Prop where
  measurable : AEStronglyMeasurable A μ
  positive : 0 < κ
  bounds : ∀ᵐ p ∂μ, κ ≤ A p ∧ A p ≤ Λ
variable {κ Λ : ℝ}
lemma Elliptic.mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {a f : α → ℝ}
    (ha : Elliptic μ a κ Λ) (hf : MemLp f 2 μ) :
    MemLp (fun x => a x * f x) 2 μ := by
  apply memL2_mul ha.measurable (C := Λ) _ hf
  filter_upwards [ha.bounds] with p h
  rw [abs_of_nonneg (ha.positive.le.trans h.1)]
  exact h.2
lemma time_derivative (hφ : ContDiff ℝ 1 φ) (x : E (N+1)) (t : ℝ) :
    HasDerivAt (fun s => φ (x,s)) (partialT φ (x,t)) t :=
  (hφ.differentiable one_ne_zero (x,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
def weight (p : E (N+1) × ℝ) : ℝ := 1 + p.2
lemma weight_smooth : ContDiff ℝ 1 (weight (N := N)) := contDiff_const.add contDiff_snd
lemma weight_bounds (hm : MeasurableSet Ω) :
    ∀ᵐ p ∂cylinder Ω T, 1 ≤ weight p ∧ weight p ≤ 1 + T := by
  filter_upwards [ae_restrict_mem (hm.prod measurableSet_Ioo)] with p hp
  exact ⟨le_add_of_nonneg_right hp.2.1.le, add_le_add_right hp.2.2.le _⟩
lemma partialX_weight (hφ : ContDiff ℝ 1 φ) (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (fun z => weight z * φ z) p i = weight p * partialX φ p i := by
  have hw : fderiv ℝ weight p = ContinuousLinearMap.snd ℝ (E (N+1)) ℝ :=
    (hasFDerivAt_snd.const_add (1 : ℝ)).fderiv
  rw [partialX, fderiv_fun_mul (weight_smooth.differentiable one_ne_zero p)
    (hφ.differentiable one_ne_zero p), hw]
  simp [partialX]
lemma temporal_ftc (hΩ : Bornology.IsBounded Ω) (hT : 0 < T)
    {f : E (N+1) × ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ (x : E (N+1)) (t : ℝ), HasDerivAt (fun s => φ (x,s)) (f (x,t)) t) :
    (∫ p in spaceTime Ω T, f p) = ∫ x in Ω, φ (x,T) - φ (x,0) := by
  have hi : IntegrableOn f (spaceTime Ω T) volume :=
    ((hf.continuousOn.integrableOn_compact
      (cylinder_bounded hΩ T).isCompact_closure).mono_set subset_closure)
  refine (setIntegral_prod f (μ := volume) (ν := volume) (s := Ω) (t := Ioo 0 T) hi).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  have ht : Continuous (fun t => f (x,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t)
    (ht.intervalIntegrable 0 T)
lemma weighted_time (hΩ : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hT : 0 < T) (hφ : ContDiff ℝ 1 φ) (hf : ∀ x ∈ Ω, φ (x,T) = 0) :
    (∫ p in spaceTime Ω T, weight p * φ p * (-partialT φ p)) =
      ((∫ p in spaceTime Ω T, φ p ^ 2) + (∫ x in Ω, φ (x,0) ^ 2)) / 2 := by
  let f (p : E (N+1) × ℝ) := φ p^2 - 2 * (weight p * φ p * (-partialT φ p))
  have hc : Continuous f := (hφ.continuous.pow 2).sub
    (continuous_const.mul ((weight_smooth.continuous.mul hφ.continuous).mul
      (continuous_partialT hφ).neg))
  have hd (x : E (N+1)) (t : ℝ) : HasDerivAt
      (fun s => weight (x,s) * φ (x,s)^2) (f (x,t)) t := by
    convert (((hasDerivAt_id' t).const_add (1:ℝ)).fun_mul ((time_derivative hφ x t).fun_pow 2))
      using 1 <;> first | rfl | (simp [f, weight]; ring)
  have he := temporal_ftc (φ := fun p => weight p * φ p ^ 2) hΩ hT hc hd
  have hr : (∫ x in Ω, weight (x,T) * φ (x,T)^2 - weight (x,0) * φ (x,0)^2) =
      -(∫ x in Ω, φ (x,0)^2) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hm (fun x hx => by simp [hf x hx, weight])
  have hi : Integrable (fun p => φ p ^ 2) (cylinder Ω T) :=
    (memL2_cyl hΩ hφ.continuous).integrable_sq
  have hj : Integrable (fun p => weight p * φ p * (-partialT φ p)) (cylinder Ω T) :=
    (memL2_cyl hΩ (weight_smooth.continuous.mul hφ.continuous)).integrable_mul
      (memL2_cyl hΩ (continuous_partialT hφ).neg)
  unfold f at he
  rw [hr, integral_sub hi (hj.const_mul 2), integral_const_mul] at he
  linarith
lemma weight_mul_l2 (hm : MeasurableSet Ω) (hf : MemLp φ 2 (cylinder Ω T)) :
    MemLp (fun p => weight p * φ p) 2 (cylinder Ω T) :=
  Elliptic.mul (κ := 1) (Λ := 1+T)
    ⟨weight_smooth.continuous.aestronglyMeasurable, one_pos, weight_bounds hm⟩ hf
lemma weight_upper (hm : MeasurableSet Ω) (hf : MemLp φ 2 (cylinder Ω T)) :
    (∫ p in spaceTime Ω T, (weight p * φ p)^2) ≤
      (1+T)^2 * (∫ p in spaceTime Ω T, φ p^2) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (weight_mul_l2 hm hf).integrable_sq (hf.integrable_sq.const_mul _)
  filter_upwards [weight_bounds (T := T) hm] with p hp
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hp.1) hp.2 2)
    (sq_nonneg _)
lemma weight_lower (hm : MeasurableSet Ω) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hf : MemLp φ 2 (cylinder Ω T)) :
    κ * (∫ p in spaceTime Ω T, φ p^2) ≤
      ∫ p in spaceTime Ω T, weight p * φ p * (A p * φ p) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hf.integrable_sq.const_mul _)
    ((weight_mul_l2 hm hf).integrable_mul (ha.mul hf))
  filter_upwards [weight_bounds (T := T) hm, ha.bounds] with p hp hA
  change κ * φ p ^ 2 ≤ weight p * φ p * (A p * φ p)
  calc
    _ ≤ weight p * A p * φ p ^ 2 := mul_le_mul_of_nonneg_right
      (hA.1.trans (le_mul_of_one_le_left (ha.positive.le.trans hA.1) hp.1)) (sq_nonneg _)
    _ = _ := by ring
abbrev DataSpace (Ω : Set (E (N+1))) (T : ℝ) :=
  JetSpace (volume.restrict Ω) (cylinder Ω T) (N+1)
def adjointJet (Ω : Set (E (N+1))) (T : ℝ) (A φ : E (N+1) × ℝ → ℝ) :
    TrialSpace Ω T :=
  jet (cylinder Ω T) (cylinder Ω T) (fun p => -partialT φ p)
    (fun p i => A p * partialX φ p i)
def traceJet (Ω : Set (E (N+1))) (T : ℝ) (φ : E (N+1) × ℝ → ℝ) :
    DataSpace Ω T :=
  jet (volume.restrict Ω) (cylinder Ω T) (fun x => φ (x,0)) (partialX φ)
def weightedJet (Ω : Set (E (N+1))) (T : ℝ) (φ : E (N+1) × ℝ → ℝ) :
    TrialSpace Ω T :=
  jet (cylinder Ω T) (cylinder Ω T) (fun p => weight p * φ p)
    (fun p i => weight p * partialX φ p i)
def testEnergy (Ω : Set (E (N+1))) (T : ℝ) (φ : E (N+1) × ℝ → ℝ) : ℝ :=
  (∫ p in spaceTime Ω T, φ p ^ 2) + ‖traceJet Ω T φ‖ ^ 2
lemma traceJet_sq (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ) (T : ℝ) :
    ‖traceJet Ω T φ‖ ^ 2 =
      (∫ x in Ω, φ (x,0)^2) + ∑ i, ∫ p in spaceTime Ω T, partialX φ p i ^ 2 :=
  jet_norm_sq (memL2_trace hΩ hφ 0) (memL2_dx hΩ hφ)
lemma weightedJet_mem (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ) (T : ℝ) :
    weightedJet Ω T φ ∈ smoothGraph hΩ T := by
  refine ⟨fun p => weight p * φ p, weight_smooth.mul hφ, ?_⟩
  have he : partialX (fun p => weight p * φ p) =
      (fun p i => weight p * partialX φ p i) :=
    funext fun p => funext fun i => partialX_weight hφ p i
  rw [smoothJet, he]
  rfl
lemma weightedJet_norm (hΩ : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hφ : ContDiff ℝ 1 φ) (T : ℝ) :
    ‖weightedJet Ω T φ‖ ^ 2 ≤ (1 + T) ^ 2 * testEnergy Ω T φ := by
  have h0 := memL2_cyl (T := T) hΩ hφ.continuous
  have hx := memL2_dx (T := T) hΩ hφ
  rw [weightedJet, jet_norm_sq (weight_mul_l2 hm h0) (fun i => weight_mul_l2 hm (hx i)),
    testEnergy, traceJet_sq hΩ hφ, mul_add, mul_add, Finset.mul_sum]
  apply add_le_add (weight_upper hm h0)
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact Finset.sum_le_sum fun i _ => weight_upper hm (hx i)
lemma weightedJet_coercive (hΩ : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hT : 0 < T) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hφ : ContDiff ℝ 1 φ) (hf : ∀ x ∈ Ω, φ (x,T) = 0) :
    min (1/2) κ * testEnergy Ω T φ ≤ ⟪weightedJet Ω T φ, adjointJet Ω T A φ⟫ := by
  have h0 := memL2_cyl (T := T) hΩ hφ.continuous
  have ht : MemLp (fun p => -partialT φ p) 2 (cylinder Ω T) :=
    memL2_cyl hΩ (continuous_partialT hφ).neg
  have hx := memL2_dx (T := T) hΩ hφ
  rw [weightedJet, adjointJet, jet_inner (weight_mul_l2 hm h0) ht
    (fun i => weight_mul_l2 hm (hx i)) (fun i => ha.mul (hx i)),
    testEnergy, traceJet_sq hΩ hφ, ← add_assoc, mul_add, Finset.mul_sum]
  apply add_le_add
  · rw [weighted_time hΩ hm hT hφ hf]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))).trans_eq (by ring)
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (integral_nonneg fun _ => sq_nonneg _)).trans (weight_lower hm ha (hx i))
lemma traceJet_zero (Ω : Set (E (N+1))) (T : ℝ) : traceJet Ω T 0 = 0 := by
  rw [traceJet, partialX_zero]
  exact jet_zero _ _
lemma adjointJet_zero (Ω : Set (E (N+1))) (T : ℝ) (A : E (N+1) × ℝ → ℝ) :
    adjointJet Ω T A 0 = 0 := by
  simp only [adjointJet, partialT_zero, partialX_zero, Pi.zero_apply, neg_zero, mul_zero]
  exact jet_zero _ _
lemma traceJet_add (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) (T : ℝ) :
    traceJet Ω T (φ+ψ) = traceJet Ω T φ + traceJet Ω T ψ := by
  have he : partialX (φ+ψ) = partialX φ + partialX ψ :=
    funext fun p => funext fun i => partialX_add hφ hψ p i
  unfold traceJet
  rw [he]
  exact jet_add (memL2_trace hΩ hφ 0) (memL2_trace hΩ hψ 0)
    (memL2_dx hΩ hφ) (memL2_dx hΩ hψ)
lemma traceJet_smul (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ) (c T : ℝ) :
    traceJet Ω T (c • φ) = c • traceJet Ω T φ := by
  have he : partialX (c • φ) = c • partialX φ :=
    funext fun p => funext fun i => partialX_smul c φ p i
  unfold traceJet
  rw [he]
  exact jet_smul c (memL2_trace hΩ hφ 0) (memL2_dx hΩ hφ)
lemma adjointJet_add (hΩ : Bornology.IsBounded Ω) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    adjointJet Ω T A (φ+ψ) = adjointJet Ω T A φ + adjointJet Ω T A ψ := by
  have ht : (fun p => -partialT (φ+ψ) p) = (-partialT φ) + (-partialT ψ) := by
    funext p
    simp [partialT_add hφ hψ, add_comm]
  have hx : (fun p i => A p * partialX (φ+ψ) p i) =
      (fun p i => A p * partialX φ p i) + (fun p i => A p * partialX ψ p i) := by
    funext p i
    simp [partialX_add hφ hψ, mul_add]
  unfold adjointJet
  rw [ht, hx]
  exact jet_add (memL2_cyl hΩ (continuous_partialT hφ).neg)
    (memL2_cyl hΩ (continuous_partialT hψ).neg)
    (fun i => ha.mul (memL2_dx hΩ hφ i)) (fun i => ha.mul (memL2_dx hΩ hψ i))
lemma adjointJet_smul (hΩ : Bornology.IsBounded Ω) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hφ : ContDiff ℝ 1 φ) (c : ℝ) :
    adjointJet Ω T A (c • φ) = c • adjointJet Ω T A φ := by
  have ht : (fun p => -partialT (c • φ) p) = c • (-partialT φ) := by
    funext p
    simp [partialT_smul]
  have hx : (fun p i => A p * partialX (c • φ) p i) =
      c • (fun p i => A p * partialX φ p i) := by
    funext p i
    simp [partialX_smul, mul_left_comm]
  unfold adjointJet
  rw [ht, hx]
  exact jet_smul c (memL2_cyl hΩ (continuous_partialT hφ).neg)
    (fun i => ha.mul (memL2_dx hΩ hφ i))
lemma data_bound (D : DataSpace Ω T) (φ : E (N+1) × ℝ → ℝ) :
    ⟪D, traceJet Ω T φ⟫ ^ 2 ≤ ‖D‖ ^ 2 * testEnergy Ω T φ := by
  calc
    _ ≤ (‖D‖ * ‖traceJet Ω T φ‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ ≤ _ := by
      rw [mul_pow, testEnergy]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg _)
theorem exists_jet (hΩ : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hT : 0 < T) (ha : Elliptic (cylinder Ω T) A κ Λ) (D : DataSpace Ω T) :
    ∃ X ∈ (smoothGraph hΩ T).topologicalClosure, ‖X‖ ≤ (1+T) / min (1/2) κ * ‖D‖ ∧
      ∀ φ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
        ⟪X, adjointJet Ω T A φ⟫ = ⟪D, traceJet Ω T φ⟫ := by
  let Test := {φ : E (N+1) × ℝ → ℝ // ContDiff ℝ 1 φ ∧ ∀ x ∈ Ω, φ (x,T) = 0}
  let Y (t : Test) := adjointJet Ω T A t.val
  let l (t : Test) := ⟪D, traceJet Ω T t.val⟫
  have hz : ∃ t, Y t = 0 ∧ l t = 0 := by
    refine ⟨⟨0,contDiff_const,fun x _ => rfl⟩, adjointJet_zero _ _ _, ?_⟩
    exact (congrArg (inner ℝ D) (traceJet_zero Ω T)).trans (inner_zero_right _)
  have hadd : ∀ s t, ∃ r, Y r = Y s + Y t ∧ l r = l s + l t := by
    rintro ⟨φ,hφ,hφf⟩ ⟨ψ,hψ,hψf⟩
    refine ⟨⟨φ+ψ, hφ.add hψ, fun x hx => by simp [hφf x hx,hψf x hx]⟩,
      adjointJet_add hΩ ha hφ hψ, ?_⟩
    exact (congrArg (inner ℝ D) (traceJet_add hΩ hφ hψ T)).trans (inner_add_right _ _ _)
  have hsmul : ∀ (c : ℝ) s, ∃ r, Y r = c • Y s ∧ l r = c * l s := by
    rintro c ⟨φ,hφ,hφf⟩
    refine ⟨⟨c • φ, contDiff_const.smul hφ, fun x hx => by simp [hφf x hx]⟩,
      adjointJet_smul hΩ ha hφ c, ?_⟩
    exact (congrArg (inner ℝ D) (traceJet_smul hΩ hφ c T)).trans (inner_smul_right _ _ _)
  have hk : 0 < min (1/2) κ := lt_min (by norm_num) ha.positive
  obtain ⟨X,hX,hb,hh⟩ := transposition (smoothGraph hΩ T) Y l hz hadd hsmul
    hk (show 0 ≤ 1 + T by positivity) (sq_nonneg ‖D‖) (by
      rintro ⟨φ,hφ,hφf⟩
      exact ⟨weightedJet Ω T φ, weightedJet_mem hΩ hφ T, testEnergy Ω T φ,
        add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _),
        weightedJet_norm hΩ hm hφ T, weightedJet_coercive hΩ hm hT ha hφ hφf,
        data_bound D φ⟩)
  rw [Real.sqrt_sq (norm_nonneg D)] at hb
  exact ⟨X,hX,hb,fun φ hφ hφf => hh ⟨φ,hφ,hφf⟩⟩
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {κ Λ : ℝ}
def flux (A : E (N+1) × ℝ → ℝ) (g G : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) := A p * g p i + G p i
lemma flux_l2 (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (hG : ∀ i, MemLp (fun p => G p i) 2 (cylinder Ω T)) (i : Fin (N+1)) :
    MemLp (fun p => flux A g G p i) 2 (cylinder Ω T) :=
  (ha.mul (hg i)).add (hG i)
lemma flux_pair (hΩ : Bornology.IsBounded Ω) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (hG : ∀ i, MemLp (fun p => G p i) 2 (cylinder Ω T)) (hφ : ContDiff ℝ 1 φ) :
    (∫ p in spaceTime Ω T, ∑ i, flux A g G p i * partialX φ p i) =
      (∑ i, ∫ p in spaceTime Ω T, g p i * (A p * partialX φ p i)) +
      (∑ i, ∫ p in spaceTime Ω T, G p i * partialX φ p i) := by
  have hi (i : Fin (N+1)) : Integrable
      (fun p => flux A g G p i * partialX φ p i) (cylinder Ω T) :=
    (flux_l2 ha hg hG i).integrable_mul (memL2_dx hΩ hφ i)
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd := memL2_dx (T := T) hΩ hφ i
  have h1 : Integrable (fun p => g p i * (A p * partialX φ p i)) (cylinder Ω T) :=
    (hg i).integrable_mul (ha.mul hd)
  have h2 : Integrable (fun p => G p i * partialX φ p i) (cylinder Ω T) :=
    (hG i).integrable_mul hd
  rw [← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with p
  unfold flux
  ring
lemma neumann_of_jet (hΩ : Bornology.IsBounded Ω) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (fun p => G p i) 2 (cylinder Ω T))
    (hu : MemLp u 2 (cylinder Ω T)) (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (h : ∀ φ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      ⟪jet (cylinder Ω T) (cylinder Ω T) u g, adjointJet Ω T A φ⟫ =
      ⟪jet (volume.restrict Ω) (cylinder Ω T) u₀ (-G), traceJet Ω T φ⟫) :
    Neumann Ω T u₀ u (flux A g G) := by
  intro φ hφ hf
  have ht : MemLp (fun p => -partialT φ p) 2 (cylinder Ω T) :=
    memL2_cyl hΩ (continuous_partialT hφ).neg
  have hneg : ∀ i, MemLp (fun p => (-G) p i) 2 (cylinder Ω T) := fun i => (hG i).neg
  have he := h φ hφ hf
  rw [adjointJet, traceJet, jet_inner hu ht hg (fun i => ha.mul (memL2_dx hΩ hφ i)),
    jet_inner hu₀ (memL2_trace hΩ hφ 0) hneg (memL2_dx hΩ hφ)] at he
  simp only [Pi.neg_apply, neg_mul, mul_neg, integral_neg, Finset.sum_neg_distrib] at he
  rw [flux_pair hΩ ha hg hG hφ]
  unfold cylinder at he
  linarith
theorem exists_neumann (hΩ : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hT : 0 < T) (ha : Elliptic (cylinder Ω T) A κ Λ)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω))
    (hG : ∀ i, MemLp (fun p => G p i) 2 (cylinder Ω T)) :
    ∃ u g, InGraph Ω T u g ∧ HasWeakSpatialGrad Ω T u g ∧
      (∀ i, MemLp (fun p => flux A g G p i) 2 (cylinder Ω T)) ∧
      Neumann Ω T u₀ u (flux A g G) ∧
      (∫ p in spaceTime Ω T, u p ^ 2) + (∑ i, ∫ p in spaceTime Ω T, g p i ^ 2) ≤
        ((1+T) / min (1/2) κ) ^ 2 *
          ((∫ x in Ω, u₀ x ^ 2) + (∑ i, ∫ p in spaceTime Ω T, G p i ^ 2)) := by
  let D := jet (volume.restrict Ω) (cylinder Ω T) u₀ (-G)
  obtain ⟨X,hX,hb,hh⟩ := exists_jet hΩ hm hT ha D
  have h := graph_of_closure hΩ hX
  refine ⟨X.fst, fun p i => X.snd i p, h, h.weak hΩ, flux_l2 ha h.2.1 hG, ?_, ?_⟩
  · apply neumann_of_jet hΩ ha hu₀ hG h.1 h.2.1
    rw [jet_rep X]
    exact hh
  have hneg : ∀ i, MemLp (fun p => (-G) p i) 2 (cylinder Ω T) := fun i => (hG i).neg
  have he := pow_le_pow_left₀ (norm_nonneg X) hb 2
  rw [mul_pow, show ‖D‖ ^ 2 = _ from jet_norm_sq hu₀ hneg] at he
  simp only [Pi.neg_apply, neg_sq] at he
  rw [← jet_norm_sq h.1 h.2.1, jet_rep X]
  exact he
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem norm_sq_split (x : E (N+1)) :
    ‖x‖ ^ 2 = ‖initCoord x‖ ^ 2 + lastCoord x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl
theorem norm_init_le (x : E (N+1)) : ‖initCoord x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_split x, sq_nonneg (lastCoord x), norm_nonneg x]
theorem neg_norm_le_last (x : E (N+1)) : -‖x‖ ≤ lastCoord x := by
  nlinarith [norm_sq_split x, sq_nonneg ‖initCoord x‖, norm_nonneg x]
theorem init_add (x y : E (N+1)) :
    initCoord (x + y) = initCoord x + initCoord y := by
  ext i
  rfl
theorem init_smul (t : ℝ) (x : E (N+1)) :
    initCoord (t • x) = t • initCoord x := by
  ext i
  rfl
theorem last_add (x y : E (N+1)) :
    lastCoord (x + y) = lastCoord x + lastCoord y := by rfl
theorem last_smul (t : ℝ) (x : E (N+1)) :
    lastCoord (t • x) = t * lastCoord x := by rfl
theorem vertical_increment {K : ℝ} (hK : 0 ≤ K) {w : E (N+1)} {r : ℝ}
    (hw : ‖w - r • (EuclideanSpace.single (Fin.last N) (K+1) : E (N+1))‖ ≤ r) :
    K * ‖initCoord w‖ ≤ lastCoord w := by
  let v : E (N+1) := EuclideanSpace.single (Fin.last N) (K+1)
  have hi : initCoord (w - r • v) = initCoord w := by
    ext i
    change w i.castSucc - r * v i.castSucc = w i.castSucc
    simp [v]
  have hl : lastCoord (w - r • v) = lastCoord w - r * (K+1) := by
    change w (Fin.last N) - r * v (Fin.last N) = w (Fin.last N) - r * (K+1)
    simp [v]
  have a := norm_init_le (w - r • v)
  rw [hi] at a
  have b := neg_norm_le_last (w - r • v)
  rw [hl] at b
  change ‖w - r • v‖ ≤ r at hw
  nlinarith [mul_le_mul_of_nonneg_left (a.trans hw) hK]
theorem epigraph_add {K : NNReal} {γ : E N → ℝ} (hγ : LipschitzWith K γ)
    {z w : E (N+1)} (hz : γ (initCoord z) < lastCoord z)
    (hw : (K : ℝ) * ‖initCoord w‖ ≤ lastCoord w) {t : ℝ} (ht : 0 ≤ t) :
    γ (initCoord (z + t • w)) < lastCoord (z + t • w) := by
  rw [init_add, init_smul, last_add, last_smul]
  have h := hγ.dist_le_mul (initCoord z + t • initCoord w) (initCoord z)
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht] at h
  linarith [le_trans (le_abs_self _) h, mul_le_mul_of_nonneg_left hw ht]
theorem move_length {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v w : V} {r : ℝ} (hr : 0 < r) (hw : w ∈ closedBall (r • v) r) :
    ‖w‖ ≤ r * (‖v‖ + 1) := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have h := norm_add_le (w - r • v) (r • v)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
  linarith
theorem move_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y v w : V} {a r t : ℝ} (hy : y ∈ ball x (a / 2)) (hr : 0 < r)
    (hr' : r ≤ a / 2 / (‖v‖ + 1)) (hw : w ∈ closedBall (r • v) r) (ht : t ∈ Icc (0:ℝ) 1) :
    y + t • w ∈ ball x a := by
  rw [mem_ball] at hy ⊢
  have hd : dist (y + t • w) y ≤ a / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans <|
      (move_length hr hw).trans ((le_div_iff₀ (by positivity)).mp hr')
  linarith [dist_triangle (y + t • w) y x]
def AdmitsMoves (Ω U : Set (E (N+1))) (v : E (N+1)) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ R → ∀ x ∈ U, ∀ w ∈ closedBall (r • v) r, ∀ t ∈ Icc (0:ℝ) 1,
    x + t • w ∈ Ω
theorem local_moves (hΩ : IsBoundedLipschitzDomain Ω) (x : E (N+1)) (hx : x ∈ closure Ω) :
    ∃ (a R : ℝ) (v : E (N+1)), 0 < a ∧ 0 < R ∧ AdmitsMoves Ω (Ω ∩ ball x a) v R := by
  by_cases h : x ∈ Ω
  · obtain ⟨a, ha, hs⟩ := Metric.isOpen_iff.mp hΩ.1 x h
    let v : E (N+1) := 0
    refine ⟨a/2, a/2/(‖v‖+1), v, by positivity, by positivity, ?_⟩
    intro r hr hr' y hy w hw t ht
    exact hs (move_ball hy.2 hr hr' hw ht)
  · have hfr : x ∈ frontier Ω := by
      rw [frontier, hΩ.1.interior_eq]
      exact ⟨hx, h⟩
    obtain ⟨a, Q, γ, K, ha, hγ, hc⟩ := hΩ.2.2.2.2 x hfr
    let v : E (N+1) := Q.symm (EuclideanSpace.single (Fin.last N) ((K:ℝ)+1))
    refine ⟨a/2, a/2/(‖v‖+1), v, by positivity, by positivity, ?_⟩
    intro r hr hr' y hy w hw t ht
    apply (hc _ (move_ball hy.2 hr hr' hw ht)).mpr
    have hz := (hc y (ball_subset_ball (by linarith : a/2 ≤ a) hy.2)).mp hy.1
    rw [add_sub_right_comm, map_add, map_smul]
    apply epigraph_add hγ hz _ ht.1
    apply vertical_increment K.coe_nonneg
    have hm : ‖Q (w - r • v)‖ ≤ r := by
      rwa [Q.norm_map, ← dist_eq_norm, ← mem_closedBall]
    simpa only [v, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply] using hm
structure ConeCover (Ω : Set (E (N+1))) where
  charts : Finset (closure Ω)
  U : closure Ω → Set (E (N+1))
  v : closure Ω → E (N+1)
  R : ℝ
  pos : 0 < R
  isOpen : ∀ i, IsOpen (U i)
  sub : ∀ i, U i ⊆ Ω
  covers : ∀ x ∈ Ω, ∃ i ∈ charts, x ∈ U i
  moves : ∀ i ∈ charts, AdmitsMoves Ω (U i) (v i) R
theorem exists_cover (hΩ : IsBoundedLipschitzDomain Ω) : Nonempty (ConeCover Ω) := by
  classical
  choose a R v ha hR hm using fun i : closure Ω => local_moves hΩ i.1 i.2
  let V (i : closure Ω) := ball i.1 (a i)
  have hcv : closure Ω ⊆ ⋃ i, V i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (ha _)⟩
  obtain ⟨s, hs⟩ := hΩ.2.2.1.isCompact_closure.elim_finite_subcover V
    (fun _ => isOpen_ball) hcv
  have hs' (x) (hx : x ∈ Ω) : ∃ i ∈ s, x ∈ Ω ∩ V i := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact ⟨i, hi, hx, hi'⟩
  have sne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hΩ.2.1
    obtain ⟨i, hi, _⟩ := hs' x hx
    exact ⟨i, hi⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image s R sne
  refine ⟨⟨s, fun i => Ω ∩ V i, v, R j, hR j, fun i => hΩ.1.inter isOpen_ball,
    fun i => inter_subset_left, hs', ?_⟩⟩
  intro i hi r hr hr'
  exact hm i r hr (hr'.trans (hj i hi))
theorem weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : ℕ → H) (M : ℝ) (hf : ∀ i, ‖f i‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (u : H), StrictMono σ ∧ ‖u‖ ≤ M ∧
      ∀ w : H, Tendsto (fun j => ⟪f (σ j), w⟫) atTop (𝓝 ⟪u, w⟫) := by
  let S := Submodule.span ℝ (range f)
  let K := S.topologicalClosure
  have : TopologicalSpace.SeparableSpace K :=
    ((countable_range f).isSeparable.span (R := ℝ)).closure.separableSpace
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let F (n : ℕ) : K := ⟨f n, S.le_topologicalClosure (Submodule.subset_span (mem_range_self n))⟩
  let G (n : ℕ) : WeakDual ℝ K := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K (F n))
  have hG : ∀ n, G n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ K) M := by
    intro n
    change dist (InnerProductSpace.toDual ℝ K (F n)) 0 ≤ M
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hf n
  obtain ⟨ℓ, hℓ, σ, hσ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ K 0 M) hG
  let u : K := (InnerProductSpace.toDual ℝ K).symm (WeakDual.toStrongDual ℓ)
  refine ⟨σ, u, hσ, ?_, ?_⟩
  · change ‖u‖ ≤ M
    unfold u
    rw [LinearIsometryEquiv.norm_map]
    simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hℓ
  intro w
  let y := K.orthogonalProjectionOnto w
  have ht : Tendsto (fun j => ⟪F (σ j), y⟫) atTop (𝓝 ⟪u, y⟫) := by
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous y).tendsto ℓ).comp hlim
  simpa only [y, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using ht
theorem continuous_int {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [ProperSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} (hs : Bornology.IsBounded s) {f : X → ℝ}
    (hf : Continuous f) : IntegrableOn f s μ :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
theorem continuous_prod_int {X Y : Type*} [MeasurableSpace X] [MetricSpace X]
    [ProperSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [MetricSpace Y]
    [ProperSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {s : Set X} {t : Set Y} (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    {f : X × Y → ℝ} (hf : Continuous f) :
    Integrable f ((μ.restrict s).prod (ν.restrict t)) := by
  rw [Measure.prod_restrict]
  exact continuous_int (hs.prod ht) hf
theorem tangent_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : μ s < ∞) {f : X → ℝ} (hf : IntegrableOn f s μ)
    (hf2 : IntegrableOn (fun x => f x ^ 2) s μ) (a : ℝ) :
    2 * a * (∫ x in s, f x ∂μ) - μ.real s * a ^ 2 ≤ ∫ x in s, f x ^ 2 ∂μ := by
  have ha : IntegrableOn (fun _ => a ^ 2) s μ := integrableOn_const hs.ne
  have h : (∫ x in s, 2*a*f x - a^2 ∂μ) ≤ ∫ x in s, f x ^ 2 ∂μ := by
    apply integral_mono ((hf.const_mul (2*a)).sub ha) hf2
    intro x
    dsimp
    nlinarith [sq_nonneg (f x - a)]
  rwa [integral_sub (hf.const_mul (2*a)) ha, integral_const_mul,
    setIntegral_const, smul_eq_mul] at h
theorem sq_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : μ s < ∞) (hp : 0 < μ.real s) {f : X → ℝ} (hf : IntegrableOn f s μ)
    (hf2 : IntegrableOn (fun x => f x ^ 2) s μ) :
    (∫ x in s, f x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ := by
  have h := tangent_integral hs hf hf2 ((∫ x in s, f x ∂μ) / μ.real s)
  field_simp at h
  linarith
theorem integral_translate (s : Set (E (N+1))) (y : E (N+1)) (f : E (N+1) → ℝ) :
    (∫ x in s, f (x + y)) = ∫ x in (fun z => z + y) '' s, f x :=
  ((measurePreserving_add_right volume y).setIntegral_image_emb
    (MeasurableEquiv.addRight y).measurableEmbedding f s).symm
theorem integral_translate_left (s : Set (E (N+1))) (x : E (N+1)) (f : E (N+1) → ℝ) :
    (∫ y in s, f (x + y)) = ∫ y in (fun z => x + z) '' s, f y :=
  ((measurePreserving_add_left volume x).setIntegral_image_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f s).symm
def grad (f : E (N+1) → ℝ) (x : E (N+1)) (i : Fin (N+1)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
def energy (g : E (N+1) → Fin (N+1) → ℝ) (x : E (N+1)) : ℝ :=
  ∑ i, g x i ^ 2
def dirichlet (Ω : Set (E (N+1))) (g : E (N+1) → Fin (N+1) → ℝ) : ℝ :=
  ∫ x in Ω, energy g x
theorem energy_nonneg (g : E (N+1) → Fin (N+1) → ℝ) (x : E (N+1)) :
    0 ≤ energy g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem dirichlet_nonneg (Ω : Set (E (N+1))) (g : E (N+1) → Fin (N+1) → ℝ) :
    0 ≤ dirichlet Ω g :=
  integral_nonneg (fun x => energy_nonneg g x)
theorem continuous_grad {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin (N+1)) :
    Continuous (fun x => grad f x i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
theorem continuous_energy {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (energy (grad f)) :=
  continuous_finsetSum _ (fun i _ => (continuous_grad hf i).pow 2)
theorem directional_le {f : E (N+1) → ℝ} (x w : E (N+1)) :
    fderiv ℝ f x w ^ 2 ≤ ‖w‖ ^ 2 * energy (grad f) x := by
  have h : (∑ i, w i * grad f x i) = fderiv ℝ f x w := by
    have h' := congrArg (fderiv ℝ f x) ((EuclideanSpace.basisFun (Fin (N+1)) ℝ).sum_repr w)
    simpa only [map_sum, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      map_smul, smul_eq_mul, grad] using h'
  rw [← h, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i) (grad f x)
theorem segment_sq {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) (x w : E (N+1)) :
    (f x - f (x+w)) ^ 2 ≤ ‖w‖ ^ 2 * ∫ t in Icc (0:ℝ) 1, energy (grad f) (x + t • w) := by
  let D (t : ℝ) := fderiv ℝ f (x + t • w) w
  have ht : Continuous (fun t : ℝ => x + t • w) := by fun_prop
  have hc : Continuous D := ((hf.continuous_fderiv one_ne_zero).comp ht).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (x + u • w)) (D t) t := by
    have h : HasDerivAt (fun u : ℝ => x + u • w) w t := by
      simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
    exact ((hf.differentiable one_ne_zero) (x + t • w)).hasFDerivAt.comp_hasDerivAt t h
  have hid : (∫ t in Icc (0:ℝ) 1, D t) = f (x+w) - f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable (μ := volume) 0 1)
  have hvol : volume.real (Icc (0:ℝ) 1) = 1 := by simp
  have hb := isBounded_Icc (0:ℝ) 1
  have hj := sq_integral_le hb.measure_lt_top (hvol.symm ▸ zero_lt_one)
    (continuous_int hb hc) (continuous_int hb (hc.pow 2))
  rw [hvol, one_mul, hid, sub_sq_comm] at hj
  refine hj.trans ?_
  rw [← integral_const_mul]
  apply integral_mono (continuous_int hb (hc.pow 2))
    (continuous_int hb (continuous_const.mul ((continuous_energy hf).comp ht)))
  exact fun t => directional_le (x + t • w) w
theorem translation_sq {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hΩ : Bornology.IsBounded Ω) {U : Set (E (N+1))} (hU : U ⊆ Ω) {w : E (N+1)}
    (h : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, x + t • w ∈ Ω) :
    (∫ x in U, (f x - f (x+w)) ^ 2) ≤ ‖w‖ ^ 2 * dirichlet Ω (grad f) := by
  let J := Icc (0:ℝ) 1
  let F (x : E (N+1)) (t : ℝ) := energy (grad f) (x + t • w)
  have hb := hΩ.subset hU
  have hJ : Bornology.IsBounded J := isBounded_Icc _ _
  have hF : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict J)) :=
    continuous_prod_int hb hJ ((continuous_energy hf).comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))
  have hi : (∫ x in U, (f x - f (x+w)) ^ 2) ≤
      ∫ x in U, ‖w‖ ^ 2 * ∫ t in J, F x t :=
    integral_mono (continuous_int hb ((hf.continuous.sub
      (hf.continuous.comp (continuous_id.add continuous_const))).pow 2))
      (hF.integral_prod_left.const_mul _) (fun x => segment_sq hf x w)
  rw [integral_const_mul, integral_integral_swap hF] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hvol : volume.real J = 1 := by simp [J]
  calc
    (∫ t in J, ∫ x in U, F x t) ≤ ∫ _t in J, dirichlet Ω (grad f) := by
      apply setIntegral_mono_on hF.integral_prod_right
        (integrableOn_const hJ.measure_lt_top.ne) measurableSet_Icc
      intro t ht
      dsimp only [Function.uncurry, F, dirichlet]
      rw [integral_translate]
      apply setIntegral_mono_set (continuous_int hΩ (continuous_energy hf))
        (Eventually.of_forall (energy_nonneg _))
      exact Eventually.of_forall fun _ ⟨x,hx,heq⟩ => heq ▸ h x hx t ht
    _ = dirichlet Ω (grad f) := by rw [setIntegral_const, hvol, one_smul]
def ballVol (N : ℕ) (r : ℝ) : ℝ :=
  r^(N+1) * volume.real (ball (0 : E (N+1)) 1)
theorem ballVol_eq (x : E (N+1)) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = ballVol N r := by
  rw [measureReal_def, Measure.addHaar_closedBall _ _ hr.le, ENNReal.toReal_mul,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  rfl
theorem unitVol_pos (N : ℕ) : 0 < volume.real (ball (0 : E (N+1)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' isBounded_ball.measure_lt_top.ne
theorem ballVol_pos (N : ℕ) {r : ℝ} (hr : 0 < r) : 0 < ballVol N r :=
  mul_pos (pow_pos hr _) (unitVol_pos N)
def probe (v : E (N+1)) (r : ℝ) (f : E (N+1) → ℝ) (x : E (N+1)) : ℝ :=
  ∫ w in closedBall (r • v) r, f (x + w)
theorem continuous_probe (v : E (N+1)) (r : ℝ) {f : E (N+1) → ℝ}
    (hf : Continuous f) : Continuous (probe v r f) :=
  continuous_parametric_integral_of_continuous
    (f := fun x w => f (x + w)) (hf.comp (continuous_fst.add continuous_snd))
    (isCompact_closedBall _ _)
theorem move_image {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R) {x : E (N+1)} (hx : x ∈ U) :
    (fun z => x + z) '' closedBall (r • v) r ⊆ Ω := by
  rintro _ ⟨z, hz, rfl⟩
  simpa using hm r hr hr' x hx z hz 1 (right_mem_Icc.mpr zero_le_one)
theorem abs_probe_le {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R)
    {f : E (N+1) → ℝ} (hf : Continuous f) {x : E (N+1)} (hx : x ∈ U) :
    |probe v r f x| ≤ ∫ y in Ω, |f y| := by
  rw [probe, integral_translate_left]
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_set (continuous_int hΩ hf.abs)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall
      (fun _ h => move_image hm hr hr' hx h))
theorem chart_estimate {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hU : U ⊆ Ω)
    (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R)
    {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ballVol N r * (∫ x in U, f x ^ 2) ≤
      ballVol N r * (r * (‖v‖ + 1)) ^ 2 * dirichlet Ω (grad f) +
      2 * ∫ x in U, f x * probe v r f x := by
  let B := closedBall (r • v) r
  let F (x w : E (N+1)) := (f x - f (x+w)) ^ 2
  have hb := hΩ.subset hU
  have hB : Bornology.IsBounded B := isBounded_closedBall
  have hvol : volume.real B = ballVol N r := ballVol_eq _ hr
  have hF : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict B)) :=
    continuous_prod_int hb hB (((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp (continuous_fst.add continuous_snd))).pow 2)
  have hpt (x : E (N+1)) :
      ballVol N r * f x ^ 2 - 2 * (f x * probe v r f x) ≤ ∫ w in B, F x w := by
    have h1 : IntegrableOn (fun _ => (f x) ^ 2) B volume := integrableOn_const hB.measure_lt_top.ne
    have h2 : IntegrableOn (fun w => f (x+w)) B volume :=
      continuous_int hB (hf.continuous.comp (continuous_const.add continuous_id))
    have h3 : IntegrableOn (F x) B volume := continuous_int hB
      ((continuous_const.sub (hf.continuous.comp (continuous_const.add continuous_id))).pow 2)
    have h : (∫ w in B, f x ^ 2 - 2 * f x * f (x+w)) ≤ ∫ w in B, F x w := by
      apply integral_mono (h1.sub (h2.const_mul _)) h3
      intro w
      dsimp [F]
      nlinarith [sq_nonneg (f (x+w))]
    rw [integral_sub h1 (h2.const_mul _), setIntegral_const, smul_eq_mul, hvol,
      integral_const_mul, mul_assoc] at h
    exact h
  have h1 : IntegrableOn (fun x => f x ^ 2) U volume := continuous_int hb (hf.continuous.pow 2)
  have h2 : IntegrableOn (fun x => f x * probe v r f x) U volume :=
    continuous_int hb (hf.continuous.mul (continuous_probe v r hf.continuous))
  have hmain : ballVol N r * (∫ x in U, f x ^ 2) - 2 * (∫ x in U, f x * probe v r f x) ≤
      ∫ w in B, ∫ x in U, F x w := by
    rw [← integral_integral_swap hF, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h1.const_mul _) (h2.const_mul _)]
    exact integral_mono ((h1.const_mul _).sub (h2.const_mul _)) hF.integral_prod_left hpt
  apply sub_le_iff_le_add.mp
  refine hmain.trans ?_
  calc
    (∫ w in B, ∫ x in U, F x w) ≤ ∫ _w in B, (r * (‖v‖ + 1)) ^ 2 * dirichlet Ω (grad f) := by
      apply setIntegral_mono_on hF.integral_prod_right
        (integrableOn_const hB.measure_lt_top.ne) measurableSet_closedBall
      intro w hw
      refine (translation_sq hf hΩ hU (w := w) (fun x hx => hm r hr hr' x hx w hw)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (move_length hr hw) _)
        (dirichlet_nonneg _ _)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol, mul_assoc]
theorem ConeCover.integral_le (C : ConeCover Ω) (hΩ : IsBoundedLipschitzDomain Ω)
    {f : E (N+1) → ℝ} (hf : Continuous f) (h : ∀ x, 0 ≤ f x) :
    (∫ x in Ω, f x) ≤ ∑ i ∈ C.charts, ∫ x in C.U i, f x := by
  have hI (i) (_ : i ∈ C.charts) : Integrable ((C.U i).indicator f) volume :=
    (continuous_int (hΩ.2.2.1.subset (C.sub i)) hf).integrable_indicator (C.isOpen i).measurableSet
  have hI' := (continuous_int (μ := volume) hΩ.2.2.1 hf).integrable_indicator hΩ.1.measurableSet
  rw [← integral_indicator hΩ.1.measurableSet]
  have hid i : (∫ x, (C.U i).indicator f x) = ∫ x in C.U i, f x :=
    integral_indicator (C.isOpen i).measurableSet
  simp_rw [← hid]
  rw [← integral_finsetSum _ hI]
  apply integral_mono hI' (integrable_finsetSum _ hI)
  intro x
  have hnn (i) (_ : i ∈ C.charts) : 0 ≤ (C.U i).indicator f x := indicator_nonneg (fun y _ => h y) x
  by_cases hx : x ∈ Ω
  · obtain ⟨i, hi, hxi⟩ := C.covers x hx
    rw [indicator_of_mem hx, ← indicator_of_mem hxi f]
    exact Finset.single_le_sum hnn hi
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hnn
def ConeCover.cost (C : ConeCover Ω) : ℝ :=
  ∑ i ∈ C.charts, (‖C.v i‖ + 1) ^ 2
theorem ConeCover.cost_nonneg (C : ConeCover Ω) : 0 ≤ C.cost :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
def ConeCover.residual (C : ConeCover Ω) (r : ℝ) (f : E (N+1) → ℝ) : ℝ :=
  ∑ i ∈ C.charts, ∫ x in C.U i, probe (C.v i) r f x ^ 2
theorem chart_L2 {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hU : U ⊆ Ω)
    (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R)
    {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ballVol N r ^ 2 * (∫ x in U, f x ^ 2) ≤
      2 * ballVol N r ^ 2 * r ^ 2 * dirichlet Ω (grad f) * (‖v‖ + 1) ^ 2 +
      4 * ∫ x in U, probe v r f x ^ 2 := by
  have hp := ballVol_pos N hr
  have hi := hΩ.subset hU
  have hpc := continuous_probe v r hf.continuous
  have h1 : IntegrableOn (fun x => f x ^ 2) U volume := continuous_int hi (hf.continuous.pow 2)
  have h2 : IntegrableOn (fun x => probe v r f x ^ 2) U volume := continuous_int hi (hpc.pow 2)
  have h3 : IntegrableOn (fun x => f x * probe v r f x) U volume :=
    continuous_int hi (hf.continuous.mul hpc)
  have ha : 4 * ballVol N r * (∫ x in U, f x * probe v r f x) ≤
      ballVol N r ^ 2 * (∫ x in U, f x ^ 2) + 4 * ∫ x in U, probe v r f x ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul _) (h2.const_mul _)]
    apply integral_mono (h3.const_mul _) ((h1.const_mul _).add (h2.const_mul _))
    intro x
    dsimp
    nlinarith [sq_nonneg (ballVol N r * f x - 2 * probe v r f x)]
  have hb := mul_le_mul_of_nonneg_left (chart_estimate hΩ hU hm hr hr' hf) hp.le
  linarith only [ha, hb]
theorem ConeCover.L2 (C : ConeCover Ω) (hΩ : IsBoundedLipschitzDomain Ω)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ C.R) {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ballVol N r ^ 2 * (∫ x in Ω, f x ^ 2) ≤
      2 * ballVol N r ^ 2 * r ^ 2 * dirichlet Ω (grad f) * C.cost +
      4 * C.residual r f := by
  refine (mul_le_mul_of_nonneg_left (C.integral_le hΩ (hf.continuous.pow 2)
    (fun _ => sq_nonneg _)) (sq_nonneg _)).trans ?_
  unfold ConeCover.cost ConeCover.residual
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    chart_L2 hΩ.2.2.1 (C.sub i) (C.moves i hi) hr hr' hf)
section WeakSets
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem norm_sq_toLp {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx, sq]
theorem weak_set_subseq [IsFiniteMeasure μ] (f : ℕ → X → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (M : ℝ) (hM : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ A : Set X, MeasurableSet A →
      ∃ a : ℝ, Tendsto (fun i => ∫ x in A, f (σ i) x ∂μ) atTop (𝓝 a) := by
  let F (i : ℕ) := (hf i).toLp (f i)
  have hF (i) : ‖F i‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_toLp]
    exact hM i
  obtain ⟨σ, u, hσ, _, hl⟩ := weak_subseq F _ hF
  refine ⟨σ, hσ, ?_⟩
  intro A hA
  have hg : MemLp (A.indicator (fun _ => (1:ℝ))) 2 μ :=
    memLp_indicator_const 2 hA 1 (.inr (measure_lt_top μ A).ne)
  let g := hg.toLp _
  refine ⟨⟪u, g⟫, (hl g).congr' (Eventually.of_forall ?_)⟩
  intro j
  dsimp only
  rw [L2.inner_def, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [(hf (σ j)).coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  dsimp only [F, g]
  rw [Real.inner_apply, hx, hx']
  by_cases hxA : x ∈ A <;> simp [hxA]
end WeakSets
def WeakOnSets (Ω : Set (E (N+1))) (f : ℕ → E (N+1) → ℝ) : Prop :=
  ∀ A : Set (E (N+1)), MeasurableSet A → A ⊆ Ω →
    ∃ a : ℝ, Tendsto (fun i => ∫ x in A, f i x) atTop (𝓝 a)
theorem exists_weakOnSets (hΩ : Bornology.IsBounded Ω)
    (f : ℕ → E (N+1) → ℝ) (hf : ∀ i, Continuous (f i))
    (M : ℝ) (hM : ∀ i, (∫ x in Ω, f i x ^ 2) ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ WeakOnSets Ω (f ∘ σ) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  have hp i : MemLp (f i) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).mpr (continuous_int hΩ ((hf i).pow 2))
  obtain ⟨σ, hσ, hlim⟩ := weak_set_subseq f hp M hM
  refine ⟨σ, hσ, ?_⟩
  intro A hA hA'
  simpa only [Measure.restrict_restrict hA, inter_eq_left.mpr hA', Function.comp_apply] using
    hlim A hA
theorem l1_bound (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : (∫ x in Ω, f x ^ 2) ≤ M) :
    (∫ x in Ω, |f x|) ≤ M + volume.real Ω := by
  have h1 : IntegrableOn (fun x => f x ^ 2) Ω volume := continuous_int hΩ (hf.pow 2)
  have h2 : IntegrableOn (fun _ => (1:ℝ)) Ω volume := integrableOn_const hΩ.measure_lt_top.ne
  calc
    _ ≤ ∫ x in Ω, f x ^ 2 + 1 := by
      apply integral_mono (continuous_int hΩ hf.abs) (h1.add h2)
      intro x
      dsimp
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + 1)], by nlinarith [sq_nonneg (f x - 1)]⟩
    _ ≤ _ := by rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, mul_one]; gcongr
theorem tendsto_probe_zero {f : ℕ → E (N+1) → ℝ} (hf : ∀ i, Continuous (f i))
    (hweak : WeakOnSets Ω f) {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R) {x : E (N+1)} (hx : x ∈ U) :
    Tendsto (fun p : ℕ × ℕ => probe v r (f p.1 - f p.2) x) atTop (𝓝 0) := by
  let B := closedBall (r • v) r
  let A := (fun z => x + z) '' B
  have hA : MeasurableSet A :=
    (MeasurableEquiv.addLeft x).measurableSet_image.mpr measurableSet_closedBall
  have hsub : A ⊆ Ω := move_image hm hr hr' hx
  obtain ⟨a, ha⟩ := hweak A hA hsub
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun i => eventually_atTop.2 ⟨(i,i), fun _ hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun i => eventually_atTop.2 ⟨(i,i), fun _ hp => hp.2⟩
  have hb : Bornology.IsBounded A := by
    exact ((isCompact_closedBall (r • v) r).image
      (continuous_const.add continuous_id)).isBounded
  have ht := (ha.comp hfst).sub (ha.comp hsnd)
  rw [sub_self] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro p
  dsimp only [Function.comp_apply]
  rw [probe, integral_translate_left]
  exact (integral_sub (continuous_int hb (hf p.1)) (continuous_int hb (hf p.2))).symm
theorem integral_sq_sub_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x)^2 ∂μ) ≤ 2 * (∫ x, f x ^ 2 ∂μ) + 2 * ∫ x, g x ^ 2 ∂μ := by
  have h1 := (memLp_two_iff_integrable_sq hf.1).mp hf
  have h2 := (memLp_two_iff_integrable_sq hg.1).mp hg
  have h3 := (memLp_two_iff_integrable_sq (hf.sub hg).1).mp (hf.sub hg)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]
  apply integral_mono h3 ((h1.const_mul _).add (h2.const_mul _))
  intro x
  dsimp
  nlinarith [sq_nonneg (f x + g x)]
theorem memLp_two (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (continuous_int hΩ (hf.pow 2))
theorem diff_bound (hΩ : Bornology.IsBounded Ω) {f : ℕ → E (N+1) → ℝ}
    (hf : ∀ i, Continuous (f i)) {M : ℝ} (hM : ∀ i, (∫ x in Ω, f i x ^ 2) ≤ M)
    (i j : ℕ) : (∫ x in Ω, ((f i - f j) x) ^ 2) ≤ 4 * M := by
  refine (integral_sq_sub_bound (memLp_two hΩ (hf i)) (memLp_two hΩ (hf j))).trans ?_
  linarith [hM i, hM j]
theorem ConeCover.residual_tendsto (C : ConeCover Ω) (hΩ : Bornology.IsBounded Ω)
    {f : ℕ → E (N+1) → ℝ} (hf : ∀ i, Continuous (f i))
    {M : ℝ} (hM : ∀ i, (∫ x in Ω, f i x ^ 2) ≤ M) (hweak : WeakOnSets Ω f)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ C.R) :
    Tendsto (fun p : ℕ × ℕ => C.residual r (f p.1 - f p.2)) atTop (𝓝 0) := by
  let F (i : closure Ω) (p : ℕ × ℕ) (x : E (N+1)) :=
    probe (C.v i) r (f p.1 - f p.2) x ^ 2
  have hF (i) (hi : i ∈ C.charts) :
      Tendsto (fun p => ∫ x in C.U i, F i p x) atTop (𝓝 0) := by
    have hb := hΩ.subset (C.sub i)
    have hm := C.moves i hi
    let b := 4*M + volume.real Ω
    have hcont (p : ℕ × ℕ) : Continuous (F i p) :=
      (continuous_probe _ _ ((hf p.1).sub (hf p.2))).pow 2
    have hbound (p) : ∀ᵐ x ∂volume.restrict (C.U i), ‖F i p x‖ ≤ b ^ 2 := by
      filter_upwards [ae_restrict_mem (C.isOpen i).measurableSet] with x hx
      have ha := (abs_probe_le hΩ hm hr hr' ((hf p.1).sub (hf p.2)) hx).trans
        (l1_bound hΩ ((hf p.1).sub (hf p.2)) (diff_bound hΩ hf hM p.1 p.2))
      unfold F
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hlim : ∀ᵐ x ∂volume.restrict (C.U i), Tendsto (fun p => F i p x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (C.isOpen i).measurableSet] with x hx
      simpa only [F, zero_pow (by decide : 2 ≠ 0)] using
        (tendsto_probe_zero hf hweak hm hr hr' hx).pow 2
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (C.U i)) (F := F i) (f := fun _ => (0:ℝ)) (fun _ => b ^ 2)
      (Eventually.of_forall (fun p => (hcont p).aestronglyMeasurable))
      (Eventually.of_forall hbound) (integrableOn_const hb.measure_lt_top.ne) hlim
  simpa only [Finset.sum_const_zero, ConeCover.residual, F] using
    (tendsto_finsetSum (a := fun _ => (0:ℝ)) C.charts hF)
theorem dirichlet_sub_bound (hΩ : Bornology.IsBounded Ω) {f : ℕ → E (N+1) → ℝ}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ}
    (hD : ∀ j i, (∫ x in Ω, grad (f j) x i ^ 2) ≤ M) (j k : ℕ) :
    dirichlet Ω (grad (f j - f k)) ≤ (N+1:ℝ) * (4*M) := by
  unfold dirichlet energy
  rw [integral_finsetSum (f := fun i x => grad (f j - f k) x i ^ 2) Finset.univ
    (fun i _ => continuous_int hΩ
    ((continuous_grad ((hf j).sub (hf k)) i).pow 2))]
  have ha (i : Fin (N+1)) (x : E (N+1)) :
      grad (f j - f k) x i = grad (f j) x i - grad (f k) x i := by
    unfold grad
    rw [fderiv_sub ((hf j).differentiable one_ne_zero x) ((hf k).differentiable one_ne_zero x)]
    rfl
  simp_rw [ha]
  calc
    _ ≤ ∑ _i : Fin (N+1), (4*M) := by
      apply Finset.sum_le_sum
      intro i _
      exact diff_bound (f := fun j x => grad (f j) x i) hΩ (fun j => continuous_grad (hf j) i) (fun j => hD j i) j k
    _ = _ := by simp
theorem cauchy_of_weakOnSets (hΩ : IsBoundedLipschitzDomain Ω)
    (f : ℕ → E (N+1) → ℝ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (M : ℝ)
    (hL : ∀ j, (∫ x in Ω, f j x ^ 2) ≤ M)
    (hD : ∀ j i, (∫ x in Ω, grad (f j) x i ^ 2) ≤ M)
    (hw : WeakOnSets Ω f) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      (∫ x in Ω, (f i x - f j x) ^ 2) < ε := by
  intro ε hε
  obtain ⟨C⟩ := exists_cover hΩ
  let B := (N+1:ℝ) * (4*M)
  have hc : Continuous (fun r : ℝ => 2 * r ^ 2 * B * C.cost) := by fun_prop
  have ht : Tendsto (fun r : ℝ => 2 * r ^ 2 * B * C.cost) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨r, ⟨hr, hr'⟩, hsmall⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 C.R from
    Ioo_mem_nhdsGT C.pos).and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hv := ballVol_pos N hr
  have hV : 0 < ballVol N r ^ 2 := sq_pos_of_pos hv
  have hres := C.residual_tendsto hΩ.2.2.1 (fun i => (hf i).continuous) hL hw hr hr'.le
  have hlim := hres.eventually (gt_mem_nhds (show 0 < ballVol N r ^ 2 * ε / 8 by positivity))
  obtain ⟨p, hp⟩ := eventually_atTop.mp hlim
  refine ⟨max p.1 p.2, ?_⟩
  intro i hi j hj
  have hprobe : C.residual r (f i - f j) < ballVol N r ^ 2 * ε / 8 :=
    hp (i,j) ⟨le_trans (le_max_left _ _) hi, le_trans (le_max_right _ _) hj⟩
  have hcost : 2 * r ^ 2 * dirichlet Ω (grad (f i - f j)) * C.cost < ε / 2 := by
    refine lt_of_le_of_lt ?_ hsmall
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dirichlet_sub_bound hΩ.2.2.1 hf hD i j) (by positivity))
      C.cost_nonneg
  have hmain := C.L2 (f := f i - f j) hΩ hr hr'.le ((hf i).sub (hf j))
  apply lt_of_mul_lt_mul_left _ hV.le
  exact lt_of_le_of_lt hmain (by linarith only [hprobe, mul_lt_mul_of_pos_left hcost hV])
theorem rellich (hΩ : IsBoundedLipschitzDomain Ω) (f : ℕ → E (N+1) → ℝ)
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (M : ℝ)
    (hL : ∀ j, (∫ x in Ω, f j x ^ 2) ≤ M)
    (hD : ∀ j i, (∫ x in Ω, (fderiv ℝ (f j) x (EuclideanSpace.single i 1)) ^ 2) ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      (∫ x in Ω, (f (σ i) x - f (σ j) x) ^ 2) < ε := by
  obtain ⟨σ, hσ, hw⟩ := exists_weakOnSets hΩ.2.2.1 f (fun i => (hf i).continuous) M hL
  exact ⟨σ, hσ, cauchy_of_weakOnSets hΩ (f ∘ σ) (fun i => hf (σ i)) M
    (fun i => hL (σ i)) (fun i => hD (σ i)) hw⟩
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem chart_mass {U : Set (E (N+1))} {v : E (N+1)} {R r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hU : U ⊆ Ω) (ho : IsOpen U)
    (hm : AdmitsMoves Ω U v R) (hr : 0 < r) (hr' : r ≤ R)
    {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ballVol N r * (∫ x in U, f x ^ 2) ≤
      ballVol N r * r ^ 2 * dirichlet Ω (grad f) * (‖v‖ + 1) ^ 2 +
      2 * (∫ y in Ω, |f y|) ^ 2 := by
  have hb := hΩ.subset hU
  let m := ∫ y in Ω, |f y|
  have hpc := continuous_probe v r hf.continuous
  have hsub : (∫ x in U, |f x|) ≤ m :=
    setIntegral_mono_set (continuous_int hΩ hf.continuous.abs)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => @hU _)
  have ha : (∫ x in U, f x * probe v r f x) ≤ m ^ 2 := by
    calc
      _ ≤ ∫ x in U, |f x| * m := by
        apply setIntegral_mono_on (continuous_int hb (hf.continuous.mul hpc))
          (continuous_int hb (hf.continuous.abs.mul continuous_const)) ho.measurableSet
        intro x hx
        apply (le_abs_self _).trans
        dsimp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_probe_le hΩ hm hr hr' hf.continuous hx) (abs_nonneg _)
      _ ≤ m ^ 2 := by
        rw [integral_mul_const, sq]
        exact mul_le_mul_of_nonneg_right hsub (integral_nonneg (fun _ => abs_nonneg _))
  refine (chart_estimate hΩ hU hm hr hr' hf).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)))
  exact le_of_eq (by ring)
theorem ConeCover.mass (C : ConeCover Ω) (hΩ : IsBoundedLipschitzDomain Ω)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ C.R) {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    ballVol N r * (∫ x in Ω, f x ^ 2) ≤
      ballVol N r * r ^ 2 * dirichlet Ω (grad f) * C.cost +
      (C.charts.card:ℝ) * (2 * (∫ y in Ω, |f y|) ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (C.integral_le hΩ (hf.continuous.pow 2)
    (fun _ => sq_nonneg _)) (ballVol_pos N hr).le).trans ?_
  unfold ConeCover.cost
  rw [Finset.mul_sum, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    chart_mass hΩ.2.2.1 (C.sub i) (C.isOpen i) (C.moves i hi) hr hr' hf)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem scale_estimate (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ R A B : ℝ, 0 < R ∧ 0 ≤ A ∧ 0 < B ∧
      ∀ (f : E (N+1) → ℝ), ContDiff ℝ 1 f → ∀ r : ℝ, 0 < r → r ≤ R →
        r ^ (N+1) * (∫ x in Ω, f x ^ 2) ≤
          r ^ (N+1) * r ^ 2 * dirichlet Ω (grad f) * A + B * (∫ x in Ω, |f x|) ^ 2 := by
  obtain ⟨C⟩ := exists_cover hΩ
  let V := volume.real (ball (0 : E (N+1)) 1)
  have hV : 0 < V := unitVol_pos N
  refine ⟨C.R, C.cost, (2*C.charts.card+1)/V, C.pos, C.cost_nonneg, by positivity, ?_⟩
  intro f hf r hr hr'
  apply le_of_mul_le_mul_left _ hV
  have h := C.mass hΩ hr hr' hf
  unfold ballVol at h
  change r ^ (N+1) * V * _ ≤ r ^ (N+1) * V * _ * _ * _ + _ at h
  field_simp
  linarith only [h, sq_nonneg (∫ x in Ω, |f x|)]
theorem nash_algebra {n : ℕ} (hn : 0 < n) {R A B : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y D m : ℝ, 0 ≤ Y → 0 ≤ D → 0 ≤ m →
      (∀ r : ℝ, 0 < r → r ≤ R → r ^ n * Y ≤ r ^ n * r ^ 2 * D * A + B * m ^ 2) →
      Y ^ (1 + 2 / (n:ℝ)) ≤ K * (D + Y) * m ^ (4 / (n:ℝ)) := by
  have hc : Continuous (fun s : ℝ => s ^ 2 * A) := by fun_prop
  have ht : Tendsto (fun s : ℝ => s ^ 2 * A) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨a, ⟨ha, ha'⟩, has⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 R from
    Ioo_mem_nhdsGT hR).and (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)))).exists
  have hn' : (0 : ℝ) < n := by positivity
  refine ⟨(2*B) ^ (2/(n:ℝ)) / a ^ 2, by positivity, ?_⟩
  intro Y D m hY hD hm h
  by_cases hY' : Y = 0
  · rw [hY', Real.zero_rpow (by positivity : (1 + 2 / (n:ℝ)) ≠ 0)]
    positivity
  have hYp := lt_of_le_of_ne hY (Ne.symm hY')
  let r := a * Real.sqrt (Y / (D+Y))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := by
    apply le_trans _ ha'.le
    apply mul_le_of_le_one_right ha.le
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hr2 : r ^ 2 * (D+Y) = a ^ 2 * Y := by
    unfold r
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hsmall : r ^ 2 * D * A ≤ Y / 2 := by
    calc
      _ ≤ r ^ 2 * (D + Y) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hA
      _ ≤ Y / 2 := by
        rw [hr2]
        linarith only [mul_le_mul_of_nonneg_right has.le hY]
  have hpow : r ^ n * Y ≤ 2 * B * m ^ 2 := by
    linarith only [h r hr hr', mul_le_mul_of_nonneg_left hsmall (pow_pos hr n).le]
  have hp := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 2/(n:ℝ))
  have h1 : (r ^ n) ^ (2/(n:ℝ)) = r ^ 2 := by
    rw [← Real.rpow_natCast_mul hr.le, mul_div_cancel₀ _ hn'.ne', Real.rpow_two]
  have h2 : (m ^ 2) ^ (2/(n:ℝ)) = m ^ (4/(n:ℝ)) := by
    rw [← Real.rpow_natCast_mul hm, show (↑(2:ℕ):ℝ) * (2/(n:ℝ)) = 4/(n:ℝ) by push_cast; ring]
  rw [Real.mul_rpow (by positivity) hY, Real.mul_rpow (by positivity) (sq_nonneg m),
    h1, h2] at hp
  rw [Real.rpow_add hYp, Real.rpow_one]
  calc
    _ = r ^ 2 * Y ^ (2/(n:ℝ)) * ((D+Y)/a ^ 2) := by
      field_simp
      linarith only [hr2]
    _ ≤ ((2*B) ^ (2/(n:ℝ)) * m ^ (4/(n:ℝ))) * ((D+Y)/a ^ 2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring
theorem nash_smooth (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : E (N+1) → ℝ, ContDiff ℝ 1 f →
      (∫ x in Ω, f x ^ 2) ^ (1 + 2 / (N+1:ℝ)) ≤
        K * (dirichlet Ω (grad f) + (∫ x in Ω, f x ^ 2)) * (∫ x in Ω, |f x|) ^ (4 / (N+1:ℝ)) := by
  obtain ⟨R,A,B,hR,hA,hB,h⟩ := scale_estimate hΩ
  obtain ⟨K,hK,h'⟩ := nash_algebra (Nat.succ_pos N) hR hA hB
  refine ⟨K, hK, ?_⟩
  intro f hf
  simpa only [Nat.cast_succ] using
    h' _ _ _ (integral_nonneg (fun _ => sq_nonneg _))
      (dirichlet_nonneg _ _) (integral_nonneg (fun _ => abs_nonneg _)) (h f hf)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def InGraph (Ω : Set (E (N+1))) (f : E (N+1) → ℝ)
    (g : E (N+1) → Fin (N+1) → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧
  (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  ∃ φ : ℕ → E (N+1) → ℝ, (∀ j, ContDiff ℝ 1 (φ j)) ∧
    Tendsto (fun j => ∫ x in Ω, (φ j x - f x)^2) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => ∫ x in Ω, (grad (φ j) x i - g x i)^2) atTop (𝓝 0)
theorem smooth_inGraph (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    InGraph Ω f (grad f) :=
  ⟨memLp_two hΩ hf.continuous, fun i => memLp_two hΩ (continuous_grad hf i),
    fun _ => f, fun _ => hf, by simp, by simp⟩
section L2
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
theorem tendsto_toLp (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' (Eventually.of_forall ?_)
  intro j
  change Real.sqrt (∫ x, ((f j - g) x)^2 ∂μ) = ‖(hf j).toLp (f j) - hg.toLp g‖
  rw [← norm_sq_toLp ((hf j).sub hg), MemLp.toLp_sub, Real.sqrt_sq (norm_nonneg _)]
theorem tendsto_sq_int (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x ^2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  simpa only [norm_sq_toLp] using (tendsto_toLp hf hg h).norm.pow 2
theorem exists_ae_subseq (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => f (σ j) x) atTop (𝓝 (g x)) := by
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp (tendsto_toLp hf hg h)).exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hg.coeFn_toLp, ae_all_iff.mpr (fun j => (hf j).coeFn_toLp), hs] with x hx hy hz
  simpa only [hx, hy] using hz
theorem tendsto_abs_int {s : Set X} (hs : μ s < ∞)
    (hf : ∀ j, MemLp (f j) 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s))
    (h : Tendsto (fun j => ∫ x in s, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in s, |f j x| ∂μ) atTop (𝓝 (∫ x in s, |g x| ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  by_cases hz : μ s = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  have hp : 0 < μ.real s := ENNReal.toReal_pos hz hs.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (h.const_mul (μ.real s)).sqrt
  rw [mul_zero, Real.sqrt_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) ?_
  intro j
  have hi := (hf j).integrable (by norm_num)
  have hi' := hg.integrable (by norm_num)
  dsimp only
  rw [Real.norm_eq_abs, ← integral_sub hi.abs hi'.abs]
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono (hi.abs.sub hi'.abs).abs (hi.sub hi').abs
    (fun x => abs_abs_sub_abs_le (f j x) (g x)))
  apply Real.le_sqrt_of_sq_le
  have ht := sq_integral_le hs hp (hi.sub hi').abs (((hf j).sub hg).abs.integrable_sq)
  simpa only [Pi.sub_apply, Pi.abs_apply, sq_abs] using ht
end L2
theorem dirichlet_eq {g : E (N+1) → Fin (N+1) → ℝ}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) :
    dirichlet Ω g = ∑ i, ∫ x in Ω, g x i ^ 2 :=
  integral_finsetSum Finset.univ (fun i _ => (hg i).integrable_sq)
theorem tendsto_dirichlet (hΩ : Bornology.IsBounded Ω)
    {f : ℕ → E (N+1) → ℝ} {g : E (N+1) → Fin (N+1) → ℝ}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω))
    (h : ∀ i, Tendsto (fun j => ∫ x in Ω, (grad (f j) x i - g x i)^2) atTop (𝓝 0)) :
    Tendsto (fun j => dirichlet Ω (grad (f j))) atTop (𝓝 (dirichlet Ω g)) := by
  have h1 j i := memLp_two hΩ (continuous_grad (hf j) i)
  simp_rw [dirichlet_eq hg, fun j => dirichlet_eq (h1 j)]
  exact tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_sq_int (fun j => h1 j i) (hg i) (h i))
theorem nash (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      (∫ x in Ω, f x ^ 2) ^ (1 + 2 / (N+1:ℝ)) ≤
        K * (dirichlet Ω g + (∫ x in Ω, f x ^ 2)) * (∫ x in Ω, |f x|) ^ (4 / (N+1:ℝ)) := by
  obtain ⟨K,hK,hn⟩ := nash_smooth hΩ
  refine ⟨K,hK,?_⟩
  rintro f g ⟨hf,hg,φ,hφ,hφf,hφg⟩
  have hb := hΩ.2.2.1
  have hp j := memLp_two hb (hφ j).continuous
  have h2 := tendsto_sq_int hp hf hφf
  have h1 := tendsto_abs_int hb.measure_lt_top hp hf hφf
  have hD := tendsto_dirichlet hb hφ hg hφg
  exact le_of_tendsto_of_tendsto (h2.rpow_const (Or.inr (by positivity)))
    (((hD.add h2).const_mul K).mul (h1.rpow_const (Or.inr (by positivity))))
    (Eventually.of_forall fun j => hn _ (hφ j))
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem InGraph.approx (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ}
    {g : E (N+1) → Fin (N+1) → ℝ} (h : InGraph Ω f g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : E (N+1) → ℝ, ContDiff ℝ 1 φ ∧ (∫ x in Ω, (φ x - f x)^2) < δ ∧
      (∫ x in Ω, φ x ^ 2) ≤ (∫ x in Ω, f x ^ 2) + 1 ∧
      ∀ i, (∫ x in Ω, grad φ x i ^ 2) ≤ (∫ x in Ω, g x i ^ 2) + 1 := by
  obtain ⟨hf,hg,φ,hφ,hf',hg'⟩ := h
  have h1 := tendsto_sq_int (fun j => memLp_two hΩ (hφ j).continuous) hf hf'
  have h2 i := tendsto_sq_int (fun j => memLp_two hΩ (continuous_grad (hφ j) i)) (hg i) (hg' i)
  have ha : ∀ᶠ j in atTop, ∀ i, (∫ x in Ω, grad (φ j) x i ^ 2) ≤
      (∫ x in Ω, g x i ^ 2) + 1 :=
    eventually_all.mpr (fun i => (h2 i).eventually_le_const (by linarith))
  obtain ⟨j,hj,hj',hj''⟩ := ((hf'.eventually_lt_const hδ).and
    ((h1.eventually_le_const (lt_add_one _)).and ha)).exists
  exact ⟨φ j, hφ j, hj, hj', hj''⟩
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Slice
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
theorem exists_ae_zero_of_nonneg {f : ℕ → X → ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hp : ∀ j x, 0 ≤ f j x)
    (h : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => f (σ j) x) atTop (𝓝 0) := by
  let F (j : ℕ) (x : X) := Real.sqrt (f j x)
  have hm (j) : MemLp (F j) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hf j).1)).mpr
    simpa only [Real.sq_sqrt (hp _ _)] using hf j
  have ht : Tendsto (fun j => ∫ x, (F j x - (0 : X → ℝ) x)^2 ∂μ) atTop (𝓝 0) := by
    simpa only [F, Pi.zero_apply, sub_zero, Real.sq_sqrt (hp _ _)] using h
  obtain ⟨σ,hσ,hs⟩ := exists_ae_subseq hm MemLp.zero ht
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hs] with x hx
  simpa only [F, Pi.zero_apply, Real.sq_sqrt (hp _ _), zero_pow (by decide : 2 ≠ 0)] using hx.pow 2
theorem exists_ae_zero_family {ι : Type*} [Fintype ι] (f : ι → ℕ → X → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) (hp : ∀ i j x, 0 ≤ f i j x)
    (h : ∀ i, Tendsto (fun j => ∫ x, f i j x ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => f i (σ j) x) atTop (𝓝 0) := by
  let F (j : ℕ) (x : X) := ∑ i, f i j x
  have hi (j) : Integrable (F j) μ := integrable_finsetSum _ (fun i _ => hf i j)
  have hn (j x) : 0 ≤ F j x := Finset.sum_nonneg fun i _ => hp i j x
  have ht : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 0) := by
    have heq (j) : (∫ x, F j x ∂μ) = ∑ i, ∫ x, f i j x ∂μ :=
      integral_finsetSum _ (fun i _ => hf i j)
    simp_rw [heq]
    simpa using (tendsto_finsetSum (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => h i))
  obtain ⟨σ,hσ,hs⟩ := exists_ae_zero_of_nonneg hi hn ht
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hs] with x hx
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
    (fun j => hp i (σ j) x)
    (fun j => Finset.single_le_sum (fun k _ => hp k (σ j) x) (Finset.mem_univ i))
variable [SFinite μ] [SFinite ν]
theorem memLp_two_slice {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => f (x,t)) 2 μ := by
  filter_upwards [hf.1.prodMk_right, hf.integrable_sq.prod_left_ae] with t ht ht'
  exact (memLp_two_iff_integrable_sq ht).mpr ht'
theorem slice_subseq {ι : Type*} [Fintype ι] (f : ι → ℕ → X × Y → ℝ) (g : ι → X × Y → ℝ)
    (hf : ∀ i j, MemLp (f i j) 2 (μ.prod ν)) (hg : ∀ i, MemLp (g i) 2 (μ.prod ν))
    (h : ∀ i, Tendsto (fun j => ∫ p, (f i j p - g i p)^2 ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t ∂ν, ∀ i, Tendsto
      (fun j => ∫ x, (f i (σ j) (x,t) - g i (x,t))^2 ∂μ) atTop (𝓝 0) := by
  let F (i : ι) (j : ℕ) (t : Y) := ∫ x, (f i j (x,t) - g i (x,t))^2 ∂μ
  have hi (i j) : Integrable (fun p => (f i j p - g i p)^2) (μ.prod ν) :=
    ((hf i j).sub (hg i)).integrable_sq
  apply exists_ae_zero_family F (fun i j => (hi i j).integral_prod_right)
    (fun _ _ _ => integral_nonneg (fun _ => sq_nonneg _))
  intro i
  refine (h i).congr' (Eventually.of_forall ?_)
  intro j
  exact integral_prod_symm _ (hi i j)
end Slice
theorem grad_slice {φ : E (N+1) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E (N+1))
    (t : ℝ) (i : Fin (N+1)) : grad (fun y => φ (y,t)) x i = partialX φ (x,t) i := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have h := ((hφ.differentiable one_ne_zero) (x,t)).hasFDerivAt.comp x hp
  unfold grad partialX
  change fderiv ℝ (φ ∘ (fun y => (id y,t))) x _ = _
  rw [h.fderiv]
  rfl
theorem volume_spaceTime (Ω : Set (E (N+1))) (T : ℝ) :
    volume.restrict (spaceTime Ω T) =
      (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := by
  rw [Measure.prod_restrict]
  rfl
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem ae_inGraph (hΩ : Bornology.IsBounded Ω) {T : ℝ}
    {u : E (N+1) × ℝ → ℝ} {g : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (h : MemLp u 2 (volume.restrict (spaceTime Ω T)) ∧
      (∀ i, MemLp (fun p => g p i) 2 (volume.restrict (spaceTime Ω T))) ∧
      ∃ φ : ℕ → E (N+1) × ℝ → ℝ, (∀ j, ContDiff ℝ 1 (φ j)) ∧
        Tendsto (fun j => ∫ p in spaceTime Ω T, (φ j p - u p)^2) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun j => ∫ p in spaceTime Ω T, (partialX (φ j) p i - g p i)^2) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), InGraph Ω (fun x => u (x,t)) (fun x => g (x,t)) := by
  simp_rw [volume_spaceTime] at h
  obtain ⟨hu,hg,φ,hφ,hu',hg'⟩ := h
  let F : Option (Fin (N+1)) → ℕ → E (N+1) × ℝ → ℝ
    | none => φ
    | some i => fun j p => partialX (φ j) p i
  let G : Option (Fin (N+1)) → E (N+1) × ℝ → ℝ
    | none => u
    | some i => fun p => g p i
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 T)
  have hF (i j) : MemLp (F i j) 2 (μ.prod ν) := by
    have hc : Continuous (F i j) := by
      cases i with
      | none => exact (hφ j).continuous
      | some i => exact ((hφ j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      (continuous_prod_int hΩ (isBounded_Ioo _ _) (hc.pow 2))
  have hG i : MemLp (G i) 2 (μ.prod ν) := by
    cases i with
    | none => exact hu
    | some i => exact hg i
  have hc i : Tendsto (fun j => ∫ p, (F i j p - G i p)^2 ∂μ.prod ν) atTop (𝓝 0) := by
    cases i with
    | none => exact hu'
    | some i => exact hg' i
  obtain ⟨σ,hσ,ht⟩ := slice_subseq F G hF hG hc
  filter_upwards [ht, memLp_two_slice hu, ae_all_iff.mpr (fun i => memLp_two_slice (hg i))]
    with t ht' hut hgt
  refine ⟨hut,hgt,fun j x => φ (σ j) (x,t), fun j =>
    (hφ (σ j)).comp (contDiff_id.prodMk contDiff_const), ht' none, ?_⟩
  intro i
  simp_rw [fun j x => grad_slice (hφ (σ j)) x t i]
  exact ht' (some i)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem grad_comp {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (x : E (N+1)) (i : Fin (N+1)) :
    grad (h ∘ f) x i = deriv h (f x) * grad f x i := by
  have h' := ((hh.differentiable one_ne_zero) (f x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiable one_ne_zero) x).hasFDerivAt
  unfold grad
  rw [h'.fderiv]
  rfl
end OMA.S_arxiv_2304_04329.Sobolev
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev Sp (N : ℕ) := E (N+1) → ℝ
abbrev VSp (N : ℕ) := E (N+1) → Fin (N+1) → ℝ
abbrev Field (N : ℕ) := E (N+1) × ℝ → ℝ
abbrev Flow (N : ℕ) := E (N+1) × ℝ → Fin (N+1) → ℝ
abbrev SpaceL (Ω : Set (E (N+1))) := Lp ℝ 2 (volume.restrict Ω)
abbrev loc (Ω : Set (E (N+1))) (f : Sp N) := asL2 (volume.restrict Ω) f
lemma metric_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (asL2 μ f) (asL2 μ g) ^ 2 = ∫ x, (f x - g x)^2 ∂μ := by
  rw [dist_eq_norm, ← asL2_sub hf hg, asL2_norm_sq (hf.sub hg)]
  rfl
lemma metric_lt {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {ε : ℝ} (he : 0 < ε)
    (h : (∫ x, (f x-g x)^2 ∂μ) < ε^2) : dist (asL2 μ f) (asL2 μ g) < ε := by
  rw [← metric_sq hf hg] at h
  nlinarith
def SmoothUnit (Ω : Set (E (N+1))) (f : Sp N) :=
  ContDiff ℝ 1 f ∧ (∫ x in Ω, f x ^ 2) ≤ 2 ∧
    ∀ i, (∫ x in Ω, Sobolev.grad f x i ^ 2) ≤ 2
def smoothSet (Ω : Set (E (N+1))) : Set (SpaceL Ω) := loc Ω '' { f | SmoothUnit Ω f }
lemma totally_of_cauchy {X : Type} [MetricSpace X] [CompleteSpace X] {S : Set X}
    (h : ∀ f : ℕ → X, (∀ i, f i ∈ S) → ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (f ∘ σ)) :
    TotallyBounded S := by
  have hc : IsCompact (closure S) := by
    rw [isCompact_iff_isSeqCompact]
    intro f hf
    choose g hg hd using fun n => Metric.mem_closure_iff.mp (hf n) (1/(n+1:ℝ)) (by positivity)
    obtain ⟨σ,hσ,hc⟩ := h g hg
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    have hs : x ∈ closure S := isClosed_closure.mem_of_tendsto hx
      (Eventually.of_forall fun j => subset_closure (hg _))
    refine ⟨x,hs,σ,hσ,?_⟩
    have he : Tendsto (fun j => dist (f (σ j)) (g (σ j))) atTop (𝓝 0) :=
      squeeze_zero (fun j => dist_nonneg) (fun j => (hd _).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle _ (g (σ j)) x)
      (by simpa using he.add (tendsto_iff_dist_tendsto_zero.mp hx))
  exact hc.totallyBounded.subset subset_closure
lemma smooth_total (hΩ : IsBoundedLipschitzDomain Ω) : TotallyBounded (smoothSet Ω) := by
  apply totally_of_cauchy
  intro f hf
  choose g hg he using fun j => (show ∃ g, SmoothUnit Ω g ∧ loc Ω g = f j from hf j)
  obtain ⟨σ,hσ,hc⟩ := Sobolev.rellich hΩ g (fun j => (hg j).1) 2
    (fun j => (hg j).2.1) (fun j => (hg j).2.2)
  have hm (j) := Sobolev.memLp_two hΩ.2.2.1 (hg j).1.continuous
  refine ⟨σ,hσ,Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := hc (ε^2) (by positivity)
  refine ⟨k,fun i hi j hj => ?_⟩
  simp only [Function.comp_apply,← he]
  exact metric_lt (hm _) (hm _) hε (hk i hi j hj)
theorem finite_probe (hΩ : IsBoundedLipschitzDomain Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Finset (Sp N), (∀ ψ ∈ D, ContDiff ℝ 1 ψ) ∧
      ∀ {f : Sp N} {g : VSp N}, Sobolev.InGraph Ω f g → (∫ x in Ω, f x^2) ≤ 1 →
      (∀ i, (∫ x in Ω, g x i^2) ≤ 1) → ∃ ψ ∈ D, dist (loc Ω f) (loc Ω ψ) < ε := by
  classical
  obtain ⟨K,hk,hF,hs⟩ := Metric.finite_approx_of_totallyBounded (smooth_total hΩ) _ (half_pos he)
  let _ := hF.fintype
  choose φ hφ heq using fun y : K =>
    (show ∃ ψ, SmoothUnit Ω ψ ∧ loc Ω ψ = y.1 from hk y.2)
  refine ⟨Finset.univ.image φ,?_,?_⟩
  · intro ψ hψ
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hψ
    exact (hφ y).1
  · intro f g hf hL hD
    obtain ⟨v,hv,hv',h1,h2⟩ := hf.approx hΩ.2.2.1 (δ := (ε/2)^2) (by positivity)
    have hvu : SmoothUnit Ω v := ⟨hv,by linarith,fun i => by linarith [h2 i,hD i]⟩
    obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hs ⟨v,hvu,rfl⟩)
    let j : K := ⟨y,hy⟩
    refine ⟨φ j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    rw [heq j]
    have hh := metric_lt (Sobolev.memLp_two hΩ.2.2.1 hv.continuous) hf.1 (half_pos he) hv'
    rw [dist_comm] at hh
    exact (dist_triangle _ (loc Ω v) _).trans_lt
      ((add_lt_add hh (mem_ball.mp hd)).trans_eq (add_halves ε))
variable {f h : Sp N} {g l : VSp N}
lemma graph_scale (hf : Sobolev.InGraph Ω f g) (c : ℝ) : Sobolev.InGraph Ω (c • f) (c • g) := by
  obtain ⟨i₁,i₂,φ,hφ,h₁,h₂⟩ := hf
  refine ⟨i₁.const_smul c,fun i => (i₂ i).const_smul c,fun j => c • φ j,
    fun j => contDiff_const.smul (hφ j),?_,?_⟩
  · simp_rw [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,integral_const_mul]
    simpa using h₁.const_mul (c^2)
  · intro i
    have hgrad (j x) : Sobolev.grad (c • φ j) x i = c * Sobolev.grad (φ j) x i := by
      unfold Sobolev.grad
      rw [fderiv_const_smul ((hφ j).differentiable one_ne_zero x)]
      rfl
    simp_rw [hgrad,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,integral_const_mul]
    simpa using (h₂ i).const_mul (c^2)
lemma sq_sub_converge {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f h : ℕ → X → ℝ} {F H : X → ℝ}
    (if' : ∀ j, MemLp (f j) 2 μ) (ih : ∀ j, MemLp (h j) 2 μ)
    (iF : MemLp F 2 μ) (iH : MemLp H 2 μ)
    (hf : Tendsto (fun j => ∫ x, (f j x - F x)^2 ∂μ) atTop (𝓝 0))
    (hh : Tendsto (fun j => ∫ x, (h j x - H x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (f j x-h j x - (F x-H x))^2 ∂μ) atTop (𝓝 0) := by
  have ht := ((asL2_tendsto_iff _ if' iF).mpr hf).sub ((asL2_tendsto_iff _ ih iH).mpr hh)
  refine (asL2_tendsto_iff (μ := μ) (fun j => f j - h j) (fun j => (if' j).sub (ih j))
    (iF.sub iH)).mp ?_
  simp_rw [asL2_sub iF iH,fun j => asL2_sub (if' j) (ih j)]
  exact ht
lemma graph_sub (hΩ : Bornology.IsBounded Ω)
    (hf : Sobolev.InGraph Ω f g) (hh : Sobolev.InGraph Ω h l) :
    Sobolev.InGraph Ω (f-h) (g-l) := by
  obtain ⟨i₁,i₂,φ,hφ,h₁,h₂⟩ := hf
  obtain ⟨i₃,i₄,ψ,hψ,h₃,h₄⟩ := hh
  have hφ' (j) := Sobolev.smooth_inGraph hΩ (hφ j)
  have hψ' (j) := Sobolev.smooth_inGraph hΩ (hψ j)
  refine ⟨i₁.sub i₃,fun i => (i₂ i).sub (i₄ i),fun j => φ j - ψ j,fun j => (hφ j).sub (hψ j),
    sq_sub_converge (fun j => (hφ' j).1) (fun j => (hψ' j).1) i₁ i₃ h₁ h₃,?_⟩
  intro i
  have hgrad (j x) : Sobolev.grad (φ j-ψ j) x i = Sobolev.grad (φ j) x i - Sobolev.grad (ψ j) x i := by
    unfold Sobolev.grad
    rw [fderiv_sub ((hφ j).differentiable one_ne_zero x) ((hψ j).differentiable one_ne_zero x)]
    rfl
  simp_rw [hgrad]
  exact sq_sub_converge (fun j => (hφ' j).2.1 i) (fun j => (hψ' j).2.1 i)
    (i₂ i) (i₄ i) (h₂ i) (h₄ i)
def graphEnergy (Ω : Set (E (N+1))) (f : Sp N) (g : VSp N) :=
  (∫ x in Ω, f x ^ 2) + ∑ i, ∫ x in Ω, g x i ^ 2
lemma graph_nonneg (Ω : Set (E (N+1))) (f : Sp N) (g : VSp N) :
    0 ≤ graphEnergy Ω f g := by
  unfold graphEnergy; positivity
lemma graph_left (Ω : Set (E (N+1))) (f : Sp N) (g : VSp N) :
    (∫ x in Ω, f x ^ 2) ≤ graphEnergy Ω f g :=
  le_add_of_nonneg_right (by positivity)
lemma graph_right (Ω : Set (E (N+1))) (f : Sp N) (g : VSp N) (i : Fin (N+1)) :
    (∫ x in Ω, g x i ^ 2) ≤ graphEnergy Ω f g :=
  (Finset.single_le_sum (f := fun i => ∫ x in Ω, g x i ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
lemma probe_estimate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) {u ψ : H}
    (hu : ‖u‖^2 ≤ a^2) (hd : dist (a⁻¹ • u) ψ < ε) :
    ‖u‖^2 ≤ 2*ε*a^2 + ε⁻¹*⟪u,ψ⟫^2 := by
  have hs : ‖u‖ ≤ a := by nlinarith
  have hb : ⟪u,a⁻¹ • u - ψ⟫ ≤ a * ε := by
    have hc := norm_inner_le_norm (𝕜 := ℝ) u (a⁻¹ • u - ψ)
    rw [Real.norm_eq_abs,← dist_eq_norm] at hc
    exact (le_abs_self _).trans (hc.trans (mul_le_mul hs hd.le dist_nonneg ha.le))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hb
  have hm := mul_le_mul_of_nonneg_left hb ha.le
  rw [mul_sub,mul_inv_cancel_left₀ ha.ne'] at hm
  have hq : a*⟪u,ψ⟫ ≤ ε*a^2 + ε⁻¹*⟪u,ψ⟫^2 := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_add,mul_inv_cancel_left₀ he.ne']
    nlinarith [sq_nonneg (ε*a - ⟪u,ψ⟫), sq_nonneg (ε*a + ⟪u,ψ⟫)]
  linarith only [hm,hq]
lemma scaled_limit {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {a : ℝ} (ha : 0 < a) (h : (∫ x, f x ^ 2 ∂μ) ≤ a^2) :
    (∫ x, (a⁻¹*f x)^2 ∂μ) ≤ 1 := by
  simp_rw [mul_pow,integral_const_mul,inv_pow,← div_eq_inv_mul]
  rwa [div_le_iff₀ (by positivity : 0 < a^2),one_mul]
def moment (Ω : Set (E (N+1))) (f ψ : Sp N) := ∫ x in Ω, f x * ψ x
theorem ehrling (hΩ : IsBoundedLipschitzDomain Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Finset (Sp N), (∀ ψ ∈ D, ContDiff ℝ 1 ψ) ∧
      ∀ {f : Sp N} {g : VSp N}, Sobolev.InGraph Ω f g →
        (∫ x in Ω, f x^2) ≤
        2*ε * graphEnergy Ω f g + ε⁻¹ * ∑ ψ ∈ D, (moment Ω f ψ)^2 := by
  obtain ⟨D,hD,hp⟩ := finite_probe hΩ he
  refine ⟨D,hD,?_⟩
  intro f g hf
  by_cases hzero : graphEnergy Ω f g ≤ 0
  · have h := (graph_left Ω f g).trans hzero
    exact h.trans (add_nonneg (mul_nonneg (by positivity) (graph_nonneg _ _ _)) (by positivity))
  let a := Real.sqrt (graphEnergy Ω f g)
  have ha : 0 < a := Real.sqrt_pos.mpr (not_le.mp hzero)
  have ha' : a^2 = graphEnergy Ω f g := Real.sq_sqrt (graph_nonneg _ _ _)
  obtain ⟨ψ,hψ,hd⟩ := hp (graph_scale hf a⁻¹)
    (scaled_limit ha ((graph_left _ _ _).trans_eq ha'.symm))
    (fun i => scaled_limit ha ((graph_right _ _ _ i).trans_eq ha'.symm))
  unfold loc at hd
  rw [asL2_smul _ hf.1] at hd
  have hb : ‖asL2 (volume.restrict Ω) f‖^2 ≤ a^2 := by
    rw [asL2_norm_sq hf.1,ha']; exact graph_left _ _ _
  have h := probe_estimate ha he hb hd
  rw [asL2_norm_sq hf.1,ha',asL2_inner hf.1
    (Sobolev.memLp_two hΩ.2.2.1 (hD ψ hψ).continuous)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun φ => moment Ω f φ ^ 2) (fun _ _ => sq_nonneg _) hψ)
    (by positivity)))
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
section TimeSlices
variable {S X H : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure S} {f : X × S → ℝ}
theorem strong_measurable_of_inner [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] {F : S → H}
    (h : ∀ w, AEStronglyMeasurable (fun t => ⟪F t,w⟫) ν) :
    AEStronglyMeasurable F ν := by
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq H
  let m (v : H) (n : ℕ) := ⟪v,e n⟫
  have hc : Continuous m := continuous_pi (fun n => continuous_id.inner continuous_const)
  have hi : Function.Injective m := by
    intro x y hxy
    have eq : (fun w : H => ⟪x,w⟫) = (fun w : H => ⟪y,w⟫) :=
      he.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
        (funext fun n => congrFun hxy n)
    have hz : ⟪x-y,x-y⟫ = 0 := by
      rw [inner_sub_left, show ⟪x,x-y⟫ = ⟪y,x-y⟫ from congrFun eq (x-y), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  apply AEMeasurable.aestronglyMeasurable
  apply (hc.measurableEmbedding hi).aemeasurable_comp_iff.mp
  exact aemeasurable_pi_iff.mpr (fun n => (h (e n)).aemeasurable)
def asSlice (μ : Measure X) (f : X × S → ℝ) (t : S) : Lp ℝ 2 μ :=
  asL2 μ (fun x => f (x,t))
variable [SFinite μ] [IsFiniteMeasure ν]
lemma ae_memL2_slice (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => f (x,t)) 2 μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, hf.integrable_sq.prod_left_ae]
    with t ht ht'
  exact (memLp_two_iff_integrable_sq ht).mpr ht'
lemma slice_inner_ae (hf : MemLp f 2 (μ.prod ν)) (w : Lp ℝ 2 μ) :
    (fun t => ⟪asSlice μ f t,w⟫) =ᵐ[ν] (fun t => ∫ x, f (x,t) * w x ∂μ) := by
  filter_upwards [ae_memL2_slice hf] with t ht
  exact (congrArg (inner ℝ (asSlice μ f t)) (asL2_coe w).symm).trans
    (asL2_inner ht (Lp.memLp w))
lemma slice_norm_ae (hf : MemLp f 2 (μ.prod ν)) :
    (fun t => ‖asSlice μ f t‖ ^ 2) =ᵐ[ν] (fun t => ∫ x, f (x,t) ^ 2 ∂μ) := by
  filter_upwards [ae_memL2_slice hf] with t ht
  exact asL2_norm_sq ht
lemma slice_isometry (hf : MemLp f 2 (μ.prod ν)) :
    (∫ t, ‖asSlice μ f t‖ ^ 2 ∂ν) = ∫ p, f p ^ 2 ∂μ.prod ν :=
  (integral_congr_ae (slice_norm_ae hf)).trans (integral_prod_symm _ hf.integrable_sq).symm
variable [MeasureTheory.IsSeparable μ]
lemma asSlice_memL2 (hf : MemLp f 2 (μ.prod ν)) : MemLp (asSlice μ f) 2 ν := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hm : AEStronglyMeasurable (asSlice μ f) ν := by
    apply strong_measurable_of_inner
    intro w
    have hi : Integrable (fun p => f p * w p.1) (μ.prod ν) :=
      hf.integrable_mul ((Lp.memLp w).comp_fst ν)
    exact hi.integral_prod_right.aestronglyMeasurable.congr (slice_inner_ae hf w).symm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (hf.integrable_sq.integral_prod_right.congr (slice_norm_ae hf).symm)
end TimeSlices
section HilbertTime
variable {S H K : Type*} [MeasurableSpace S] {ν : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
lemma l2_inner_integrable {F G : S → H} (hf : MemLp F 2 ν) (hg : MemLp G 2 ν) :
    Integrable (fun t => ⟪F t,G t⟫) ν := by
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
lemma l2_prod {F : S → H} {G : S → K} (hf : MemLp F 2 ν) (hg : MemLp G 2 ν) :
    MemLp (fun t => WithLp.toLp 2 (F t,G t)) 2 ν := by
  have hm := (WithLp.prod_continuous_toLp 2 H K).comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).add
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
lemma l2_pi [CompleteSpace H] [SecondCountableTopology H] {n : ℕ}
    {F : S → Fin n → H} (hf : ∀ i, MemLp (fun t => F t i) 2 ν) :
    MemLp (fun t => WithLp.toLp 2 (F t)) 2 ν := by
  have hm : AEStronglyMeasurable (fun t => WithLp.toLp 2 (F t)) ν := by
    apply strong_measurable_of_inner
    intro w
    simp only [PiLp.inner_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hf i).aestronglyMeasurable.inner_const
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp only [PiLp.norm_sq_eq_of_L2]
  exact integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).mp (hf i)
end HilbertTime
abbrev timeMeasure (T : ℝ) := (volume : Measure ℝ).restrict (Ioo 0 T)
abbrev ScalarSpace (Ω : Set (E (N+1))) := Lp ℝ 2 (volume.restrict Ω)
abbrev VectorSpace (Ω : Set (E (N+1))) := PiLp 2 (fun _ : Fin (N+1) => ScalarSpace Ω)
abbrev SpatialSpace (Ω : Set (E (N+1))) := WithLp 2 (ScalarSpace Ω × VectorSpace Ω)
lemma cylinder_prod (Ω : Set (E (N+1))) (T : ℝ) :
    cylinder Ω T = (volume.restrict Ω).prod (timeMeasure T) :=
  (Measure.prod_restrict Ω (Ioo 0 T)).symm
abbrev scalarSlice (Ω : Set (E (N+1))) (u : E (N+1) × ℝ → ℝ) (t : ℝ) :
    ScalarSpace Ω := asSlice (volume.restrict Ω) u t
def vectorSlice (Ω : Set (E (N+1))) (g : E (N+1) × ℝ → Fin (N+1) → ℝ) (t : ℝ) :
    VectorSpace Ω := WithLp.toLp 2 (fun i => scalarSlice Ω (fun p => g p i) t)
def graphSlice (Ω : Set (E (N+1))) (u : E (N+1) × ℝ → ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) (t : ℝ) : SpatialSpace Ω :=
  WithLp.toLp 2 (scalarSlice Ω u t, vectorSlice Ω g t)
lemma scalarSlice_memL2 (hu : MemLp u 2 (cylinder Ω T)) :
    MemLp (scalarSlice Ω u) 2 (timeMeasure T) := by
  rw [cylinder_prod] at hu
  exact asSlice_memL2 hu
lemma scalarSlice_isometry (hu : MemLp u 2 (cylinder Ω T)) :
    (∫ t in Ioo 0 T, ‖scalarSlice Ω u t‖ ^ 2) = ∫ p in spaceTime Ω T, u p ^ 2 := by
  change _ = ∫ p, u p ^ 2 ∂cylinder Ω T
  rw [cylinder_prod] at hu ⊢
  exact slice_isometry hu
lemma scalarSlice_ae (hu : MemLp u 2 (cylinder Ω T)) :
    ∀ᵐ t ∂timeMeasure T, MemLp (fun x => u (x,t)) 2 (volume.restrict Ω) := by
  rw [cylinder_prod] at hu
  exact ae_memL2_slice hu
lemma vectorSlice_memL2 (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    MemLp (vectorSlice Ω g) 2 (timeMeasure T) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact l2_pi (F := fun t i => scalarSlice Ω (fun p => g p i) t)
    (fun i => scalarSlice_memL2 (hg i))
lemma vectorSlice_isometry (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    (∫ t in Ioo 0 T, ‖vectorSlice Ω g t‖ ^ 2) =
      ∑ i, ∫ p in spaceTime Ω T, g p i ^ 2 := by
  have hi (i) := scalarSlice_memL2 (hg i)
  have hj (i) := (memLp_two_iff_integrable_sq_norm (hi i).aestronglyMeasurable).mp (hi i)
  simp only [vectorSlice, PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum _ (fun i _ => hj i)]
  exact Finset.sum_congr rfl fun i _ => scalarSlice_isometry (hg i)
lemma vectorSlice_ae (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    ∀ᵐ t ∂timeMeasure T, ∀ i, MemLp (fun x => g (x,t) i) 2 (volume.restrict Ω) :=
  ae_all_iff.mpr (fun i => scalarSlice_ae (hg i))
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {u v : Field N} {g h : Flow N}
  {ψ : Sp N}
def probe (Ω : Set (E (N+1))) (ψ : Sp N) (u : Field N) (t : ℝ) :=
  ⟪scalarSlice Ω u t, loc Ω ψ⟫
def total (Ω : Set (E (N+1))) (T : ℝ) (u : Field N) (g : Flow N) :=
  (∫ p in spaceTime Ω T, u p^2) + ∑ i, ∫ p in spaceTime Ω T, g p i^2
def sliceE (Ω : Set (E (N+1))) (u : Field N) (g : Flow N) (t : ℝ) :=
  ‖scalarSlice Ω u t‖^2 + ‖vectorSlice Ω g t‖^2
lemma energy_int (hu : InGraph Ω T u g) : Integrable (sliceE Ω u g) (timeMeasure T) :=
  ((memLp_two_iff_integrable_sq_norm (scalarSlice_memL2 hu.1).aestronglyMeasurable).mp
    (scalarSlice_memL2 hu.1)).add
    ((memLp_two_iff_integrable_sq_norm (vectorSlice_memL2 hu.2.1).aestronglyMeasurable).mp
      (vectorSlice_memL2 hu.2.1))
lemma energy_eq (hu : InGraph Ω T u g) : (∫ t, sliceE Ω u g t ∂(timeMeasure T)) =
    total Ω T u g := by
  have hi := scalarSlice_memL2 hu.1
  have hj := vectorSlice_memL2 hu.2.1
  unfold sliceE
  rw [integral_add ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
    ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj)]
  exact congrArg₂ (·+·) (scalarSlice_isometry hu.1) (vectorSlice_isometry hu.2.1)
lemma graph_eq {t : ℝ}
    (hu : Sobolev.InGraph Ω (fun x => u (x,t)) (fun x => g (x,t))) :
    graphEnergy Ω (fun x => u (x,t)) (fun x => g (x,t)) = sliceE Ω u g t := by
  unfold graphEnergy sliceE vectorSlice scalarSlice asSlice
  rw [PiLp.norm_sq_eq_of_L2,asL2_norm_sq hu.1]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact (asL2_norm_sq (hu.2.1 i)).symm
lemma probe_l2 (hu : MemLp u 2 (cylinder Ω T)) (ψ : Sp N) :
    MemLp (probe Ω ψ u) 2 (timeMeasure T) := by
  have h := scalarSlice_memL2 hu
  exact (h.norm.mul_const ‖loc Ω ψ‖).mono'
    (h.aestronglyMeasurable.inner aestronglyMeasurable_const)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
lemma probe_eq (hu : MemLp u 2 (cylinder Ω T)) (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    probe Ω ψ u =ᵐ[timeMeasure T] fun t => moment Ω (fun x => u (x,t)) ψ := by
  filter_upwards [scalarSlice_ae hu] with t ht
  exact asL2_inner ht hψ
lemma diff_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x)^2 ∂μ) ≤ 2*(∫ x, f x^2 ∂μ) + 2*(∫ x, g x^2 ∂μ) := by
  rw [← metric_sq hf hg,← asL2_norm_sq hf,← asL2_norm_sq hg,dist_eq_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖asL2 μ f‖-‖asL2 μ g‖)]
lemma spatial_diff {h' : VSp N} (hu : Sobolev.InGraph Ω ψ h') {φ g'}
    (hv : Sobolev.InGraph Ω φ g') :
    graphEnergy Ω (ψ-φ) (h'-g') ≤ 2*graphEnergy Ω ψ h' + 2*graphEnergy Ω φ g' := by
  unfold graphEnergy
  rw [mul_add,mul_add,add_add_add_comm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact add_le_add (diff_sq hu.1 hv.1) (Finset.sum_le_sum fun i _ =>
    diff_sq (hu.2.1 i) (hv.2.1 i))
def component (Ω : Set (E (N+1))) (T : ℝ) (ψ : Sp N) (u : Field N) :=
  asL2 (timeMeasure T) (probe Ω ψ u)
lemma mean_diff {t : ℝ} (hu : MemLp (fun x => u (x,t)) 2 (volume.restrict Ω))
    (hv : MemLp (fun x => v (x,t)) 2 (volume.restrict Ω))
    (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    moment Ω ((fun x => u (x,t))-(fun x => v (x,t))) ψ = probe Ω ψ u t - probe Ω ψ v t := by
  unfold moment
  rw [← asL2_inner (hu.sub hv) hψ,asL2_sub hu hv,inner_sub_left]
  rfl
lemma slice_int (hu : MemLp u 2 (cylinder Ω T)) :
    Integrable (fun t => ∫ x in Ω, u (x,t)^2) (timeMeasure T) := by
  have h := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  rw [cylinder_prod] at h
  exact h.integral_prod_right
lemma slice_time_eq (hu : MemLp u 2 (cylinder Ω T)) :
    (∫ t, (∫ x in Ω, u (x,t)^2) ∂timeMeasure T) =
    (∫ p, u p^2 ∂cylinder Ω T) := by
  have h := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  rw [cylinder_prod] at h ⊢
  exact (integral_prod_symm _ h).symm
theorem spacetime_ehrling (hΩ : IsBoundedLipschitzDomain Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Finset (Sp N), (∀ ψ ∈ D, ContDiff ℝ 1 ψ) ∧
      ∀ {u v : Field N} {g h : Flow N}, InGraph Ω T u g → InGraph Ω T v h →
      dist (asL2 (cylinder Ω T) u) (asL2 (cylinder Ω T) v)^2 ≤
        2*ε*(2*total Ω T u g+2*total Ω T v h) +
        ε⁻¹ * ∑ φ ∈ D, dist (component Ω T φ u) (component Ω T φ v)^2 := by
  obtain ⟨D,hD,hd⟩ := ehrling hΩ he
  refine ⟨D,hD,?_⟩
  intro u v g h hu hv
  let α := fun (φ : Sp N) t => (probe Ω φ u t - probe Ω φ v t)^2
  have hi (φ) : Integrable (α φ) (timeMeasure T) := by
    have hm := (probe_l2 hu.1 φ).sub (probe_l2 hv.1 φ)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hcmp : ∀ᵐ t ∂timeMeasure T, (∫ x in Ω, ((u-v) (x,t))^2) ≤
      2*ε*(2*sliceE Ω u g t+2*sliceE Ω v h t) + ε⁻¹ * ∑ φ ∈ D, α φ t := by
    filter_upwards [Sobolev.ae_inGraph hΩ.2.2.1 hu,Sobolev.ae_inGraph hΩ.2.2.1 hv] with t h₁ h₂
    have hl := hd (graph_sub hΩ.2.2.1 h₁ h₂)
    refine le_trans hl (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (le_of_eq (congrArg (ε⁻¹ * ·) (Finset.sum_congr rfl ?_))))
    · rw [← graph_eq h₁,← graph_eq h₂]
      exact spatial_diff h₁ h₂
    · intro φ hφ
      rw [mean_diff h₁.1 h₂.1 (Sobolev.memLp_two hΩ.2.2.1 (hD φ hφ).continuous)]
  have hi₁ := (energy_int hu).const_mul 2
  have hi₂ := (energy_int hv).const_mul 2
  have hi₃ := (hi₁.add hi₂).const_mul (2*ε)
  have hi₄ := (integrable_finsetSum D (fun φ _ => hi φ)).const_mul ε⁻¹
  have hb := integral_mono_ae (slice_int (hu.1.sub hv.1)) (hi₃.add hi₄) hcmp
  simp only [Pi.add_apply] at hb hi₃
  rw [slice_time_eq (hu.1.sub hv.1),integral_add hi₃ hi₄,integral_const_mul,integral_add hi₁ hi₂,
    integral_const_mul,integral_const_mul,energy_eq hu,energy_eq hv,integral_const_mul,
    integral_finsetSum D (fun φ _ => hi φ)] at hb
  rw [metric_sq hu.1 hv.1]
  refine le_trans hb (le_of_eq (congrArg (_ + ·) (congrArg (ε⁻¹ * ·) (Finset.sum_congr rfl ?_))))
  intro φ _
  exact (metric_sq (probe_l2 hu.1 φ) (probe_l2 hv.1 φ)).symm
theorem strong_of_probes (hΩ : IsBoundedLipschitzDomain Ω)
    {U : ℕ → Field N} {G : ℕ → Flow N} {M : ℝ}
    (h : ∀ j, InGraph Ω T (U j) (G j)) (hM : ∀ j, total Ω T (U j) (G j) ≤ M)
    (hc : ∀ φ : Sp N, ContDiff ℝ 1 φ → CauchySeq (fun j => component Ω T φ (U j))) :
    CauchySeq (fun j => asL2 (cylinder Ω T) (U j)) := by
  have h0 : 0 ≤ M := le_trans (by unfold total; positivity) (hM 0)
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  let ε := δ^2 / (8*M+1)
  have he : 0 < ε := by unfold ε; positivity
  have hpay : ε*(8*M+1) = δ^2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,hD,hb⟩ := spacetime_ehrling (T := T) hΩ he
  let d := fun φ (k : ℕ × ℕ) =>
    dist (component Ω T φ (U k.1)) (component Ω T φ (U k.2)) ^ 2
  have hd (φ) (hφ : φ ∈ D) : Tendsto (d φ) atTop (𝓝 0) := by
    have ht := cauchySeq_iff_tendsto_dist_atTop_0.mp (hc φ (hD φ hφ))
    simpa [d] using ht.pow 2
  have ht := (tendsto_finsetSum D hd).const_mul ε⁻¹
  simp only [Finset.sum_const_zero,mul_zero] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const he)
  refine ⟨max k.1 k.2,?_⟩
  intro i hi j hj
  have hle : k ≤ (i,j) := ⟨(le_max_left _ _).trans hi,(le_max_right _ _).trans hj⟩
  have hh : ε⁻¹ * ∑ φ ∈ D, dist (component Ω T φ (U i)) (component Ω T φ (U j)) ^ 2 < ε :=
    hk (i,j) hle
  have hx := hb (h i) (h j)
  have hmi := mul_le_mul_of_nonneg_left (hM i) he.le
  have hmj := mul_le_mul_of_nonneg_left (hM j) he.le
  have hq : dist (asL2 (cylinder Ω T) (U i)) (asL2 (cylinder Ω T) (U j))^2 < δ^2 := by
    linarith only [hpay,hmi,hmj,hh,hx]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hq
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
omit [CompleteSpace V] in
lemma dense_of_orthogonal (B : V →L[ℝ] H)
    (h : ∀ x : H, (∀ v, ⟪B v,x⟫ = 0) → x = 0) : DenseRange B := by
  let S := LinearMap.range B.toLinearMap
  have hs : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot ℝ).mpr (h x (fun v =>
      (S.mem_orthogonal x).mp hx (B v) ⟨v,rfl⟩))
  change Dense (S : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← S.orthogonal_orthogonal_eq_closure, hs, Submodule.bot_orthogonal_eq_top]
lemma adjoint_contract (B : V →L[ℝ] H) (h : ∀ v, ‖B v‖ ≤ ‖v‖) (x : H) :
    ‖(B†) x‖ ≤ ‖x‖ := by
  have hb : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one
    (fun v => (h v).trans_eq (one_mul _).symm)
  calc
    _ ≤ ‖B†‖ * ‖x‖ := (B†).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.adjoint.norm_map B).le.trans hb) (norm_nonneg _)
    _ = _ := one_mul _
omit [CompleteSpace V] in
lemma powers_contract (P : V →L[ℝ] V) (h : ∀ v, ‖P v‖ ≤ ‖v‖) (n : ℕ) (x : V) :
    ‖(P^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' P, mul_apply_eq_comp]
    exact (h _).trans ih
omit [CompleteSpace V] in
lemma dissipative_contract (P : V →L[ℝ] V)
    (h : ∀ v, ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 ≤ ‖v‖ ^ 2) (v : V) :
    ‖P v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h v)) (norm_nonneg _)
omit [CompleteSpace V] in
lemma dissipative_power (P : V →L[ℝ] V)
    (h : ∀ v, ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hd : DenseRange (1 - P : V →L[ℝ] V)) (x : V) :
    Tendsto (fun n : ℕ => (P^n) x) atTop (𝓝 0) := by
  have hc := dissipative_contract P h
  have hs (y : V) : Tendsto (fun n : ℕ => (P^n) ((1-P : V →L[ℝ] V) y)) atTop (𝓝 0) := by
    let a (n : ℕ) := ‖(P^n) y‖ ^ 2
    have ha : Antitone a := antitone_nat_of_succ_le (by
      intro n
      unfold a
      rw [pow_succ' P, mul_apply_eq_comp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc _) _)
    have hl := tendsto_atTop_ciInf ha (show BddBelow (range a) from
      ⟨0, by rintro _ ⟨n,rfl⟩; exact sq_nonneg _⟩)
    have ht : Tendsto (fun n => a n - a (n+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hl.sub (hl.comp (tendsto_add_atTop_nat 1))
    have hb (n : ℕ) : ‖(P^n) ((1-P : V →L[ℝ] V) y)‖ ^ 2 ≤ a n - a (n+1) := by
      unfold a
      rw [sub_apply, one_apply_eq_self, map_sub,
        ← mul_apply_eq_comp, ← pow_succ, pow_succ' P, mul_apply_eq_comp]
      exact le_sub_iff_add_le'.mpr (h _)
    have hsq := squeeze_zero (fun n => sq_nonneg _) hb ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy⟩ := hd.exists_dist_lt x (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hs y) (ε/2) (half_pos hε)] with n hn
  apply lt_of_le_of_lt (dist_triangle _ ((P^n) ((1-P : V →L[ℝ] V) y)) _)
  have hdist : dist ((P^n) x) ((P^n) ((1-P : V →L[ℝ] V) y)) < ε/2 := by
    rw [dist_eq_norm, ← map_sub]
    rw [dist_eq_norm] at hy
    exact (powers_contract P hc n _).trans_lt hy
  exact (add_lt_add hdist hn).trans_eq (add_halves ε)
lemma residual_power (B : V →L[ℝ] H) (hB : ∀ v, ‖B v‖ ≤ ‖v‖)
    (hinj : Function.Injective B) (P : V →L[ℝ] V)
    (heq : ∀ v, P v = v - (B†) (B v)) :
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧ ∀ v, Tendsto (fun n : ℕ => (P^n) v) atTop (𝓝 0) := by
  have hd : DenseRange (1-P : V →L[ℝ] V) := by
    apply dense_of_orthogonal
    intro x hx
    specialize hx x
    rw [sub_apply, one_apply_eq_self, heq,
      sub_sub_cancel, adjoint_inner_left, inner_self_eq_zero] at hx
    exact hinj (hx.trans (map_zero B).symm)
  have h (v : V) : ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [heq, sub_sub_cancel, norm_sub_sq_real, adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (adjoint_contract B hB (B v)) 2]
  exact ⟨dissipative_contract P h, dissipative_power P h hd⟩
structure EnergyGraph (V H Y : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] where
  j : V →L[ℝ] H
  k : V →L[ℝ] Y
  split : ∀ v w, ⟪j v,j w⟫ + ⟪k v,k w⟫ = ⟪v,w⟫
  inj : Function.Injective j
  dense : DenseRange j
namespace EnergyGraph
variable (G : EnergyGraph V H Y)
def P : V →L[ℝ] V := (G.k†) ∘L G.k
def Q : Y →L[ℝ] Y := G.k ∘L (G.k†)
def R : H →L[ℝ] H := 1 - G.j ∘L (G.j†)
lemma P_eq (v : V) : G.P v = v - (G.j†) (G.j v) := by
  apply ext_inner_right ℝ
  intro w
  rw [P, ContinuousLinearMap.comp_apply, adjoint_inner_left, inner_sub_left, adjoint_inner_left]
  exact eq_sub_of_add_eq' (G.split v w)
lemma R_eq (x : H) : G.R x = x - G.j ((G.j†) x) := rfl
lemma mass_complement (v : V) : (G.j†) (G.j v) = v - G.P v := by
  rw [G.P_eq, sub_sub_cancel]
lemma split_sq (v : V) : ‖G.j v‖ ^ 2 + ‖G.k v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using G.split v v
lemma j_contract (v : V) : ‖G.j v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (G.split_sq v)
lemma k_contract (v : V) : ‖G.k v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (G.split_sq v)
lemma j_adjoint_inj : Function.Injective (G.j†) := by
  intro x y he
  apply ext_inner_right ℝ
  have eq : (fun w : H => ⟪x,w⟫) = (fun w : H => ⟪y,w⟫) := by
    apply G.dense.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
    funext v
    exact (adjoint_inner_left G.j v x).symm.trans
      ((congrArg (fun a : V => ⟪a,v⟫) he).trans (adjoint_inner_left G.j v y))
  exact fun w => congrFun eq w
lemma P_limit (v : V) : Tendsto (fun n : ℕ => (G.P^n) v) atTop (𝓝 0) :=
  (residual_power G.j G.j_contract G.inj G.P G.P_eq).2 v
lemma R_limit (x : H) : Tendsto (fun n : ℕ => (G.R^n) x) atTop (𝓝 0) := by
  apply (residual_power (G.j†) (adjoint_contract G.j G.j_contract) G.j_adjoint_inj G.R ?_).2
  intro w
  rw [ContinuousLinearMap.adjoint_adjoint, G.R_eq]
lemma Q_power (n : ℕ) (y : Y) : ‖(G.Q ^ n) y‖ ≤ ‖y‖ :=
  powers_contract G.Q (fun w =>
    (G.k_contract ((G.k†) w)).trans (adjoint_contract G.k G.k_contract w)) n y
lemma k_P (v : V) : G.k (G.P v) = G.Q (G.k v) := rfl
lemma P_k (y : Y) : G.P ((G.k†) y) = (G.k†) (G.Q y) := rfl
lemma j_P (v : V) : G.j (G.P v) = G.R (G.j v) := by
  rw [G.P_eq, map_sub, G.R_eq]
lemma k_P_pow (n : ℕ) (v : V) : G.k ((G.P^n) v) = (G.Q^n) (G.k v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' G.P, pow_succ' G.Q, mul_apply_eq_comp, mul_apply_eq_comp,
      G.k_P, ih]
lemma P_pow_k (n : ℕ) (y : Y) : (G.P^n) ((G.k†) y) = (G.k†) ((G.Q^n) y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' G.P, pow_succ' G.Q, mul_apply_eq_comp, mul_apply_eq_comp,
      ih, G.P_k]
lemma Q_limit (y : Y) : Tendsto (fun n : ℕ => (G.Q^n) y) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := (G.k.continuous.tendsto 0).comp (G.P_limit ((G.k†) y))
  rw [map_zero] at ht
  apply ht.congr
  intro n
  rw [Function.comp_apply, G.k_P_pow, pow_succ G.Q, mul_apply_eq_comp]
  rfl
def reg : ℕ → V →L[ℝ] V
  | 0 => 0
  | n+1 => 1 + G.P * reg n
lemma reg_succ (n : ℕ) (v : V) : G.reg (n+1) v = v + G.P (G.reg n v) := by
  rw [reg, add_apply, one_apply_eq_self, mul_apply_eq_comp]
lemma reg_mass (n : ℕ) (v : V) :
    G.reg n ((G.j†) (G.j v)) = v - (G.P ^ n) v := by
  induction n with
  | zero => simp [reg]
  | succ n ih =>
    rw [G.reg_succ, ih, G.mass_complement, map_sub, pow_succ' G.P, mul_apply_eq_comp]
    abel
lemma mass_reg (n : ℕ) (v : V) :
    (G.j†) (G.j (G.reg n v)) = v - (G.P ^ n) v := by
  rw [G.mass_complement]
  induction n with
  | zero => simp [reg]
  | succ n ih =>
    have h := congrArg G.P ih
    rw [map_sub] at h
    rw [map_sub] at h
    rw [G.reg_succ, map_add, pow_succ' G.P, mul_apply_eq_comp]
    exact (show v + G.P (G.reg n v) - (G.P v + G.P (G.P (G.reg n v))) =
        v + (G.P (G.reg n v) - G.P (G.P (G.reg n v))) - G.P v by abel).trans
      (by rw [h]; abel)
lemma reg_initial (n : ℕ) (x : H) :
    G.j (G.reg n ((G.j†) x)) = x - (G.R ^ n) x := by
  induction n with
  | zero => simp [reg]
  | succ n ih =>
    rw [G.reg_succ, map_add, G.j_P, ih, map_sub, pow_succ' G.R, mul_apply_eq_comp]
    nth_rw 1 [G.R_eq]
    abel
lemma reg_flux (n : ℕ) (y : Y) (v : V) :
    ⟪G.j (G.reg n ((G.k†) y)),G.j v⟫ = ⟪y - (G.Q ^ n) y,G.k v⟫ := by
  rw [← adjoint_inner_left G.j, G.mass_reg, G.P_pow_k, ← map_sub, adjoint_inner_left]
end EnergyGraph
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section AbsoluteContinuity
variable {a b T t : ℝ}
lemma ac_by_majorant {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : ℝ → A} {g : ℝ → B} {K : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at hg ⊢
  apply squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ (by simpa only [mul_zero] using hg.const_mul K)
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2
lemma ac_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A} {g : A → B}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ContDiff ℝ 1 g) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  have hc : IsCompact (f '' uIcc a b) := isCompact_Icc.image_of_continuousOn hf.continuousOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hg.locallyLipschitz.locallyLipschitzOn
  exact ac_by_majorant (K := K) hf (fun x hx y hy =>
    hK.dist_le_mul _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy))
lemma ac_primitive {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℝ → A}
    (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, f s) a b := by
  apply ac_by_majorant (K := 1)
    (hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  intro x hx y hy
  have h₁ := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have h₂ := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
  rw [one_mul, dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left h₁ h₂,
    intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm
lemma time_integrable {A : Type*} [NormedAddCommGroup A] {F : ℝ → A}
    (hT : 0 < T) (hF : MemLp F 2 (timeMeasure T)) : IntervalIntegrable F volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hF.integrable (by norm_num))
lemma ae_time_primitive {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {f : ℝ → A} (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f t) t := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx
  intro h
  exact hx (Icc_subset_uIcc (Ioo_subset_Icc_self h)) _ left_mem_uIcc
lemma ae_time_mono {P : ℝ → Prop} (ht : t ≤ T) (h : ∀ᵐ s ∂timeMeasure T, P s) :
    ∀ᵐ s ∂timeMeasure t, P s :=
  h.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl))
lemma ac_time_ftc {f d : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ s ∂timeMeasure T, HasDerivAt f (d s) s) (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, d s) = f t - f 0 := by
  have ht' := h.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
  have hid := ht'.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hid
  exact (integral_congr_ae ((ae_time_mono ht.2 hd).mono fun _ h' => h'.deriv.symm)).trans hid
end AbsoluteContinuity
lemma uniform_limit_of_error {X A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
    {s : Set X} {F : ℕ → X → A} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ m n, ∀ x ∈ s, dist (F m x) (F n x) ^ 2 ≤ 2 * (e m + e n)) :
    ∃ f, TendstoUniformlyOn F f atTop s := by
  have hc : UniformCauchySeqOn F atTop s := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually
      (gt_mem_nhds (show 0 < ε^2/4 by positivity)))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    exact (h m n x hx).trans_lt (by linarith [hN m hm, hN n hn])
  let f := fun x => limUnder atTop (fun n => F n x)
  exact ⟨f, hc.tendstoUniformlyOn_of_tendsto (fun x hx =>
    (hc.cauchySeq hx).tendsto_limUnder)⟩
section TimeBounds
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {T t : ℝ} {a b : ℝ → A}
lemma sq_sub_norm (x y : A) : ‖x-y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real]
  have h := sq_nonneg ‖x+y‖
  rw [norm_add_sq_real] at h
  linarith
lemma pair_error (x y z w : A) :
    -(2 * ⟪x-y,z-w⟫) ≤ 2 * ((‖x‖ ^ 2 + ‖z‖ ^ 2) + (‖y‖ ^ 2 + ‖w‖ ^ 2)) := by
  have h := sq_nonneg ‖(x-y)+(z-w)‖
  rw [norm_add_sq_real] at h
  linarith [sq_sub_norm x y, sq_sub_norm z w]
omit [InnerProductSpace ℝ A] in
lemma time_norm_sq_integrable (ha : MemLp a 2 (timeMeasure T)) :
    Integrable (fun s => ‖a s‖ ^ 2) (timeMeasure T) :=
  (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
lemma timeMeasure_le (ht : t ≤ T) : timeMeasure t ≤ timeMeasure T :=
  Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl
lemma dominated_time_bound {s d : ℝ → ℝ} (ht : t ≤ T) (hd : Integrable d (timeMeasure T))
    (hn : ∀ x, 0 ≤ d x) (hs : ∀ᵐ x ∂timeMeasure T, s x ≤ d x) :
    (∫ x in Ioo 0 t, s x) ≤ ∫ x in Ioo 0 T, d x := by
  by_cases hi : Integrable s (timeMeasure t)
  · exact (integral_mono_ae hi (hd.mono_measure (timeMeasure_le ht))
      (ae_time_mono ht hs)).trans
      (integral_mono_measure (timeMeasure_le ht) (Eventually.of_forall hn) hd)
  rw [integral_undef hi]
  exact integral_nonneg hn
lemma decay_norm_integral (P : A →L[ℝ] A) (hp : ∀ n x, ‖(P ^ n) x‖ ≤ ‖x‖)
    (hl : ∀ x, Tendsto (fun n : ℕ => (P ^ n) x) atTop (𝓝 0))
    (ha : MemLp a 2 (timeMeasure T)) :
    Tendsto (fun n : ℕ => ∫ s in Ioo 0 T, ‖(P ^ n) (a s)‖ ^ 2) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence
    (F := fun n s => ‖(P^n) (a s)‖ ^ 2) (f := fun _ => (0:ℝ))
    (fun s => ‖a s‖ ^ 2)
    (fun n => (((P^n).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable).norm.pow
      (2:ℕ)))
    (time_norm_sq_integrable ha)
    (fun n => Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp n _) 2)
    (Eventually.of_forall fun s => by simpa using (hl (a s)).norm.pow 2)
  simpa only [integral_zero] using he
end TimeBounds
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma ac_linear {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A} {a b : ℝ}
    (L : A →L[ℝ] B) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => L (f t)) a b :=
  ac_by_majorant (K := ‖L‖) hf (fun x _ y _ => L.lipschitz.dist_le_mul (f x) (f y))
lemma ac_constant {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (x : A) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) a b :=
  contDiff_const.contDiffOn.absolutelyContinuousOnInterval
namespace EnergyGraph
structure Evolution (G : EnergyGraph V H Y) (T : ℝ) (x : H)
    (v : ℝ → V) (F : ℝ → Y) : Prop where
  pos : 0 < T
  state : MemLp v 2 (timeMeasure T)
  flux : MemLp F 2 (timeMeasure T)
  weak : ∀ᵐ t ∂timeMeasure T, (G.j†) x - (G.k†) (∫ s in (0:ℝ)..t, F s) = (G.j†) (G.j (v t))
variable (G : EnergyGraph V H Y)
def regular (x : H) (F : ℝ → Y) (n : ℕ) (t : ℝ) : V :=
  G.reg n ((G.j†) x - (G.k†) (∫ s in (0:ℝ)..t, F s))
def velocity (F : ℝ → Y) (n : ℕ) (t : ℝ) : V :=
  -(G.reg n ((G.k†) (F t)))
def value (x : H) (F : ℝ → Y) (n : ℕ) (t : ℝ) : H :=
  G.j (G.regular x F n t)
def filtered (n : ℕ) (y : Y) : Y := y - (G.Q ^ n) y
lemma value_zero (x : H) (F : ℝ → Y) (n : ℕ) :
    G.value x F n 0 = x - (G.R ^ n) x := by
  simp only [value, regular, intervalIntegral.integral_same, map_zero, sub_zero, G.reg_initial]
lemma velocity_pair (F : ℝ → Y) (n : ℕ) (s : ℝ) (w : V) :
    ⟪G.j (G.velocity F n s),G.j w⟫ = -⟪G.filtered n (F s), G.k w⟫ := by
  rw [velocity, map_neg, inner_neg_left, G.reg_flux, filtered]
lemma filtered_norm (n : ℕ) (y : Y) : ‖G.filtered n y‖ ≤ 2 * ‖y‖ := by
  rw [filtered, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (G.Q_power n y))
lemma filtered_limit (y : Y) : Tendsto (fun n => G.filtered n y) atTop (𝓝 y) := by
  simpa only [filtered, sub_zero] using (tendsto_const_nhds (x := y)).sub (G.Q_limit y)
variable {G} {T : ℝ} {x : H} {v : ℝ → V} {F : ℝ → Y}
namespace Evolution
variable (h : G.Evolution T x v F)
include h
lemma regular_ac (n : ℕ) :
    AbsolutelyContinuousOnInterval (G.regular x F n) 0 T := by
  unfold regular
  exact ac_linear (G.reg n) ((ac_constant ((G.j†) x) 0 T).fun_sub
    (ac_linear (G.k†) (ac_primitive (time_integrable h.pos h.flux))))
lemma value_ac (n : ℕ) :
    AbsolutelyContinuousOnInterval (G.value x F n) 0 T := by
  unfold value
  exact ac_linear G.j (h.regular_ac n)
lemma regular_derivative (n : ℕ) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (G.regular x F n) (G.velocity F n t) t := by
  filter_upwards [ae_time_primitive (time_integrable h.pos h.flux)] with t ht
  have hh := ((G.k†).hasFDerivAt.comp_hasDerivAt t ht).const_sub ((G.j†) x)
  have h' := (G.reg n).hasFDerivAt.comp_hasDerivAt t hh
  rw [map_neg] at h'
  exact h'
lemma value_derivative (n : ℕ) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (G.value x F n) (G.j (G.velocity F n t)) t := by
  filter_upwards [h.regular_derivative n] with t ht
  exact G.j.hasFDerivAt.comp_hasDerivAt t ht
lemma regular_ae :
    ∀ᵐ t ∂timeMeasure T, ∀ n, G.regular x F n t = v t - (G.P^n) (v t) := by
  filter_upwards [h.weak] with t ht
  intro n
  rw [regular, ht, G.reg_mass]
lemma grad_ae :
    ∀ᵐ t ∂timeMeasure T, ∀ n, G.k (G.regular x F n t) = G.filtered n (G.k (v t)) := by
  filter_upwards [h.regular_ae] with t ht
  intro n
  rw [ht, map_sub, G.k_P_pow, filtered]
lemma regular_limit :
    ∀ᵐ t ∂timeMeasure T, Tendsto (fun n => G.regular x F n t) atTop (𝓝 (v t)) := by
  filter_upwards [h.regular_ae] with t ht
  simp_rw [ht]
  simpa only [sub_zero] using (tendsto_const_nhds (x := v t)).sub (G.P_limit (v t))
lemma difference_energy (m n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, -(2 * ⟪(G.Q ^ m) (F s) - (G.Q ^ n) (F s),
      (G.Q ^ m) (G.k (v s)) - (G.Q ^ n) (G.k (v s))⟫)) =
      ‖G.value x F m t - G.value x F n t‖ ^ 2 -
      ‖G.value x F m 0 - G.value x F n 0‖ ^ 2 := by
  apply ac_time_ftc (ac_comp ((h.value_ac m).fun_sub (h.value_ac n)) (contDiff_norm_sq ℝ))
    _ ht
  filter_upwards [h.value_derivative m,h.value_derivative n,h.grad_ae] with s hm hn hg
  convert (hm.fun_sub hn).norm_sq using 1
  conv_rhs =>
    rw [real_inner_comm, value, value, ← map_sub G.j (G.regular x F m s) (G.regular x F n s),
      inner_sub_left, G.velocity_pair,
      G.velocity_pair, map_sub, hg, hg]
  simp only [filtered, inner_sub_left, inner_sub_right]
  ring
end Evolution
end EnergyGraph
namespace EnergyGraph
def errorRate (G : EnergyGraph V H Y) (v : ℝ → V) (F : ℝ → Y) (n : ℕ) (s : ℝ) :=
  ‖(G.Q^n) (F s)‖ ^ 2 + ‖(G.Q^n) (G.k (v s))‖ ^ 2
def errorTotal (G : EnergyGraph V H Y) (T : ℝ) (x : H) (v : ℝ → V) (F : ℝ → Y) (n : ℕ) :=
  ‖(G.R^n) x‖ ^ 2 + ∫ s in Ioo 0 T, G.errorRate v F n s
variable {G : EnergyGraph V H Y} {T : ℝ} {x : H} {v : ℝ → V} {F : ℝ → Y}
namespace Evolution
variable (h : G.Evolution T x v F)
include h
lemma rate_integrable (n : ℕ) : Integrable (G.errorRate v F n) (timeMeasure T) :=
  (time_norm_sq_integrable (h.flux.continuousLinearMap_comp (G.Q ^ n))).add
    (time_norm_sq_integrable ((h.state.continuousLinearMap_comp G.k).continuousLinearMap_comp
      (G.Q ^ n)))
lemma error_limit : Tendsto (G.errorTotal T x v F) atTop (𝓝 0) := by
  have h₁ := decay_norm_integral G.Q G.Q_power G.Q_limit h.flux
  have h₂ := decay_norm_integral G.Q G.Q_power G.Q_limit
    (h.state.continuousLinearMap_comp G.k)
  have ht := ((G.R_limit x).norm.pow 2).add (h₁.add h₂)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at ht
  apply ht.congr
  intro n
  exact congrArg (_ + ·) (integral_add
    (time_norm_sq_integrable (h.flux.continuousLinearMap_comp (G.Q ^ n)))
    (time_norm_sq_integrable ((h.state.continuousLinearMap_comp G.k).continuousLinearMap_comp
      (G.Q ^ n)))).symm
lemma difference_bound (m n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (G.value x F m t) (G.value x F n t) ^ 2 ≤
      2 * (G.errorTotal T x v F m + G.errorTotal T x v F n) := by
  have he := h.difference_energy m n ht
  have hd : Integrable (fun s => 2 * (G.errorRate v F m s + G.errorRate v F n s))
      (timeMeasure T) := ((h.rate_integrable m).add (h.rate_integrable n)).const_mul 2
  have hl := dominated_time_bound (s := fun s => -(2 *
      ⟪(G.Q ^ m) (F s) - (G.Q ^ n) (F s),
        (G.Q ^ m) (G.k (v s)) - (G.Q ^ n) (G.k (v s))⟫))
    ht.2 hd (by intro s; unfold errorRate; positivity)
    (Eventually.of_forall fun s => pair_error _ _ _ _)
  rw [he, integral_const_mul, integral_add (h.rate_integrable m) (h.rate_integrable n),
    G.value_zero, G.value_zero, sub_sub_sub_cancel_left] at hl
  rw [dist_eq_norm]
  unfold errorTotal
  linarith [sq_sub_norm ((G.R ^ n) x) ((G.R ^ m) x)]
lemma uniform_value_limit :
    ∃ u : ℝ → H, TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T) :=
  uniform_limit_of_error h.error_limit (fun m n _ ht => h.difference_bound m n ht)
theorem continuous_representative :
    ∃ u : ℝ → H, ContinuousOn u (Icc 0 T) ∧ u 0 = x ∧
      u =ᵐ[timeMeasure T] (fun t => G.j (v t)) ∧
      TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T) := by
  obtain ⟨u,hu⟩ := h.uniform_value_limit
  refine ⟨u,hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (h.value_ac n).continuousOn.mono Icc_subset_uIcc)), ?_, ?_, hu⟩
  · apply tendsto_nhds_unique (hu.tendsto_at (left_mem_Icc.mpr h.pos.le))
    simp_rw [G.value_zero]
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub (G.R_limit x)
  filter_upwards [h.regular_limit, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t hl ht
  exact tendsto_nhds_unique (hu.tendsto_at (Ioo_subset_Icc_self ht))
    ((G.j.continuous.tendsto _).comp hl)
end Evolution
end EnergyGraph
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
section Moments
variable {m n : ℝ → ℝ} {a b c : ℝ}
lemma primitive_by_parts (hab : a < b) (hn : IntegrableOn n (Ioo a b))
    (c : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hz : η b = 0) :
    (∫ t in Ioo a b, (c - ∫ s in a..t, n s) * deriv η t) =
      (∫ t in Ioo a b, n t * η t) - c * η a := by
  let f := fun t => c - ∫ s in a..t, n s
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
  have hf : AbsolutelyContinuousOnInterval f a b := (ac_constant c a b).fun_sub (ac_primitive hi)
  have h := hf.integral_mul_deriv_eq_deriv_mul hη.contDiffOn.absolutelyContinuousOnInterval
  rw [hz, mul_zero, show f a = c by simp [f], intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at h
  have he : (∫ t in Ioo a b, deriv f t * η t) = -(∫ t in Ioo a b, n t * η t) := by
    rw [← integral_neg]
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    have hd : HasDerivAt f (-n t) t :=
      (ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) a left_mem_uIcc).const_sub c
    rw [hd.deriv, neg_mul]
  rw [he] at h
  exact h.trans (by ring)
lemma continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    ContDiff ℝ 1 (fun t => ∫ s in a..t, f s) ∧ deriv (fun t => ∫ s in a..t, f s) = f := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he := funext (fun t => (hd t).deriv)
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by rw [he]; exact hf⟩,
    he⟩
lemma scalar_moment (hab : a < b) (hm : IntegrableOn m (Ioo a b))
    (hn : IntegrableOn n (Ioo a b))
    (h : ∀ η, ContDiff ℝ 1 η → η b = 0 →
      (∫ t in Ioo a b, m t * deriv η t) = (∫ t in Ioo a b, n t * η t) - c * η a) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), m t = c - ∫ s in a..t, n s := by
  let f := fun t => c - ∫ s in a..t, n s
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
  have hf : AbsolutelyContinuousOnInterval f a b := (ac_constant c a b).fun_sub (ac_primitive hi)
  have hf' : IntegrableOn f (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hf.continuousOn.intervalIntegrable
  have hz : ∀ᵐ t ∂volume.restrict (Ioo a b), (m-f) t = 0 := by
    have hi' := (hm.sub hf').integrableOn (s := Ioo a b)
    have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hi'.locallyIntegrableOn (by
        intro g hg _ _
        obtain ⟨hη,hη'⟩ := continuous_primitive hg.continuous b
        have he := (h _ hη (by simp)).trans
          (primitive_by_parts hab hn c hη (by simp)).symm
        rw [hη'] at he
        have hmul (w : ℝ → ℝ) (hw : IntegrableOn w (Ioo a b)) :
            IntegrableOn (fun t => w t * g t) (Ioo a b) :=
          hw.mul_continuousOn_of_subset hg.continuous.continuousOn measurableSet_Ioo
            isCompact_Icc Ioo_subset_Icc_self
        change (∫ t in Ioo a b, m t * g t) = ∫ t in Ioo a b, f t * g t at he
        simp only [Pi.sub_apply, smul_eq_mul, mul_comm (g _), sub_mul]
        rw [integral_sub (hmul m hm) (hmul f hf'), he, sub_self])
    filter_upwards [hz,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with t ht ht'
    exact ht ht'
  exact hz.mono fun _ h' => sub_eq_zero.mp h'
end Moments
lemma grad_continuous (hφ : ContDiff ℝ 1 φ₀) (i : Fin (N+1)) :
    Continuous (fun x => Sobolev.grad φ₀ x i) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma grad_memL2 (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ₀) (i : Fin (N+1)) :
    MemLp (fun x => Sobolev.grad φ₀ x i) 2 (volume.restrict Ω) :=
  memL2_continuous hΩ (grad_continuous hφ i)
lemma slice_grad (hφ : ContDiff ℝ 1 φ) (x : E (N+1)) (t : ℝ) (i : Fin (N+1)) :
    Sobolev.grad (fun y => φ (y,t)) x i = partialX φ (x,t) i := by
  have h := (hφ.differentiable one_ne_zero (x,t)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  unfold Sobolev.grad
  change fderiv ℝ (φ ∘ fun y => (id y,t)) x (EuclideanSpace.single i 1) = _
  rw [h.fderiv]
  rfl
def tensor (φ₀ : E (N+1) → ℝ) (η : ℝ → ℝ) (p : E (N+1) × ℝ) : ℝ :=
  φ₀ p.1 * η p.2
lemma tensor_smooth (hφ : ContDiff ℝ 1 φ₀) (hη : ContDiff ℝ 1 η) :
    ContDiff ℝ 1 (tensor φ₀ η) := (hφ.comp contDiff_fst).mul (hη.comp contDiff_snd)
lemma tensor_partialT (hφ : ContDiff ℝ 1 φ₀) (hη : ContDiff ℝ 1 η) (p : E (N+1) × ℝ) :
    partialT (tensor φ₀ η) p = φ₀ p.1 * deriv η p.2 :=
  (time_derivative (tensor_smooth hφ hη) p.1 p.2).unique
    ((hη.differentiable one_ne_zero p.2).hasDerivAt.const_mul (φ₀ p.1))
lemma tensor_partialX (hφ : ContDiff ℝ 1 φ₀) (hη : ContDiff ℝ 1 η)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (tensor φ₀ η) p i = Sobolev.grad φ₀ p.1 i * η p.2 := by
  rw [← slice_grad (tensor_smooth hφ hη) p.1 p.2 i]
  change fderiv ℝ (fun y => φ₀ y * η p.2) p.1 (EuclideanSpace.single i 1) = _
  rw [((hφ.differentiable one_ne_zero p.1).hasFDerivAt.mul_const (η p.2)).fderiv,
    smul_apply, smul_eq_mul, mul_comm]
  rfl
lemma spatial_prod_eq (Ω : Set (E (N+1))) (I : Set ℝ) :
    (volume.restrict (Ω ×ˢ I)) = (volume.restrict Ω).prod (volume.restrict I) :=
  (Measure.prod_restrict Ω I).symm
lemma time_integral_of_product {I : Set ℝ} (hu : IntegrableOn u (Ω ×ˢ I)) :
    IntegrableOn (fun t => ∫ x in Ω, u (x,t)) I := by
  unfold IntegrableOn at hu
  rw [spatial_prod_eq] at hu
  exact hu.integral_prod_right
lemma time_separate {I : Set ℝ} {f : E (N+1) × ℝ → ℝ} {z : ℝ → ℝ}
    (hu : IntegrableOn u (Ω ×ˢ I)) (h : ∀ p, u p = f p * z p.2) :
    (∫ p in Ω ×ˢ I, u p) = ∫ t in I, (∫ x in Ω, f (x,t)) * z t := by
  unfold IntegrableOn at hu
  rw [spatial_prod_eq] at hu ⊢
  rw [integral_prod_symm _ hu]
  apply integral_congr_ae
  filter_upwards with t
  simp_rw [h, integral_mul_const]
lemma tensor_terms (hΩ : Bornology.IsBounded Ω)
    (hu : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
    (hF : ∀ i, MemLp (fun p => F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
    (hφ : ContDiff ℝ 1 φ₀) (hη : ContDiff ℝ 1 η) :
    (∫ p in Ω ×ˢ Ioo a b, u p * partialT (tensor φ₀ η) p) =
      (∫ t in Ioo a b, (∫ x in Ω, u (x,t) * φ₀ x) * deriv η t) ∧
    (∫ p in Ω ×ˢ Ioo a b, ∑ i, F p i * partialX (tensor φ₀ η) p i) =
      (∫ t in Ioo a b, (∫ x in Ω, ∑ i, F (x,t) i * Sobolev.grad φ₀ x i) * η t) := by
  have hb := hΩ.prod (Metric.isBounded_Ioo a b)
  have hs := tensor_smooth hφ hη
  constructor
  · refine time_separate (f := fun p => u p * φ₀ p.1) (z := deriv η)
      (hu.integrable_mul (memL2_continuous hb (continuous_partialT hs))) ?_
    intro p
    rw [tensor_partialT hφ hη, mul_assoc]
  · refine time_separate (f := fun p => ∑ i, F p i * Sobolev.grad φ₀ p.1 i) (z := η)
      (integrable_finsetSum _ fun i _ => (hF i).integrable_mul
        (memL2_continuous hb (continuous_partialX hs i))) ?_
    intro p
    simp_rw [Finset.sum_mul, tensor_partialX hφ hη, mul_assoc]
lemma tensor_moments_integrable (hΩ : Bornology.IsBounded Ω)
    (hu : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
    (hF : ∀ i, MemLp (fun p => F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
    (hφ : ContDiff ℝ 1 φ₀) :
    IntegrableOn (fun t => ∫ x in Ω, u (x,t) * φ₀ x) (Ioo a b) ∧
    IntegrableOn (fun t => ∫ x in Ω, ∑ i, F (x,t) i * Sobolev.grad φ₀ x i) (Ioo a b) := by
  have hb := hΩ.prod (Metric.isBounded_Ioo a b)
  constructor
  · apply time_integral_of_product (u := fun p => u p * φ₀ p.1)
    exact hu.integrable_mul (memL2_continuous hb (hφ.continuous.comp continuous_fst))
  · apply time_integral_of_product (u := fun p => ∑ i, F p i * Sobolev.grad φ₀ p.1 i)
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_mul
      (memL2_continuous hb ((grad_continuous hφ i).comp continuous_fst))
theorem Neumann.moment (h : Neumann Ω T u₀ u F) (hΩ : Bornology.IsBounded Ω)
    (hT : 0 < T) (_hu₀ : MemLp u₀ 2 (volume.restrict Ω))
    (hu : MemLp u 2 (cylinder Ω T))
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T))
    {φ : E (N+1) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∀ᵐ t ∂timeMeasure T, (∫ x in Ω, u (x,t) * φ x) = (∫ x in Ω, u₀ x * φ x) -
      ∫ s in (0:ℝ)..t, ∫ x in Ω, ∑ i, F (x,s) i * Sobolev.grad φ x i := by
  obtain ⟨hm,hn⟩ := tensor_moments_integrable (a := 0) (b := T) hΩ hu hF hφ
  apply scalar_moment hT hm hn
  intro η hη hz
  obtain ⟨hl,hr⟩ := tensor_terms (a := 0) (b := T) hΩ hu hF hφ hη
  have he := h (tensor φ η) (tensor_smooth hφ hη) (by intro x _; simp [tensor,hz])
  have h₀ : (∫ x in Ω, u₀ x * tensor φ η (x,0)) = (∫ x in Ω, u₀ x * φ x) * η 0 := by
    simp_rw [tensor, ← mul_assoc, integral_mul_const]
  rw [spaceTime, hl, hr, h₀] at he
  exact he
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
section Weak
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {U : ℕ → X → ℝ} {u : X → ℝ}
structure Weak (μ : Measure X) (U : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  seq : ∀ j, MemLp (U j) 2 μ
  dst : MemLp u 2 μ
  bd : ∃ M : ℝ, ∀ j, ‖asL2 μ (U j)‖ ≤ M
  lim : ∀ h : X → ℝ, MemLp h 2 μ →
    Tendsto (fun j => ∫ x, U j x * h x ∂μ) atTop (𝓝 (∫ x, u x * h x ∂μ))
lemma Weak.subseq (w : Weak μ U u) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Weak μ (fun j => U (σ j)) u := by
  obtain ⟨M,hm⟩ := w.bd
  exact ⟨fun _ => w.seq _,w.dst,⟨M,fun _ => hm _⟩,
    fun h hh => (w.lim h hh).comp hs.tendsto_atTop⟩
lemma Weak.weak_pair (w : Weak μ U u) (h : Lp ℝ 2 μ) :
    Tendsto (fun j => ⟪asL2 μ (U j),h⟫) atTop (𝓝 ⟪asL2 μ u,h⟫) := by
  have wh := w.lim h (Lp.memLp h)
  simp_rw [← fun j => asL2_inner (w.seq j) (Lp.memLp h),← asL2_inner w.dst (Lp.memLp h),
    asL2_coe] at wh
  exact wh
lemma weak_of_pair (Z : Lp ℝ 2 μ) (hU : ∀ j, MemLp (U j) 2 μ)
    {M : ℝ} (hm : ∀ j, ‖asL2 μ (U j)‖ ≤ M)
    (h : ∀ y : Lp ℝ 2 μ, Tendsto (fun j => ⟪asL2 μ (U j),y⟫) atTop (𝓝 ⟪Z,y⟫)) :
    Weak μ U Z := by
  refine ⟨hU,Lp.memLp _,⟨M,hm⟩,fun g hg => ?_⟩
  have hv := h (asL2 μ g)
  have he : ⟪Z,asL2 μ g⟫ = ∫ x, Z x * g x ∂μ := by
    simpa only [asL2_coe] using asL2_inner (Lp.memLp Z) hg
  simp_rw [fun j => asL2_inner (hU j) hg,he] at hv
  exact hv
lemma Weak.add {V : ℕ → X → ℝ} {v : X → ℝ}
    (w : Weak μ U u) (w' : Weak μ V v) :
    Weak μ (fun j x => U j x + V j x) (fun x => u x + v x) := by
  obtain ⟨B,hb⟩ := w.bd
  obtain ⟨C,hc⟩ := w'.bd
  refine ⟨fun j => (w.seq j).add (w'.seq j),w.dst.add w'.dst,⟨B+C,?_⟩,?_⟩
  · intro j
    change ‖asL2 μ (U j + V j)‖ ≤ _
    rw [asL2_add (w.seq j) (w'.seq j)]
    exact (norm_add_le _ _).trans (add_le_add (hb j) (hc j))
  · intro h hh
    have hi {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
        (∫ x, (f x + g x) * h x ∂μ) = (∫ x, f x*h x ∂μ) + ∫ x, g x*h x ∂μ := by
      simp only [add_mul]
      exact integral_add (hf.integrable_mul hh) (hg.integrable_mul hh)
    simp_rw [fun j => hi (w.seq j) (w'.seq j),hi w.dst w'.dst]
    exact (w.lim _ hh).add (w'.lim _ hh)
lemma Weak.const (hf : MemLp u 2 μ) : Weak μ (fun _ => u) u :=
  ⟨fun _ => hf,hf,⟨_,fun _ => le_rfl⟩,fun _ _ => tendsto_const_nhds⟩
theorem collect_weak {ι : Type} [Fintype ι] (f : ι → ℕ → X → ℝ)
    (hf : ∀ i j, MemLp (f i j) 2 μ)
    (hb : ∀ i, ∃ B : ℝ, ∀ j, ‖asL2 μ (f i j)‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ι → X → ℝ, ∀ i, Weak μ (fun j => f i (σ j)) (g i) := by
  classical
  choose B hB using hb
  let Y := PiLp 2 (fun _ : ι => Lp ℝ 2 μ)
  let F (j) : Y := WithLp.toLp 2 (fun i => asL2 μ (f i j))
  have bd (j) : ‖F j‖ ≤ Real.sqrt (∑ i, B i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2
  obtain ⟨σ,y,hs,_,hy⟩ := Sobolev.weak_subseq F _ bd
  refine ⟨σ,hs,fun i => y i,fun i => weak_of_pair (y i) (fun j => hf _ _) (fun j => hB i _) ?_⟩
  intro h
  have he (z : Y) : ⟪z,PiLp.single 2 i h⟫ = ⟪z i,h⟫ := by
    rw [PiLp.inner_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have ht := hy (PiLp.single 2 i h)
  simp_rw [he] at ht
  exact ht
lemma L2_mono {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : ‖asL2 μ f‖ ≤ ‖asL2 μ g‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [asL2_norm_sq hf,asL2_norm_sq hg]
  apply integral_mono_ae hf.integrable_sq hg.integrable_sq
  filter_upwards [h] with x hx
  simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
lemma strong_dominated (hU : ∀ j, MemLp (U j) 2 μ) (hu : MemLp u 2 μ)
    {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |U j x| ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => U j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => asL2 μ (U j)) atTop (𝓝 (asL2 μ u)) := by
  apply (asL2_tendsto_iff U hU hu).mpr
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun x => (g x + |u x|)^2)
    (fun j => ((hU j).sub hu).integrable_sq.aestronglyMeasurable)
    (hg.add hu.abs).integrable_sq ?_ ?_
  · intro j
    filter_upwards [hb j] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (U j x) (u x)).trans
      (add_le_add_left hx _)) 2
  · filter_upwards [ht] with x hx
    simpa using (hx.sub tendsto_const_nhds (b := u x)).pow 2
lemma Weak.test (w : Weak μ U u) {v : X → ℝ} {V : ℕ → X → ℝ}
    (hV : ∀ j, MemLp (V j) 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun j => asL2 μ (V j)) atTop (𝓝 (asL2 μ v))) :
    Tendsto (fun j => ∫ x, U j x * V j x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  obtain ⟨B,hb⟩ := w.bd
  have hh : Tendsto (fun j => ⟪asL2 μ (U j),asL2 μ (V j)-asL2 μ v⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))) ?_
    simpa using ((ht.sub tendsto_const_nhds (b := asL2 μ v)).norm).const_mul B
  have hy := hh.add (w.weak_pair (asL2 μ v))
  simpa only [inner_sub_right,sub_add_cancel,zero_add,fun j => asL2_inner (w.seq j) (hV j),
    asL2_inner w.dst hv] using hy
lemma mul_asL2 {f a : X → ℝ} {B : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ B)
    (hf : MemLp f 2 μ) :
    ‖asL2 μ (fun x => a x * f x)‖ ≤ |B| * ‖asL2 μ f‖ := by
  have hm : MemLp (B • f) 2 μ := hf.const_smul B
  have hi : ‖asL2 μ (B • f)‖ = |B| * ‖asL2 μ f‖ := by
    rw [asL2_smul B hf,norm_smul,Real.norm_eq_abs]
  rw [← hi]
  apply L2_mono (memL2_mul ha hb hf) hm
  filter_upwards [hb] with x hx
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _)
theorem Weak.mul {a : X → ℝ} {A : ℕ → X → ℝ} {B : ℝ} (w : Weak μ U u)
    (hA : ∀ j, AEStronglyMeasurable (A j) μ) (ha : AEStronglyMeasurable a μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |A j x| ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (a x))) :
    Weak μ (fun j x => A j x * U j x) (fun x => a x * u x) := by
  have hb' : ∀ᵐ x ∂μ, |a x| ≤ B := by
    filter_upwards [ht,ae_all_iff.mpr hb] with x hx hy
    exact le_of_tendsto hx.abs (Eventually.of_forall hy)
  obtain ⟨M,hm⟩ := w.bd
  refine ⟨fun j => memL2_mul (hA j) (hb j) (w.seq j),memL2_mul ha hb' w.dst,⟨|B| * M,?_⟩,?_⟩
  · intro j
    exact (mul_asL2 (hA j) (hb j) (w.seq j)).trans
      (mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _))
  · intro h hh
    have h1 (j) := memL2_mul (hA j) (hb j) hh
    have h2 := memL2_mul ha hb' hh
    have h3 : MemLp (fun x => B * |h x|) 2 μ := hh.abs.const_smul B
    have h4 (j) : ∀ᵐ x ∂μ, |A j x * h x| ≤ B * |h x| := by
      filter_upwards [hb j] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have h5 := strong_dominated h1 h2 h3 h4 (ht.mono fun x hx => hx.mul_const (h x))
    simpa only [mul_assoc,mul_left_comm,mul_comm] using w.test h1 h2 h5
lemma Weak.unique {v : X → ℝ} (w : Weak μ U u) (w' : Weak μ U v) :
    asL2 μ u = asL2 μ v := by
  apply ext_inner_right ℝ
  intro y
  exact tendsto_nhds_unique (w.weak_pair y) (w'.weak_pair y)
lemma Weak.asL2_tendsto (w : Weak μ U u) (hc : CauchySeq (fun j => asL2 μ (U j))) :
    Tendsto (fun j => asL2 μ (U j)) atTop (𝓝 (asL2 μ u)) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have he : asL2 μ u = v := by
    apply ext_inner_right ℝ
    intro y
    exact tendsto_nhds_unique (w.weak_pair y) (hv.inner tendsto_const_nhds)
  rwa [he]
lemma asL2_congr {f g : X → ℝ} (hf : MemLp f 2 μ) (h : f =ᵐ[μ] g) :
    asL2 μ f = asL2 μ g := by
  have hg := hf.ae_eq h
  rw [asL2_eq hf,asL2_eq hg]
  exact Lp.ext ((hf.coeFn_toLp.trans h).trans hg.coeFn_toLp.symm)
lemma asL2_ae (h : MemLp u 2 μ) : ⇑(asL2 μ u) =ᵐ[μ] u := by
  rw [asL2_eq h]
  exact h.coeFn_toLp
lemma Weak.congr {V : ℕ → X → ℝ} {v : X → ℝ} (w : Weak μ U u)
    (h1 : ∀ j, U j =ᵐ[μ] V j) (h2 : u =ᵐ[μ] v) : Weak μ V v := by
  obtain ⟨M,hm⟩ := w.bd
  refine ⟨fun j => (w.seq j).ae_eq (h1 j),w.dst.ae_eq h2,⟨M,?_⟩,?_⟩
  · intro j
    rw [← asL2_congr (w.seq j) (h1 j)]
    exact hm j
  · intro φ hφ
    have he (j) : (∫ x, U j x*φ x ∂μ) = ∫ x, V j x*φ x ∂μ :=
      integral_congr_ae ((h1 j).mul (EventuallyEq.refl (ae μ) φ))
    rw [← integral_congr_ae (show (fun x => u x * φ x) =ᵐ[μ] fun x => v x * φ x from
      h2.mul (EventuallyEq.refl (ae μ) φ))]
    simp_rw [← he]
    exact w.lim φ hφ
end Weak
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {u₀ : Sp N} {u : Field N} {F : Flow N}
    {U : ℕ → Field N} {G W : ℕ → Flow N} {φ : Sp N}
def cutoffTest (φ : Sp N) (t : ℝ) (i : Fin (N+1)) : Field N :=
  {p | p.2 ∈ Ioo (0:ℝ) t}.indicator (fun p => Sobolev.grad φ p.1 i)
lemma cutoff_mem (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) (i : Fin (N+1)) : MemLp (cutoffTest φ t i) 2 (cylinder Ω T) :=
  (memL2_cyl hΩ ((grad_continuous hφ i).comp continuous_fst)).indicator
    (measurable_snd measurableSet_Ioo)
lemma cutoff_le (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) (i : Fin (N+1)) : ‖asL2 (cylinder Ω T) (cutoffTest φ t i)‖ ≤
      ‖asL2 (cylinder Ω T) (fun p => Sobolev.grad φ p.1 i)‖ := by
  apply L2_mono (cutoff_mem hΩ hφ t i) (memL2_cyl hΩ ((grad_continuous hφ i).comp continuous_fst))
  filter_upwards with p
  by_cases h : p.2 ∈ Ioo (0:ℝ) t <;> simp only [cutoffTest,Set.indicator,mem_ofPred_eq,h,ite_true,ite_false] <;> simp
def cumPair (Ω : Set (E (N+1))) (T : ℝ) (φ : Sp N) (F : Flow N) (t : ℝ) :=
  ∑ i, ∫ p, F p i * cutoffTest φ t i p ∂cylinder Ω T
lemma cumPair_eq (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    cumPair Ω T φ F t =
      ∫ s in (0:ℝ)..t, ∫ x in Ω, ∑ i, F (x,s) i * Sobolev.grad φ x i := by
  have hi (i) : Integrable (fun p => F p i * cutoffTest φ t i p) (cylinder Ω T) :=
    (hF i).integrable_mul (cutoff_mem hΩ hφ t i)
  unfold cumPair
  rw [← integral_finsetSum _ (fun i _ => hi i),intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]
  have h := integrable_finsetSum Finset.univ (fun i _ => hi i)
  rw [cylinder_prod] at h ⊢
  rw [integral_prod_symm _ h]
  let g := fun s : ℝ => ∫ x in Ω, ∑ i, F (x,s) i * Sobolev.grad φ x i
  have he (s : ℝ) : (∫ x in Ω, ∑ i, F (x,s) i * cutoffTest φ t i (x,s)) =
      (Ioo 0 t).indicator g s := by
    by_cases hs : s ∈ Ioo 0 t <;> simp only [cutoffTest,Set.indicator,mem_ofPred_eq,hs,ite_true,ite_false,g]
    simp
  simp_rw [he]
  unfold timeMeasure
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right
    (Ioo_subset_Ioo_right ht.2.le)]
lemma Neumann_probes (hΩ : Bornology.IsBounded Ω) (hT : 0 < T) (hφ : ContDiff ℝ 1 φ)
    (h₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : MemLp u 2 (cylinder Ω T))
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T)) (h : Neumann Ω T u₀ u F) :
    ∀ᵐ t ∂timeMeasure T, probe Ω φ u t = moment Ω u₀ φ - cumPair Ω T φ F t := by
  filter_upwards [probe_eq hu (memL2_continuous hΩ hφ.continuous),
    h.moment hΩ hT h₀ hu hF hφ,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T))]
    with t he he' ht
  rw [he,cumPair_eq hΩ hφ hF ht]
  exact he'
def WeakFlow (Ω : Set (E (N+1))) (T : ℝ) (W : ℕ → Flow N) (F : Flow N) :=
  ∀ i, Weak (cylinder Ω T) (fun j p => W j p i) (fun p => F p i)
lemma WeakFlow.seq (w : WeakFlow Ω T W F) (j) (i) :
    MemLp (fun p => W j p i) 2 (cylinder Ω T) := (w i).seq j
lemma WeakFlow.dst (w : WeakFlow Ω T W F) (i) :
    MemLp (fun p => F p i) 2 (cylinder Ω T) := (w i).dst
lemma WeakFlow.subseq (w : WeakFlow Ω T W F) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    WeakFlow Ω T (fun j => W (σ j)) F := fun i => (w i).subseq hs
lemma WeakFlow.cumBound (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (w : WeakFlow Ω T W F) : ∃ M : ℝ, ∀ j t, |cumPair Ω T φ (W j) t| ≤ M := by
  choose B hB using (fun i => (w i).bd)
  refine ⟨∑ i, B i * ‖asL2 (cylinder Ω T) (fun p => Sobolev.grad φ p.1 i)‖,fun j t => ?_⟩
  unfold cumPair
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← asL2_inner (w.seq j i) (cutoff_mem hΩ hφ t i),← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hB i j) (cutoff_le hΩ hφ t i)
    (norm_nonneg _) ((norm_nonneg _).trans (hB i j)))
lemma pair_flow (w : WeakFlow Ω T W F) {H : Flow N}
    (hH : ∀ i, MemLp (fun p => H p i) 2 (cylinder Ω T)) :
    Tendsto (fun j => ∫ p, ∑ i, W j p i * H p i ∂cylinder Ω T) atTop
      (𝓝 (∫ p, ∑ i, F p i * H p i ∂cylinder Ω T)) := by
  have he (K : Flow N) (hk : ∀ i, MemLp (fun p => K p i) 2 (cylinder Ω T)) :
      (∫ p, ∑ i, K p i * H p i ∂cylinder Ω T) =
        ∑ i, ∫ p, K p i * H p i ∂cylinder Ω T :=
    integral_finsetSum _ (fun i _ => (hk i).integrable_mul (hH i))
  simp_rw [he F w.dst,fun j => he (W j) (w.seq j)]
  exact tendsto_finsetSum _ fun i _ => (w i).lim _ (hH i)
theorem limit_neumann (hΩ : Bornology.IsBounded Ω) (wu : Weak (cylinder Ω T) U u)
    (wf : WeakFlow Ω T W F) (hne : ∀ j, Neumann Ω T u₀ (U j) (W j)) :
    Neumann Ω T u₀ u F := by
  intro ψ hψ ht
  have hl := wu.lim _ (memL2_cyl hΩ (continuous_partialT hψ))
  have hr := (pair_flow wf (H := partialX ψ) (memL2_dx hΩ hψ)).sub_const
    (∫ x in Ω, u₀ x * ψ (x,0))
  exact tendsto_nhds_unique hl (hr.congr fun j => (hne j ψ hψ ht).symm)
theorem strong_probes (hΩ : Bornology.IsBounded Ω) (hT : 0 < T) (hφ : ContDiff ℝ 1 φ)
    (h₀ : MemLp u₀ 2 (volume.restrict Ω)) (wu : Weak (cylinder Ω T) U u)
    (wf : WeakFlow Ω T W F) (hne : ∀ j, Neumann Ω T u₀ (U j) (W j)) :
    Tendsto (fun j => component Ω T φ (U j)) atTop (𝓝 (component Ω T φ u)) := by
  have he (j) := Neumann_probes hΩ hT hφ h₀ (wu.seq j) (wf.seq j) (hne j)
  have he' := Neumann_probes hΩ hT hφ h₀ wu.dst wf.dst (limit_neumann hΩ wu wf hne)
  obtain ⟨M,hm⟩ := wf.cumBound hΩ hφ
  let _ : IsFiniteMeasure (timeMeasure T) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  apply strong_dominated (fun j => probe_l2 (wu.seq j) φ) (probe_l2 wu.dst φ)
    (memLp_const (|moment Ω u₀ φ|+M))
  · intro j
    filter_upwards [he j] with t ht
    rw [ht]
    exact (abs_sub _ _).trans (add_le_add_right (hm j t) _)
  · filter_upwards [ae_all_iff.mpr he,he'] with t ht ht'
    simp_rw [ht,ht']
    exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ =>
      (wf i).lim _ (cutoff_mem hΩ hφ t i))
theorem parabolic_compact (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (h₀ : MemLp u₀ 2 (volume.restrict Ω)) (wu : Weak (cylinder Ω T) U u)
    (wf : WeakFlow Ω T W F) (hne : ∀ j, Neumann Ω T u₀ (U j) (W j))
    (hg : ∀ j, InGraph Ω T (U j) (G j)) {M : ℝ}
    (hM : ∀ j, total Ω T (U j) (G j) ≤ M) :
    Tendsto (fun j => asL2 (cylinder Ω T) (U j)) atTop (𝓝 (asL2 (cylinder Ω T) u)) :=
  wu.asL2_tendsto (strong_of_probes hΩ hg hM fun _ hφ =>
    (strong_probes hΩ.2.2.1 hT hφ h₀ wu wf hne).cauchySeq)
variable {g : Flow N}
lemma jet_pairing (hu : MemLp u 2 (cylinder Ω T)) (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (Y : TrialSpace Ω T) :
    ⟪jet (cylinder Ω T) (cylinder Ω T) u g,Y⟫ =
      (∫ p, u p * Y.fst p ∂cylinder Ω T) + ∑ i, ∫ p, g p i * Y.snd i p ∂cylinder Ω T := by
  have h := jet_inner (v := g) (v' := fun p i => Y.snd i p) hu (Lp.memLp Y.fst) hg
    (fun i => Lp.memLp (Y.snd i))
  rw [jet_rep] at h
  exact h
theorem graph_closure (hΩ : Bornology.IsBounded Ω) (h : InGraph Ω T u g) :
    jet (cylinder Ω T) (cylinder Ω T) u g ∈ (smoothGraph hΩ T).topologicalClosure := by
  obtain ⟨hu,hg,f,hf,hfu,hfg⟩ := h
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro Y hY
  rw [jet_pairing hu hg]
  have hx := asL2_pair_limit (fun j => memL2_cyl hΩ (hf j).continuous) hu (Lp.memLp Y.fst) hfu
  have hy := tendsto_finsetSum Finset.univ fun i _ =>
    asL2_pair_limit (F := fun j p => partialX (f j) p i)
      (fun j => memL2_dx hΩ (hf j) i) (hg i) (Lp.memLp (Y.snd i)) (hfg i)
  apply tendsto_nhds_unique (hx.add hy)
  apply (tendsto_const_nhds (x := (0:ℝ))).congr
  intro j
  have he := ((smoothGraph hΩ T).mem_orthogonal Y).mp hY
    (smoothJet Ω T (f j)) ⟨f j,hf j,rfl⟩
  unfold smoothJet at he
  rw [jet_pairing (memL2_cyl hΩ (hf j).continuous) (memL2_dx hΩ (hf j))] at he
  exact he.symm
lemma inGraph_of_closure (hΩ : Bornology.IsBounded Ω)
    (hu : MemLp u 2 (cylinder Ω T)) (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (h : jet (cylinder Ω T) (cylinder Ω T) u g ∈ (smoothGraph hΩ T).topologicalClosure) :
    InGraph Ω T u g := by
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp
    (show jet (cylinder Ω T) (cylinder Ω T) u g ∈ closure (smoothGraph hΩ T : Set _) from h)
  choose φ hφ he using (show ∀ j, ∃ φ, ContDiff ℝ 1 φ ∧ smoothJet Ω T φ = z j from hz)
  refine ⟨hu,hg,φ,hφ,?_⟩
  exact jet_limit (F := φ) (V := fun j => partialX (φ j))
    (fun j => memL2_cyl hΩ (hφ j).continuous) (fun j => memL2_dx hΩ (hφ j)) hu hg
    (hl.congr fun j => (he j).symm)
theorem graph_limit (hΩ : Bornology.IsBounded Ω) (wu : Weak (cylinder Ω T) U u)
    (wg : WeakFlow Ω T G g) (h : ∀ j, InGraph Ω T (U j) (G j)) : InGraph Ω T u g := by
  apply inGraph_of_closure hΩ wu.dst wg.dst
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro Y hY
  rw [jet_pairing wu.dst wg.dst]
  have hx := wu.lim _ (Lp.memLp Y.fst)
  have hy := tendsto_finsetSum Finset.univ fun i _ => (wg i).lim _ (Lp.memLp (Y.snd i))
  apply tendsto_nhds_unique (hx.add hy)
  apply (tendsto_const_nhds (x := (0:ℝ))).congr
  intro j
  have he := graph_closure hΩ (h j)
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal'] at he
  have hi := he Y hY
  rw [jet_pairing (wu.seq j) (wg.seq j)] at hi
  exact hi.symm
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev ST (N : ℕ) := E (N+1) × ℝ
variable {U : ℕ → Field N} {u v : Field N}
def zeroExt (Ω : Set (E (N+1))) (T : ℝ) (u : Field N) : Field N :=
  (spaceTime Ω T).indicator u
def lag (Ω : Set (E (N+1))) (T d : ℝ) (u : Field N) (p : ST N) :=
  zeroExt Ω T u (p - (0,d))
lemma spaceTime_meas (hm : MeasurableSet Ω) (T : ℝ) :
    MeasurableSet (spaceTime Ω T) := hm.prod measurableSet_Ioo
lemma ext_mem (hm : MeasurableSet Ω) (hu : MemLp u 2 (cylinder Ω T)) :
    MemLp (zeroExt Ω T u) 2 volume :=
  (memLp_indicator_iff_restrict (spaceTime_meas hm T)).mpr hu
lemma time_translate (d : ℝ) :
    MeasurePreserving (fun p : ST N => p - (0,d)) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure (E (N+1)))).prod
    (measurePreserving_sub_right volume d)
  have he : (fun p : ST N => p - (0,d)) = Prod.map id (fun s => s - d) := by
    ext p <;> simp
  rw [he,Measure.volume_eq_prod]
  exact h
lemma lag_mem (hm : MeasurableSet Ω) (hu : MemLp u 2 (cylinder Ω T)) (d : ℝ) :
    MemLp (lag Ω T d u) 2 volume :=
  (ext_mem hm hu).comp_measurePreserving (time_translate d)
lemma ext_dist (hm : MeasurableSet Ω) (u v : Field N) :
    (∫ p, (zeroExt Ω T u p-zeroExt Ω T v p)^2) =
    ∫ p, (u p-v p)^2 ∂cylinder Ω T := by
  rw [← integral_indicator (spaceTime_meas hm T)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ spaceTime Ω T <;> simp [zeroExt,hp]
lemma ext_limit (hm : MeasurableSet Ω) (hU : ∀ j, MemLp (U j) 2 (cylinder Ω T))
    (hu : MemLp u 2 (cylinder Ω T))
    (hh : Tendsto (fun j => asL2 (cylinder Ω T) (U j)) atTop (𝓝 (asL2 (cylinder Ω T) u))) :
    Tendsto (fun j => asL2 volume (zeroExt Ω T (U j))) atTop (𝓝 (asL2 volume (zeroExt Ω T u))) := by
  rw [asL2_tendsto_iff _ (fun j => ext_mem hm (hU j)) (ext_mem hm hu)]
  simp_rw [ext_dist hm]
  exact (asL2_tendsto_iff _ hU hu).mp hh
lemma asL2_shift (hu : MemLp u 2 volume) (d : ℝ) :
    (Lp.compMeasurePreserving (fun p => p - ((0,d) : ST N))
      (time_translate d) (asL2 volume u)) =
      asL2 volume (fun p => u (p - (0,d))) := by
  have h := time_translate (N := N) d
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ h).trans
    ((h.quasiMeasurePreserving.ae_eq (asL2_ae hu)).trans (asL2_ae (hu.comp_measurePreserving h)).symm))
lemma shift_limit (hU : ∀ j, MemLp (U j) 2 volume) (hu : MemLp u 2 volume)
    (hh : Tendsto (fun j => asL2 volume (U j)) atTop (𝓝 (asL2 volume u)))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => asL2 volume (fun p => U j (p - (0,d j)))) atTop (𝓝 (asL2 volume u)) := by
  let Z := Lp ℝ 2 (volume : Measure (ST N)) × ℝ
  let f (z : Z) := z.1
  let g (z : Z) : C(ST N,ST N) := ⟨fun p => p - (0,z.2),by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (by
    change Continuous (fun p : Z × ST N => p.2 - (0,p.1.2))
    exact continuous_snd.sub (continuous_const.prodMk (continuous_snd.comp continuous_fst)))
  have gm (z : Z) : MeasurePreserving (g z) volume volume :=
    time_translate z.2
  have hf : Continuous f := continuous_fst
  have ht := (hf.compMeasurePreservingLp hg gm (by norm_num)).continuousAt.tendsto.comp
    (hh.prodMk_nhds hd)
  change Tendsto (fun j => Lp.compMeasurePreserving _ (time_translate (N := N) (d j)) (asL2 volume (U j))) atTop
    (𝓝 (Lp.compMeasurePreserving _ (time_translate (N := N) 0) (asL2 volume u))) at ht
  simp_rw [fun j => asL2_shift (hU j) (d j),asL2_shift hu 0] at ht
  simpa only [show ((0,0) : ST N) = 0 from rfl,sub_zero] using ht
lemma lag_causal (hm : MeasurableSet Ω) {a b d : ℝ} (hb : b ≤ a+d)
    (hu : u =ᵐ[cylinder Ω a] v) :
    lag Ω T d u =ᵐ[cylinder Ω b] lag Ω T d v := by
  have ha := (ae_restrict_iff' (spaceTime_meas hm a)).mp hu
  have hs := (time_translate d).quasiMeasurePreserving.ae ha
  apply (ae_restrict_iff' (spaceTime_meas hm b)).mpr
  filter_upwards [hs] with p hp
  intro h
  let q := p - (0,d)
  change (spaceTime Ω T).indicator u q = (spaceTime Ω T).indicator v q
  by_cases hq : q ∈ spaceTime Ω T
  · rw [indicator_of_mem hq,indicator_of_mem hq]
    have hj : p.2 < b := h.2.2
    have he : q.2 = p.2 - d := rfl
    exact hp ⟨hq.1,hq.2.1,by linarith⟩
  · rw [indicator_of_notMem hq,indicator_of_notMem hq]
lemma ae_subsequence {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun j => asL2 μ (f j)) atTop (𝓝 (asL2 μ g))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => f (σ j) x) atTop (𝓝 (g x)) :=
  ((tendstoInMeasure_of_tendsto_Lp ht).congr
    (fun j => asL2_ae (hf j)) (asL2_ae hg)).exists_seq_tendsto_ae
theorem lag_subsequence (hm : MeasurableSet Ω) (hU : ∀ j, MemLp (U j) 2 (cylinder Ω T))
    (hu : MemLp u 2 (cylinder Ω T))
    (hh : Tendsto (fun j => asL2 (cylinder Ω T) (U j)) atTop (𝓝 (asL2 (cylinder Ω T) u)))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ p ∂cylinder Ω T,
      Tendsto (fun j => lag Ω T (d (σ j)) (U (σ j)) p) atTop (𝓝 (u p)) := by
  have hl := shift_limit (fun j => ext_mem hm (hU j)) (ext_mem hm hu)
    (ext_limit hm hU hu hh) hd
  obtain ⟨σ,hσ,h⟩ := ae_subsequence (f := fun j => lag Ω T (d j) (U j))
    (fun j => lag_mem hm (hU j) _) (ext_mem hm hu) hl
  refine ⟨σ,hσ,?_⟩
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (spaceTime_meas hm T)] with p hp hq
  rwa [zeroExt,indicator_of_mem hq] at hp
theorem finite_subsequence {ι : Type} [Fintype ι]
    (P : ι → (ℕ → ℕ) → Prop)
    (stable : ∀ i σ, P i σ → ∀ τ : ℕ → ℕ, StrictMono τ → P i (σ ∘ τ))
    (extend : ∀ i (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P i (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, P i σ := by
  classical
  suffices h : ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, P i σ by
    obtain ⟨σ,hs,h⟩ := h Finset.univ
    exact ⟨σ,hs,fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hs,h⟩ := ih
    obtain ⟨τ,ht,hτ⟩ := extend i σ hs
    refine ⟨σ ∘ τ,hs.comp ht,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hτ
    · exact stable _ _ (h j hj) _ ht
theorem family_lag {ι : Type} [Fintype ι] (hm : MeasurableSet Ω)
    {X : ℕ → ι → Field N} {x : ι → Field N}
    (hx : ∀ i, Weak (cylinder Ω T) (fun j => X j i) (x i))
    (hh : ∀ i, Tendsto (fun j => asL2 (cylinder Ω T) (X j i)) atTop (𝓝 (asL2 (cylinder Ω T) (x i))))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ᵐ p ∂cylinder Ω T,
      Tendsto (fun j => lag Ω T (d (σ j)) (X (σ j) i) p) atTop (𝓝 (x i p)) := by
  apply finite_subsequence (fun i σ => ∀ᵐ p ∂cylinder Ω T,
    Tendsto (fun j => lag Ω T (d (σ j)) (X (σ j) i) p) atTop (𝓝 (x i p)))
  · intro i σ h τ ht
    exact h.mono fun p hp => hp.comp ht.tendsto_atTop
  · intro i σ h
    exact lag_subsequence (Ω := Ω) (T := T) (u := x i) (d := fun j => d (σ j)) (U := fun j => X (σ j) i) hm ((hx i).subseq h).seq (hx i).dst
      ((hh i).comp h.tendsto_atTop) (hd.comp h.tendsto_atTop)
def delay (T : ℝ) (n : ℕ) := T / (n+1:ℝ)
lemma delay_pos (hT : 0 < T) (n : ℕ) : 0 < delay T n := by unfold delay; positivity
lemma delay_end (T : ℝ) (n : ℕ) : ((n:ℝ)+1)*delay T n = T := by
  unfold delay
  field_simp
lemma delay_small (T : ℝ) : Tendsto (delay T) atTop (𝓝 0) := by
  unfold delay
  simpa only [mul_one_div,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
lemma cyl_mono {a b : ℝ} (h : a ≤ b) : cylinder Ω a ≤ cylinder Ω b :=
  Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right h))
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type}
structure Data (Ω : Set (E (N+1))) (T : ℝ) (ι : Type) where
  domain : IsBoundedLipschitzDomain Ω
  pos : 0 < T
  initial : ι → Sp N
  source : ι → Flow N
  main : ι → ℝ → ℝ
  link : ι → ι
  lower : ℝ
  upper : ℝ
  hp : 0 < lower
  bd : ∀ i x, lower ≤ main i x ∧ main i x ≤ upper
  cont : ∀ i, Continuous (main i)
  h0 : ∀ i, MemLp (initial i) 2 (volume.restrict Ω)
  hs : ∀ i k, MemLp (fun p => source i p k) 2 (cylinder Ω T)
namespace Data
variable (D : Data Ω T ι)
def energy (i : ι) :=
  ((1+T) / min (1/2) D.lower) ^ 2 *
    ((∫ x in Ω, D.initial i x ^ 2) + ∑ k, ∫ p in spaceTime Ω T, D.source i p k ^ 2)
def coeff (x : ι → Field N) (i : ι) (p : ST N) := D.main i (x (D.link i) p)
def current (x : ι → Field N) (g : ι → Flow N) (i : ι) :=
  flux (D.coeff x i) (g i) (D.source i)
structure Solves (x u : ι → Field N) (g : ι → Flow N) : Prop where
  graph : ∀ i, InGraph Ω T (u i) (g i)
  admissible : ∀ i, MemLp (x i) 2 (cylinder Ω T)
  law : ∀ i, Neumann Ω T (D.initial i) (u i) (D.current x g i)
  cost : ∀ i, total Ω T (u i) (g i) ≤ D.energy i
lemma elliptic {x : ι → Field N} (hx : ∀ i, MemLp (x i) 2 (cylinder Ω T)) (i : ι) :
    Elliptic (cylinder Ω T) (D.coeff x i) D.lower D.upper :=
  ⟨(D.cont i).comp_aestronglyMeasurable (hx _).aestronglyMeasurable,D.hp,
    Eventually.of_forall fun _ => D.bd i _⟩
theorem frozen {x : ι → Field N} (hx : ∀ i, MemLp (x i) 2 (cylinder Ω T)) :
    ∃ u g, D.Solves x u g := by
  choose u g h using (fun i => exists_neumann D.domain.2.2.1 D.domain.1.measurableSet
    D.pos (D.elliptic hx i) (D.h0 i) (D.hs i))
  exact ⟨u,g,fun i => (h i).1,hx,fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2⟩
variable {D} {x y u v : ι → Field N} {g h : ι → Flow N}
lemma Solves.hf (z : D.Solves x u g) (i k) :
    MemLp (fun p => D.current x g i p k) 2 (cylinder Ω T) :=
  flux_l2 (D.elliptic z.admissible i) (z.graph i).2.1 (D.hs i) k
lemma Solves.replace (z : D.Solves x u g) (hy : ∀ i, x i =ᵐ[cylinder Ω T] y i) :
    D.Solves y u g := by
  refine ⟨z.graph,fun i => (z.admissible i).ae_eq (hy i),?_,z.cost⟩
  intro i φ hφ ht
  rw [z.law i φ hφ ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [hy (D.link i)] with p hp
  simp only [current,flux,coeff,hp]
def Causal (Ω : Set (E (N+1))) (T : ℝ) : Prop :=
  ∀ {u₀ : Sp N} {u v : Field N} {g h F G : Flow N},
    Neumann Ω T u₀ u F → Neumann Ω T u₀ v G →
    MemLp u₀ 2 (volume.restrict Ω) → InGraph Ω T u g → InGraph Ω T v h →
    (∀ k, MemLp (fun p => F p k) 2 (cylinder Ω T)) →
    (∀ k, MemLp (fun p => G p k) 2 (cylinder Ω T)) →
    ∀ {a : ℝ}, 0 < a → a ≤ T →
      (∀ᵐ p ∂cylinder Ω a, 0 ≤ ∑ k, (F p k-G p k) * (g p k-h p k)) →
      u =ᵐ[cylinder Ω a] v
lemma agree (hc : Causal Ω T) (z : D.Solves x u g) (z' : D.Solves y v h)
    {a : ℝ} (ha : 0 < a) (haT : a ≤ T) (he : ∀ i, x i =ᵐ[cylinder Ω a] y i) :
    ∀ i, u i =ᵐ[cylinder Ω a] v i := by
  intro i
  apply hc (z.law i) (z'.law i) (D.h0 i) (z.graph i) (z'.graph i) (z.hf i) (z'.hf i) ha haT
  filter_upwards [he (D.link i)] with p hp
  have hq := D.hp.le.trans (D.bd i (y (D.link i) p)).1
  apply Finset.sum_nonneg
  intro k _
  simp only [current,flux,coeff,hp,add_sub_add_right_eq_sub,← mul_sub,mul_assoc]
  exact mul_nonneg hq (mul_self_nonneg _)
def past (Ω : Set (E (N+1))) (T d : ℝ) (u : ι → Field N) (i : ι) := lag Ω T d (u i)
abbrev Inputs (Ω : Set (E (N+1))) (T : ℝ) (ι : Type) :=
  {u : ι → Field N // ∀ i, MemLp (u i) 2 (cylinder Ω T)}
variable (D)
theorem iterates (d : ℝ) :
    ∃ X : ℕ → ι → Field N, ∃ G : ℕ → ι → Flow N,
      ∀ k, D.Solves (past Ω T d (X k)) (X (k+1)) (G k) := by
  have aux (w : Inputs Ω T ι) : ∃ v : Inputs Ω T ι, ∃ g, D.Solves (past Ω T d w.val) v.val g := by
    obtain ⟨q,g,z⟩ := D.frozen (x := past Ω T d w.val) (fun i =>
      (lag_mem D.domain.1.measurableSet (w.property i) d).restrict (spaceTime Ω T))
    exact ⟨⟨q,fun i => (z.graph i).1⟩,g,z⟩
  choose advance g h using aux
  let start : Inputs Ω T ι := ⟨fun _ => 0,fun _ => MemLp.zero⟩
  let S : ℕ → Inputs Ω T ι := Nat.rec start (fun _ prev => advance prev)
  exact ⟨fun j => (S j).val,fun j => g (S j),fun j => h (S j)⟩
lemma stable_prefix (hc : Causal Ω T) (n : ℕ)
    {X : ℕ → ι → Field N} {G : ℕ → ι → Flow N}
    (hh : ∀ k, D.Solves (past Ω T (delay T n) (X k)) (X (k+1)) (G k)) (k : ℕ) :
    ∀ i, X k i =ᵐ[cylinder Ω (min T (k * delay T n))] X (k+1) i := by
  induction k with
  | zero =>
    intro i
    simp only [Nat.cast_zero,zero_mul,min_eq_right D.pos.le]
    apply (ae_restrict_iff' (spaceTime_meas D.domain.1.measurableSet _)).mpr
    filter_upwards with p hp
    exact (lt_irrefl (0:ℝ) (lt_trans hp.2.1 hp.2.2)).elim
  | succ k ih =>
    have hd := delay_pos D.pos n
    refine agree hc (hh k) (hh (k+1)) (lt_min D.pos (by positivity)) (min_le_left _ _) ?_
    intro i
    apply lag_causal D.domain.1.measurableSet _ (ih i)
    rw [Nat.cast_succ,add_mul,one_mul,← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right hd.le) le_rfl
theorem delayed (hc : Causal Ω T) (n : ℕ) :
    ∃ u g, D.Solves (past Ω T (delay T n) u) u g := by
  obtain ⟨X,G,h⟩ := D.iterates (delay T n)
  have he := D.stable_prefix hc n h (n+1)
  rw [Nat.cast_add,Nat.cast_one,delay_end,min_self] at he
  refine ⟨X (n+1+1),G (n+1),(h (n+1)).replace ?_⟩
  intro i
  exact lag_causal D.domain.1.measurableSet (le_add_of_nonneg_right (delay_pos D.pos n).le) (he i)
end Data
open Data
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type} {u : Field N} {U : ℕ → Field N} {g : Flow N} {G : ℕ → Flow N}
lemma value_bound {M : ℝ} (h : InGraph Ω T u g) (he : total Ω T u g ≤ M) :
    ‖asL2 (cylinder Ω T) u‖ ≤ Real.sqrt M := by
  apply Real.le_sqrt_of_sq_le
  rw [asL2_norm_sq h.1]
  apply le_trans _ he
  unfold total
  exact le_add_of_nonneg_right (by positivity)
lemma gradient_bound {M : ℝ} (h : InGraph Ω T u g) (he : total Ω T u g ≤ M) (i) :
    ‖asL2 (cylinder Ω T) (fun p => g p i)‖ ≤ Real.sqrt M := by
  apply Real.le_sqrt_of_sq_le
  rw [asL2_norm_sq (h.2.1 i)]
  apply le_trans _ he
  unfold total
  apply le_add_of_nonneg_of_le (by positivity)
  exact Finset.single_le_sum (f := fun i => ∫ p in spaceTime Ω T, g p i ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)
lemma weak_total {M : ℝ} (wu : Weak (cylinder Ω T) U u) (wg : WeakFlow Ω T G g)
    (he : ∀ j, total Ω T (U j) (G j) ≤ M) : total Ω T u g ≤ M := by
  let Y := jet (cylinder Ω T) (cylinder Ω T) u g
  let Yj (j) := jet (cylinder Ω T) (cylinder Ω T) (U j) (G j)
  have hh : Tendsto (fun j => ⟪Yj j,Y⟫) atTop (𝓝 ⟪Y,Y⟫) := by
    unfold Yj Y
    simp_rw [fun j => jet_inner (wu.seq j) wu.dst (wg.seq j) wg.dst,
      jet_inner wu.dst wu.dst wg.dst wg.dst]
    exact (wu.lim _ wu.dst).add (tendsto_finsetSum _ fun i _ => (wg i).lim _ (wg.dst i))
  have hv (j) : ‖Yj j‖^2 ≤ M := (jet_norm_sq (wu.seq j) (wg.seq j)).trans_le (he j)
  have hn := le_of_tendsto hh (Eventually.of_forall fun j =>
    (real_inner_le_norm (Yj j) Y).trans (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (hv j)) (norm_nonneg _)))
  rw [real_inner_self_eq_norm_sq] at hn
  change (∫ p, u p^2 ∂cylinder Ω T) + ∑ i, ∫ p, g p i ^ 2 ∂cylinder Ω T ≤ M
  rw [← jet_norm_sq wu.dst wg.dst]
  change ‖Y‖^2 ≤ M
  have h0 := (sq_nonneg _).trans (hv 0)
  nlinarith [sq_nonneg (‖Y‖-Real.sqrt M), Real.sq_sqrt h0]
theorem flow_subsequence [Fintype ι] (Y : ℕ → ι → Flow N)
    (hY : ∀ i k j, MemLp (fun p => Y j i p k) 2 (cylinder Ω T))
    (hb : ∀ i k, ∃ B : ℝ, ∀ j, ‖asL2 (cylinder Ω T) (fun p => Y j i p k)‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y : ι → Flow N, ∀ i, WeakFlow Ω T (fun j => Y (σ j) i) (y i) := by
  obtain ⟨σ,hs,v,hv⟩ := collect_weak (μ := cylinder Ω T) (ι := ι × Fin (N+1))
    (fun a j p => Y j a.1 p a.2) (fun a => hY _ _) (fun a => hb _ _)
  exact ⟨σ,hs,fun i p k => v (i,k) p,fun i k => hv (i,k)⟩
theorem trajectory_subsequence [Fintype ι]
    {u₀ : ι → Sp N} {X : ℕ → ι → Field N} {Y W : ℕ → ι → Flow N}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (h₀ : ∀ i, MemLp (u₀ i) 2 (volume.restrict Ω))
    (hne : ∀ j i, Neumann Ω T (u₀ i) (X j i) (W j i))
    (hg : ∀ j i, InGraph Ω T (X j i) (Y j i))
    (hw : ∀ j i k, MemLp (fun p => W j i p k) 2 (cylinder Ω T))
    {M : ι → ℝ} (hM : ∀ j i, total Ω T (X j i) (Y j i) ≤ M i)
    (hb : ∀ i k, ∃ B : ℝ, ∀ j, ‖asL2 (cylinder Ω T) (fun p => W j i p k)‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (x : ι → Field N) (y : ι → Flow N), ∀ i,
      Weak (cylinder Ω T) (fun j => X (σ j) i) (x i) ∧
      WeakFlow Ω T (fun j => Y (σ j) i) (y i) ∧
      Tendsto (fun j => asL2 (cylinder Ω T) (X (σ j) i)) atTop (𝓝 (asL2 (cylinder Ω T) (x i))) := by
  obtain ⟨s,hs,x,hx⟩ := collect_weak (μ := cylinder Ω T) (fun i j => X j i)
    (fun i j => (hg j i).1) (fun i => ⟨_,fun j => value_bound (hg j i) (hM j i)⟩)
  obtain ⟨r,hr,y,hy⟩ := flow_subsequence (Ω := Ω) (T := T) (fun j => Y (s j))
    (fun i k j => (hg (s j) i).2.1 k)
    (fun i k => ⟨_,fun j => gradient_bound (hg (s j) i) (hM (s j) i) k⟩)
  obtain ⟨q,hq,w,hw'⟩ := flow_subsequence (Ω := Ω) (T := T) (fun j => W (s (r j)))
    (fun i k j => hw _ i k) (fun i k => by
      obtain ⟨B,hB⟩ := hb i k
      exact ⟨B,fun _ => hB _⟩)
  let σ := s ∘ r ∘ q
  refine ⟨σ,hs.comp (hr.comp hq),x,y,fun i => ?_⟩
  have hu : Weak (cylinder Ω T) (fun j => X (σ j) i) (x i) := (hx i).subseq (hr.comp hq)
  refine ⟨hu,(hy i).subseq hq,?_⟩
  exact parabolic_compact (G := fun j => Y (σ j) i) hΩ hT (h₀ i) hu (hw' i)
    (fun j => hne (σ j) i) (fun j => hg (σ j) i) (fun j => hM (σ j) i)
namespace Data
variable {D : Data Ω T ι}
lemma coeff_bound (D : Data Ω T ι) (x : ι → Field N) (i : ι) :
    ∀ᵐ p ∂cylinder Ω T, |D.coeff x i p| ≤ D.upper := by
  filter_upwards with p
  have hx := D.bd i (x (D.link i) p)
  rw [coeff,abs_of_nonneg (D.hp.le.trans hx.1)]
  exact hx.2
lemma Solves.bound {x u : ι → Field N} {g : ι → Flow N}
    (z : D.Solves x u g) (i k) :
    ‖asL2 (cylinder Ω T) (fun p => D.current x g i p k)‖ ≤
      |D.upper| * Real.sqrt (D.energy i) + ‖asL2 (cylinder Ω T) (fun p => D.source i p k)‖ := by
  have ha := D.elliptic z.admissible i
  have hg := (z.graph i).2.1 k
  have hx := mul_asL2 ha.measurable (D.coeff_bound x i) hg
  have hy := asL2_add (ha.mul hg) (D.hs i k)
  refine le_trans (congrArg norm hy).le ?_
  exact (norm_add_le _ _).trans (add_le_add_left
    (hx.trans (mul_le_mul_of_nonneg_left (gradient_bound (z.graph i) (z.cost i) k)
      (abs_nonneg _))) _)
lemma limit_current {Y : ℕ → ι → Flow N} {y : ι → Flow N}
    {A : ℕ → ι → Field N} {x : ι → Field N}
    (D : Data Ω T ι) (hy : ∀ i, WeakFlow Ω T (fun j => Y j i) (y i))
    (ha : ∀ j i, MemLp (A j i) 2 (cylinder Ω T))
    (hx : ∀ i, MemLp (x i) 2 (cylinder Ω T))
    (ht : ∀ i, ∀ᵐ p ∂cylinder Ω T, Tendsto (fun j => A j i p) atTop (𝓝 (x i p))) (i : ι) :
    WeakFlow Ω T (fun j => D.current (A j) (Y j) i) (D.current x y i) := by
  intro k
  have hp : ∀ᵐ p ∂cylinder Ω T, Tendsto (fun j => D.coeff (A j) i p) atTop
      (𝓝 (D.coeff x i p)) := (ht (D.link i)).mono fun p h => ((D.cont i).tendsto _).comp h
  exact ((hy i k).mul (fun j => (D.elliptic (ha j) i).measurable)
    (D.elliptic hx i).measurable (fun j => D.coeff_bound (A j) i) hp).add
      (Weak.const (D.hs i k))
end Data
theorem Data.nonlin [Fintype ι] (D : Data Ω T ι) (hc : Data.Causal Ω T) :
    ∃ u g, D.Solves u u g := by
  choose X Y hz using D.delayed hc
  let A := fun j => Data.past Ω T (delay T j) (X j)
  let W := fun j i => D.current (A j) (Y j) i
  obtain ⟨σ,hσ,x,y,h⟩ := trajectory_subsequence (X := X) (Y := Y) (W := W)
    (M := D.energy) D.domain D.pos D.h0 (fun j => (hz j).law) (fun j => (hz j).graph)
    (fun j => (hz j).hf) (fun j => (hz j).cost) (fun i k => ⟨_,fun j => (hz j).bound i k⟩)
  have hu (i) := (h i).1
  have hg (i) := (h i).2.1
  have ht (i) := (h i).2.2
  obtain ⟨τ,hτ,hA⟩ := family_lag (X := fun j => X (σ j)) (d := fun j => delay T (σ j))
    D.domain.1.measurableSet hu ht ((delay_small T).comp hσ.tendsto_atTop)
  have hx (i) := (hu i).dst
  have hf := D.limit_current (Y := fun j => Y (σ (τ j))) (A := fun j => A (σ (τ j)))
    (fun i => (hg i).subseq hτ) (fun j => (hz (σ (τ j))).admissible) hx hA
  refine ⟨x,y,fun i => graph_limit D.domain.2.2.1 (hu i) (hg i)
    (fun j => (hz (σ j)).graph i),hx,?_,?_⟩
  · intro i
    exact limit_neumann D.domain.2.2.1 ((hu i).subseq hτ) (hf i)
      (fun j => (hz (σ (τ j))).law i)
  · exact fun i => weak_total (hu i) (hg i) (fun j => (hz (σ j)).cost i)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def SliceGraph (Ω : Set (E (N+1))) (I : Set ℝ) (u : E (N+1) × ℝ → ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω ×ˢ I)) ∧
  (∀ i, MemLp (fun p => g p i) 2 (volume.restrict (Ω ×ˢ I))) ∧
  ∀ᵐ t ∂volume.restrict I, InGraph Ω (fun x => u (x,t)) (fun x => g (x,t))
end OMA.S_arxiv_2304_04329.Sobolev
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
abbrev StateData (Ω : Set (E (N+1))) := WithLp 2 (ScalarSpace Ω × SpatialSpace Ω)
variable {f : E (N+1) → ℝ} {d : E (N+1) → Fin (N+1) → ℝ}
def stateData (Ω : Set (E (N+1))) (f : E (N+1) → ℝ)
    (d : E (N+1) → Fin (N+1) → ℝ) : StateData Ω :=
  WithLp.toLp 2 (asL2 (volume.restrict Ω) f, jet (volume.restrict Ω) (volume.restrict Ω) f d)
def smoothStates (hΩ : Bornology.IsBounded Ω) : Submodule ℝ (StateData Ω) where
  carrier := {z | ∃ f, ContDiff ℝ 1 f ∧ stateData Ω f (Sobolev.grad f) = z}
  zero_mem' := by
    refine ⟨0,contDiff_const,?_⟩
    have he : Sobolev.grad (N := N) 0 = 0 := by
      funext x i
      simp [Sobolev.grad]
    rw [stateData, he, asL2_zero, jet_zero]
    rfl
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f+g,hf.add hg,?_⟩
    have he : Sobolev.grad (f+g) = Sobolev.grad f + Sobolev.grad g := by
      funext x i
      rw [Sobolev.grad, fderiv_add (hf.differentiable one_ne_zero x)
        (hg.differentiable one_ne_zero x)]
      rfl
    rw [he]
    have h₁ := memL2_continuous (μ := volume) hΩ hf.continuous
    have h₂ := memL2_continuous (μ := volume) hΩ hg.continuous
    exact WithLp.ofLp_injective 2 (Prod.ext (asL2_add h₁ h₂)
      (jet_add h₁ h₂ (grad_memL2 hΩ hf) (grad_memL2 hΩ hg)))
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    refine ⟨c • f,contDiff_const.smul hf,?_⟩
    have he : Sobolev.grad (c • f) = c • Sobolev.grad f := by
      funext x i
      rw [Sobolev.grad, fderiv_const_smul_field c]
      rfl
    rw [he]
    have h₁ := memL2_continuous (μ := volume) hΩ hf.continuous
    exact WithLp.ofLp_injective 2 (Prod.ext (asL2_smul c h₁)
      (jet_smul c h₁ (grad_memL2 hΩ hf)))
def stateGraph (hΩ : Bornology.IsBounded Ω) : Submodule ℝ (StateData Ω) :=
  (smoothStates hΩ).topologicalClosure
abbrev State (hΩ : Bornology.IsBounded Ω) := ↥(stateGraph hΩ)
instance stateComplete (hΩ : Bornology.IsBounded Ω) : CompleteSpace (State hΩ) :=
  (smoothStates hΩ).isClosed_topologicalClosure.completeSpace_coe
def stateValue (hΩ : Bornology.IsBounded Ω) : State hΩ →L[ℝ] ScalarSpace Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (stateGraph hΩ).subtypeL
def stateBlock (hΩ : Bornology.IsBounded Ω) : State hΩ →L[ℝ] SpatialSpace Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (stateGraph hΩ).subtypeL
lemma state_equal_coord {hΩ : Bornology.IsBounded Ω} (z : State hΩ) :
    (stateBlock hΩ z).fst = stateValue hΩ z := by
  let s := {x : StateData Ω | x.snd.fst = x.fst}
  have hc : IsClosed s := isClosed_eq
    ((WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _))
    (WithLp.continuous_fst 2 _ _)
  have hs : (smoothStates hΩ : Set (StateData Ω)) ⊆ s := by
    rintro _ ⟨f,hf,rfl⟩
    rfl
  exact closure_minimal hs hc z.property
def smoothState (hΩ : Bornology.IsBounded Ω) (hf : ContDiff ℝ 1 f) : State hΩ :=
  ⟨stateData Ω f (Sobolev.grad f), (smoothStates hΩ).le_topologicalClosure ⟨f,hf,rfl⟩⟩
lemma state_approx {hΩ : Bornology.IsBounded Ω} (z : State hΩ) :
    ∃ f : ℕ → E (N+1) → ℝ, (∀ n, ContDiff ℝ 1 (f n)) ∧
      Tendsto (fun n => stateData Ω (f n) (Sobolev.grad (f n))) atTop (𝓝 z.val) := by
  obtain ⟨F,hF,hl⟩ := mem_closure_iff_seq_limit.mp
    (show z.val ∈ closure (smoothStates hΩ : Set (StateData Ω)) from z.property)
  choose f hf he using (show ∀ j, ∃ f, ContDiff ℝ 1 f ∧
    stateData Ω f (Sobolev.grad f) = F j from hF)
  exact ⟨f,hf,hl.congr fun n => (he n).symm⟩
lemma state_inGraph {hΩ : Bornology.IsBounded Ω} (z : State hΩ) :
    Sobolev.InGraph Ω (stateValue hΩ z) (fun x i => (stateBlock hΩ z).snd i x) := by
  obtain ⟨f,hf,hl⟩ := state_approx z
  refine ⟨Lp.memLp _, fun i => Lp.memLp _, f, hf, ?_⟩
  apply jet_limit (F := f) (V := fun n => Sobolev.grad (f n))
    (fun n => memL2_continuous hΩ (hf n).continuous) (fun n => grad_memL2 hΩ (hf n))
    (Lp.memLp (stateValue hΩ z)) (fun i => Lp.memLp ((stateBlock hΩ z).snd i))
  rw [← state_equal_coord, jet_rep]
  exact ((WithLp.continuous_snd 2 _ _).tendsto _).comp hl
lemma state_of_inGraph (hΩ : Bornology.IsBounded Ω) (h : Sobolev.InGraph Ω f d) :
    stateData Ω f d ∈ stateGraph hΩ := by
  obtain ⟨hf,hd,φ,hφ,hl,hl'⟩ := h
  have h₁ := (asL2_tendsto_iff φ
    (fun n => memL2_continuous hΩ (hφ n).continuous) hf).mpr hl
  have h₂ (i : Fin (N+1)) := (asL2_tendsto_iff
    (fun n x => Sobolev.grad (φ n) x i) (fun n => grad_memL2 hΩ (hφ n) i) (hd i)).mpr (hl' i)
  have h₃ : Tendsto
      (fun n => WithLp.toLp 2 (fun i => asL2 (volume.restrict Ω)
        (fun x => Sobolev.grad (φ n) x i))) atTop
      (𝓝 (WithLp.toLp 2 (fun i => asL2 (volume.restrict Ω) (fun x => d x i)))) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h₂)
  have h₄ := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₃)
  change stateData Ω f d ∈ closure (smoothStates hΩ : Set (StateData Ω))
  apply mem_closure_of_tendsto
    (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₄))
  exact Eventually.of_forall fun n => ⟨φ n,hφ n,rfl⟩
lemma smooth_spatial_slice_ibp {φ ψ : E (N+1) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) (i : Fin (N+1)) :
    (∫ p in Ω, φ p * Sobolev.grad ψ p i) =
      - ∫ p in Ω, Sobolev.grad φ p i * ψ p := by
  have hψ' : HasCompactSupport (fun p => Sobolev.grad ψ p i) :=
    (hc.fderiv ℝ).comp_left (g := fun f : E (N+1) →L[ℝ] ℝ =>
      f (EuclideanSpace.single i 1)) rfl
  have hz (p) (hp : p ∉ Ω) : ψ p = 0 :=
    not_ne_iff.mp (fun hn => hp (hs (subset_tsupport ψ hn)))
  have hz' (p) (hp : p ∉ Ω) : Sobolev.grad ψ p i = 0 := by
    have h : fderiv ℝ ψ p = 0 := not_ne_iff.mp
      (fun hn => hp (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
    rw [Sobolev.grad, h]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => φ p * Sobolev.grad ψ p i) (fun p hp => by rw [hz' p hp, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => Sobolev.grad φ p i * ψ p) (fun p hp => by rw [hz p hp, mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := (EuclideanSpace.single i 1)) (f := φ) (g := ψ)
    (((grad_continuous hφ i).mul hψ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun p => Sobolev.grad φ p i)))
    ((hφ.continuous.mul (grad_continuous hψ i)).integrable_of_hasCompactSupport
      (hψ'.mul_left (f := φ)))
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := φ)))
    (fun p _ => hφ.differentiable one_ne_zero p) (fun p _ => hψ.differentiable one_ne_zero p)
lemma sobolev_ibp (hΩ : Bornology.IsBounded Ω) (h : Sobolev.InGraph Ω f d)
    {ψ : E (N+1) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) (i : Fin (N+1)) :
    (∫ x in Ω, f x * Sobolev.grad ψ x i) = - ∫ x in Ω, d x i * ψ x := by
  obtain ⟨hf,hd,φ,hφ,hl,hl'⟩ := h
  have hl₁ := asL2_pair_limit (F := φ)
    (fun n => memL2_continuous hΩ (hφ n).continuous) hf (grad_memL2 hΩ hψ i) hl
  have hl₂ := asL2_pair_limit (F := fun n x => Sobolev.grad (φ n) x i)
    (fun n => grad_memL2 hΩ (hφ n) i) (hd i) (memL2_continuous hΩ hψ.continuous) (hl' i)
  exact tendsto_nhds_unique hl₁ (hl₂.neg.congr fun n =>
    (smooth_spatial_slice_ibp (hφ n) hψ hc hs i).symm)
lemma scalar_zero_of_test (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (w : ScalarSpace Ω)
    (h : ∀ f : E (N+1) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ Ω →
      (∫ x in Ω, w x * f x) = 0) : w = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hi := ((Lp.memLp w).integrable (by norm_num)).integrableOn (s := Ω)
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    (fun f hf hc hs => by
      simp only [smul_eq_mul, mul_comm (f _)]
      exact h f (hf.of_le (by simp)) hc hs)
  apply Lp.ext
  filter_upwards [hz,ae_restrict_mem (μ := volume) ho.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hx' he
  exact (hx hx').trans he.symm
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
lemma stateValue_dense (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    DenseRange (stateValue hΩ) := by
  let S := LinearMap.range (stateValue hΩ).toLinearMap
  have hs : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    apply scalar_zero_of_test hΩ ho
    intro f hf _ _
    have hp : asL2 (volume.restrict Ω) f ∈ S := ⟨smoothState hΩ hf,rfl⟩
    have h := (S.mem_orthogonal' x).mp hx _ hp
    have he := asL2_inner (Lp.memLp x) (memL2_continuous hΩ hf.continuous)
    rw [asL2_coe] at he
    exact he.symm.trans h
  change Dense (S : Set (ScalarSpace Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← S.orthogonal_orthogonal_eq_closure, hs, Submodule.bot_orthogonal_eq_top]
lemma stateValue_injective (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    Function.Injective (stateValue hΩ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hz' : (stateBlock hΩ z).fst = 0 := (state_equal_coord z).trans hz
  have hg (i : Fin (N+1)) : (stateBlock hΩ z).snd i = 0 := by
    apply scalar_zero_of_test hΩ ho
    intro f hf hc hs
    have he := sobolev_ibp hΩ (state_inGraph z) hf hc hs i
    rw [hz] at he
    have h₀ : (∫ x in Ω, (0 : ScalarSpace Ω) x * Sobolev.grad f x i) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      rw [hx]
      exact zero_mul _
    exact neg_eq_zero.mp (he.symm.trans h₀)
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext hz (WithLp.ofLp_injective 2 (Prod.ext hz' (PiLp.ext hg)))
def spatialGraph (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    EnergyGraph (State hΩ) (ScalarSpace Ω) (SpatialSpace Ω) where
  j := stateValue hΩ
  k := stateBlock hΩ
  split := fun _ _ => rfl
  inj := stateValue_injective hΩ ho
  dense := stateValue_dense hΩ ho
def stateProjection (hΩ : Bornology.IsBounded Ω) : StateData Ω →L[ℝ] State hΩ :=
  (stateGraph hΩ).orthogonalProjectionOnto
lemma stateProjection_val (hΩ : Bornology.IsBounded Ω) {x : StateData Ω}
    (hx : x ∈ stateGraph hΩ) : (stateProjection hΩ x).val = x :=
  (stateGraph hΩ).starProjection_eq_self_iff.mpr hx
lemma ae_eq_of_inner {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [SecondCountableTopology Y] {μ : Measure X} {p q : X → Y}
    (h : ∀ y, ∀ᵐ x ∂μ, ⟪p x,y⟫ = ⟪q x,y⟫) : p =ᵐ[μ] q := by
  obtain ⟨e,he⟩ := TopologicalSpace.exists_dense_seq Y
  filter_upwards [ae_all_iff.mpr (fun n => h (e n))] with x hx
  have eq : (fun w => ⟪p x,w⟫) = (fun w => ⟪q x,w⟫) :=
    he.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (funext hx)
  exact ext_inner_right ℝ (fun w => congrFun eq w)
lemma state_ae_eq {hΩ : Bornology.IsBounded Ω} {p q : ℝ → State hΩ} {ν : Measure ℝ}
    (h : ∀ (φ : E (N+1) → ℝ) (hφ : ContDiff ℝ 1 φ),
      ∀ᵐ t ∂ν, ⟪p t,smoothState hΩ hφ⟫ = ⟪q t,smoothState hΩ hφ⟫) :
    p =ᵐ[ν] q := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (ScalarSpace Ω) := inferInstance
  have : SecondCountableTopology (VectorSpace Ω) := inferInstance
  have : SecondCountableTopology (SpatialSpace Ω) := inferInstance
  have : SecondCountableTopology (StateData Ω) := inferInstance
  have : SecondCountableTopology (State hΩ) := inferInstance
  apply ae_eq_of_inner
  intro y
  obtain ⟨f,hf,hl⟩ := state_approx y
  have ht : Tendsto (fun n => smoothState hΩ (hf n)) atTop (𝓝 y) :=
    tendsto_subtype_rng.mpr hl
  filter_upwards [ae_all_iff.mpr (fun n => h (f n) (hf n))] with s hs
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := p s)).inner ht)
    (((tendsto_const_nhds (x := q s)).inner ht).congr fun n => (hs n).symm)
def liftedState (hΩ : Bornology.IsBounded Ω) (u : E (N+1) × ℝ → ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) (t : ℝ) : State hΩ :=
  stateProjection hΩ (stateData Ω (fun x => u (x,t)) (fun x => g (x,t)))
lemma liftedState_l2 (hΩ : Bornology.IsBounded Ω)
    (hu : MemLp u 2 (cylinder Ω T)) (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    MemLp (liftedState hΩ u g) 2 (timeMeasure T) := by
  have hs := scalarSlice_memL2 hu
  exact (l2_prod hs (l2_prod hs (vectorSlice_memL2 hg))).continuousLinearMap_comp
    (stateProjection hΩ)
lemma liftedState_ae (hΩ : Bornology.IsBounded Ω) {I : Set ℝ}
    (h : Sobolev.SliceGraph Ω I u g) :
    ∀ᵐ t ∂volume.restrict I, stateValue hΩ (liftedState hΩ u g t) = scalarSlice Ω u t ∧
      stateBlock hΩ (liftedState hΩ u g t) = graphSlice Ω u g t := by
  filter_upwards [h.2.2] with t ht
  have he := stateProjection_val hΩ (state_of_inGraph hΩ ht)
  exact ⟨congrArg WithLp.fst he, congrArg WithLp.snd he⟩
lemma spatial_graph_k (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    (spatialGraph hΩ ho).k = stateBlock hΩ := rfl
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ}
def LocalGraph (D : Set (E (N+1))) (I : Set ℝ)
    (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (D ×ˢ I)) ∧
  (∀ i, MemLp (fun p => g p i) 2 (volume.restrict (D ×ˢ I))) ∧
  ∃ φ : ℕ → E (N+1) × ℝ → ℝ, (∀ j, ContDiff ℝ 1 (φ j)) ∧
    Tendsto (fun j => ∫ p in D ×ˢ I, (φ j p - u p)^2) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun j => ∫ p in D ×ˢ I, (partialX (φ j) p i - g p i)^2) atTop (𝓝 0)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
namespace EnergyGraph
variable {G : EnergyGraph V H Y} {T : ℝ} {x y : H} {v w : ℝ → V} {F B : ℝ → Y}
namespace Evolution
variable (h : G.Evolution T x v F)
include h
lemma sub (h' : G.Evolution T y w B) : G.Evolution T (x-y) (v-w) (F-B) := by
  refine ⟨h.pos, h.state.sub h'.state, h.flux.sub h'.flux, ?_⟩
  filter_upwards [h.weak, h'.weak, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht' ht''
  have hsub := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht''))
  have he : (∫ s in (0:ℝ)..t, (F-B) s) =
      (∫ s in (0:ℝ)..t, F s) - ∫ s in (0:ℝ)..t, B s :=
    intervalIntegral.integral_sub ((time_integrable h.pos h.flux).mono_set hsub)
      ((time_integrable h'.pos h'.flux).mono_set hsub)
  rw [he, Pi.sub_apply, map_sub, map_sub, map_sub, map_sub, ← ht, ← ht']
  abel
lemma regular_energy (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, -(2 * ⟪G.filtered n (F s), G.filtered n (G.k (v s))⟫)) =
      ‖G.value x F n t‖ ^ 2 - ‖G.value x F n 0‖ ^ 2 := by
  apply ac_time_ftc (ac_comp (h.value_ac n) (contDiff_norm_sq ℝ)) _ ht
  filter_upwards [h.value_derivative n, h.grad_ae] with s hs hg
  convert hs.norm_sq using 1
  conv_rhs =>
    rw [real_inner_comm, value, G.velocity_pair, hg, mul_neg]
lemma pairing_limit {t : ℝ} (ht : t ≤ T) :
    Tendsto (fun n => ∫ s in Ioo 0 t, -(2 * ⟪G.filtered n (F s), G.filtered n (G.k (v s))⟫))
      atTop (𝓝 (∫ s in Ioo 0 t, -(2 * ⟪F s,G.k (v s)⟫))) := by
  have h₁ := h.flux.mono_measure (timeMeasure_le ht)
  have h₂ := (h.state.continuousLinearMap_comp G.k).mono_measure (timeMeasure_le ht)
  apply tendsto_integral_of_dominated_convergence (fun s => 8 * (‖F s‖ * ‖G.k (v s)‖))
  · intro n
    have hm (w : ℝ → Y) (hw : MemLp w 2 (timeMeasure t)) :
        AEStronglyMeasurable (fun s => G.filtered n (w s)) (timeMeasure t) :=
      (hw.sub (hw.continuousLinearMap_comp (G.Q ^ n))).aestronglyMeasurable
    exact (aestronglyMeasurable_const.mul ((hm _ h₁).inner (hm _ h₂))).neg
  · exact (h₁.norm.integrable_mul h₂.norm).const_mul 8
  · intro n
    filter_upwards with s
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (‖G.filtered n (F s)‖ * ‖G.filtered n (G.k (v s))‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (2 * ‖F s‖ * (2 * ‖G.k (v s)‖)) := by
        gcongr <;> apply G.filtered_norm
      _ = _ := by ring
  · filter_upwards with s
    exact (tendsto_const_nhds.mul ((G.filtered_limit _).inner (G.filtered_limit _))).neg
theorem energy {u : ℝ → H} (hu : TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 + 2 * (∫ s in Ioo 0 t, ⟪F s,G.k (v s)⟫) = ‖x‖ ^ 2 := by
  have h₀ : Tendsto (fun n => G.value x F n 0) atTop (𝓝 x) := by
    simp_rw [G.value_zero]
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub (G.R_limit x)
  have he := tendsto_nhds_unique (h.pairing_limit ht.2)
    ((((hu.tendsto_at ht).norm.pow 2).sub (h₀.norm.pow 2)).congr
      (fun n => (h.regular_energy n ht).symm))
  rw [integral_neg, integral_const_mul] at he
  linarith
end Evolution
end EnergyGraph
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
lemma LocalGraph.sliceGraph {I : Set ℝ} (h : LocalGraph Ω I u g)
    (hΩ : Bornology.IsBounded Ω) (hI : Bornology.IsBounded I) :
    Sobolev.SliceGraph Ω I u g := by
  refine ⟨h.1,h.2.1,?_⟩
  obtain ⟨hu,hg,φ,hφ,hu',hg'⟩ := h
  rw [spatial_prod_eq] at hu
  simp_rw [spatial_prod_eq] at hg hu' hg'
  let f : Option (Fin (N+1)) → ℕ → E (N+1) × ℝ → ℝ
    | none => φ
    | some i => fun j p => partialX (φ j) p i
  let y : Option (Fin (N+1)) → E (N+1) × ℝ → ℝ
    | none => u
    | some i => fun p => g p i
  let μ := volume.restrict Ω
  let ν := volume.restrict I
  have hf (i j) : MemLp (f i j) 2 (μ.prod ν) := by
    have hc : Continuous (f i j) := by
      cases i with
      | none => exact (hφ j).continuous
      | some i => exact continuous_partialX (hφ j) i
    change MemLp _ _ ((volume.restrict Ω).prod (volume.restrict I))
    rw [← spatial_prod_eq]
    exact memL2_continuous (hΩ.prod hI) hc
  have hy i : MemLp (y i) 2 (μ.prod ν) := by
    cases i with
    | none => exact hu
    | some i => exact hg i
  have hl i : Tendsto (fun j => ∫ p, (f i j p - y i p)^2 ∂μ.prod ν) atTop (𝓝 0) := by
    cases i with
    | none => exact hu'
    | some i => exact hg' i
  obtain ⟨σ,_,ht⟩ := Sobolev.slice_subseq f y hf hy hl
  filter_upwards [ht,Sobolev.memLp_two_slice hu,
    ae_all_iff.mpr (fun i => Sobolev.memLp_two_slice (hg i))] with t ht' hut hgt
  refine ⟨hut,hgt,fun j x => φ (σ j) (x,t), fun j =>
    (hφ (σ j)).comp (contDiff_id.prodMk contDiff_const), ht' none, ?_⟩
  intro i
  simp_rw [fun j x => slice_grad (hφ (σ j)) x t i]
  exact ht' (some i)
lemma InGraph.slices (h : InGraph Ω T u g) (hΩ : Bornology.IsBounded Ω) :
    Sobolev.SliceGraph Ω (Ioo 0 T) u g :=
  LocalGraph.sliceGraph h hΩ (Metric.isBounded_Ioo 0 T)
lemma vector_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {f h : X → Fin n → ℝ} (hf : ∀ i, MemLp (fun x => f x i) 2 μ)
    (hh : ∀ i, MemLp (fun x => h x i) 2 μ) :
    ⟪WithLp.toLp 2 (fun i => asL2 μ (fun x => f x i)),
      WithLp.toLp 2 (fun i => asL2 μ (fun x => h x i))⟫ =
      ∫ x, ∑ i, f x i * h x i ∂μ := by
  have hi (i) : Integrable (fun x => f x i * h x i) μ := (hf i).integrable_mul (hh i)
  rw [PiLp.inner_apply, integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => asL2_inner (hf i) (hh i)
lemma block_pair {f f' : E (N+1) → ℝ} {d d' : E (N+1) → Fin (N+1) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hf' : MemLp f' 2 (volume.restrict Ω))
    (hd : ∀ i, MemLp (fun x => d x i) 2 (volume.restrict Ω))
    (hd' : ∀ i, MemLp (fun x => d' x i) 2 (volume.restrict Ω)) :
    ⟪jet (volume.restrict Ω) (volume.restrict Ω) f d,
      jet (volume.restrict Ω) (volume.restrict Ω) f' d'⟫ =
      (∫ x in Ω, f x * f' x) + ∫ x in Ω, ∑ i, d x i * d' x i := by
  rw [WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (asL2_inner hf hf') (vector_pair hd hd')
lemma block_zero_pair {f : E (N+1) → ℝ} {d d' : E (N+1) → Fin (N+1) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hd : ∀ i, MemLp (fun x => d x i) 2 (volume.restrict Ω))
    (hd' : ∀ i, MemLp (fun x => d' x i) 2 (volume.restrict Ω)) :
    ⟪jet (volume.restrict Ω) (volume.restrict Ω) 0 d,
      jet (volume.restrict Ω) (volume.restrict Ω) f d'⟫ =
      ∫ x in Ω, ∑ i, d x i * d' x i := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using
    block_pair MemLp.zero hf hd hd'
lemma blockSlice_l2 (hu : MemLp u 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    MemLp (graphSlice Ω u g) 2 (timeMeasure T) :=
  l2_prod (scalarSlice_memL2 hu) (vectorSlice_memL2 hg)
lemma interval_inner_left {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : ℝ → Y} (hf : IntervalIntegrable f volume a b) (y : Y) :
    ⟪∫ s in a..b, f s,y⟫ = ∫ s in a..b, ⟪f s,y⟫ := by
  simp_rw [real_inner_comm y _]
  exact ((InnerProductSpace.toDual ℝ Y y).intervalIntegral_comp_comm hf).symm
lemma smooth_block_test (hΩ : Bornology.IsBounded Ω)
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T))
    (hφ : ContDiff ℝ 1 φ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪(∫ s in (0:ℝ)..t, graphSlice Ω 0 F s), stateBlock hΩ (smoothState hΩ hφ)⟫ =
      ∫ s in (0:ℝ)..t, ∫ x in Ω, ∑ i, F (x,s) i * Sobolev.grad φ₀ x i := by
  have hi := blockSlice_l2 (u := 0) MemLp.zero hF
  have hin : IntervalIntegrable (graphSlice Ω 0 F) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hi.integrable (by norm_num)).mono_measure (timeMeasure_le ht.2))
  rw [interval_inner_left hin, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_time_mono ht.2 (vectorSlice_ae hF)] with s hs
  exact block_zero_pair (memL2_continuous hΩ hφ.continuous)
    (d := fun x => F (x,s)) hs (grad_memL2 hΩ hφ)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma EnergyGraph.of_inner {ι : Type*} {T : ℝ} (G : EnergyGraph V H Y)
    (f : ι → V) (dense : ∀ p q : ℝ → V,
      (∀ i, ∀ᵐ t ∂timeMeasure T, ⟪p t,f i⟫ = ⟪q t,f i⟫) → p =ᵐ[timeMeasure T] q)
    {x : H} {v : ℝ → V} {B : ℝ → Y}
    (hT : 0 < T) (hv : MemLp v 2 (timeMeasure T)) (hB : MemLp B 2 (timeMeasure T))
    (h : ∀ i, ∀ᵐ t ∂timeMeasure T,
      ⟪G.j (v t),G.j (f i)⟫ = ⟪x,G.j (f i)⟫ -
        ⟪(∫ s in (0:ℝ)..t, B s), G.k (f i)⟫) :
    G.Evolution T x v B := by
  refine ⟨hT,hv,hB,?_⟩
  apply dense
  intro i
  filter_upwards [h i] with t ht
  rw [inner_sub_left, adjoint_inner_left, adjoint_inner_left, adjoint_inner_left]
  exact ht.symm
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left)
lemma smooth_scalar_test (hΩ : Bornology.IsBounded Ω)
    (h₀ : MemLp u₀ 2 (volume.restrict Ω)) (hφ : ContDiff ℝ 1 φ₀) :
    ⟪asL2 (volume.restrict Ω) u₀, stateValue hΩ (smoothState hΩ hφ)⟫ =
      ∫ x in Ω, u₀ x * φ₀ x :=
  asL2_inner h₀ (memL2_continuous hΩ hφ.continuous)
lemma evolution_of_pairings (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    {x : ScalarSpace Ω} {v : ℝ → State hΩ} {B : ℝ → SpatialSpace Ω}
    (hT : 0 < T) (hv : MemLp v 2 (timeMeasure T)) (hB : MemLp B 2 (timeMeasure T))
    (h : ∀ (φ : E (N+1) → ℝ) (hφ : ContDiff ℝ 1 φ), ∀ᵐ t ∂timeMeasure T,
      ⟪stateValue hΩ (v t), stateValue hΩ (smoothState hΩ hφ)⟫ =
        ⟪x, stateValue hΩ (smoothState hΩ hφ)⟫ -
          ⟪(∫ s in (0:ℝ)..t, B s), stateBlock hΩ (smoothState hΩ hφ)⟫) :
    (spatialGraph hΩ ho).Evolution T x v B := by
  let f : {φ : E (N+1) → ℝ // ContDiff ℝ 1 φ} → State hΩ := fun φ =>
    smoothState hΩ φ.property
  exact (spatialGraph hΩ ho).of_inner f
    (fun _ _ hd => state_ae_eq (fun φ hφ => hd ⟨φ,hφ⟩)) hT hv hB
    (fun φ => h φ.val φ.property)
theorem Neumann.evolution (h : Neumann Ω T u₀ u F) (hΩ : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hT : 0 < T) (hu₀ : MemLp u₀ 2 (volume.restrict Ω))
    (hu : InGraph Ω T u g) (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T)) :
    (spatialGraph hΩ ho).Evolution T (asL2 (volume.restrict Ω) u₀)
      (liftedState hΩ u g) (graphSlice Ω 0 F) := by
  apply evolution_of_pairings hΩ ho hT (liftedState_l2 hΩ hu.1 hu.2.1)
    (blockSlice_l2 MemLp.zero hF)
  intro φ hφ
  filter_upwards [h.moment hΩ hT hu₀ hu.1 hF hφ, scalarSlice_ae hu.1,
    liftedState_ae hΩ (hu.slices hΩ), ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t hm hu' hl ht
  rw [hl.1, smooth_scalar_test hΩ hu₀ hφ, smooth_block_test hΩ hF hφ (Ioo_subset_Icc_self ht)]
  exact (smooth_scalar_test hΩ hu' hφ).trans hm
lemma cylinder_le {a T : ℝ} (ha : a ≤ T) (Ω : Set (E (N+1))) :
    cylinder Ω a ≤ cylinder Ω T :=
  Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right ha)) le_rfl
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma EnergyGraph.Evolution.equal_of_flux {G : EnergyGraph V H Y} {a T : ℝ}
    {x : H} {v w : ℝ → V} {F B : ℝ → Y}
    (h : G.Evolution T x v F) (h' : G.Evolution T x w B)
    (haT : a ≤ T) (hmono : ∀ᵐ s ∂timeMeasure a, 0 ≤ ⟪(F-B) s,G.k ((v-w) s)⟫) :
    v =ᵐ[timeMeasure a] w := by
  have hd := h.sub h'
  obtain ⟨U,_,_,hu,hl⟩ := hd.continuous_representative
  filter_upwards [ae_time_mono haT hu, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := a))] with t htu ht
  have he := hd.energy hl ⟨ht.1.le,ht.2.le.trans haT⟩
  have hp := integral_nonneg_of_ae (ae_time_mono ht.2.le hmono)
  rw [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  have h0 : U t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖U t‖]))
  apply sub_eq_zero.mp
  apply G.inj
  rw [map_zero]
  exact htu.symm.trans h0
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {u' : E (N+1) × ℝ → ℝ} {g' F' : E (N+1) × ℝ → Fin (N+1) → ℝ}
lemma ae_slice_right {P : E (N+1) × ℝ → Prop} (h : ∀ᵐ p ∂cylinder Ω T, P p) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume.restrict Ω, P (x,t) := by
  rw [cylinder_prod] at h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
lemma graphSlice_sub_ae (hu : MemLp u 2 (cylinder Ω T))
    (hu' : MemLp u' 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (hg' : ∀ i, MemLp (fun p => g' p i) 2 (cylinder Ω T)) :
    ∀ᵐ t ∂timeMeasure T, graphSlice Ω u g t - graphSlice Ω u' g' t =
      graphSlice Ω (u-u') (g-g') t := by
  filter_upwards [scalarSlice_ae hu, scalarSlice_ae hu',vectorSlice_ae hg,vectorSlice_ae hg']
    with t ht ht' hs hs'
  exact jet_ext (asL2_sub ht ht').symm (fun i => (asL2_sub (hs i) (hs' i)).symm)
lemma ae_eq_of_scalarSlice_eq (hu : MemLp u 2 (cylinder Ω T))
    (hu' : MemLp u' 2 (cylinder Ω T))
    (h : scalarSlice Ω u =ᵐ[timeMeasure T] scalarSlice Ω u') : u =ᵐ[cylinder Ω T] u' := by
  have hz : ‖asL2 (cylinder Ω T) (u-u')‖ ^ 2 = 0 := by
    rw [asL2_norm_sq (hu.sub hu'), ← scalarSlice_isometry (hu.sub hu')]
    apply integral_eq_zero_of_ae
    filter_upwards [scalarSlice_ae hu,scalarSlice_ae hu',h] with t ht ht' he
    have e : scalarSlice Ω (u-u') t = 0 := (asL2_sub ht ht').trans (sub_eq_zero.mpr he)
    simp [e]
  rw [asL2_sub hu hu',asL2_eq hu,asL2_eq hu'] at hz
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  refine hu.coeFn_toLp.symm.trans ?_
  rw [he]
  exact hu'.coeFn_toLp
lemma ae_eq_of_graphSlice_eq (hu : MemLp u 2 (cylinder Ω T))
    (hu' : MemLp u' 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T))
    (hg' : ∀ i, MemLp (fun p => g' p i) 2 (cylinder Ω T))
    (h : graphSlice Ω u g =ᵐ[timeMeasure T] graphSlice Ω u' g') :
    u =ᵐ[cylinder Ω T] u' ∧ g =ᵐ[cylinder Ω T] g' := by
  refine ⟨ae_eq_of_scalarSlice_eq hu hu' (h.fun_comp WithLp.fst),?_⟩
  have hi : ∀ᵐ p ∂cylinder Ω T, ∀ i, g p i = g' p i :=
    ae_all_iff.mpr fun i => ae_eq_of_scalarSlice_eq (hg i) (hg' i)
      (h.fun_comp (fun z => z.snd i))
  exact hi.mono (fun _ hp => funext hp)
theorem Neumann.eq_of_monotone (h : Neumann Ω T u₀ u F) (h' : Neumann Ω T u₀ u' F')
    (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : InGraph Ω T u g)
    (hu' : InGraph Ω T u' g')
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T))
    (hF' : ∀ i, MemLp (fun p => F' p i) 2 (cylinder Ω T))
    {a : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hmono : ∀ᵐ p ∂cylinder Ω a, 0 ≤ ∑ i, (F p i - F' p i) * (g p i - g' p i)) :
    u =ᵐ[cylinder Ω a] u' ∧ g =ᵐ[cylinder Ω a] g' := by
  have he := h.evolution hΩ ho (ha.trans_le haT) hu₀ hu hF
  have he' := h'.evolution hΩ ho hT hu₀ hu' hF'
  have hs := liftedState_ae hΩ (hu.slices hΩ)
  have hs' := liftedState_ae hΩ (hu'.slices hΩ)
  have hv : liftedState hΩ u g =ᵐ[timeMeasure a] liftedState hΩ u' g' := by
    apply he.equal_of_flux he' haT
    filter_upwards [ae_slice_right hmono,ae_time_mono haT hs,ae_time_mono haT hs',
      ae_time_mono haT (graphSlice_sub_ae hu.1 hu'.1 hu.2.1 hu'.2.1),
      ae_time_mono haT (graphSlice_sub_ae (u := 0) (u' := 0) MemLp.zero MemLp.zero hF hF'),
      ae_time_mono haT (scalarSlice_ae (hu.1.sub hu'.1)),
      ae_time_mono haT (vectorSlice_ae (g := F-F') (fun i => (hF i).sub (hF' i))),
      ae_time_mono haT (vectorSlice_ae (g := g-g') (fun i => (hu.2.1 i).sub (hu'.2.1 i)))]
      with t hm ht ht' hsub hsub' hu₁ hF₁ hg₁
    rw [Pi.sub_apply,Pi.sub_apply,spatial_graph_k,map_sub,ht.2,ht'.2,hsub,hsub',sub_self]
    exact (integral_nonneg_of_ae hm).trans_eq
      (block_zero_pair hu₁ (d := fun x => (F-F') (x,t))
        (d' := fun x => (g-g') (x,t)) hF₁ hg₁).symm
  have hc := cylinder_le haT Ω
  apply ae_eq_of_graphSlice_eq (hu.1.mono_measure hc) (hu'.1.mono_measure hc)
    (fun i => (hu.2.1 i).mono_measure hc) (fun i => (hu'.2.1 i).mono_measure hc)
  filter_upwards [ae_time_mono haT hs,ae_time_mono haT hs',hv] with t ht ht' htv
  exact ht.2.symm.trans ((congrArg (stateBlock hΩ) htv).trans ht'.2)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type}
theorem nonlinear_existence [Fintype ι] (D : Data Ω T ι) :
    ∃ u g, D.Solves u u g := by
  apply D.nonlin
  intro u₀ u v g h F G z z' hu₀ hu hv hF hG a ha haT hmono
  exact (z.eq_of_monotone z' D.domain.2.2.1 D.domain.1 D.pos hu₀ hu hv hF hG ha haT hmono).1
def clipped (L : ℝ) (x : ℝ) := 1 + max 0 (min x L)
lemma clipped_bound {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 1 ≤ clipped L x ∧ clipped L x ≤ 1+L := by
  unfold clipped
  exact ⟨le_add_of_nonneg_right (le_max_left _ _),add_le_add_right (max_le hL (min_le_right _ _)) _⟩
lemma clipped_eq {L x : ℝ} (h : x ∈ Icc 0 L) : clipped L x = 1+x := by
  rw [clipped,min_eq_left h.2,max_eq_right h.1]
theorem clipped_existence (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    {u₀ : Bool → Sp N} (h₀ : ∀ i, MemLp (u₀ i) 2 (volume.restrict Ω))
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ (u : Bool → Field N) (g : Bool → Flow N), ∀ i, InGraph Ω T (u i) (g i) ∧
      Neumann Ω T (u₀ i) (u i) (fun p k => clipped L (u (!i) p) * g i p k) := by
  let D : Data Ω T Bool := ⟨hΩ,hT,u₀,fun _ => 0,fun _ => clipped L,(!·),1,1+L,
    one_pos,fun _ => clipped_bound hL,fun _ => by unfold clipped; fun_prop,
    h₀,fun _ _ => MemLp.zero⟩
  obtain ⟨u,g,h⟩ := nonlinear_existence D
  refine ⟨u,g,fun i => ⟨h.graph i,?_⟩⟩
  have he : D.current u g i = (fun p k => clipped L (u (!i) p) * g i p k) := by
    funext p k
    simp only [Data.current,Data.coeff,flux,D,Pi.zero_apply,add_zero]
  exact he ▸ h.law i
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
section Cut
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {w a u : X → ℝ} {U : ℕ → X → ℝ}
def high (w : X → ℝ) (b : ℝ) := {x | b ≤ w x}
def level (n : ℕ) : ℝ := 1 / (n+1:ℝ)
lemma level_pos (n) : 0 < level n := by unfold level; positivity
lemma level_zero : Tendsto level atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
lemma measurable_high (hw : Measurable w) (b : ℝ) : MeasurableSet (high w b) :=
  measurableSet_le measurable_const hw
lemma high_cover (hw : Measurable w) (hp : ∀ᵐ x ∂μ, 0 < w x) :
    AECover μ atTop (fun n => high w (level n)) :=
  ⟨hp.mono fun _ h => (level_zero.eventually_lt_const h).mono fun _ h' => h'.le,
    fun n => measurable_high hw (level n)⟩
structure Light (μ : Measure X) (w : X → ℝ) (U : ℕ → X → ℝ) : Prop where
  l1 : ∀ j, Integrable (U j) μ
  bound : ∃ M : ℝ, ∀ j, (∫ x, |U j x| ∂μ) ≤ M
  early : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ j, (∫ x in (high w b)ᶜ, |U j x| ∂μ) ≤ ε
structure WeakOne (μ : Measure X) (U : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  l1 : ∀ j, Integrable (U j) μ
  dst : Integrable u μ
  test : ∀ a : X → ℝ, AEStronglyMeasurable a μ → ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |a x| ≤ B) →
    Tendsto (fun j => ∫ x, U j x * a x ∂μ) atTop (𝓝 (∫ x, u x * a x ∂μ))
lemma Light.subseq (h : Light μ w U) (σ : ℕ → ℕ) : Light μ w (fun j => U (σ j)) := by
  obtain ⟨B,hb⟩ := h.bound
  refine ⟨fun _ => h.l1 _,⟨B,fun _ => hb _⟩,fun ε he => ?_⟩
  obtain ⟨b,hb,hb'⟩ := h.early ε he
  exact ⟨b,hb,fun _ => hb' _⟩
lemma cut_meas (hw : Measurable w) {B b : ℝ} (hb : 0 < b)
    (ha : AEStronglyMeasurable a μ) (hB : 0 ≤ B) (haB : ∀ᵐ x ∂μ, |a x| ≤ B) :
    AEStronglyMeasurable ((high w b).indicator (a / w)) μ ∧
    ∀ᵐ x ∂μ, ‖(high w b).indicator (a / w) x‖ ≤ B/b := by
  refine ⟨(ha.aemeasurable.div hw.aemeasurable).aestronglyMeasurable.indicator (measurable_high hw b),?_⟩
  filter_upwards [haB] with x hx
  by_cases hy : x ∈ high w b
  · have hh : b ≤ w x := hy
    rw [indicator_of_mem hy,Real.norm_eq_abs,Pi.div_apply,abs_div,abs_of_pos (hb.trans_le hh)]
    exact div_le_div₀ hB hx hb hh
  · rw [indicator_of_notMem hy,norm_zero]
    positivity
lemma cut_int (hw : Measurable w) {b : ℝ} (hb : 0 < b) (u a : X → ℝ) :
    (∫ x, w x * u x * (high w b).indicator (a/w) x ∂μ) =
      ∫ x in high w b, u x * a x ∂μ := by
  rw [← integral_indicator (measurable_high hw b)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ high w b
  · have hp : 0 < w x := hb.trans_le hx
    rw [indicator_of_mem hx,indicator_of_mem hx,Pi.div_apply]
    field_simp
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
variable [IsFiniteMeasure μ]
lemma cut_lim (hw : Measurable w) (h : Weak μ (fun j x => w x * U j x) (fun x => w x * u x))
    {B b : ℝ} (hb : 0 < b) (ha : AEStronglyMeasurable a μ)
    (hB : 0 ≤ B) (haB : ∀ᵐ x ∂μ, |a x| ≤ B) :
    Tendsto (fun j => ∫ x in high w b, U j x * a x ∂μ) atTop (𝓝 (∫ x in high w b, u x * a x ∂μ)) := by
  obtain ⟨hg,hg'⟩ := cut_meas hw hb ha hB haB
  have ht := h.lim _ (MemLp.of_bound hg _ hg')
  simp_rw [cut_int hw hb] at ht
  exact ht
lemma cut_l1 (hw : Measurable w) {b : ℝ} (hb : 0 < b)
    (h : MemLp (fun x => w x * u x) 2 μ) : IntegrableOn u (high w b) μ := by
  obtain ⟨hg,hg'⟩ := cut_meas (μ := μ) (a := fun _ => 1) hw hb aestronglyMeasurable_const
    zero_le_one (Eventually.of_forall fun _ => (abs_of_pos one_pos).le)
  have hi := (h.integrable (by norm_num)).mul_bdd hg hg'
  apply hi.integrableOn.congr_fun_ae
  filter_upwards [ae_restrict_mem (measurable_high hw b)] with x hx
  have hp : 0 < w x := hb.trans_le hx
  rw [indicator_of_mem hx,Pi.div_apply]
  field_simp
omit [IsFiniteMeasure μ] in
lemma divide_meas (hw : Measurable w) (hp : ∀ᵐ x ∂μ, 0 < w x)
    (h : MemLp (fun x => w x * u x) 2 μ) : AEStronglyMeasurable u μ := by
  have ha := h.aestronglyMeasurable.aemeasurable.div hw.aemeasurable
  apply ha.aestronglyMeasurable.congr
  filter_upwards [hp] with x hx
  exact mul_div_cancel_left₀ _ hx.ne'
lemma sign_one (x : ℝ) : abs (x / |x|) ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hx)]
lemma abs_by_sign (x : ℝ) : x * (x/|x|) = |x| := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← mul_div_assoc,← sq,← sq_abs]
  exact (div_eq_iff (abs_ne_zero.mpr hx)).mpr (sq _)
lemma weak_l1 (hw : Measurable w) (hp : ∀ᵐ x ∂μ, 0 < w x)
    (h : Weak μ (fun j x => w x * U j x) (fun x => w x * u x))
    (hl : Light μ w U) : Integrable u μ := by
  obtain ⟨M,hM⟩ := hl.bound
  let a := fun x => u x / |u x|
  have hu := (divide_meas hw hp h.dst).aemeasurable
  have ha : AEStronglyMeasurable a μ :=
    (hu.div ((continuous_abs.measurable).comp_aemeasurable hu)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, |a x| ≤ 1 := Eventually.of_forall fun x => sign_one _
  apply (high_cover hw hp).integrable_of_integral_norm_bounded M (fun i => cut_l1 hw (level_pos i) h.dst)
  filter_upwards with n
  have hi := cut_lim hw h (level_pos n) ha zero_le_one hb
  simp only [Real.norm_eq_abs]
  have he : (fun x => u x * a x) = fun x => |u x| := funext fun x => abs_by_sign (u x)
  rw [← he]
  apply le_of_tendsto hi
  filter_upwards with j
  have hm := (hl.l1 j).mul_bdd ha (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1)
  refine le_trans (integral_mono_ae hm.integrableOn (hl.l1 j).abs.integrableOn ?_)
    ((setIntegral_le_integral (hl.l1 j).abs (Eventually.of_forall fun x => abs_nonneg _)).trans (hM j))
  filter_upwards [ae_restrict_of_ae hb] with x hx
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hx)
omit [IsFiniteMeasure μ] in
lemma tail_estimate (hw : Measurable w) (hu : Integrable u μ) {B : ℝ}
    (ha : AEStronglyMeasurable a μ) (haB : ∀ᵐ x ∂μ, |a x| ≤ B) (b : ℝ) :
    dist (∫ x, u x * a x ∂μ) (∫ x in high w b, u x * a x ∂μ) ≤
      (∫ x in (high w b)ᶜ, |u x| ∂μ) * B := by
  have hi := hu.mul_bdd ha (by simpa only [Real.norm_eq_abs] using haB : ∀ᵐ x ∂μ, ‖a x‖ ≤ B)
  rw [Real.dist_eq,← setIntegral_compl (measurable_high hw _) hi,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs.integrableOn
    (hu.abs.mul_const B).integrableOn ?_)
  filter_upwards [ae_restrict_of_ae haB] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
theorem forget_weight (hw : Measurable w) (hp : ∀ᵐ x ∂μ, 0 < w x)
    (h : Weak μ (fun j x => w x * U j x) (fun x => w x * u x))
    (hl : Light μ w U) : WeakOne μ U u := by
  have hu := weak_l1 hw hp h hl
  refine ⟨hl.l1,hu,?_⟩
  intro φ hφ B hb hB
  have hi := hu.mul_bdd hφ (by simpa only [Real.norm_eq_abs] using hB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B)
  have ht := (high_cover hw hp).integral_tendsto_of_countably_generated hi
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε he
  let δ := ε / (3*(B+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he' : δ*B < ε/3 := by
    unfold δ
    field_simp
    nlinarith
  obtain ⟨b,hb',hh⟩ := hl.early δ hd
  obtain ⟨n,h1,h2⟩ := ((level_zero.eventually_lt_const hb').and (ht (ε/3) (by positivity))).exists
  have hy := cut_lim hw h (level_pos n) hφ hb hB
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with j hj
  have hc := tail_estimate hw (hl.l1 j) hφ hB (level n)
  have hs : (high w (level n))ᶜ ⊆ (high w b)ᶜ :=
    compl_subset_compl.mpr (fun _ h => h1.le.trans h)
  have hh' := setIntegral_mono_set (hl.l1 j).abs.integrableOn
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hs)
  have h3 := (hc.trans (mul_le_mul_of_nonneg_right (hh'.trans (hh j)) hb)).trans_lt he'
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    ((add_lt_add (add_lt_add h3 hj) h2).trans_eq (by ring))
end Cut
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
def clockWeight (N : ℕ) (t : ℝ) := t ^ (N+1)
def wt (p : ST N) := clockWeight N p.2
def weighted (u : Field N) (p : ST N) := wt p * u p
def weightedGrad (g : Flow N) (p : ST N) (i : Fin (N+1)) := wt p * g p i
lemma wt_meas : Measurable (wt (N := N)) := by unfold wt clockWeight; fun_prop
lemma wt_bd {p : ST N} (h : p.2 ∈ Ioo (0:ℝ) 1) : 0 < wt p ∧ wt p ≤ 1 :=
  ⟨pow_pos h.1 _,pow_le_one₀ h.1.le h.2.le⟩
lemma wt_ae (hm : MeasurableSet Ω) : ∀ᵐ p ∂cylinder Ω 1, 0 < wt p ∧ wt p ≤ 1 :=
  (ae_restrict_mem (spaceTime_meas hm 1)).mono fun _ h => wt_bd h.2
lemma wt_ae_abs (hm : MeasurableSet Ω) : ∀ᵐ p ∂cylinder Ω 1, |wt p| ≤ 1 :=
  (wt_ae hm).mono fun _ h => (abs_of_pos h.1).trans_le h.2
lemma clock_derivative {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {φ : Field N} (hφ : ContDiff ℝ 1 φ)
    (p : ST N) (i : Fin (N+1)) :
    partialX (fun q => η q.2 * φ q) p i = η p.2 * partialX φ p i := by
  rw [← slice_grad (φ := fun q => η q.2 * φ q) ((hη.comp contDiff_snd).mul hφ) p.1 p.2 i,
    ← slice_grad hφ p.1 p.2 i]
  have hf : ContDiff ℝ 1 (fun x => φ (x,p.2)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  unfold Sobolev.grad
  rw [((hf.differentiable one_ne_zero p.1).hasFDerivAt.const_mul (η p.2)).fderiv]
  rfl
lemma bounded_factor {X : Type} [MeasurableSpace X] {μ : Measure X} {b f : X → ℝ} {B : ℝ}
    (hb : AEStronglyMeasurable b μ) (hB : ∀ᵐ x ∂μ, |b x| ≤ B)
    {F : ℕ → X → ℝ} (hf : MemLp f 2 μ) (hF : ∀ j, MemLp (F j) 2 μ)
    (ht : Tendsto (fun j => ∫ x, (F j x - f x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (b x*F j x - b x*f x)^2 ∂μ) atTop (𝓝 0) := by
  apply (asL2_tendsto_iff _ (fun j => memL2_mul hb hB (hF j)) (memL2_mul hb hB hf)).mp
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := tendsto_iff_dist_tendsto_zero.mp ((asL2_tendsto_iff _ hF hf).mpr ht)
  have hm := hh.const_mul |B|
  rw [mul_zero] at hm
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hm
  intro j
  rw [dist_eq_norm,dist_eq_norm,← asL2_sub (memL2_mul hb hB (hF j)) (memL2_mul hb hB hf),
    ← asL2_sub (hF j) hf]
  have he : ((fun x => b x * F j x) - fun x => b x * f x) = fun x => b x * (F j - f) x :=
    funext fun x => (mul_sub _ _ _).symm
  rw [he]
  exact mul_asL2 hb hB ((hF j).sub hf)
variable {u : Field N} {g : Flow N} {I : Set ℝ}
lemma graph_time (hΩ : Bornology.IsBounded Ω) (hI : Bornology.IsBounded I)
    (h : LocalGraph Ω I u g) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    {M : ℝ} (hb : ∀ᵐ p ∂volume.restrict (Ω ×ˢ I), |η p.2| ≤ M) :
    LocalGraph Ω I (fun p => η p.2*u p) (fun p i => η p.2*g p i) := by
  obtain ⟨hu,hg,φ,hφ,h1,h2⟩ := h
  have ha : AEStronglyMeasurable (fun p : ST N => η p.2) (volume.restrict (Ω ×ˢ I)) :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hp (j) : MemLp (φ j) 2 (volume.restrict (Ω ×ˢ I)) :=
    memL2_continuous (hΩ.prod hI) (hφ j).continuous
  refine ⟨memL2_mul ha hb hu,fun i => memL2_mul ha hb (hg i),fun j p => η p.2*φ j p,
    fun j => (hη.comp contDiff_snd).mul (hφ j),bounded_factor ha hb hu hp h1,?_⟩
  intro i
  simp_rw [fun j p => clock_derivative hη (hφ j) p i]
  exact bounded_factor (F := fun j p => partialX (φ j) p i) ha hb (hg i)
    (fun j => memL2_continuous (hΩ.prod hI) (continuous_partialX (hφ j) i)) (h2 i)
lemma weighted_graph (hΩ : IsBoundedLipschitzDomain Ω) (h : InGraph Ω 1 u g) :
    InGraph Ω 1 (weighted u) (weightedGrad g) :=
  graph_time (η := clockWeight N) hΩ.2.2.1 (Metric.isBounded_Ioo 0 1) h
    (by unfold clockWeight; fun_prop) (wt_ae_abs hΩ.1.measurableSet)
lemma weighted_probe {φ : Sp N} (hΩ : Bornology.IsBounded Ω) (hφ : ContDiff ℝ 1 φ)
    (hu : MemLp u 2 (cylinder Ω 1)) (hw : MemLp (weighted u) 2 (cylinder Ω 1)) :
    ∀ᵐ t ∂timeMeasure 1, probe Ω φ (weighted u) t = clockWeight N t * probe Ω φ u t := by
  have hm := memL2_continuous (μ := volume) hΩ hφ.continuous
  filter_upwards [probe_eq hu hm,probe_eq hw hm] with t h h'
  rw [h,h']
  unfold moment weighted wt
  simp_rw [mul_assoc,integral_const_mul]
lemma continuous_bdd {X : Type} [MetricSpace X] [ProperSpace X] {s : Set X} {f : X → ℝ}
    (hs : Bornology.IsBounded s) (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, |f x| ≤ B := by
  obtain ⟨M,hm⟩ := hs.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|M|,abs_nonneg _,fun x hx => by
    rw [← Real.norm_eq_abs]
    exact (hm x (subset_closure hx)).trans (le_abs_self _)⟩
lemma WeakOne.continuous_test {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] {μ : Measure X} {s : Set X} {U : ℕ → X → ℝ} {u φ : X → ℝ}
    (w : WeakOne (μ.restrict s) U u)
    (hs : Bornology.IsBounded s) (hm : MeasurableSet s) (hφ : Continuous φ) :
    Tendsto (fun j => ∫ x in s, U j x * φ x ∂μ) atTop (𝓝 (∫ x in s, u x * φ x ∂μ)) := by
  obtain ⟨B,hb,h⟩ := continuous_bdd hs hφ
  exact w.test _ hφ.aestronglyMeasurable B hb
    ((ae_restrict_mem hm).mono fun x hx => h x hx)
lemma cum_limit (hΩ : IsBoundedLipschitzDomain Ω)
    {W : ℕ → Flow N} {F : Flow N} {φ : Sp N} (hφ : ContDiff ℝ 1 φ)
    (hw : ∀ i, WeakOne (cylinder Ω 1) (fun j p => W j p i) (fun p => F p i)) (t : ℝ) :
    Tendsto (fun j => cumPair Ω 1 φ (W j) t) atTop (𝓝 (cumPair Ω 1 φ F t)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨B,hb,h⟩ := continuous_bdd hΩ.2.2.1 (grad_continuous hφ i)
  apply (hw i).test _ (cutoff_mem hΩ.2.2.1 hφ t i).aestronglyMeasurable B hb
  filter_upwards [ae_restrict_mem (spaceTime_meas hΩ.1.measurableSet 1)] with p hp
  unfold cutoffTest
  by_cases hx : p ∈ {p : ST N | p.2 ∈ Ioo (0:ℝ) t}
  · rw [indicator_of_mem hx]
    exact h _ hp.1
  · rwa [indicator_of_notMem hx,abs_zero]
lemma cauchy_bound_ae {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {V : ℕ → X → ℝ} {v : X → ℝ} {B : ℝ}
    (hm : ∀ j, MemLp (V j) 2 μ) (hb : ∀ j, ∀ᵐ x ∂μ, |V j x| ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => V j x) atTop (𝓝 (v x))) :
    CauchySeq (fun j => asL2 μ (V j)) := by
  have hv : MemLp v 2 μ := by
    apply MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae _
      (fun j => (hm j).aestronglyMeasurable) ht) B
    filter_upwards [ht,ae_all_iff.mpr hb] with x hx hx'
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hx.abs (Eventually.of_forall hx')
  exact (strong_dominated hm hv (memLp_const B) hb ht).cauchySeq
lemma probe_bdd (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : Sp N} (hφ : ContDiff ℝ 1 φ)
    (hu : MemLp u 2 (cylinder Ω 1)) {B M : ℝ}
    (hb : ∀ x ∈ Ω, |φ x| ≤ B) (hB : 0 ≤ B)
    (hm : ∀ᵐ t ∂timeMeasure 1, (∫ x in Ω, |u (x,t)|) ≤ M) :
    ∀ᵐ t ∂timeMeasure 1, |probe Ω φ u t| ≤ M * B := by
  have hψ := memL2_continuous (μ := volume) hΩ.2.2.1 hφ.continuous
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  filter_upwards [hm,scalarSlice_ae hu,probe_eq hu hψ] with t ht h ht'
  rw [ht',moment]
  refine abs_integral_le_integral_abs.trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right ht hB))
  rw [← integral_mul_const]
  have hi := (h.integrable (by norm_num)).abs.mul_const B
  apply integral_mono_ae (h.integrable_mul hψ).abs hi
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
theorem strong_weighted (hΩ : IsBoundedLipschitzDomain Ω)
    {U₀ : ℕ → Sp N} {u₀ : Sp N} {U : ℕ → Field N} {G W : ℕ → Flow N} {F : Flow N}
    (h₀ : ∀ j, MemLp (U₀ j) 2 (volume.restrict Ω))
    (hw₀ : WeakOne (volume.restrict Ω) U₀ u₀)
    (hu : Weak (cylinder Ω 1) (fun j => weighted (U j)) (weighted u))
    (hF : ∀ j i, MemLp (fun p => W j p i) 2 (cylinder Ω 1))
    (hw : ∀ i, WeakOne (cylinder Ω 1) (fun j p => W j p i) (fun p => F p i))
    (hne : ∀ j, Neumann Ω 1 (U₀ j) (U j) (W j))
    (hg : ∀ j, InGraph Ω 1 (U j) (G j)) {M B : ℝ}
    (hM : ∀ j, total Ω 1 (weighted (U j)) (weightedGrad (G j)) ≤ M)
    (hb : ∀ j, ∀ᵐ t ∂timeMeasure 1, (∫ x in Ω, |U j (x,t)|) ≤ B) :
    Tendsto (fun j => asL2 (cylinder Ω 1) (weighted (U j))) atTop (𝓝 (asL2 (cylinder Ω 1) (weighted u))) := by
  apply hu.asL2_tendsto
  apply strong_of_probes hΩ (fun j => weighted_graph hΩ (hg j)) hM
  intro φ hφ
  obtain ⟨C,hC,hc⟩ := continuous_bdd hΩ.2.2.1 hφ.continuous
  have hp (j) := probe_bdd hΩ hφ (hg j).1 hc hC (hb j)
  have he (j) := weighted_probe hΩ.2.2.1 hφ (hg j).1 (hu.seq j)
  have hn (j) := Neumann_probes hΩ.2.2.1 one_pos hφ (h₀ j) (hg j).1 (hF j) (hne j)
  let v := fun t => clockWeight N t * (moment Ω u₀ φ - cumPair Ω 1 φ F t)
  have : IsFiniteMeasure (timeMeasure 1) := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  apply cauchy_bound_ae (V := fun j => probe Ω φ (weighted (U j))) (v := v) (B := B*C)
    (fun j => probe_l2 (hu.seq j) φ)
  · intro j
    filter_upwards [hp j,he j,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with t h1 h2 ht
    have hw' := wt_bd (p := ((0 : E (N+1)),t)) ht
    rw [h2,abs_mul,abs_of_pos (show 0 < clockWeight N t from hw'.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw'.2).trans h1
  · filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr hn] with t ht ht'
    simp_rw [ht,ht']
    have hl := hw₀.continuous_test hΩ.2.2.1 hΩ.1.measurableSet hφ.continuous
    exact (hl.sub (cum_limit hΩ hφ hw t)).const_mul (clockWeight N t)
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type} {U : ℕ → Field N} {u : Field N} {G : ℕ → Flow N} {g : Flow N}
structure Controlled (Ω : Set (E (N+1))) (U : ℕ → Field N) : Prop where
  light : Light (cylinder Ω 1) wt U
  l2 : ∀ j, MemLp (weighted (U j)) 2 (cylinder Ω 1)
  bd : ∃ B : ℝ, ∀ j, ‖asL2 (cylinder Ω 1) (weighted (U j))‖ ≤ B
structure Converges (Ω : Set (E (N+1))) (U : ℕ → Field N) (u : Field N) : Prop where
  one : WeakOne (cylinder Ω 1) U u
  two : Weak (cylinder Ω 1) (fun j => weighted (U j)) (weighted u)
lemma finite_cylinder (hΩ : Bornology.IsBounded Ω) (T : ℝ) : IsFiniteMeasure (cylinder Ω T) :=
  isFiniteMeasure_restrict.mpr (cylinder_bounded hΩ T).measure_lt_top.ne
lemma WeakOne.subseq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → X → ℝ} {u : X → ℝ}
    (h : WeakOne μ U u) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    WeakOne μ (fun j => U (σ j)) u :=
  ⟨fun _ => h.l1 _,h.dst,fun a ha B hb hB => (h.test a ha B hb hB).comp hs.tendsto_atTop⟩
lemma Controlled.subseq (h : Controlled Ω U) (σ : ℕ → ℕ) :
    Controlled Ω (fun j => U (σ j)) := by
  obtain ⟨M,hM⟩ := h.bd
  exact ⟨h.light.subseq σ,fun _ => h.l2 _,M,fun _ => hM _⟩
lemma Converges.subseq (h : Converges Ω U u) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Converges Ω (fun j => U (σ j)) u := ⟨h.one.subseq hs,h.two.subseq hs⟩
lemma extract_weight (hΩ : IsBoundedLipschitzDomain Ω)
    {v : Field N} (hl : Light (cylinder Ω 1) wt U)
    (h : Weak (cylinder Ω 1) (fun j => weighted (U j)) v) : Converges Ω U (v/wt) := by
  have := finite_cylinder hΩ.2.2.1 1
  have hp : ∀ᵐ p ∂cylinder Ω 1, 0 < wt p :=
    (wt_ae hΩ.1.measurableSet).mono fun _ h => h.1
  have he : v =ᵐ[cylinder Ω 1] weighted (v/wt) := by
    filter_upwards [hp] with p h
    exact (mul_div_cancel₀ (v p) h.ne').symm
  have h' := h.congr (fun j => EventuallyEq.rfl) he
  exact ⟨forget_weight wt_meas hp h' hl,h'⟩
theorem controlled_fields [Fintype ι] (hΩ : IsBoundedLipschitzDomain Ω)
    (X : ℕ → ι → Field N) (h : ∀ i, Controlled Ω (fun j => X j i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : ι → Field N, ∀ i, Converges Ω (fun j => X (σ j) i) (x i) := by
  obtain ⟨σ,hs,v,hv⟩ := collect_weak (μ := cylinder Ω 1) (fun i j => weighted (X j i))
    (fun i => (h i).l2) (fun i => (h i).bd)
  exact ⟨σ,hs,fun i => v i/wt,fun i => extract_weight hΩ ((h i).light.subseq σ) (hv i)⟩
def ConvergesVec (Ω : Set (E (N+1))) (G : ℕ → Flow N) (g : Flow N) :=
  ∀ k, Converges Ω (fun j p => G j p k) (fun p => g p k)
lemma ConvergesVec.subseq (h : ConvergesVec Ω G g) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    ConvergesVec Ω (fun j => G (σ j)) g := fun k => (h k).subseq hs
theorem controlled_flows [Fintype ι] (hΩ : IsBoundedLipschitzDomain Ω)
    (Y : ℕ → ι → Flow N) (h : ∀ i k, Controlled Ω (fun j p => Y j i p k)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y : ι → Flow N, ∀ i, ConvergesVec Ω (fun j => Y (σ j) i) (y i) := by
  obtain ⟨σ,hs,v,hv⟩ := controlled_fields (ι := ι × Fin (N+1)) hΩ (fun j a p => Y j a.1 p a.2)
    (fun a => h _ _)
  exact ⟨σ,hs,fun i p k => v (i,k) p,fun i k => hv (i,k)⟩
lemma Weak.ae_unique {X : Type} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → X → ℝ} {u v : X → ℝ} (h : Weak μ U u) (h' : Weak μ U v) : u =ᵐ[μ] v := by
  have h0 := asL2_ae h.dst
  rw [h.unique h'] at h0
  exact h0.symm.trans (asL2_ae h'.dst)
def diagFlux (u : Field N) (g : Flow N) (p : ST N) (i : Fin (N+1)) :=
  (1+u p)*g p i
theorem identify_flux (hΩ : IsBoundedLipschitzDomain Ω)
    (hu : Converges Ω U u) (hg : ConvergesVec Ω G g) {F : Flow N}
    (hf : ConvergesVec Ω (fun j => diagFlux (U j) (G j)) F)
    (ha : ∀ᵐ p ∂cylinder Ω 1, Tendsto (fun j => U j p) atTop (𝓝 (u p)))
    {B : ℝ} (hb : ∀ j, ∀ᵐ p ∂cylinder Ω 1, |weighted (U j) p| ≤ B) :
    F =ᵐ[cylinder Ω 1] diagFlux u g := by
  have hw := wt_ae_abs hΩ.1.measurableSet
  have hm := wt_meas.aestronglyMeasurable (μ := cylinder Ω 1)
  have hl : ∀ᵐ p ∂cylinder Ω 1,
      Tendsto (fun j => wt p + weighted (U j) p) atTop (𝓝 (wt p + weighted u p)) :=
    ha.mono fun p h => (h.const_mul _).const_add _
  have hb' (j) : ∀ᵐ p ∂cylinder Ω 1, |wt p + weighted (U j) p| ≤ 1+B := by
    filter_upwards [hw,hb j] with p h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have he (i) : ∀ᵐ p ∂cylinder Ω 1, F p i = diagFlux u g p i := by
    have lhs := (hf i).two.mul (A := fun _ => wt) (a := wt) (fun _ => hm) hm
      (fun _ => hw) (Eventually.of_forall fun _ => tendsto_const_nhds)
    have rhs := (hg i).two.mul (A := fun j p => wt p + weighted (U j) p)
      (a := fun p => wt p + weighted u p)
      (fun j => hm.add (hu.two.seq j).aestronglyMeasurable) (hm.add hu.two.dst.aestronglyMeasurable) hb' hl
    have hid (v : Field N) (d : Flow N) (p : ST N) :
        (wt p + weighted v p) * weighted (fun x => d x i) p =
          wt p * weighted (fun x => diagFlux v d x i) p := by
      unfold weighted diagFlux
      ring
    have hR := rhs.congr (fun j => Eventually.of_forall (hid (U j) (G j)))
      (Eventually.of_forall (hid u g))
    filter_upwards [lhs.ae_unique hR,wt_ae hΩ.1.measurableSet] with p hp hw'
    exact mul_left_cancel₀ hw'.1.ne' (mul_left_cancel₀ hw'.1.ne' hp)
  filter_upwards [ae_all_iff.mpr he] with p hp
  exact funext hp
lemma weighted_pointwise (hΩ : IsBoundedLipschitzDomain Ω)
    (h : ∀ᵐ p ∂cylinder Ω 1, Tendsto (fun j => weighted (U j) p) atTop (𝓝 (weighted u p))) :
    ∀ᵐ p ∂cylinder Ω 1, Tendsto (fun j => U j p) atTop (𝓝 (u p)) := by
  filter_upwards [h,wt_ae hΩ.1.measurableSet] with p hp hw
  simpa only [weighted,mul_div_cancel_left₀ _ hw.1.ne'] using hp.div_const (wt p)
theorem weighted_family [Fintype ι] (hΩ : IsBoundedLipschitzDomain Ω)
    {X : ℕ → ι → Field N} {x : ι → Field N}
    (hx : ∀ i, Converges Ω (fun j => X j i) (x i))
    (ht : ∀ i, Tendsto (fun j => asL2 (cylinder Ω 1) (weighted (X j i))) atTop
      (𝓝 (asL2 (cylinder Ω 1) (weighted (x i))))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ᵐ p ∂cylinder Ω 1,
      Tendsto (fun j => X (σ j) i p) atTop (𝓝 (x i p)) := by
  apply finite_subsequence (fun i σ => ∀ᵐ p ∂cylinder Ω 1,
    Tendsto (fun j => X (σ j) i p) atTop (𝓝 (x i p)))
  · intro i σ h τ hτ
    exact h.mono fun _ hp => hp.comp hτ.tendsto_atTop
  · intro i σ hs
    obtain ⟨τ,hτ,h⟩ := ae_subsequence (f := fun j => weighted (X (σ j) i))
      ((hx i).two.subseq hs).seq (hx i).two.dst ((ht i).comp hs.tendsto_atTop)
    exact ⟨τ,hτ,weighted_pointwise (U := fun j => X (σ (τ j)) i) hΩ h⟩
lemma total_from_controls (h : Controlled Ω U)
    (hg : ∀ k, Controlled Ω (fun j p => G j p k)) :
    ∃ M : ℝ, ∀ j, total Ω 1 (weighted (U j)) (weightedGrad (G j)) ≤ M := by
  obtain ⟨B,hb⟩ := h.bd
  choose C hc using (fun i => (hg i).bd)
  refine ⟨B^2+∑ i, C i ^ 2,fun j => ?_⟩
  unfold total
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · exact (asL2_norm_sq (h.l2 j)).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hb j) 2)
  · exact (asL2_norm_sq ((hg i).l2 j)).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hc i j) 2)
structure Family (Ω : Set (E (N+1))) (u₀ : ι → Sp N) (U₀ : ℕ → ι → Sp N)
    (X : ℕ → ι → Field N) (Y W : ℕ → ι → Flow N) : Prop where
  data : ∀ i, WeakOne (volume.restrict Ω) (fun j => U₀ j i) (u₀ i)
  initial : ∀ j i, MemLp (U₀ j i) 2 (volume.restrict Ω)
  law : ∀ j i, Neumann Ω 1 (U₀ j i) (X j i) (W j i)
  graph : ∀ j i, InGraph Ω 1 (X j i) (Y j i)
  flux : ∀ j i k, MemLp (fun p => W j i p k) 2 (cylinder Ω 1)
  mass : ∀ i, ∃ B : ℝ, ∀ j, ∀ᵐ t ∂timeMeasure 1, (∫ x in Ω, |X j i (x,t)|) ≤ B
  xc : ∀ i, Controlled Ω (fun j => X j i)
  yc : ∀ i k, Controlled Ω (fun j p => Y j i p k)
  wc : ∀ i k, Controlled Ω (fun j p => W j i p k)
theorem Family.compact [Fintype ι] (hΩ : IsBoundedLipschitzDomain Ω)
    {u₀ : ι → Sp N} {U₀ : ℕ → ι → Sp N}
    {X : ℕ → ι → Field N} {Y W : ℕ → ι → Flow N}
    (h : Family Ω u₀ U₀ X Y W) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (x : ι → Field N) (y w : ι → Flow N), ∀ i,
      Converges Ω (fun j => X (σ j) i) (x i) ∧
      ConvergesVec Ω (fun j => Y (σ j) i) (y i) ∧
      ConvergesVec Ω (fun j => W (σ j) i) (w i) ∧
      InGraph Ω 1 (weighted (x i)) (weightedGrad (y i)) ∧
      ∀ᵐ p ∂cylinder Ω 1, Tendsto (fun j => X (σ j) i p) atTop (𝓝 (x i p)) := by
  obtain ⟨s,hs,x,hx⟩ := controlled_fields hΩ X h.xc
  obtain ⟨r,hr,y,hy⟩ := controlled_flows hΩ (fun j => Y (s j)) (fun i k => (h.yc i k).subseq s)
  obtain ⟨q,hq,w,hw⟩ := controlled_flows hΩ (fun j => W (s (r j)))
    (fun i k => (h.wc i k).subseq (s ∘ r))
  let σ := s ∘ r ∘ q
  have hσ := hs.comp (hr.comp hq)
  have hu (i) : Converges Ω (fun j => X (σ j) i) (x i) := (hx i).subseq (hr.comp hq)
  have hg (i) : ConvergesVec Ω (fun j => Y (σ j) i) (y i) := (hy i).subseq hq
  have ht (i) : Tendsto (fun j => asL2 (cylinder Ω 1) (weighted (X (σ j) i))) atTop
      (𝓝 (asL2 (cylinder Ω 1) (weighted (x i)))) := by
    obtain ⟨B,hB⟩ := h.mass i
    obtain ⟨M,hM⟩ := total_from_controls (G := fun j => Y j i) (h.xc i) (h.yc i)
    exact strong_weighted (U := fun j => X (σ j) i) (G := fun j => Y (σ j) i)
      (W := fun j => W (σ j) i) (F := w i) (U₀ := fun j => U₀ (σ j) i)
      hΩ (fun j => h.initial (σ j) i) ((h.data i).subseq hσ) (hu i).two
      (fun j => h.flux (σ j) i) (fun k => (hw i k).one)
      (fun j => h.law (σ j) i) (fun j => h.graph (σ j) i) (fun j => hM (σ j)) (fun j => hB (σ j))
  obtain ⟨τ,hτ,hlim⟩ := weighted_family (X := fun j => X (σ j)) hΩ hu ht
  refine ⟨σ ∘ τ,hσ.comp hτ,x,y,w,fun i => ⟨(hu i).subseq hτ,(hg i).subseq hτ,
    (hw i).subseq hτ,?_,hlim i⟩⟩
  exact graph_limit (G := fun j => weightedGrad (Y (σ j) i)) hΩ.2.2.1 (hu i).two
    (fun k => (hg i k).two) (fun j => weighted_graph hΩ (h.graph (σ j) i))
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
theorem fatou_norm_real {f : ℕ → X → ℝ} {u : X → ℝ} {C : ℝ}
    (hi : ∀ j, Integrable (f j) μ)
    (hb : ∀ j, (∫ x, ‖f j x‖ ∂μ) ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ (∫ x, ‖u x‖ ∂μ) ≤ C := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hi j).aestronglyMeasurable) hl
  have bound : (∫⁻ x, ‖u x‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun j => ‖f j x‖ₑ) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hl] with x hx
        exact hx.enorm.liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ x, ‖f j x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' (fun i => (hi i).aestronglyMeasurable.enorm)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le ?_
        apply Eventually.frequently
        filter_upwards with j
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hi j)]
        exact ENNReal.ofReal_le_ofReal (hb j)
  have hu : Integrable u μ := ⟨hm,lt_of_le_of_lt bound ENNReal.ofReal_lt_top⟩
  refine ⟨hu,?_⟩
  have hC : 0 ≤ C := le_trans (integral_nonneg fun _ => norm_nonneg _) (hb 0)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hu] at bound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp bound
variable {f g : ℕ → X → ℝ} {u v : X → ℝ}
variable {N : ℕ} {Ω : Set (E (N+1))}
abbrev Z (n : ℕ) := E (n+1) × ℝ
abbrev cyl {n : ℕ} (Ω : Set (E (n+1))) : Measure (Z n) := volume.restrict (spaceTime Ω 1)
def EntAt (Ω : Set (E (N+1))) (u : Z N → ℝ) (M : ℝ) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
    IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧
    (∫ x in Ω, |u (x,t) * Real.log (u (x,t))|) ≤ M
theorem entropy_passes {U : ℕ → Z N → ℝ} {r : Z N → ℝ} {M : ℝ}
    (hi : ∀ j, EntAt Ω (U j) M)
    (hl : ∀ᵐ x ∂(cyl Ω), Tendsto (fun j => U j x) atTop (𝓝 (r x))) :
    EntAt Ω r M := by
  let μx := (volume : Measure (E (N+1))).restrict Ω
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hc : cyl Ω = Measure.map Prod.swap (ν.prod μx) := by
    rw [Measure.prod_swap]
    unfold μx ν
    rw [Measure.prod_restrict]
    rfl
  rw [hc] at hl
  have ht := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hl)
  have hall := ae_all_iff.mpr hi
  filter_upwards [ht,hall] with t htx hx
  have hlim : ∀ᵐ x ∂μx,
      Tendsto (fun j => U j (x,t) * Real.log (U j (x,t))) atTop
        (𝓝 (r (x,t) * Real.log (r (x,t)))) := by
    filter_upwards [htx] with x hlx
    exact (Real.continuous_mul_log.tendsto _).comp hlx
  have hB (j : ℕ) : (∫ x in Ω, ‖U j (x,t) * Real.log (U j (x,t))‖) ≤ M := by
    simp_rw [Real.norm_eq_abs]
    exact (hx j).2
  have hh := fatou_norm_real (fun j => (hx j).1) hB hlim
  simp only [Real.norm_eq_abs] at hh
  exact hh
section
variable {U V : ℕ → Z N → ℝ} {r m : Z N → ℝ}
lemma test_bound (hΩ : IsBoundedLipschitzDomain Ω) {φ : Z N → ℝ} (hφ : Continuous φ) :
    ∃ C : ℝ, ∀ᵐ p ∂(cyl Ω), ‖φ p‖ ≤ C := by
  have hc : IsCompact (closure Ω ×ˢ Icc (0:ℝ) 1) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hΩ.2.2.1.closure⟩).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨C,?_⟩
  have hm : MeasurableSet (spaceTime Ω 1) := hΩ.1.measurableSet.prod measurableSet_Ioo
  filter_upwards [ae_restrict_mem (μ := volume) hm] with p hp
  exact hC p ⟨subset_closure hp.1,Ioo_subset_Icc_self hp.2⟩
end
abbrev Vec (N : ℕ) := Z N → Fin (N+1) → ℝ
end FluxIteration
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type} {U : ℕ → Field N} {u : Field N}
    {G W : ℕ → Flow N} {g F : Flow N} {U₀ : ℕ → Sp N} {u₀ : Sp N}
lemma controlled_derivative (hΩ : IsBoundedLipschitzDomain Ω) (h : ∀ j, InGraph Ω 1 (U j) (G j))
    (hu : Converges Ω U u) (hg : ConvergesVec Ω G g) :
    HasWeakSpatialGrad Ω 1 u g := by
  refine ⟨hu.one.dst,fun i => (hg i).one.dst,?_⟩
  intro i φ hφ hc hs
  have hb := cylinder_bounded hΩ.2.2.1 1
  have hm := spaceTime_meas hΩ.1.measurableSet 1
  have hl := hu.one.continuous_test hb hm (continuous_partialX hφ i)
  have hr := ((hg i).one.continuous_test hb hm hφ.continuous).neg
  exact tendsto_nhds_unique hl (hr.congr (fun j => ((h j).weak hΩ.2.2.1).2.2 i φ hφ hc hs |>.symm))
lemma flow_integrable (hΩ : IsBoundedLipschitzDomain Ω) {φ : Field N} (hφ : ContDiff ℝ 1 φ)
    (h : ∀ i, Integrable (fun p => F p i) (cylinder Ω 1)) (i : Fin (N+1)) :
    Integrable (fun p => F p i * partialX φ p i) (cylinder Ω 1) := by
  obtain ⟨C,hc⟩ := FluxIteration.test_bound hΩ (continuous_partialX hφ i)
  exact (h i).mul_bdd (continuous_partialX hφ i).aestronglyMeasurable hc
lemma controlled_equation (hΩ : IsBoundedLipschitzDomain Ω)
    (h₀ : WeakOne (volume.restrict Ω) U₀ u₀)
    (hu : Converges Ω U u) (hw : ConvergesVec Ω W F)
    (he : ∀ j, Neumann Ω 1 (U₀ j) (U j) (W j)) :
    Neumann Ω 1 u₀ u F := by
  intro φ hφ h0
  have hb := cylinder_bounded hΩ.2.2.1 1
  have hm := spaceTime_meas hΩ.1.measurableSet 1
  have hl := hu.one.continuous_test hb hm (continuous_partialT hφ)
  have hx := h₀.continuous_test hΩ.2.2.1 hΩ.1.measurableSet
    (hφ.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ)))))
  have hr := tendsto_finsetSum Finset.univ fun i _ =>
    (hw i).one.continuous_test hb hm (continuous_partialX hφ i)
  rw [integral_finsetSum _ (fun i _ => flow_integrable hΩ hφ (fun k => (hw k).one.dst) i)]
  apply tendsto_nhds_unique hl
  apply (hr.sub hx).congr
  intro j
  rw [he j φ hφ h0,integral_finsetSum _
    (fun i _ => flow_integrable hΩ hφ (F := W j) (fun k => (hw k).one.l1 j) i)]
  rfl
lemma Neumann_ae {G : Flow N} (h : Neumann Ω T u₀ u F) (he : F =ᵐ[cylinder Ω T] G) :
    Neumann Ω T u₀ u G := by
  intro φ hφ ht
  rw [h φ hφ ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with p hp
  rw [hp]
lemma unit_mass (h : Neumann Ω 1 u₀ u F) :
    (∫ p, u p ∂cylinder Ω 1) = ∫ x in Ω, u₀ x := by
  let φ : Field N := fun p => (1:ℝ) - p.2
  have hc : ContDiff ℝ 1 φ := contDiff_const.sub contDiff_snd
  have he := h φ hc (by intro x _;simp [φ])
  have hd (p : ST N) : fderiv ℝ φ p = -ContinuousLinearMap.snd ℝ (E (N+1)) ℝ :=
    (hasFDerivAt_snd.const_sub (1 : ℝ)).fderiv
  have hx (p : ST N) (i) : partialX φ p i = 0 := by simp [partialX,hd]
  have ht (p : ST N) : partialT φ p = -1 := by simp [partialT,hd]
  simp only [ht,hx,mul_neg,mul_one,mul_zero,Finset.sum_const_zero,integral_zero,zero_sub,integral_neg] at he
  simpa [φ,cylinder] using he
def Upper (Ω : Set (E (N+1))) (u : Field N) :=
  ∃ B : ℝ, ∀ᵐ p ∂cylinder Ω 1, |weighted u p| ≤ B
def Lower (Ω : Set (E (N+1))) (u : Field N) :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo a 1), δ ≤ u p
structure Diagonal (Ω : Set (E (N+1))) (u₀ : Bool → Sp N) (u : Bool → Field N)
    (g : Bool → Flow N) : Prop where
  pos : ∀ i, ∀ᵐ p ∂cylinder Ω 1, 0 ≤ u i p
  ent : ∀ i, HasLinfL1Entropy Ω 1 (u i)
  graph : ∀ i, InGraph Ω 1 (weighted (u i)) (weightedGrad (g i))
  weak : ∀ i, HasWeakSpatialGrad Ω 1 (u i) (g i)
  flux : ∀ i k, Integrable (fun p => diagFlux (u (!i)) (g i) p k) (cylinder Ω 1)
  law : ∀ i, Neumann Ω 1 (u₀ i) (u i) (diagFlux (u (!i)) (g i))
  upper : ∀ i, Upper Ω (u i)
  lower : ∀ i, 0 < (∫ x in Ω, u₀ i x) → Lower Ω (u i)
def diagonalCurrent (u : Bool → Field N) (g : Bool → Flow N) (i : Bool) :=
  diagFlux (u (!i)) (g i)
def LowerFamily (Ω : Set (E (N+1))) (U : ℕ → Field N) :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ j in atTop, ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo a 1), δ ≤ U j p
lemma late_sub {a : ℝ} (h : 0 ≤ a) :
    volume.restrict (Ω ×ˢ Ioo a 1) ≤ cylinder Ω 1 :=
  Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left h))
lemma lower_pass {σ : ℕ → ℕ} (hs : StrictMono σ) (h : LowerFamily Ω U)
    (ht : ∀ᵐ p ∂cylinder Ω 1, Tendsto (fun j => U (σ j) p) atTop (𝓝 (u p))) :
    Lower Ω u := by
  intro a ha ha'
  obtain ⟨δ,hd,hδ⟩ := h a ha ha'
  refine ⟨δ,hd,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hs.tendsto_atTop.eventually hδ)
  have hx (j) : ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo a 1), δ ≤ U (σ (n+j)) p :=
    hn (n+j) (Nat.le_add_right n j)
  filter_upwards [ae_all_iff.mpr hx,ae_mono (late_sub ha.le) ht] with p hp htp
  exact ge_of_tendsto htp (eventually_atTop.mpr ⟨n,fun k hk => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hp j⟩)
theorem diagonal_limit (hΩ : IsBoundedLipschitzDomain Ω) {a : Bool → Sp N}
    {A : ℕ → Bool → Sp N} {X : ℕ → Bool → Field N} {Y : ℕ → Bool → Flow N}
    (h : Family Ω a A X Y (fun j => diagonalCurrent (X j) (Y j)))
    (hp : ∀ i j, ∀ᵐ p ∂cylinder Ω 1, 0 ≤ X j i p)
    (hent : ∀ i, ∃ M, ∀ j, FluxIteration.EntAt Ω (X j i) M)
    (hb : ∀ i, ∃ B, ∀ j, ∀ᵐ p ∂cylinder Ω 1, |weighted (X j i) p| ≤ B)
    (hd : ∀ i, 0 < (∫ x in Ω, a i x) → LowerFamily Ω (fun j => X j i)) :
    ∃ u g, Diagonal Ω a u g := by
  obtain ⟨σ,hs,u,g,F,hc⟩ := h.compact hΩ
  have hx (i) := (hc i).1
  have hy (i) := (hc i).2.1
  have hw (i) := (hc i).2.2.1
  have ht (i) := (hc i).2.2.2.2
  have he (i) : F i =ᵐ[cylinder Ω 1] diagFlux (u (!i)) (g i) := by
    obtain ⟨B,hB⟩ := hb (!i)
    exact identify_flux (G := fun j => Y (σ j) i) hΩ (hx (!i)) (hy i) (hw i) (ht (!i))
      (fun j => hB (σ j))
  refine ⟨u,g,?_,?_,fun i => (hc i).2.2.2.1,?_,?_,?_,?_,?_⟩
  · intro i
    filter_upwards [ht i,ae_all_iff.mpr (hp i)] with p h1 h2
    exact ge_of_tendsto h1 (Eventually.of_forall fun _ => h2 _)
  · intro i
    obtain ⟨M,hM⟩ := hent i
    exact ⟨M,FluxIteration.entropy_passes (fun j => hM (σ j)) (ht i)⟩
  · exact fun i => controlled_derivative hΩ (fun j => h.graph (σ j) i) (hx i) (hy i)
  · intro i k
    exact (hw i k).one.dst.congr ((he i).mono fun p h' => congrFun h' k)
  · intro i
    exact Neumann_ae (controlled_equation hΩ ((h.data i).subseq hs)
      (hx i) (hw i) (fun j => h.law (σ j) i)) (he i)
  · intro i
    obtain ⟨B,hB⟩ := hb i
    refine ⟨B,?_⟩
    filter_upwards [ht i,ae_all_iff.mpr hB] with p h1 h2
    exact le_of_tendsto (h1.const_mul (wt p)).abs (Eventually.of_forall fun _ => h2 _)
  · exact fun i hi => lower_pass hs (hd i hi) (ht i)
lemma Diagonal.zero_of_mass {a : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N}
    (h : Diagonal Ω a x y) {i : Bool} (hi : (∫ z in Ω, a i z) ≤ 0) :
    x i =ᵐ[cylinder Ω 1] 0 := by
  apply (integral_eq_zero_iff_of_nonneg_ae (h.pos i) (h.weak i).1).mp
  exact le_antisymm ((unit_mass (h.law i)).trans_le hi) (integral_nonneg_of_ae (h.pos i))
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Multipliers
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S W : Set X}
theorem integral_sq_add_bound {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x)^2 ∂μ) ≤ 2 * (∫ x, f x^2 ∂μ) + 2*∫ x, g x^2 ∂μ := by
  simpa only [Pi.neg_apply,sub_neg_eq_add,neg_sq] using integral_sq_sub_bound hf hg.neg
theorem add_sq_limit {f g : X → ℝ} {φ ψ : ℕ → X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hφ : ∀ j, MemLp (φ j) 2 μ) (hψ : ∀ j, MemLp (ψ j) 2 μ)
    (hφlim : Tendsto (fun j => ∫ x, (φ j x - f x)^2 ∂μ) atTop (𝓝 0))
    (hψlim : Tendsto (fun j => ∫ x, (ψ j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ((φ j x + ψ j x) - (f x + g x))^2 ∂μ) atTop (𝓝 0) := by
  have h := (hφlim.const_mul 2).add (hψlim.const_mul 2)
  simp only [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro j
  simpa only [Pi.sub_apply, add_sub_add_comm] using
    integral_sq_add_bound ((hφ j).sub hf) ((hψ j).sub hg)
end Multipliers
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Composition
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
  {φ ψ : ℕ → X → ℝ} {A : ℝ} {η : ℝ → ℝ}
theorem bound_from_deriv (hη : ContDiff ℝ 1 η) (hA : ∀ t, |deriv η t| ≤ A) (x y : ℝ) :
    |η x - η y| ≤ A*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hη.differentiable one_ne_zero t)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hA t) (mem_univ y) (mem_univ x)
theorem comp_memLp_two [IsFiniteMeasure μ] (hf : MemLp f 2 μ)
    (hη : ContDiff ℝ 1 η) (hA : ∀ t, |deriv η t| ≤ A) : MemLp (fun x => η (f x)) 2 μ := by
  refine ((hf.abs.const_mul A).add (memLp_const |η 0|)).mono'
    (hη.continuous.comp_aestronglyMeasurable hf.1) ?_
  refine Eventually.of_forall fun x => ?_
  change ‖η (f x)‖ ≤ A*|f x| + |η 0|
  rw [Real.norm_eq_abs]
  have h := bound_from_deriv hη hA (f x) 0
  rw [sub_zero] at h
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans h))
theorem comp_sq_limit [IsFiniteMeasure μ] (hf : MemLp f 2 μ) (hφ : ∀ j, MemLp (φ j) 2 μ)
    (hlim : Tendsto (fun j => ∫ x, (φ j x - f x)^2 ∂μ) atTop (𝓝 0))
    (hη : ContDiff ℝ 1 η) (hA : ∀ t, |deriv η t| ≤ A) :
    Tendsto (fun j => ∫ x, (η (φ j x) - η (f x))^2 ∂μ) atTop (𝓝 0) := by
  have h := hlim.const_mul (A^2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro j
  dsimp only
  rw [← integral_const_mul]
  refine integral_mono (((comp_memLp_two (hφ j) hη hA).sub (comp_memLp_two hf hη hA)).integrable_sq)
    (((hφ j).sub hf).integrable_sq.const_mul (A^2)) ?_
  intro x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (bound_from_deriv hη hA (φ j x) (f x)) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  exact hh
theorem mul_memLp_two (hf : AEStronglyMeasurable f μ) (hA : ∀ x, |f x| ≤ A)
    (hg : MemLp g 2 μ) : MemLp (fun x => f x * g x) 2 μ := by
  have h : MemLp f ∞ μ := memLp_top_of_bound hf A
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hA x)
  exact hg.mul' h
theorem mul_sq_limit (hf : AEStronglyMeasurable f μ) (hφ : ∀ j, AEStronglyMeasurable (φ j) μ)
    (hA : ∀ x, |f x| ≤ A) (hA' : ∀ j x, |φ j x| ≤ A)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => φ j x) atTop (𝓝 (f x)))
    (hg : MemLp g 2 μ) (hψ : ∀ j, MemLp (ψ j) 2 μ)
    (hlim : Tendsto (fun j => ∫ x, (ψ j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (φ j x * ψ j x - f x * g x)^2 ∂μ) atTop (𝓝 0) := by
  let U j x := φ j x * ψ j x - φ j x * g x
  let V j x := φ j x * g x - f x * g x
  have hu (j) : MemLp (U j) 2 μ :=
    (mul_memLp_two (hφ j) (hA' j) (hψ j)).sub (mul_memLp_two (hφ j) (hA' j) hg)
  have hv (j) : MemLp (V j) 2 μ :=
    (mul_memLp_two (hφ j) (hA' j) hg).sub (mul_memLp_two hf hA hg)
  have hl : Tendsto (fun j => ∫ x, (V j x)^2 ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : X, (0:ℝ) ∂μ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (2*A)^2 * (g x)^2)
      (fun j => (hv j).integrable_sq.1) (hg.integrable_sq.const_mul _) ?_ ?_
    · intro j
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      unfold V
      rw [← sub_mul,mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      refine (abs_sub _ _).trans ?_
      exact (add_le_add (hA' j x) (hA x)).trans ((two_mul A).symm.le.trans (le_abs_self _))
    · filter_upwards [ht] with x hx
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
        (((hx.mul_const (g x)).sub_const (f x*g x)).pow 2)
  have h := (hlim.const_mul (2*A^2)).add (hl.const_mul 2)
  simp only [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro j
  have hU : (∫ x, (U j x)^2 ∂μ) ≤ A^2 * ∫ x, (ψ j x - g x)^2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hu j).integrable_sq (((hψ j).sub hg).integrable_sq.const_mul _) ?_
    intro x
    dsimp only [U]
    rw [← mul_sub,mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hA' j x).trans (le_abs_self _))) (sq_nonneg _)
  have hadd := integral_sq_add_bound (hu j) (hv j)
  simp only [U,V,sub_add_sub_cancel] at hadd
  exact hadd.trans (add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (by norm_num)) le_rfl)
end Composition
theorem InGraph.comp (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ}
    {g : E (N+1) → Fin (N+1) → ℝ} (h : InGraph Ω f g) {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) {A : ℝ} (hA : ∀ t, |deriv η t| ≤ A) :
    InGraph Ω (fun x => η (f x)) (fun x i => deriv η (f x) * g x i) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨hf,hg,φ,hφ,hf',hg'⟩ := h
  have hi j := memLp_two hΩ (hφ j).continuous
  obtain ⟨σ,hσ,ht⟩ := exists_ae_subseq hi hf hf'
  have hd := hη.continuous_deriv le_rfl
  have hm : AEStronglyMeasurable (fun x => deriv η (f x)) (volume.restrict Ω) :=
    hd.comp_aestronglyMeasurable hf.1
  refine ⟨comp_memLp_two hf hη hA,fun i => mul_memLp_two hm (fun x => hA (f x)) (hg i),
    fun j => η ∘ φ (σ j),fun j => hη.comp (hφ _),
    (comp_sq_limit hf hi hf' hη hA).comp hσ.tendsto_atTop,?_⟩
  intro i
  simp_rw [fun j x => grad_comp (hφ (σ j)) hη x i]
  refine mul_sq_limit hm (fun j => hd.comp_aestronglyMeasurable (hi (σ j)).1)
    (fun x => hA (f x)) (fun j x => hA (φ (σ j) x)) ?_
    (hg i) (fun j => memLp_two hΩ (continuous_grad (hφ (σ j)) i))
    ((hg' i).comp hσ.tendsto_atTop)
  exact ht.mono fun x hx => (hd.tendsto (f x)).comp hx
end OMA.S_arxiv_2304_04329.Sobolev
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section Extension
variable {l r : ℝ} {f d : ℝ → ℝ}
lemma derivative_on_of_c1 (hf : ∀ x ∈ Icc l r, ContDiffAt ℝ 1 f x) :
    ContinuousOn (deriv f) (Icc l r) := by
  intro x hx
  have hd : ContDiffAt ℝ 0 (deriv f) x := (hf x hx).derivWithin (by simp)
  exact hd.continuousAt.continuousWithinAt
lemma c1_primitive (hd : Continuous d) (a b : ℝ) :
    ContDiff ℝ 1 (fun t => b + ∫ x in a..t, d x) ∧
    ∀ t, deriv (fun t => b + ∫ x in a..t, d x) t = d t := by
  have h t : HasDerivAt (fun t => b + ∫ x in a..t, d x) (d t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable a t)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt).const_add b
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (h t).differentiableAt,?_⟩,
    fun t => (h t).deriv⟩
  rwa [show deriv (fun t => b + ∫ x in a..t, d x) = d from funext fun t => (h t).deriv]
lemma c1_extend (hf : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (hd : ContinuousOn d (Icc l r)) :
    ∃ (F : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 F ∧ (∀ t, |deriv F t| ≤ C) ∧
      ∀ x ∈ Icc l r, F x = f x ∧ deriv F x = d x := by
  by_cases hl : l ≤ r
  · let D := fun t => d (max l (min t r))
    have hs (x : ℝ) : max l (min x r) ∈ Icc l r :=
      ⟨le_max_left _ _,max_le hl (min_le_right _ _)⟩
    have hc : Continuous D := hd.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hs
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
    obtain ⟨hF,hD⟩ := c1_primitive hc l (f l)
    have he (x) (hx : x ∈ Icc l r) : D x = d x := by
      simp only [D,max_eq_right hx.1,min_eq_left hx.2]
    refine ⟨_,C,hF,fun t => ?_,fun x hx => ⟨?_,(hD x).trans (he x hx)⟩⟩
    · rw [hD,← Real.norm_eq_abs]
      exact hC _ (hs t)
    · have hsub : uIcc l x ⊆ Icc l r := by
        rw [uIcc_of_le hx.1]
        exact Icc_subset_Icc_right hx.2
      have eq : (∫ t in l..x, D t) = f x - f l :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => (he t (hsub ht)).symm ▸ hf t (hsub ht)) (hc.intervalIntegrable _ _)
      linarith
  refine ⟨fun _ => 0,0,contDiff_const,by simp,?_⟩
  intro x hx
  exact (hl (hx.1.trans hx.2)).elim
lemma c1_extend_of_at (hf : ∀ x ∈ Icc l r, ContDiffAt ℝ 1 f x) :
    ∃ (F : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 F ∧ (∀ t, |deriv F t| ≤ C) ∧
      ∀ x ∈ Icc l r, F x = f x ∧ deriv F x = deriv f x :=
  c1_extend (fun x hx => ((hf x hx).differentiableAt one_ne_zero).hasDerivAt)
    (derivative_on_of_c1 hf)
end Extension
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {v : E (N+1) × ℝ → ℝ} {g' : E (N+1) × ℝ → Fin (N+1) → ℝ}
lemma InGraph.congr (h : InGraph Ω T u g) (he : u =ᵐ[cylinder Ω T] v)
    (hd : ∀ i, ∀ᵐ p ∂cylinder Ω T, g p i = g' p i) : InGraph Ω T v g' := by
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := h
  refine ⟨hu.ae_eq he,fun i => (hg i).ae_eq (hd i),φ,hφ,?_,?_⟩
  · apply hs.congr
    intro j
    exact integral_congr_ae (he.mono (fun p hp => by simp only [hp]))
  intro i
  apply (hs' i).congr
  intro j
  exact integral_congr_ae ((hd i).mono (fun p hp => by simp only [hp]))
lemma InGraph.add (h : InGraph Ω T u g) (h' : InGraph Ω T v g') (hΩ : Bornology.IsBounded Ω) :
    InGraph Ω T (fun p => u p + v p) (fun p i => g p i + g' p i) := by
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := h
  obtain ⟨hv,hg',ψ,hψ,ht,ht'⟩ := h'
  refine ⟨hu.add hv,fun i => (hg i).add (hg' i),fun j => φ j + ψ j,
    fun j => (hφ j).add (hψ j),?_,?_⟩
  · exact Sobolev.add_sq_limit hu hv (fun j => memL2_cyl hΩ (hφ j).continuous)
      (fun j => memL2_cyl hΩ (hψ j).continuous) hs ht
  intro i
  simp_rw [fun j p => partialX_add (hφ j) (hψ j) p i]
  exact Sobolev.add_sq_limit (hg i) (hg' i) (fun j => memL2_dx hΩ (hφ j) i)
    (fun j => memL2_dx hΩ (hψ j) i) (hs' i) (ht' i)
lemma InGraph.scale (h : InGraph Ω T u g) (c : ℝ) :
    InGraph Ω T (fun p => c * u p) (fun p i => c * g p i) := by
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := h
  refine ⟨hu.const_mul c,fun i => (hg i).const_mul c,fun j => c • φ j,
    fun j => contDiff_const.smul (hφ j),?_,?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,integral_const_mul,mul_zero] using
      hs.const_mul (c^2)
  intro i
  simp_rw [partialX_smul]
  simpa only [smul_eq_mul,← mul_sub,mul_pow,integral_const_mul,mul_zero] using
    (hs' i).const_mul (c^2)
lemma partialX_comp (hf : ContDiff ℝ 1 u) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (η ∘ u) p i = deriv η (u p) * partialX u p i := by
  have h := (hη.differentiable one_ne_zero (u p)).hasDerivAt.comp_hasFDerivAt p
    (hf.differentiable one_ne_zero p).hasFDerivAt
  unfold partialX
  rw [h.fderiv]
  rfl
theorem InGraph.comp (h : InGraph Ω T u g) (hΩ : Bornology.IsBounded Ω)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {C : ℝ} (hC : ∀ t, |deriv η t| ≤ C) :
    InGraph Ω T (fun p => η (u p)) (fun p i => deriv η (u p) * g p i) := by
  have : IsFiniteMeasure (cylinder Ω T) :=
    isFiniteMeasure_restrict.mpr (cylinder_bounded hΩ T).measure_lt_top.ne
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := h
  have hi j := memL2_cyl (T := T) hΩ (hφ j).continuous
  obtain ⟨σ,hσ,ht⟩ := Sobolev.exists_ae_subseq hi hu hs
  have hd := hη.continuous_deriv le_rfl
  have hm : AEStronglyMeasurable (fun p => deriv η (u p)) (cylinder Ω T) :=
    hd.comp_aestronglyMeasurable hu.1
  refine ⟨Sobolev.comp_memLp_two hu hη hC,
    fun i => Sobolev.mul_memLp_two hm (fun x => hC (u x)) (hg i),
    fun j => η ∘ φ (σ j),fun j => hη.comp (hφ _),
    (Sobolev.comp_sq_limit hu hi hs hη hC).comp hσ.tendsto_atTop,?_⟩
  intro i
  simp_rw [fun j p => partialX_comp (hφ (σ j)) hη p i]
  refine Sobolev.mul_sq_limit hm (fun j => hd.comp_aestronglyMeasurable (hi (σ j)).1)
    (fun x => hC (u x)) (fun j x => hC (φ (σ j) x)) ?_
    (hg i) (fun j => memL2_dx hΩ (hφ (σ j)) i) ((hs' i).comp hσ.tendsto_atTop)
  exact ht.mono fun x hx => (hd.tendsto (u x)).comp hx
theorem InGraph.compOn (h : InGraph Ω T u g) (hΩ : Bornology.IsBounded Ω)
    {δ L : ℝ} (hb : ∀ᵐ p ∂cylinder Ω T, u p ∈ Icc δ L)
    {η : ℝ → ℝ} (hη : ∀ t ∈ Icc δ L, ContDiffAt ℝ 1 η t) :
    InGraph Ω T (fun p => η (u p)) (fun p i => deriv η (u p) * g p i) := by
  obtain ⟨F,C,hF,hC,he⟩ := c1_extend_of_at hη
  exact (h.comp hΩ hF hC).congr (hb.mono fun p hp => (he _ hp).1)
    (fun i => hb.mono fun p hp => congrArg (· * g p i) (he _ hp).2)
theorem InGraph.sq (h : InGraph Ω T u g) (hΩ : Bornology.IsBounded Ω)
    {U : ℝ} (hb : ∀ᵐ p ∂cylinder Ω T, |u p| ≤ U) :
    InGraph Ω T (fun p => u p ^ 2) (fun p i => 2 * u p * g p i) := by
  have hs : ∀ᵐ p ∂cylinder Ω T, u p ∈ Icc (-U) U := hb.mono (fun _ h => abs_le.mp h)
  have hc := h.compOn hΩ hs (η := fun x => x ^ 2)
    (fun _ _ => (contDiff_id.pow 2).contDiffAt)
  refine hc.congr EventuallyEq.rfl (fun i => Eventually.of_forall fun p => ?_)
  have hd : deriv (fun x : ℝ => x ^ 2) (u p) = 2 * u p := by
    simp
  rw [hd]
theorem InGraph.mul (h : InGraph Ω T u g) (h' : InGraph Ω T v g')
    (hΩ : Bornology.IsBounded Ω) {U V : ℝ}
    (hb : ∀ᵐ p ∂cylinder Ω T, |u p| ≤ U) (hb' : ∀ᵐ p ∂cylinder Ω T, |v p| ≤ V) :
    InGraph Ω T (fun p => u p * v p) (fun p i => u p * g' p i + v p * g p i) := by
  have ha : ∀ᵐ p ∂cylinder Ω T, |u p + v p| ≤ U + V := by
    filter_upwards [hb,hb'] with p hp hp'
    exact (abs_add_le _ _).trans (add_le_add hp hp')
  have h₁ := (h.add h' hΩ).sq hΩ ha
  have h₂ := (h.sq hΩ hb).add (h'.sq hΩ hb') hΩ
  have h₃ := (h₁.add (h₂.scale (-1)) hΩ).scale (1/2)
  exact h₃.congr (Eventually.of_forall fun p => by ring)
    (fun i => Eventually.of_forall fun p => by ring)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {a : ℝ} {u v : Field N} {g h : Flow N}
abbrev late (Ω : Set (E (N+1))) (a : ℝ) := volume.restrict (Ω ×ˢ Ioo a 1)
lemma local_limit {X : Type} [MeasurableSpace X] {μ : Measure X} {S D : Set X} {u v : X → ℝ}
    {f : ℕ → X → ℝ} (hs : S ⊆ D) (he : u =ᵐ[μ.restrict S] v)
    (hu : MemLp u 2 (μ.restrict D)) (hf : ∀ j, MemLp (f j) 2 (μ.restrict D))
    (ht : Tendsto (fun j => ∫ x in D, (f j x - u x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in S, (f j x - v x)^2 ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) ht
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (f := fun x => (f j x - u x)^2)
    ((hf j).sub hu).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hs))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
lemma late_graph (hΩ : IsBoundedLipschitzDomain Ω) (ha : 0 < a)
    (h : InGraph Ω 1 (weighted u) (weightedGrad g)) :
    LocalGraph Ω (Ioo a 1) u g := by
  have hf (t) (ht : t ∈ Icc a 1) : ContDiffAt ℝ 1 (fun s => (clockWeight N s)⁻¹) t := by
    have h0 : 0 < t := ha.trans_le ht.1
    exact (contDiffAt_id.pow _).inv (pow_pos h0 _).ne'
  obtain ⟨η,C,hη,_,he⟩ := c1_extend_of_at hf
  obtain ⟨B,_,hb⟩ := continuous_bdd (Metric.isBounded_Ioo (0:ℝ) 1) hη.continuous
  have hi : ∀ᵐ p ∂cylinder Ω 1, |η p.2| ≤ B :=
    (ae_restrict_mem (spaceTime_meas hΩ.1.measurableSet 1)).mono fun p hp => hb _ hp.2
  have hs := Set.prod_mono (Subset.rfl (s := Ω)) (Ioo_subset_Ioo_left (b := 1) ha.le)
  have hm (f : Field N) : (fun p => η p.2 * weighted f p) =ᵐ[late Ω a] f := by
    filter_upwards [ae_restrict_mem (hΩ.1.measurableSet.prod measurableSet_Ioo)] with p hp
    have h0 : 0 < clockWeight N p.2 := (wt_bd (p := p) (hs hp).2).1
    unfold weighted wt
    rw [(he _ (Ioo_subset_Icc_self hp.2)).1,inv_mul_cancel_left₀ h0.ne']
  obtain ⟨hu,hg,φ,hφ,h1,h2⟩ := graph_time hΩ.2.2.1 (Metric.isBounded_Ioo 0 1) h hη hi
  have hB := cylinder_bounded hΩ.2.2.1 1
  refine ⟨(hu.mono_measure (late_sub ha.le)).ae_eq (hm u),
    fun i => ((hg i).mono_measure (late_sub ha.le)).ae_eq (hm (fun p => g p i)),
    φ,hφ,local_limit hs (hm u) hu (fun j => memL2_continuous hB (hφ j).continuous) h1,?_⟩
  exact fun i => local_limit (f := fun j p => partialX (φ j) p i) hs (hm (fun p => g p i))
    (hg i) (fun j => memL2_dx hΩ.2.2.1 (hφ j) i) (h2 i)
lemma Upper.late_bdd (hu : Upper Ω u) (hΩ : IsBoundedLipschitzDomain Ω) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ p ∂late Ω a, |u p| ≤ K := by
  obtain ⟨B,hB⟩ := hu
  have h0 : 0 < clockWeight N a := pow_pos ha _
  refine ⟨(|B|+1)/clockWeight N a,by positivity,?_⟩
  filter_upwards [ae_mono (late_sub ha.le) hB,
    ae_restrict_mem (hΩ.1.measurableSet.prod measurableSet_Ioo)] with p hp ht
  have hh : clockWeight N a ≤ wt p := pow_le_pow_left₀ ha.le ht.2.1.le _
  rw [weighted,abs_mul,abs_of_pos (h0.trans_le hh)] at hp
  rw [le_div_iff₀ h0,mul_comm]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (hp.trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
lemma graph_unique (hΩ : IsBoundedLipschitzDomain Ω) (hu : InGraph Ω T u g) (hv : InGraph Ω T v h)
    (he : u =ᵐ[cylinder Ω T] v) : g =ᵐ[cylinder Ω T] h := by
  refine (ae_eq_of_graphSlice_eq hu.1 hv.1 hu.2.1 hv.2.1 ?_).2
  have hb := hΩ.2.2.1
  have hx := liftedState_ae hb (hu.slices hb)
  have hy := liftedState_ae hb (hv.slices hb)
  filter_upwards [hx,hy,ae_slice_right he,scalarSlice_ae hu.1] with t ht ht' he' h1
  have he'' : liftedState hb u g t = liftedState hb v h t := by
    apply stateValue_injective hb hΩ.1
    rw [ht.1,ht'.1]
    exact asL2_congr h1 he'
  rw [← ht.2,← ht'.2,he'']
lemma graph_zero (Ω : Set (E (N+1))) (T : ℝ) : InGraph Ω T 0 0 := by
  refine ⟨MemLp.zero,fun _ => MemLp.zero,fun _ => 0,fun _ => contDiff_const,?_,?_⟩
  · simp
  · simp [partialX_zero]
lemma weighted_zero (hΩ : IsBoundedLipschitzDomain Ω)
    (hu : InGraph Ω 1 (weighted u) (weightedGrad g)) (he : u =ᵐ[cylinder Ω 1] 0) :
    g =ᵐ[cylinder Ω 1] 0 := by
  have hw : weighted u =ᵐ[cylinder Ω 1] 0 := by
    filter_upwards [he] with p hp
    simp [weighted,hp]
  have hz := graph_unique hΩ hu (graph_zero Ω 1) hw
  filter_upwards [hz,wt_ae hΩ.1.measurableSet] with p hp h0
  funext i
  exact (mul_eq_zero.mp (show wt p * g p i = 0 from congrFun hp i)).resolve_left h0.1.ne'
variable {d : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N}
lemma Diagonal.flux_late (h : Diagonal Ω d x y) (hΩ : IsBoundedLipschitzDomain Ω)
    (ha : 0 < a) (i : Bool) (k : Fin (N+1)) :
    MemLp (fun p => diagFlux (x (!i)) (y i) p k) 2 (late Ω a) := by
  obtain ⟨K,_,hK⟩ := (h.upper (!i)).late_bdd hΩ ha
  have hm := (late_graph hΩ ha (h.graph (!i))).1.aestronglyMeasurable
  apply memL2_mul (b := fun p => 1 + x (!i) p) (aestronglyMeasurable_const.add hm)
    (C := 1+K) _ ((late_graph hΩ ha (h.graph i)).2.1 k)
  filter_upwards [hK] with p hp
  exact (abs_add_le _ _).trans (add_le_add (abs_one.le) hp)
lemma Diagonal.integrable_product (h : Diagonal Ω d x y) (i : Bool) (k) :
    Integrable (fun p => x (!i) p * y i p k) (cylinder Ω 1) := by
  apply ((h.flux i k).sub ((h.weak i).2.1 k)).congr
  filter_upwards with p
  simp [diagFlux,add_mul]
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {u : Field N} {g : Flow N}
lemma small_spatial (hΩ : IsBoundedLipschitzDomain Ω) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Sp N) (d : VSp N), Sobolev.InGraph Ω f d →
      (∫ x in Ω, |f x|) ≤ M →
      (∫ x in Ω, f x^2) ≤ ε * (∑ i, ∫ x in Ω, d x i^2) + C := by
  let δ := min (1/4:ℝ) (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : 2*δ ≤ 1/2 := by linarith [show δ ≤ 1/4 from min_le_left _ _]
  have hd2 : 2*δ ≤ ε/2 := by linarith [show δ ≤ ε/4 from min_le_right _ _]
  obtain ⟨D,hD,h⟩ := ehrling hΩ hd
  choose! B hb hb' using fun φ hφ => continuous_bdd hΩ.2.2.1 (hD φ hφ).continuous
  refine ⟨2 * (δ⁻¹ * ∑ φ ∈ D, (M*B φ)^2),by positivity,?_⟩
  intro f d hf hM
  have hi : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  have hq (φ) (hφ : φ ∈ D) : moment Ω f φ ^ 2 ≤ (M * B φ)^2 := by
    have hψ := Sobolev.memLp_two hΩ.2.2.1 (hD φ hφ).continuous
    have hp : |moment Ω f φ| ≤ M * B φ := by
      refine abs_integral_le_integral_abs.trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right hM (hb φ hφ)))
      rw [← integral_mul_const]
      apply integral_mono_ae (hf.1.integrable_mul hψ).abs ((hf.1.integrable (by norm_num)).abs.mul_const _)
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
      rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb' φ hφ x hx) (abs_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq) (inv_nonneg.mpr hd.le)
  have hh := h hf
  rw [graphEnergy,mul_add] at hh
  have ha := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ ∫ x in Ω, f x^2 by positivity)
  have hg := mul_le_mul_of_nonneg_right hd2
    (show 0 ≤ ∑ i, ∫ x in Ω, d x i ^ 2 by positivity)
  linarith only [hh,hs,ha,hg]
def gradCost (Ω : Set (E (N+1))) (T : ℝ) (g : Flow N) :=
  ∑ i, ∫ p in spaceTime Ω T, g p i ^ 2
lemma grad_slice (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    Integrable (fun t => ∑ i, ∫ x in Ω, g (x,t) i ^ 2) (timeMeasure T) ∧
    (∫ t, (∑ i, ∫ x in Ω, g (x,t) i ^ 2) ∂timeMeasure T) = gradCost Ω T g := by
  have hi := fun i => slice_int (hg i)
  constructor
  · exact integrable_finsetSum _ fun i _ => hi i
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => slice_time_eq (hg i)
lemma time_space_bound (hΩ : IsBoundedLipschitzDomain Ω) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (f : Field N) (d : Flow N),
      InGraph Ω 1 f d → (∀ᵐ t ∂timeMeasure 1, (∫ x in Ω, |f (x,t)|) ≤ M) →
      (∫ p in spaceTime Ω a, f p^2) ≤ ε * gradCost Ω 1 d + C*a := by
  obtain ⟨C,hC,hc⟩ := small_spatial hΩ M he
  refine ⟨C,hC,?_⟩
  intro a ha ha' f d hf hm
  have hsub := cyl_mono (Ω := Ω) ha'
  have hu := hf.1.mono_measure hsub
  have hd := fun i => (hf.2.1 i).mono_measure hsub
  obtain ⟨hg,hg'⟩ := grad_slice (g := d) hd
  have hc' : ∀ᵐ t ∂timeMeasure a, (∫ x in Ω, f (x,t)^2) ≤
      ε * (∑ i, ∫ x in Ω, d (x,t) i ^ 2) + C := by
    apply ae_time_mono ha'
    filter_upwards [Sobolev.ae_inGraph hΩ.2.2.1 hf,hm] with t ht ht'
    exact hc _ _ ht ht'
  have : IsFiniteMeasure (timeMeasure a) := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hh := integral_mono_ae (slice_int hu) ((hg.const_mul ε).add (integrable_const C)) hc'
  simp only [Pi.add_apply] at hh
  rw [slice_time_eq hu, integral_add (hg.const_mul ε) (integrable_const C),integral_const_mul,
    hg',integral_const,smul_eq_mul] at hh
  have hv : (timeMeasure a).real univ = a := by
    simp [timeMeasure,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal ha]
  rw [hv,mul_comm a C] at hh
  refine hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ he.le) _)
  unfold gradCost
  exact Finset.sum_le_sum fun i _ => setIntegral_mono_set (hf.2.1 i).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right ha')))
lemma product_small {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a*B ≤ ε := by
  refine ⟨min 1 (ε/(B+1)),by positivity,min_le_left _ _,?_⟩
  have h1 := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (min_le_right 1 (ε/(B+1)))
  linarith [show (0:ℝ) ≤ min 1 (ε/(B+1)) by positivity]
lemma early_le (h : MemLp u 2 (cylinder Ω 1)) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∫ p in (high wt (clockWeight N a))ᶜ, |u p ^ 2| ∂cylinder Ω 1) ≤
      ∫ p in spaceTime Ω a, u p ^ 2 := by
  have hs : (high wt (clockWeight N a))ᶜ ∩ spaceTime Ω 1 ⊆ spaceTime Ω a := by
    intro p hp
    refine ⟨hp.2.1,hp.2.2.1,lt_of_not_ge fun ho => hp.1 ?_⟩
    exact pow_le_pow_left₀ ha.le ho _
  have hi : IntegrableOn (fun p => u p ^ 2) (spaceTime Ω a) :=
    (h.mono_measure (cyl_mono ha')).integrable_sq
  unfold cylinder
  rw [Measure.restrict_restrict (measurable_high wt_meas _).compl]
  simp only [abs_of_nonneg (sq_nonneg (_ : ℝ))]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hs)
theorem light_square (hΩ : IsBoundedLipschitzDomain Ω) {U : ℕ → Field N} {G : ℕ → Flow N}
    (h : ∀ j, InGraph Ω 1 (U j) (G j)) {M B : ℝ}
    (hm : ∀ j, ∀ᵐ t ∂timeMeasure 1, (∫ x in Ω, |U j (x,t)|) ≤ M)
    (hb : ∀ j, gradCost Ω 1 (G j) ≤ B) :
    Light (cylinder Ω 1) wt (fun j p => U j p^2) := by
  have h0 := le_trans (show 0 ≤ gradCost Ω 1 (G 0) by unfold gradCost; positivity) (hb 0)
  refine ⟨fun j => (h j).1.integrable_sq,?_,?_⟩
  · obtain ⟨C,_,hc⟩ := time_space_bound hΩ M one_pos
    refine ⟨B+C,fun j => ?_⟩
    have hj := hc 1 zero_le_one le_rfl _ _ (h j) (hm j)
    simp only [one_mul,mul_one] at hj
    simp only [abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact hj.trans (add_le_add_left (hb j) _)
  · intro ε he
    obtain ⟨δ,hd,_,hd'⟩ := product_small h0 (half_pos he)
    obtain ⟨C,hC,hc⟩ := time_space_bound hΩ M hd
    obtain ⟨a,ha,ha',ha''⟩ := product_small hC (half_pos he)
    refine ⟨clockWeight N a,pow_pos ha _,fun j => ?_⟩
    refine ((early_le (h j).1 ha ha').trans (hc a ha.le ha' _ _ (h j) (hm j))).trans ?_
    linarith only [hd',ha'',mul_le_mul_of_nonneg_left (hb j) hd.le]
lemma simple_split {r d z b : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (h : z^2 ≤ r * d) :
    |z| ≤ |r|/b + b*d := by
  rcases le_or_gt |z| (b*d) with h₁|h₁
  · exact le_add_of_nonneg_of_le (by positivity) h₁
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [le_div_iff₀ hb]
  have h0 : 0 < |z| := lt_of_le_of_lt (by positivity) h₁
  have h2 : 0 < d := hd.lt_of_ne fun he => by
    rw [← he,mul_zero] at h
    nlinarith [sq_abs z]
  apply le_of_mul_le_mul_right _ h2
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁.le h0.le).trans
    ((show |z| * |z| = z^2 by rw [←sq,sq_abs]).trans_le
      (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)))
structure Budget (Ω : Set (E (N+1))) (D : ℕ → Field N) : Prop where
  l1 : ∀ j, Integrable (D j) (cylinder Ω 1)
  pos : ∀ j, ∀ᵐ p ∂cylinder Ω 1, 0 ≤ D j p
  bounded : ∃ B : ℝ, ∀ j, (∫ p, D j p ∂cylinder Ω 1) ≤ B
variable {Z R D : ℕ → Field N}
lemma budget_split {μ : Measure (ST N)} {r d z : Field N}
    (hr : Integrable r μ) (hd : Integrable d μ) (hz : Integrable z μ)
    (hn : ∀ᵐ p ∂μ, 0 ≤ d p) (h : ∀ᵐ p ∂μ, z p ^ 2 ≤ r p * d p)
    {b : ℝ} (hb : 0 < b) :
    (∫ p, |z p| ∂μ) ≤ (∫ p, |r p| ∂μ)/b + b*(∫ p, d p ∂μ) := by
  rw [← integral_div,← integral_const_mul,← integral_add (hr.abs.div_const b) (hd.const_mul b)]
  apply integral_mono_ae hz.abs ((hr.abs.div_const b).add (hd.const_mul b))
  filter_upwards [hn,h] with p hp hp'
  exact simple_split hp hb hp'
theorem product_control (hΩ : IsBoundedLipschitzDomain Ω)
    (hr : Light (cylinder Ω 1) wt R) (hd : Budget Ω D) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ j, ∀ᵐ p ∂cylinder Ω 1, wt p ^ 2 * R j p ≤ L)
    (hz : ∀ j, MemLp (Z j) 2 (cylinder Ω 1))
    (h : ∀ j, ∀ᵐ p ∂cylinder Ω 1, Z j p ^ 2 ≤ R j p * D j p) :
    Controlled Ω Z := by
  have := finite_cylinder hΩ.2.2.1 1
  have hi (j) := (hz j).integrable (by norm_num)
  have hm (j) : MemLp (weighted (Z j)) 2 (cylinder Ω 1) :=
    memL2_mul wt_meas.aestronglyMeasurable (wt_ae_abs hΩ.1.measurableSet) (hz j)
  obtain ⟨B,hB⟩ := hd.bounded
  have hb := (integral_nonneg_of_ae (hd.pos 0)).trans (hB 0)
  refine ⟨⟨hi,?_,?_⟩,hm,Real.sqrt (L*B),?_⟩
  · obtain ⟨C,hC⟩ := hr.bound
    refine ⟨C+B,fun j => ?_⟩
    have hh := budget_split (hr.l1 j) (hd.l1 j) (hi j) (hd.pos j) (h j) one_pos
    rw [div_one,one_mul] at hh
    exact hh.trans (add_le_add (hC j) (hB j))
  · intro ε he
    obtain ⟨b,hb',_,hbB⟩ := product_small hb (half_pos he)
    obtain ⟨s,hs,hS⟩ := hr.early (ε/2*b) (by positivity)
    refine ⟨s,hs,fun j => ?_⟩
    have hh := budget_split (μ := (cylinder Ω 1).restrict (high wt s)ᶜ)
      (hr.l1 j).integrableOn (hd.l1 j).integrableOn (hi j).integrableOn
      (ae_restrict_of_ae (hd.pos j)) (ae_restrict_of_ae (h j)) hb'
    refine hh.trans (le_trans (add_le_add ((div_le_iff₀ hb').mpr (hS j))
      ((mul_le_mul_of_nonneg_left (le_trans (setIntegral_le_integral
        (hd.l1 j) (hd.pos j)) (hB j)) hb'.le).trans hbB)) (by linarith))
  · intro j
    apply Real.le_sqrt_of_sq_le
    rw [asL2_norm_sq (hm j)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB j) hL)
    rw [← integral_const_mul]
    apply integral_mono_ae (hm j).integrable_sq ((hd.l1 j).const_mul _)
    filter_upwards [hd.pos j,hw j,h j] with p hp hp' hz'
    rw [weighted,mul_pow]
    exact (mul_le_mul_of_nonneg_left hz' (sq_nonneg _)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hp' hp)
end CrossDiffusion.Parabolic.Compactness
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
structure UniformCone (Ω : Set (E (N+1))) where
  R : ℝ
  L : ℝ
  Rpos : 0 < R
  Lone : 1 ≤ L
  inwardMoves : ∀ z ∈ closure Ω, ∃ v : E (N+1), ‖v‖+1 ≤ L ∧
    AdmitsMoves Ω (Ω ∩ ball z R) v R
theorem uniform_cone (hΩ : IsBoundedLipschitzDomain Ω) : Nonempty (UniformCone Ω) := by
  classical
  choose a R v ha hR hm using fun i : closure Ω => local_moves hΩ i.1 i.2
  let V (i : closure Ω) := ball i.1 (a i / 2)
  have hcv : closure Ω ⊆ ⋃ i, V i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (half_pos (ha _))⟩
  obtain ⟨s, hs⟩ := hΩ.2.2.1.isCompact_closure.elim_finite_subcover V
    (fun _ => isOpen_ball) hcv
  have sne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hΩ.2.1
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact ⟨i, hi⟩
  let m (i) := min (a i / 2) (R i)
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image s m sne
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image s (fun i => ‖v i‖ + 1) sne
  refine ⟨⟨m j, ‖v k‖+1, lt_min (half_pos (ha j)) (hR j),
    by linarith [norm_nonneg (v k)], ?_⟩⟩
  intro z hz
  obtain ⟨i, hi, hiz⟩ := mem_iUnion₂.mp (hs hz)
  refine ⟨v i, hk i hi, ?_⟩
  intro r hr hr' x hx
  have hid := le_min_iff.mp (hj i hi)
  have hx' : x ∈ ball i.1 (a i) := by
    have h1 : dist x z < m j := hx.2
    have h2 : dist z i.1 < a i / 2 := hiz
    rw [mem_ball]
    linarith [dist_triangle x z i.1, hid.1]
  exact hm i r hr (hr'.trans hid.2) x ⟨hx.1,hx'⟩
def patch (Ω : Set (E (N+1))) (z : E (N+1)) (r : ℝ) : Set (E (N+1)) :=
  Ω ∩ ball z r
def innerBall (z v : E (N+1)) (r : ℝ) : Set (E (N+1)) :=
  closedBall (z + (2*r) • v) r
theorem innerBall_image {z x : E (N+1)} {r : ℝ} (hx : x ∈ ball z r) (v : E (N+1)) :
    innerBall z v r ⊆ (fun w => x + w) '' closedBall ((2*r) • v) (2*r) := by
  intro y hy
  refine ⟨y - x, ?_, add_sub_cancel _ _⟩
  have ha : dist y (z + (2*r) • v) ≤ r := hy
  have hb : dist (z + (2*r) • v) (x + (2*r) • v) < r := by
    rw [dist_add_right, dist_comm]
    exact hx
  rw [mem_closedBall, ← dist_add_left x, add_sub_cancel]
  linarith [dist_triangle y (z + (2*r) • v) (x + (2*r) • v)]
theorem patch_moves {z v : E (N+1)} {r R L : ℝ} (hr : 0 < r)
    (hr' : 2*r ≤ R) (hL : ‖v‖+1 ≤ L) (hm : AdmitsMoves Ω (Ω ∩ ball z R) v R)
    {w : E (N+1)} (hw : w ∈ closedBall ((2*r) • v) (2*r)) :
    ∀ x ∈ patch Ω z r, ∀ t ∈ Icc (0:ℝ) 1,
      x + t • w ∈ patch Ω z ((2*L+1)*r) := by
  intro x hx t ht
  refine ⟨hm _ (by positivity) hr' x
    ⟨hx.1, ball_subset_ball (by linarith : r ≤ R) hx.2⟩ w hw t ht, ?_⟩
  have ha : dist x z < r := hx.2
  have hd : dist (x + t • w) x ≤ 2*r*L := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans <|
      (move_length (by positivity) hw).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  rw [mem_ball]
  linarith [dist_triangle (x + t • w) x z]
theorem innerBall_patch {z v : E (N+1)} {r R L : ℝ} (hz : z ∈ closure Ω) (hr : 0 < r)
    (hr' : 2*r ≤ R) (hL : ‖v‖+1 ≤ L) (hm : AdmitsMoves Ω (Ω ∩ ball z R) v R) :
    innerBall z v r ⊆ patch Ω z ((2*L+1)*r) := by
  obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp hz r hr
  have hx' : x ∈ ball z r := by rw [mem_ball, dist_comm]; exact hxz
  intro y hy
  obtain ⟨w, hw, rfl⟩ := innerBall_image hx' v hy
  simpa using patch_moves hr hr' hL hm hw x ⟨hx,hx'⟩ 1 (right_mem_Icc.mpr zero_le_one)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def spatialMean (S : Set (E (N+1))) (f : E (N+1) → ℝ) : ℝ :=
  (∫ x in S, f x) / volume.real S
theorem translate_to_ball {U V B : Set (E (N+1))} (hU : Bornology.IsBounded U)
    (ho : MeasurableSet U) (hV : Bornology.IsBounded V)
    (hB : Bornology.IsBounded B) (hB' : MeasurableSet B)
    (hs : ∀ x ∈ U, V ⊆ (fun w => x + w) '' B)
    {F : E (N+1) → E (N+1) → ℝ} (hF : Continuous (Function.uncurry F))
    (hn : ∀ x y, 0 ≤ F x y) {M : ℝ}
    (h : ∀ w ∈ B, (∫ x in U, F x (x+w)) ≤ M) :
    (∫ x in U, ∫ y in V, F x y) ≤ volume.real B * M := by
  let G (x w) := F x (x+w)
  have hI : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict V)) :=
    continuous_prod_int hU hV hF
  have hJ : Integrable (Function.uncurry G) ((volume.restrict U).prod (volume.restrict B)) :=
    continuous_prod_int hU hB
      (hF.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
  calc
    _ ≤ ∫ x in U, ∫ w in B, G x w := by
      apply setIntegral_mono_on hI.integral_prod_left hJ.integral_prod_left ho
      intro x hx
      change (∫ y in V, F x y) ≤ ∫ w in B, F x (x+w)
      rw [integral_translate_left]
      have hb : Bornology.IsBounded ((fun w => x + w) '' B) :=
        ((hB.isCompact_closure.image (continuous_const.add continuous_id)).isBounded).subset
          (image_mono subset_closure)
      have hc : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
      exact setIntegral_mono_set (continuous_int hb hc) (Eventually.of_forall (hn x))
        (Eventually.of_forall (fun _ hy => hs x hx hy))
    _ = ∫ w in B, ∫ x in U, G x w := integral_integral_swap hJ
    _ ≤ ∫ _w in B, M := setIntegral_mono_on hJ.integral_prod_right
      (integrableOn_const hB.measure_lt_top.ne) hB' h
    _ = _ := by rw [setIntegral_const, smul_eq_mul]
theorem mean_difference {V : Set (E (N+1))} (hV : Bornology.IsBounded V)
    {f : E (N+1) → ℝ} (hf : Continuous f) (c : ℝ) (hp : 0 < volume.real V) :
    (∫ y in V, c - f y) = volume.real V * (c - spatialMean V f) := by
  have hc : IntegrableOn (fun _ => c) V volume := integrableOn_const hV.measure_lt_top.ne
  rw [integral_sub hc (continuous_int hV hf),
    setIntegral_const, smul_eq_mul, spatialMean, mul_sub, mul_div_cancel₀ _ hp.ne']
theorem sq_mean_difference {V : Set (E (N+1))} (hV : Bornology.IsBounded V)
    {f : E (N+1) → ℝ} (hf : Continuous f) (c : ℝ) (hp : 0 < volume.real V) :
    volume.real V * (c - spatialMean V f) ^ 2 ≤ ∫ y in V, (c - f y) ^ 2 := by
  have hi : Continuous (fun y => c - f y) := continuous_const.sub hf
  have h := sq_integral_le hV.measure_lt_top hp (continuous_int hV hi)
    (continuous_int hV (hi.pow 2))
  rw [mean_difference hV hf c hp, mul_pow] at h
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq]
  exact h
theorem abs_mean_difference {V : Set (E (N+1))} (hV : Bornology.IsBounded V)
    {f : E (N+1) → ℝ} (hf : Continuous f) (c : ℝ) (hp : 0 < volume.real V) :
    volume.real V * |c - spatialMean V f| ≤ ∫ y in V, |c - f y| := by
  have h := abs_integral_le_integral_abs (μ := volume.restrict V) (f := fun y => c - f y)
  rwa [mean_difference hV hf c hp, abs_mul, abs_of_pos hp] at h
theorem patch_estimate {z v : E (N+1)} {r : ℝ} (hr : 0 < r) (hΩ : IsOpen Ω)
    {f : E (N+1) → ℝ} (hf : Continuous f) {P : ℝ → ℝ} (hP : Continuous P)
    (hn : ∀ t, 0 ≤ P t)
    (hmean : ∀ x, volume.real (innerBall z v r) * P (f x - spatialMean (innerBall z v r) f) ≤
      ∫ y in innerBall z v r, P (f x - f y)) {M : ℝ}
    (hM : ∀ w ∈ closedBall ((2*r) • v) (2*r), (∫ x in patch Ω z r, P (f x - f (x+w))) ≤ M) :
    (∫ x in patch Ω z r, P (f x - spatialMean (innerBall z v r) f)) ≤ (2:ℝ)^(N+1) * M := by
  let U := patch Ω z r
  let V := innerBall z v r
  let B := closedBall ((2*r) • v) (2*r)
  let F (x y : E (N+1)) := P (f x - f y)
  have hU : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have ho : MeasurableSet U := (hΩ.inter isOpen_ball).measurableSet
  have hV : Bornology.IsBounded V := isBounded_closedBall
  have hB : Bornology.IsBounded B := isBounded_closedBall
  have hF : Continuous (Function.uncurry F) :=
    hP.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
  have hI : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict V)) :=
    continuous_prod_int hU hV hF
  have hp : 0 < volume.real V := by
    unfold V innerBall
    rw [ballVol_eq _ hr]
    exact ballVol_pos _ hr
  apply le_of_mul_le_mul_left _ hp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x in U, ∫ y in V, F x y :=
      integral_mono ((continuous_int hU (hP.comp (hf.sub continuous_const))).const_mul _)
        hI.integral_prod_left hmean
    _ ≤ volume.real B * M := translate_to_ball hU ho hV hB measurableSet_closedBall
      (fun _ hx => innerBall_image hx.2 v) hF (fun x y => hn _) hM
    _ = _ := by
      unfold V B innerBall
      rw [ballVol_eq _ (by positivity : 0 < 2*r), ballVol_eq _ hr]
      unfold ballVol
      rw [mul_pow]
      ring
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def gradNorm (g : E (N+1) → Fin (N+1) → ℝ) (x : E (N+1)) := Real.sqrt (energy g x)
theorem continuous_gradNorm {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradNorm (grad f)) := (continuous_energy hf).sqrt
theorem segment_abs {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) (x w : E (N+1)) :
    |f x - f (x+w)| ≤ ‖w‖ * ∫ t in Icc (0:ℝ) 1, gradNorm (grad f) (x + t • w) := by
  let D (t : ℝ) := fderiv ℝ f (x + t • w) w
  have ht : Continuous (fun t : ℝ => x + t • w) := by fun_prop
  have hc : Continuous D := ((hf.continuous_fderiv one_ne_zero).comp ht).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (x + u • w)) (D t) t := by
    have h : HasDerivAt (fun u : ℝ => x + u • w) w t := by
      simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
    exact ((hf.differentiable one_ne_zero) (x + t • w)).hasFDerivAt.comp_hasDerivAt t h
  have hid : (∫ t in Icc (0:ℝ) 1, D t) = f (x+w) - f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable (μ := volume) 0 1)
  have hb := isBounded_Icc (0:ℝ) 1
  rw [abs_sub_comm, ← hid, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (continuous_int hb hc.abs)
    (continuous_int hb (continuous_const.mul ((continuous_gradNorm hf).comp ht)))
  intro t
  change |D t| ≤ ‖w‖ * Real.sqrt (energy (grad f) (x + t • w))
  have h := Real.sqrt_le_sqrt (directional_le (f := f) (x + t • w) w)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h
theorem translation_abs {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hΩ : Bornology.IsBounded Ω) {U : Set (E (N+1))} (hU : U ⊆ Ω) {w : E (N+1)}
    (h : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, x + t • w ∈ Ω) :
    (∫ x in U, |f x - f (x+w)|) ≤ ‖w‖ * ∫ x in Ω, gradNorm (grad f) x := by
  let J := Icc (0:ℝ) 1
  let F (x : E (N+1)) (t : ℝ) := gradNorm (grad f) (x + t • w)
  have hb := hΩ.subset hU
  have hJ : Bornology.IsBounded J := isBounded_Icc _ _
  have hF : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict J)) :=
    continuous_prod_int hb hJ ((continuous_gradNorm hf).comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))
  have hi : (∫ x in U, |f x - f (x+w)|) ≤
      ∫ x in U, ‖w‖ * ∫ t in J, F x t :=
    integral_mono (continuous_int hb ((hf.continuous.sub
      (hf.continuous.comp (continuous_id.add continuous_const))).abs))
      (hF.integral_prod_left.const_mul _) (fun x => segment_abs hf x w)
  rw [integral_const_mul, integral_integral_swap hF] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hvol : volume.real J = 1 := by simp [J]
  calc
    (∫ t in J, ∫ x in U, F x t) ≤ ∫ _t in J, ∫ x in Ω, gradNorm (grad f) x := by
      apply setIntegral_mono_on hF.integral_prod_right
        (integrableOn_const hJ.measure_lt_top.ne) measurableSet_Icc
      intro t ht
      dsimp only [Function.uncurry, F]
      rw [integral_translate]
      apply setIntegral_mono_set (continuous_int hΩ (continuous_gradNorm hf))
        (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
      exact Eventually.of_forall fun _ ⟨x,hx,heq⟩ => heq ▸ h x hx t ht
    _ = _ := by rw [setIntegral_const, hvol, one_smul]
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem patch_bounded (Ω : Set (E (N+1))) (z : E (N+1)) (r : ℝ) :
    Bornology.IsBounded (patch Ω z r) :=
  isBounded_ball.subset inter_subset_right
theorem patch_mono {z : E (N+1)} {r s : ℝ} (h : r ≤ s) : patch Ω z r ⊆ patch Ω z s :=
  inter_subset_inter (Subset.refl _) (ball_subset_ball h)
theorem patch_open (hΩ : IsOpen Ω) (z : E (N+1)) (r : ℝ) : IsOpen (patch Ω z r) :=
  hΩ.inter isOpen_ball
theorem patch_nonempty {z : E (N+1)} (hz : z ∈ closure Ω) {r : ℝ} (hr : 0 < r) :
    (patch Ω z r).Nonempty := by
  obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp hz r hr
  exact ⟨x,hx,by rw [mem_ball, dist_comm]; exact hxz⟩
theorem volume_pos_of_open {S : Set (E (N+1))} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hne : S.Nonempty) : 0 < volume.real S :=
  ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hb.measure_lt_top.ne
theorem patch_pos (hΩ : IsOpen Ω) {z : E (N+1)} (hz : z ∈ closure Ω)
    {r : ℝ} (hr : 0 < r) : 0 < volume.real (patch Ω z r) :=
  volume_pos_of_open (patch_open hΩ z r) (patch_bounded _ _ _) (patch_nonempty hz hr)
def UniformCone.dilation (C : UniformCone Ω) : ℝ := 2*C.L+1
theorem UniformCone.dilation_ge (C : UniformCone Ω) : 1 ≤ C.dilation := by
  unfold UniformCone.dilation
  linarith [C.Lone]
theorem UniformCone.patch_dilate (C : UniformCone Ω) (z : E (N+1)) {r : ℝ} (hr : 0 < r) :
    patch Ω z r ⊆ patch Ω z (C.dilation*r) :=
  patch_mono (le_mul_of_one_le_left hr.le C.dilation_ge)
theorem UniformCone.local_poincare (C : UniformCone Ω) (hΩ : IsOpen Ω)
    {z : E (N+1)} (hz : z ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ C.R) :
    ∃ V : Set (E (N+1)), IsCompact V ∧ V ⊆ patch Ω z (C.dilation*r) ∧
      volume.real V = ballVol N r ∧ ∀ f : E (N+1) → ℝ, ContDiff ℝ 1 f →
      (∫ x in patch Ω z r, (f x - spatialMean V f) ^ 2) ≤
        (2:ℝ)^(N+1) * ((2*r*C.L)^2 * dirichlet (patch Ω z (C.dilation*r)) (grad f)) ∧
      (∫ x in patch Ω z r, |f x - spatialMean V f|) ≤
        (2:ℝ)^(N+1) * (2*r*C.L * ∫ x in patch Ω z (C.dilation*r), gradNorm (grad f) x) := by
  obtain ⟨v,hv,hm⟩ := C.inwardMoves z hz
  let V := innerBall z v r
  let U := patch Ω z (C.dilation*r)
  have hc : IsCompact V := isCompact_closedBall _ _
  have heq : volume.real V = ballVol N r := ballVol_eq _ hr
  have hp : 0 < volume.real V := heq.symm ▸ ballVol_pos N hr
  have hB := patch_bounded Ω z (C.dilation*r)
  have hs := C.patch_dilate z hr
  have hw (w) (hw : w ∈ closedBall ((2*r) • v) (2*r)) : ‖w‖ ≤ 2*r*C.L :=
    (move_length (by positivity) hw).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine ⟨V,hc,innerBall_patch hz hr hr' hv hm,heq,?_⟩
  intro f hf
  constructor
  · refine patch_estimate (v := v) hr hΩ hf.continuous
      (P := fun s => s^2) (by fun_prop) (fun t => sq_nonneg t)
      (fun x => sq_mean_difference hc.isBounded hf.continuous (f x) hp) ?_
    intro w hW
    exact (translation_sq hf hB hs (patch_moves hr hr' hv hm hW)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) (hw w hW) 2)
        (dirichlet_nonneg _ _))
  · refine patch_estimate (v := v) hr hΩ hf.continuous
      (P := abs) continuous_abs abs_nonneg
      (fun x => abs_mean_difference hc.isBounded hf.continuous (f x) hp) ?_
    intro w hW
    exact (translation_abs hf hB hs (patch_moves hr hr' hv hm hW)).trans
      (mul_le_mul_of_nonneg_right (hw w hW) (integral_nonneg fun _ => Real.sqrt_nonneg _))
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Limits
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
theorem tendsto_int_of_sq [IsFiniteMeasure μ] (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have h1 : MemLp (fun _ => (1:ℝ)) 2 μ := memLp_const 1
  let u := h1.toLp _
  have hid {v : X → ℝ} (hv : MemLp v 2 μ) : ⟪hv.toLp v,u⟫ = ∫ x, v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, h1.coeFn_toLp] with x hx hx'
    unfold u
    rw [Real.inner_apply, hx, hx', mul_one]
  simpa only [hid] using (tendsto_toLp hf hg h).inner
    (tendsto_const_nhds (x := u)) (𝕜 := ℝ)
theorem tendsto_sq_restrict {S W : Set X} (hs : S ⊆ W)
    (hf : ∀ j, MemLp (f j) 2 (μ.restrict W)) (hg : MemLp g 2 (μ.restrict W))
    (h : Tendsto (fun j => ∫ x in W, (f j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in S, (f j x - g x)^2 ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun j => integral_nonneg (fun _ => sq_nonneg _)
  intro j
  exact setIntegral_mono_set ((hf j).sub hg).integrable_sq
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ => @hs _)
theorem tendsto_centered [IsFiniteMeasure μ] (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0))
    {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun j => ∫ x, ((f j x - c j) - (g x - a))^2 ∂μ) atTop (𝓝 0) := by
  have hlim := (h.const_mul 2).add ((((hc.sub_const a).pow 2).const_mul (μ.real univ)).const_mul 2)
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · exact fun j => integral_nonneg (fun _ => sq_nonneg _)
  intro j
  have ht := integral_sq_sub_bound ((hf j).sub hg)
    (memLp_const (c j - a) (μ := μ) (p := 2))
  simp only [Pi.sub_apply, integral_const, smul_eq_mul] at ht
  simpa only [sub_sub_sub_comm (f j _) (g _) (c j) a] using ht
end Limits
theorem tendsto_mean {S : Set (E (N+1))} (hs : Bornology.IsBounded S)
    {φ : ℕ → E (N+1) → ℝ} {f : E (N+1) → ℝ} (hφ : ∀ j, MemLp (φ j) 2 (volume.restrict S))
    (hf : MemLp f 2 (volume.restrict S))
    (h : Tendsto (fun j => ∫ x in S, (φ j x - f x)^2) atTop (𝓝 0)) :
    Tendsto (fun j => spatialMean S (φ j)) atTop (𝓝 (spatialMean S f)) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  exact (tendsto_int_of_sq hφ hf h).div_const _
theorem memLp_gradNorm {g : E (N+1) → Fin (N+1) → ℝ}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) :
    MemLp (gradNorm g) 2 (volume.restrict Ω) := by
  have hi : IntegrableOn (energy g) Ω volume :=
    integrable_finsetSum Finset.univ fun i _ => (hg i).integrable_sq
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1)).mpr
  simpa only [Real.sq_sqrt (energy_nonneg g _)] using! hi
theorem gradNorm_sq_sub {g h : E (N+1) → Fin (N+1) → ℝ} (x : E (N+1)) :
    (gradNorm g x - gradNorm h x)^2 ≤ ∑ i, (g x i - h x i)^2 := by
  let a : E (N+1) := WithLp.toLp 2 (g x)
  let b : E (N+1) := WithLp.toLp 2 (h x)
  have hga : gradNorm g x = ‖a‖ := by
    rw [← Real.sqrt_sq (norm_nonneg a), EuclideanSpace.real_norm_sq_eq]
    rfl
  have hgb : gradNorm h x = ‖b‖ := by
    rw [← Real.sqrt_sq (norm_nonneg b), EuclideanSpace.real_norm_sq_eq]
    rfl
  have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) 2
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq] at hle
  rw [hga,hgb]
  exact hle
theorem tendsto_gradNorm {G : ℕ → E (N+1) → Fin (N+1) → ℝ}
    {g : E (N+1) → Fin (N+1) → ℝ} (hG : ∀ j i, MemLp (fun x => G j x i) 2 (volume.restrict Ω))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω))
    (h : ∀ i, Tendsto (fun j => ∫ x in Ω, (G j x i - g x i)^2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in Ω, (gradNorm (G j) x - gradNorm g x)^2) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => h i)
  rw [Finset.sum_const_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun j => integral_nonneg (fun _ => sq_nonneg _)
  intro j
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (fun x => (G j x i - g x i)^2) Ω volume :=
    ((hG j i).sub (hg i)).integrable_sq
  dsimp only
  rw [← integral_finsetSum _ hi]
  exact integral_mono ((memLp_gradNorm (hG j)).sub (memLp_gradNorm hg)).integrable_sq
    (integrable_finsetSum _ hi) gradNorm_sq_sub
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem transition_smooth : ContDiff ℝ 1 Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := 1)
theorem transition_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ A := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (transition_smooth.continuous_deriv le_rfl).continuousOn
  refine ⟨|C|+1, by positivity, ?_⟩
  intro t
  by_cases h0 : 0 ≤ t
  · by_cases h1 : t ≤ 1
    · have h := hC t ⟨h0,h1⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    · have h : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 1) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge h1)] with x hx
        exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
      rw [h.deriv_eq, deriv_const, abs_zero]
      positivity
  · have h : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge h0)] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [h.deriv_eq, deriv_const, abs_zero]
    positivity
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def excess (u : E (N+1) × ℝ → ℝ) (s k : ℝ) (p : E (N+1) × ℝ) :=
  max (s*u p - k) 0
theorem InGraph.mono {S : Set (E (N+1))} {f : E (N+1) → ℝ} {g : E (N+1) → Fin (N+1) → ℝ}
    (h : InGraph Ω f g) (hs : S ⊆ Ω) (hΩ : Bornology.IsBounded Ω) : InGraph S f g := by
  obtain ⟨hf,hg,φ,hφ,hf',hg'⟩ := h
  have hm : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono hs le_rfl
  exact ⟨hf.mono_measure hm, fun i => (hg i).mono_measure hm, φ,hφ,
    tendsto_sq_restrict hs (fun j => memLp_two hΩ (hφ j).continuous) hf hf',
    fun i => tendsto_sq_restrict hs (fun j => memLp_two hΩ (continuous_grad (hφ j) i))
      (hg i) (hg' i)⟩
theorem centered_limits {S V : Set (E (N+1))} (hΩ : Bornology.IsBounded Ω)
    (hS : S ⊆ Ω) (hV : V ⊆ Ω)
    {f : E (N+1) → ℝ} {φ : ℕ → E (N+1) → ℝ}
    (hφ : ∀ j, MemLp (φ j) 2 (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    (h : Tendsto (fun j => ∫ x in Ω, (φ j x - f x)^2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in S, (φ j x - spatialMean V (φ j))^2)
      atTop (𝓝 (∫ x in S, (f x - spatialMean V f)^2)) ∧
    Tendsto (fun j => ∫ x in S, |φ j x - spatialMean V (φ j)|)
      atTop (𝓝 (∫ x in S, |f x - spatialMean V f|)) := by
  have hm : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono hS le_rfl
  have hm' : volume.restrict V ≤ volume.restrict Ω := Measure.restrict_mono hV le_rfl
  have hs : volume S < ∞ := (hΩ.subset hS).measure_lt_top
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hs.ne
  have ht := tendsto_mean (hΩ.subset hV) (fun j => (hφ j).mono_measure hm') (hf.mono_measure hm')
    (tendsto_sq_restrict hV hφ hf h)
  have hlim := tendsto_centered (fun j => (hφ j).mono_measure hm) (hf.mono_measure hm)
    (tendsto_sq_restrict hS hφ hf h) ht
  have hi (j) : MemLp (fun x => φ j x - spatialMean V (φ j)) 2 (volume.restrict S) :=
    ((hφ j).mono_measure hm).sub (memLp_const _)
  have hi' : MemLp (fun x => f x - spatialMean V f) 2 (volume.restrict S) :=
    (hf.mono_measure hm).sub (memLp_const _)
  exact ⟨tendsto_sq_int hi hi' hlim, tendsto_abs_int hs hi hi' hlim⟩
theorem UniformCone.local_poincare_graph (C : UniformCone Ω) (hΩ : IsOpen Ω)
    {z : E (N+1)} (hz : z ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ C.R) :
    ∃ V : Set (E (N+1)), IsCompact V ∧ V ⊆ patch Ω z (C.dilation*r) ∧
      volume.real V = ballVol N r ∧
      ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ),
      InGraph (patch Ω z (C.dilation*r)) f g →
      (∫ x in patch Ω z r, (f x - spatialMean V f) ^ 2) ≤
        (2:ℝ)^(N+1) * ((2*r*C.L)^2 * dirichlet (patch Ω z (C.dilation*r)) g) ∧
      (∫ x in patch Ω z r, |f x - spatialMean V f|) ≤
        (2:ℝ)^(N+1) * (2*r*C.L * ∫ x in patch Ω z (C.dilation*r), gradNorm g x) := by
  obtain ⟨V,hc,hs,hv,hP⟩ := C.local_poincare hΩ hz hr hr'
  refine ⟨V,hc,hs,hv,?_⟩
  rintro f g ⟨hf,hg,φ,hφ,hf',hg'⟩
  let U := patch Ω z (C.dilation*r)
  have hb := patch_bounded Ω z (C.dilation*r)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi j := memLp_two hb (hφ j).continuous
  obtain ⟨h2,h1⟩ := centered_limits hb (C.patch_dilate z hr) hs hi hf hf'
  have hd := tendsto_dirichlet hb hφ hg hg'
  have hG (j i) := memLp_two hb (continuous_grad (hφ j) i)
  have hN := tendsto_gradNorm (G := fun j => grad (φ j)) hG hg hg'
  have ht := tendsto_int_of_sq (fun j => memLp_gradNorm (hG j)) (memLp_gradNorm hg) hN
  exact ⟨le_of_tendsto_of_tendsto h2 ((hd.const_mul _).const_mul _)
      (Eventually.of_forall fun j => (hP _ (hφ j)).1),
    le_of_tendsto_of_tendsto h1 ((ht.const_mul _).const_mul _)
      (Eventually.of_forall fun j => (hP _ (hφ j)).2)⟩
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Variance
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S W : Set X} {f : X → ℝ}
theorem sq_const_int (hs : μ S < ∞) (hf : MemLp f 2 (μ.restrict S)) (a : ℝ) :
    IntegrableOn (fun x => (f x - a)^2) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hs.ne
  exact (hf.sub (memLp_const a)).integrable_sq
theorem variance_expand (hs : μ S < ∞) (hf : MemLp f 2 (μ.restrict S)) (a : ℝ) :
    (∫ x in S, (f x - a)^2 ∂μ) =
      (∫ x in S, f x^2 ∂μ) - 2*a*(∫ x in S, f x ∂μ) + μ.real S * a^2 := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hs.ne
  have h1 := hf.integrable_sq
  have h2 : IntegrableOn (fun x => 2*a*f x) S μ := (hf.integrable (by norm_num)).const_mul _
  have h3 : IntegrableOn (fun _ => a^2) S μ := integrableOn_const hs.ne
  have h12 : IntegrableOn (fun x => f x^2 - 2*a*f x) S μ := h1.sub h2
  rw [← integral_const_mul, ← integral_sub h1 h2]
  rw [← smul_eq_mul (μ.real S), ← setIntegral_const, ← integral_add h12 h3]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp; ring
theorem variance_min (hs : μ S < ∞) (hpos : 0 < μ.real S) (hf : MemLp f 2 (μ.restrict S)) (a : ℝ) :
    (∫ x in S, (f x - ((∫ y in S, f y ∂μ) / μ.real S))^2 ∂μ) ≤ ∫ x in S, (f x - a)^2 ∂μ := by
  rw [variance_expand hs hf, variance_expand hs hf]
  let m := (∫ y in S, f y ∂μ) / μ.real S
  have h : μ.real S * m = ∫ y in S, f y ∂μ := mul_div_cancel₀ _ hpos.ne'
  change _ - 2*m*_ + μ.real S * m^2 ≤ _
  linarith only [mul_nonneg hpos.le (sq_nonneg (a-m)), congrArg (fun y => a*y) h,
    congrArg (fun y => m*y) h]
theorem variance_mono (hs : μ S < ∞) (hf : MemLp f 2 (μ.restrict S)) (a : ℝ) (hw : W ⊆ S) :
    (∫ x in W, (f x - a)^2 ∂μ) ≤ ∫ x in S, (f x - a)^2 ∂μ :=
  setIntegral_mono_set (sq_const_int hs hf a) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hw _)
theorem constants_gap (hs : μ S < ∞) (hf : MemLp f 2 (μ.restrict S)) (a b : ℝ) :
    μ.real S * (a-b)^2 ≤
    2 * (∫ x in S, (f x-a)^2 ∂μ) + 2 * (∫ x in S, (f x-b)^2 ∂μ) := by
  have h1 := sq_const_int hs hf a
  have h2 := sq_const_int hs hf b
  have h3 : IntegrableOn (fun _ => (a-b)^2) S μ := integrableOn_const hs.ne
  rw [← smul_eq_mul (μ.real S), ← setIntegral_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h2.const_mul _)]
  apply integral_mono h3 ((h1.const_mul _).add (h2.const_mul _))
  intro x
  dsimp
  nlinarith [sq_nonneg (2*f x-a-b)]
theorem change_center (hs : μ S < ∞) (hf : MemLp f 2 (μ.restrict S)) (a b : ℝ) :
    (∫ x in S, (f x-b)^2 ∂μ) ≤ 2 * (∫ x in S, (f x-a)^2 ∂μ) + 2 * (μ.real S * (a-b)^2) := by
  have h1 := sq_const_int hs hf a
  have h2 := sq_const_int hs hf b
  have h3 : IntegrableOn (fun _ => (a-b)^2) S μ := integrableOn_const hs.ne
  rw [← smul_eq_mul (μ.real S), ← setIntegral_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h3.const_mul _)]
  apply integral_mono h2 ((h1.const_mul _).add (h3.const_mul _))
  intro x
  dsimp
  nlinarith [sq_nonneg (f x-2*a+b)]
end Variance
theorem dirichlet_mono {S : Set (E (N+1))} {g : E (N+1) → Fin (N+1) → ℝ}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) (hs : S ⊆ Ω) :
    dirichlet S g ≤ dirichlet Ω g :=
  setIntegral_mono_set (integrable_finsetSum _ (fun i _ => (hg i).integrable_sq))
    (Eventually.of_forall (energy_nonneg _)) (Eventually.of_forall fun _ => @hs _)
theorem uniform_patch_variance (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z ∈ closure Ω,
      ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      (∫ x in patch Ω z r, (f x - spatialMean (patch Ω z r) f)^2) ≤ C * dirichlet Ω g := by
  obtain ⟨U⟩ := uniform_cone hΩ
  let r := U.R/2
  have hr : 0 < r := half_pos U.Rpos
  refine ⟨r, (2:ℝ)^(N+1)*(2*r*U.L)^2, hr, by positivity, ?_⟩
  intro z hz f g h
  obtain ⟨V,_,_,_,hP⟩ := U.local_poincare_graph hΩ.1 hz hr (by unfold r; linarith)
  have hm : volume.restrict (patch Ω z r) ≤ volume.restrict Ω :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hsub : patch Ω z (U.dilation*r) ⊆ Ω := inter_subset_left
  have hi := variance_min (patch_bounded Ω z r).measure_lt_top (patch_pos hΩ.1 hz hr)
    (h.1.mono_measure hm) (spatialMean V f)
  refine (hi.trans (hP f g (h.mono hsub hΩ.2.2.1)).1).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (dirichlet_mono h.2.1 hsub) (by positivity)
def MeansComparable (Ω : Set (E (N+1))) (r : ℝ) (x y : E (N+1)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
    (spatialMean (patch Ω x r) f - spatialMean (patch Ω y r) f)^2 ≤ K * dirichlet Ω g
theorem MeansComparable.symm {x y : E (N+1)} {r : ℝ} (h : MeansComparable Ω r x y) :
    MeansComparable Ω r y x := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K,hK,fun f g hfg => by rw [sub_sq_comm]; exact h f g hfg⟩
theorem MeansComparable.trans {x y z : E (N+1)} {r : ℝ}
    (h : MeansComparable Ω r x y) (h' : MeansComparable Ω r y z) :
    MeansComparable Ω r x z := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨L,hL,h'⟩ := h'
  refine ⟨2*K + 2*L,by positivity,?_⟩
  intro f g hfg
  linarith only [h f g hfg, h' f g hfg, sq_nonneg (spatialMean (patch Ω x r) f -
    2 * spatialMean (patch Ω y r) f + spatialMean (patch Ω z r) f)]
theorem means_chain (hΩ : IsBoundedLipschitzDomain Ω) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ z ∈ closure Ω,
      ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      (∫ x in patch Ω z r, (f x - spatialMean (patch Ω z r) f)^2) ≤ C * dirichlet Ω g) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, MeansComparable Ω r x y := by
  have hnear (x) (hx : x ∈ closure Ω) : ∀ᶠ y in 𝓝[closure Ω] x, MeansComparable Ω r x y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)]
      with y hy hyx
    let S := patch Ω x r ∩ patch Ω y r
    have hs : S ⊆ Ω := fun _ h => h.1.1
    have hb := hΩ.2.2.1.subset hs
    have ho : IsOpen S := (patch_open hΩ.1 x r).inter (patch_open hΩ.1 y r)
    have hne : S.Nonempty := by
      obtain ⟨u,⟨hux,huy⟩,hu⟩ := mem_closure_iff_nhds.mp hy (ball x r ∩ ball y r)
        (inter_mem (isOpen_ball.mem_nhds hyx) (ball_mem_nhds y hr))
      exact ⟨u,⟨hu,hux⟩,⟨hu,huy⟩⟩
    have hp := volume_pos_of_open ho hb hne
    refine ⟨4*C/volume.real S,by positivity,?_⟩
    intro f g hfg
    let a := spatialMean (patch Ω x r) f
    let b := spatialMean (patch Ω y r) f
    have ha (z) (hz : z ∈ closure Ω) (hs' : S ⊆ patch Ω z r) :
        (∫ u in S, (f u - spatialMean (patch Ω z r) f)^2) ≤ C * dirichlet Ω g :=
      (variance_mono (patch_bounded Ω z r).measure_lt_top
        (hfg.1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) _ hs').trans (h z hz f g hfg)
    have hg := constants_gap hb.measure_lt_top
      (hfg.1.mono_measure (Measure.restrict_mono hs le_rfl)) a b
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    unfold a b at hg
    linarith only [hg, ha x hx inter_subset_left, ha y hy inter_subset_right]
  intro x hx y hy
  exact hΩ.2.2.2.1.isPreconnected.closure.induction₂ (MeansComparable Ω r)
    hnear (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hx hy
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem finite_cover_integral {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ℝ} (hi : IntegrableOn f Ω μ)
    (hn : ∀ x, 0 ≤ f x) (U : ι → Set X) (s : Finset ι)
    (hm : ∀ i, MeasurableSet (U i)) (hs : ∀ i, U i ⊆ Ω)
    (hc : ∀ x ∈ Ω, ∃ i ∈ s, x ∈ U i) :
    (∫ x in Ω, f x ∂μ) ≤ ∑ i ∈ s, ∫ x in U i, f x ∂μ := by
  have hI (i) (_ : i ∈ s) : Integrable ((U i).indicator f) μ :=
    (hi.mono_set (hs i)).integrable_indicator (hm i)
  rw [← integral_indicator hΩ]
  have hid i : (∫ x, (U i).indicator f x ∂μ) = ∫ x in U i, f x ∂μ :=
    integral_indicator (hm i)
  simp_rw [← hid]
  rw [← integral_finsetSum _ hI]
  apply integral_mono (hi.integrable_indicator hΩ) (integrable_finsetSum _ hI)
  intro x
  have hnn (i) (_ : i ∈ s) : 0 ≤ (U i).indicator f x := indicator_nonneg (fun y _ => hn y) x
  by_cases hx : x ∈ Ω
  · obtain ⟨i, hsi, hxi⟩ := hc x hx
    rw [indicator_of_mem hx, ← indicator_of_mem hxi f]
    exact Finset.single_le_sum hnn hsi
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hnn
theorem poincare (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      (∫ x in Ω, (f x - spatialMean Ω f)^2) ≤ K * dirichlet Ω g := by
  classical
  obtain ⟨r,C,hr,hC,hP⟩ := uniform_patch_variance hΩ
  obtain ⟨y,hy⟩ := hΩ.2.1
  let U (i : closure Ω) := patch Ω i.1 r
  choose K hK hcomp using fun i : closure Ω =>
    means_chain hΩ hr hC hP i.1 i.2 y (subset_closure hy)
  have hcv : closure Ω ⊆ ⋃ i : closure Ω, ball i.1 r := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self hr⟩
  obtain ⟨s, hs⟩ := hΩ.2.2.1.isCompact_closure.elim_finite_subcover
    (fun i : closure Ω => ball i.1 r) (fun _ => isOpen_ball) hcv
  have hc (x) (hx : x ∈ Ω) : ∃ i ∈ s, x ∈ U i := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact ⟨i, hi, hx, hi'⟩
  let M (i) := 2*C + 2 * (volume.real (U i) * K i)
  have hM (i) (_ : i ∈ s) : 0 ≤ M i :=
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg measureReal_nonneg (hK i)))
  have hsum := Finset.sum_nonneg hM
  refine ⟨(∑ i ∈ s, M i)+1, by positivity, ?_⟩
  intro f g h
  let b := spatialMean (patch Ω y r) f
  have hp := volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1
  have hi := sq_const_int hΩ.2.2.1.measure_lt_top h.1 b
  have hD := dirichlet_nonneg Ω g
  refine (variance_min hΩ.2.2.1.measure_lt_top hp h.1 b).trans ?_
  refine (finite_cover_integral hΩ.1.measurableSet hi (fun _ => sq_nonneg _) U s
    (fun _ => (patch_open hΩ.1 _ _).measurableSet) (fun _ => inter_subset_left) hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hs' : U i ⊆ Ω := inter_subset_left
  have ha := change_center (hΩ.2.2.1.subset hs').measure_lt_top
    (h.1.mono_measure (Measure.restrict_mono hs' le_rfl)) (spatialMean (U i) f) b
  have h1 : (∫ x in U i, (f x - spatialMean (U i) f)^2) ≤ C * dirichlet Ω g :=
    hP i.1 i.2 f g h
  have h2 : (spatialMean (U i) f - b)^2 ≤ K i * dirichlet Ω g := hcomp i f g h
  unfold M
  linarith only [ha, h1, mul_le_mul_of_nonneg_left h2 (measureReal_nonneg (μ := volume) (s := U i))]
theorem anchored_poincare (hΩ : IsBoundedLipschitzDomain Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      ∀ (S : Set (E (N+1))) (L : ℝ), S ⊆ Ω → δ ≤ volume.real S → (∀ᵐ x ∂volume.restrict S, f x ≤ L) →
      (max ((∫ x in Ω, f x) - volume.real Ω * L) 0)^2 ≤ K * dirichlet Ω g := by
  obtain ⟨C,hC,hP⟩ := poincare hΩ
  have hp := volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1
  refine ⟨volume.real Ω ^ 2 * C / δ,by positivity,?_⟩
  intro f g h S L hs hS hL
  let m := spatialMean Ω f
  let Z := max ((∫ x in Ω, f x) - volume.real Ω * L) 0
  have hm : volume.real Ω * m = ∫ x in Ω, f x := mul_div_cancel₀ _ hp.ne'
  have h1 := sq_const_int hΩ.2.2.1.measure_lt_top h.1 m
  have h2 : IntegrableOn (fun _ => Z^2) S volume :=
    integrableOn_const (hΩ.2.2.1.subset hs).measure_lt_top.ne
  have ha : volume.real S * Z^2 ≤ volume.real Ω ^ 2 * ∫ x in S, (f x - m)^2 := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_const_mul]
    apply integral_mono_ae h2 ((h1.mono_set hs).const_mul _)
    filter_upwards [hL] with x hx
    rw [← mul_pow]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ Z from le_max_right _ _)]
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (neg_le_abs _)
    linarith only [hm, mul_le_mul_of_nonneg_left hx hp.le]
  have hb := (variance_mono hΩ.2.2.1.measure_lt_top h.1 m hs).trans (hP f g h)
  apply le_of_mul_le_mul_left _ hδ
  rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne']
  exact ((mul_le_mul_of_nonneg_right hS (sq_nonneg _)).trans ha).trans <|
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (le_of_eq (by ring))
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem backwards_growth {b t A B q : ℝ} {Y : ℝ → ℝ} (hbt : b < t)
    (hA : 0 ≤ A) (hB : 1 < B) (hq : 0 < q) (hBq : B ^ q = 2)
    (hpos : 0 < Y t) (hanti : AntitoneOn Y (Icc b t))
    (hg : ∀ x y : ℝ, b ≤ x → x < y → y ≤ t → (y-x) * Y y ^ (1+q) ≤ A * Y x) :
    (t-b) * Y t ^ q ≤ 2*B*A := by
  by_contra! hlarge
  have hδ := sub_pos.mpr hbt
  have hB' : 0 < B := by linarith
  let s (j : ℕ) := b + (t-b) / 2^j
  have hs₀ : s 0 = t := by simp [s]
  have hs (j) : s j ∈ Icc b t := by
    have ha : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hb := div_le_self hδ.le ha
    exact ⟨le_add_of_nonneg_right (by positivity), by unfold s; linarith⟩
  have hstep (j) : s j - s (j+1) = (t-b)/(2*2^j) := by
    unfold s
    rw [pow_succ]
    field_simp
    ring
  have hmono (j) : s (j+1) < s j := by
    rw [← sub_pos, hstep]
    positivity
  have hin (j : ℕ) : B^j * Y t ≤ Y (s j) := by
    induction j with
    | zero => simp [hs₀]
    | succ j ih =>
      have hY : 0 < Y (s j) := lt_of_lt_of_le (by positivity) ih
      have hp := Real.rpow_le_rpow (by positivity) ih hq.le
      rw [Real.mul_rpow (by positivity) hpos.le, ← Real.rpow_natCast_mul hB'.le,
        mul_comm (j:ℝ) q, Real.rpow_mul_natCast hB'.le, hBq] at hp
      have h1 : B*A < (s j - s (j+1)) * Y (s j)^q := by
        rw [hstep]
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
        field_simp
        linarith only [hlarge]
      have h2 := hg _ _ (hs (j+1)).1 (hmono j) (hs j).2
      rw [Real.rpow_add hY, Real.rpow_one] at h2
      have h3 : B * Y (s j) < Y (s (j+1)) := by
        apply lt_of_mul_lt_mul_left _ hA
        linarith only [h2, mul_lt_mul_of_pos_right h1 hY]
      rw [pow_succ, mul_comm (B^j), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hB'.le).trans h3.le
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually
    (eventually_gt_atTop (Y b / Y t))).exists
  have hhigh : Y b < B^j * Y t := (div_lt_iff₀ hpos).mp hj
  exact (not_lt_of_ge ((hin j).trans (hanti (left_mem_Icc.mpr hbt.le) (hs j) (hs j).1))) hhigh
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def Dissipates (a b : ℝ) (Y D : ℝ → ℝ) : Prop :=
  IntegrableOn D (Ioo a b) volume ∧
  ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → Y t + (∫ τ in Ioo s t, D τ) ≤ Y s
theorem time_interval_sub {a b x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx hy
theorem Dissipates.lower {a b : ℝ} {Y D : ℝ → ℝ} (hd : Dissipates a b Y D)
    {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
    {A c : ℝ} (hA : 0 ≤ A) (hl : ∀ᵐ τ ∂volume.restrict (Ioo s t), c ≤ A * D τ) :
    A * Y t + (t-s)*c ≤ A * Y s := by
  have hi := hd.1.mono_set (time_interval_sub hs ht)
  have hc : IntegrableOn (fun _ => c) (Ioo s t) volume := integrableOn_const
    (isBounded_Ioo _ _).measure_lt_top.ne
  have h := integral_mono_ae hc (hi.const_mul A) hl
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hst.le),
    smul_eq_mul, integral_const_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left (hd.2 s t hs hst ht) hA]
theorem Dissipates.antitone {a b : ℝ} {Y D : ℝ → ℝ} (hd : Dissipates a b Y D)
    (hD : ∀ᵐ τ ∂volume.restrict (Ioo a b), 0 ≤ D τ) : AntitoneOn Y (Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  have h : 0 ≤ ∫ t in Ioo x y, D t :=
    integral_nonneg_of_ae (ae_mono (Measure.restrict_mono (time_interval_sub hx.1 hy.2) le_rfl) hD)
  exact (le_add_of_nonneg_right h).trans (hd.2 x y hx.1 hxy hy.2)
theorem nash_dissipation {a b q B K M : ℝ} {Y D : ℝ → ℝ}
    (hq : 0 < q) (hB : 1 < B) (hBq : B ^ q = 2) (hK : 0 < K) (_hM : 0 ≤ M)
    (hY : ∀ t ∈ Icc a b, 0 ≤ Y t) (hanti : AntitoneOn Y (Icc a b))
    (hd : Dissipates a b Y D)
    (hn : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Y τ ^ (1+q) ≤ K * (D τ + Y τ) * (M ^ 2) ^ q)
    (hab : a < b) (hlen : b-a ≤ 1) :
    (b-a) * Y b ^ q ≤ 4 * B * K * (M^2)^q := by
  let A := K * (M^2)^q
  have hA : 0 ≤ A := by unfold A; positivity
  have hB' : 0 < B := by linarith
  have hYb := hY b (right_mem_Icc.mpr hab.le)
  by_cases hz : Y b = 0
  · rw [hz, Real.zero_rpow hq.ne', mul_zero]
    positivity
  have hpos : 0 < Y b := lt_of_le_of_ne hYb (Ne.symm hz)
  by_cases hsmall : Y b ^ q ≤ 2*A
  · calc
      _ ≤ Y b ^ q := mul_le_of_le_one_left (by positivity) hlen
      _ ≤ 2*A := hsmall
      _ ≤ 4*B*A := by nlinarith [mul_le_mul_of_nonneg_right hB.le hA]
      _ = _ := by unfold A; ring
  have hbig := lt_of_not_ge hsmall
  have hg (s t : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      (t-s) * Y t ^ (1+q) ≤ 2*A*Y s := by
    have hmem : t ∈ Icc a b := ⟨hs.trans hst.le,ht⟩
    have hlow : ∀ᵐ τ ∂volume.restrict (Ioo s t), Y t ^ (1+q) ≤ 2*A * D τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (time_interval_sub hs ht) le_rfl) hn] with τ hτ hN
      have hmem' := Ioo_subset_Icc_self (time_interval_sub hs ht hτ)
      have hτt : Y t ≤ Y τ := hanti hmem' hmem hτ.2.le
      have hτb : Y b ≤ Y τ := hanti hmem' (right_mem_Icc.mpr hab.le) hmem'.2
      have hτp := lt_of_lt_of_le hpos hτb
      have hpow := Real.rpow_le_rpow hpos.le hτb hq.le
      refine (Real.rpow_le_rpow (hY _ hmem) hτt (by positivity : 0 ≤ 1+q)).trans ?_
      rw [Real.rpow_add hτp, Real.rpow_one] at hN ⊢
      have hx := mul_le_mul_of_nonneg_left (hbig.le.trans hpow) hτp.le
      unfold A at hx ⊢
      linarith only [hx,hN]
    exact (le_add_of_nonneg_left (mul_nonneg (by positivity) (hY _ hmem))).trans
      (hd.lower hs hst ht (by positivity : 0 ≤ 2*A) hlow)
  have hg' := backwards_growth hab (by positivity : 0 ≤ 2*A) hB hq hBq hpos hanti hg
  exact hg'.trans (le_of_eq (by unfold A; ring))
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
structure NashFamily (a b q K : ℝ) (Y D : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ k, ∀ t ∈ Icc a b, 0 ≤ Y k t
  anti : ∀ k, AntitoneOn (Y k) (Icc a b)
  Dnonneg : ∀ k, ∀ᵐ τ ∂volume.restrict (Ioo a b), 0 ≤ D k τ
  diss : ∀ k, Dissipates a b (Y (k+1)) (D k)
  nash : ∀ k, ∀ᵐ τ ∂volume.restrict (Ioo a b),
    Y (k+1) τ ^ (1+q) ≤ K * (D k τ + Y (k+1) τ) * (Y k τ ^ 2) ^ q
theorem Dissipates.mono {a b s t : ℝ} {Y D : ℝ → ℝ} (h : Dissipates a b Y D)
    (hs : a ≤ s) (ht : t ≤ b) : Dissipates s t Y D :=
  ⟨h.1.mono_set (time_interval_sub hs ht),
    fun x y hx hxy hy => h.2 x y (hs.trans hx) hxy (hy.trans ht)⟩
theorem NashFamily.step {a b q K B : ℝ} {Y D : ℕ → ℝ → ℝ} (h : NashFamily a b q K Y D)
    (hq : 0 < q) (hB : 1 < B) (hBq : B ^ q = 2) (hK : 0 < K)
    {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (hlen : t-s ≤ 1) (k : ℕ) :
    (t-s) * Y (k+1) t ^ q ≤ 4*B*K * (Y k s ^ 2)^q := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  have hm : s ∈ Icc a b := hsub (left_mem_Icc.mpr hst.le)
  refine nash_dissipation hq hB hBq hK (h.nonneg k s hm)
    (fun _ hτ => h.nonneg _ _ (hsub hτ)) ((h.anti _).mono hsub) ((h.diss _).mono hs ht)
    ?_ hst hlen
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono (time_interval_sub hs ht) le_rfl) (h.nash k),
    ae_mono (Measure.restrict_mono (time_interval_sub hs ht) le_rfl) (h.Dnonneg k)]
    with τ hτ hN hD
  have hτ' := hsub (Ioo_subset_Icc_self hτ)
  have hle := h.anti k hm hτ' hτ.1.le
  have hpow := Real.rpow_le_rpow (sq_nonneg (Y k τ)) (pow_le_pow_left₀ (h.nonneg _ _ hτ') hle 2) hq.le
  exact hN.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK.le
    (add_nonneg hD (h.nonneg _ _ hτ'))))
theorem NashFamily.power_bound {a b q K B : ℝ} {Y D : ℕ → ℝ → ℝ} (h : NashFamily a b q K Y D)
    (hq : 0 < q) (hB : 1 < B) (hBq : B ^ q = 2) (hK : 1 ≤ K)
    {t δ : ℝ} (hs : a+δ ≤ t) (ht : t ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ) :
    Y k t ≤ (((4*B*K/δ) ^ (1/q)) * B ^ 2 * Y 0 a) ^ (2^k : ℕ) := by
  have hK' : 0 < K := by linarith
  have hB' : 0 < B := by linarith
  let A := (4*B*K/δ) ^ (1/q)
  have hA : 1 ≤ A := by
    apply Real.one_le_rpow _ (by positivity)
    rw [le_div_iff₀ hδ, one_mul]
    nlinarith [one_le_mul_of_one_le_of_one_le hB.le hK]
  have hA' : 0 < A := by linarith
  have hAq : A ^ q = 4*B*K/δ := by
    unfold A
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  let s (j : ℕ) := t - δ / 2^j
  have hs' (j) : s j ∈ Icc a t := by
    have ha : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hb := div_le_self hδ.le ha
    exact ⟨by unfold s; linarith, sub_le_self _ (by positivity)⟩
  have hstep (j) : s (j+1) - s j = δ / 2^(j+1) := by
    unfold s
    rw [pow_succ]
    field_simp
    ring
  have hsm (j) : s j ∈ Icc a b := ⟨(hs' j).1, (hs' j).2.trans ht⟩
  have hrec (j : ℕ) : Y (j+1) (s (j+1)) ≤ A * B^(j+1) * Y j (s j)^2 := by
    have hj : s j < s (j+1) := by rw [← sub_pos, hstep]; positivity
    have hlen : s (j+1)-s j ≤ 1 := by
      rw [hstep]
      exact (div_le_self hδ.le (one_le_pow₀ (by norm_num))).trans hδ'
    have hb := h.step hq hB hBq hK' (hsm j).1 hj (hsm (j+1)).2 hlen j
    apply (Real.rpow_le_rpow_iff (h.nonneg _ _ (hsm _)) (by positivity) hq).mp
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hj)
    refine hb.trans (le_of_eq ?_)
    rw [hstep, Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow hA'.le (by positivity), hAq, ← Real.rpow_natCast_mul hB'.le,
      mul_comm (↑(j+1):ℝ) q, Real.rpow_mul_natCast hB'.le, hBq]
    field_simp
  have hin (j : ℕ) : A * B^(j+2) * Y j (s j) ≤ (A * B^2 * Y 0 a) ^ (2^j : ℕ) := by
    induction j with
    | zero =>
      rw [pow_zero, pow_one]
      exact mul_le_mul_of_nonneg_left (h.anti 0 (left_mem_Icc.mpr (by linarith))
        (hsm 0) (hsm 0).1) (by positivity)
    | succ j ih =>
      rw [pow_succ (2:ℕ) j, pow_mul]
      refine (mul_le_mul_of_nonneg_left (hrec j) (by positivity : 0 ≤ A * B^(j+1+2))).trans ?_
      apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (by positivity)
        (h.nonneg j (s j) (hsm j))) ih 2)
      exact le_of_eq (by ring)
  have htime : t ∈ Icc a b := ⟨by linarith,ht⟩
  have hm : 1 ≤ A*B^(k+2) := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB.le)
  exact ((h.anti k (hsm k) htime (hs' k).2).trans
    (le_mul_of_one_le_left (h.nonneg _ _ (hsm _)) hm)).trans (hin k)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem ae_bound_of_powers {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hi : ∀ j : ℕ, Integrable (fun x => |f x| ^ (2^j : ℕ)) μ)
    (h : ∀ j : ℕ, (∫ x, |f x| ^ (2^j : ℕ) ∂μ) ≤ L ^ (2^j : ℕ)) :
    ∀ᵐ x ∂μ, |f x| ≤ L := by
  have hlevel (r : ℝ) (hr : L < r) : ∀ᵐ x ∂μ, |f x| < r := by
    have hr' := lt_of_le_of_lt hL hr
    let S := {x | r ≤ |f x|}
    have hn (j : ℕ) : μ.real S ≤ (L/r) ^ (2^j : ℕ) := by
      let n := (2^j : ℕ)
      have hsub : S ⊆ {x | r ^ n ≤ |f x| ^ n} := fun x hx => pow_le_pow_left₀ hr'.le hx n
      have hm := measureReal_mono (μ := μ) hsub (measure_lt_top _ _).ne
      have hb := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => pow_nonneg (abs_nonneg (f x)) n) (hi j) (r^n)
      rw [div_pow, le_div_iff₀ (pow_pos hr' _), mul_comm]
      exact (mul_le_mul_of_nonneg_left hm (pow_pos hr' n).le).trans (hb.trans (h j))
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hL hr'.le) ((div_lt_one hr').mpr hr)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
    have hz : μ.real S = 0 :=
      le_antisymm (ge_of_tendsto ht (Eventually.of_forall hn)) measureReal_nonneg
    have hz' := (measureReal_eq_zero_iff (measure_lt_top μ S).ne).mp hz
    rw [ae_iff]
    simpa only [not_lt] using hz'
  have hg (n : ℕ) := hlevel (L + 1/(n+1:ℝ)) (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hg] with x hx
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add L
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => (hx n).le)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
structure PowerFlow (Ω : Set (E (N+1))) (a b : ℝ) (u : E (N+1) × ℝ → ℝ)
    (Y : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ k, ∀ t ∈ Icc a b, 0 ≤ Y k t
  mass : AntitoneOn (Y 0) (Icc a b)
  trace : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo a b),
    IntegrableOn (fun x => |u (x,t)| ^ (2^k : ℕ)) Ω volume ∧
    Y k t = ∫ x in Ω, |u (x,t)| ^ (2^k : ℕ)
  energy : ∀ k : ℕ, ∃ D : ℝ → ℝ, Dissipates a b (Y (k+1)) D ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ g : E (N+1) → Fin (N+1) → ℝ,
      InGraph Ω (fun x => |u (x,t)| ^ (2^k : ℕ)) g ∧ dirichlet Ω g ≤ D t
theorem PowerFlow.restrict {a b c d : ℝ} {Y : ℕ → ℝ → ℝ} (h : PowerFlow Ω a b u Y)
    (hc : a ≤ c) (hd : d ≤ b) : PowerFlow Ω c d u Y := by
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hc hd
  have hm : volume.restrict (Ioo c d) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono (time_interval_sub hc hd) le_rfl
  refine ⟨fun k t ht => h.nonneg k t (hs ht),h.mass.mono hs,
    fun k => ae_mono hm (h.trace k),?_⟩
  intro k
  obtain ⟨D,hD,hg⟩ := h.energy k
  exact ⟨D,hD.mono hc hd,ae_mono hm hg⟩
theorem power_nash (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a b : ℝ) (u : E (N+1) × ℝ → ℝ) (Y : ℕ → ℝ → ℝ),
      PowerFlow Ω a b u Y → ∃ D, NashFamily a b (2/(N+1:ℝ)) K Y D := by
  obtain ⟨C,hC,hN⟩ := nash hΩ
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro a b u Y h
  choose D hd hg using h.energy
  have hD (k) : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ D k t := by
    filter_upwards [hg k] with t ht
    obtain ⟨g,_,hle⟩ := ht
    exact (dirichlet_nonneg _ _).trans hle
  refine ⟨D,h.nonneg,?_,hD,hd,?_⟩
  · rintro (_|k)
    · exact h.mass
    exact (hd k).antitone (hD k)
  intro k
  filter_upwards [h.trace k, h.trace (k+1), hg k] with t ht ht' htG
  obtain ⟨g,hg',hgd⟩ := htG
  let f (x) := |u (x,t)| ^ (2^k : ℕ)
  have h1 : (∫ x in Ω, |f x|) = Y k t := by
    rw [ht.2]
    simp only [f, abs_pow, abs_abs]
  have h2 : (∫ x in Ω, f x ^ 2) = Y (k+1) t := by
    rw [ht'.2]
    simp only [f, ← pow_mul, pow_succ (2:ℕ) k]
  have hn := hN f g hg'
  rw [h1,h2] at hn
  have hy : 0 ≤ Y k t := h1 ▸ integral_nonneg (fun _ => abs_nonneg _)
  have hy' : 0 ≤ Y (k+1) t := h2 ▸ integral_nonneg (fun _ => sq_nonneg _)
  rw [← Real.rpow_natCast_mul hy, show (↑(2:ℕ):ℝ)*(2/(N+1:ℝ)) = 4/(N+1:ℝ) by push_cast; ring]
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul (le_max_left _ _) (add_le_add_left hgd _)
    (add_nonneg (dirichlet_nonneg _ _) hy') (le_trans hC.le (le_max_left _ _))
theorem positive_time_bound (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (u : E (N+1) × ℝ → ℝ) (Y : ℕ → ℝ → ℝ),
      PowerFlow Ω a b u Y → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᵐ t ∂volume.restrict (Ioo (a+δ) b), ∀ᵐ x ∂volume.restrict Ω,
        |u (x,t)| ≤ C * (1/δ) ^ ((N+1:ℝ)/2) * Y 0 a := by
  obtain ⟨K,hK,hN⟩ := power_nash hΩ
  let q := 2/(N+1:ℝ)
  let B := (2:ℝ) ^ (1/q)
  have hq : 0 < q := by unfold q; positivity
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by positivity)
  have hB' : 0 < B := by linarith
  have hK' : 0 < K := by linarith
  have hBq : B ^ q = 2 := by
    unfold B
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one]
  refine ⟨(4*B*K) ^ (1/q) * B^2,by positivity,?_⟩
  intro a b u Y h δ hδ hδ'
  obtain ⟨D,hD⟩ := hN a b u Y h
  have hs : Ioo (a+δ) b ⊆ Ioo a b := time_interval_sub (by linarith) le_rfl
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono hs le_rfl) (ae_all_iff.mpr h.trace)] with t ht ht'
  have hv := h.nonneg 0 a (left_mem_Icc.mpr (by linarith [ht.1,ht.2]))
  apply ae_bound_of_powers (by positivity) (fun j => (ht' j).1)
  intro k
  rw [← (ht' k).2]
  refine (hD.power_bound hq hB hBq hK ht.1.le ht.2.le hδ hδ' k).trans (le_of_eq ?_)
  have he : 1/q = (N+1:ℝ)/2 := by unfold q; field_simp
  rw [show 4*B*K/δ = (4*B*K)*(1/δ) by ring,
    Real.mul_rpow (by positivity : 0 ≤ 4*B*K) (by positivity), he]
  ring
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem mean_decay {a b B C : ℝ} {Y D : ℝ → ℝ} (hC : 0 < C)
    (hanti : AntitoneOn Y (Icc a b)) (hd : Dissipates a b Y D)
    (h : ∀ᵐ τ ∂volume.restrict (Ioo a b), (max (Y τ - B) 0)^2 ≤ C * D τ)
    {t : ℝ} (ht : a < t) (ht' : t ≤ b) : Y t ≤ B + 4*C/(t-a) := by
  have hδ := sub_pos.mpr ht
  by_cases hB : Y t ≤ B
  · exact hB.trans (le_add_of_nonneg_right (by positivity))
  let Z (s : ℝ) := Y s - B
  have hpos : 0 < Z t := sub_pos.mpr (lt_of_not_ge hB)
  have hmono : AntitoneOn Z (Icc a t) := fun s hs r hr hsr =>
    sub_le_sub_right (hanti (Icc_subset_Icc le_rfl ht' hs)
      (Icc_subset_Icc le_rfl ht' hr) hsr) B
  have hg (x y : ℝ) (hx : a ≤ x) (hxy : x < y) (hy : y ≤ t) :
      (y-x) * Z y ^ (1+(1:ℝ)) ≤ C * Z x := by
    have hY : y ∈ Icc a t := ⟨hx.trans hxy.le,hy⟩
    have hZ : 0 ≤ Z y := hpos.le.trans (hmono hY (right_mem_Icc.mpr ht.le) hy)
    have hl : ∀ᵐ s ∂volume.restrict (Ioo x y), Z y ^ 2 ≤ C * D s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (time_interval_sub hx (hy.trans ht')) le_rfl) h] with s hs h'
      have hys := hmono ⟨hx.trans hs.1.le,hs.2.le.trans hy⟩ hY hs.2.le
      exact (pow_le_pow_left₀ hZ (hys.trans (le_max_left _ _)) 2).trans h'
    have hi := hd.lower hx hxy (hy.trans ht') hC.le hl
    rw [show (1:ℝ)+1=2 by norm_num, Real.rpow_two]
    unfold Z at hZ hl ⊢
    linarith only [hi,mul_nonneg hC.le hZ]
  have h' := backwards_growth ht hC.le (by norm_num : (1:ℝ) < 2)
    zero_lt_one (by norm_num) hpos hmono hg
  rw [Real.rpow_one] at h'
  have : Z t ≤ 4*C/(t-a) := (le_div_iff₀ hδ).mpr (by linarith only [h'])
  unfold Z at this
  linarith only [this]
theorem mass_anchor (hΩ : IsBoundedLipschitzDomain Ω) {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    {f : E (N+1) → ℝ} (hf : IntegrableOn f Ω volume)
    (hM : m ≤ ∫ x in Ω, f x) (hmax : ∀ᵐ x ∂volume.restrict Ω, f x ≤ K) :
    ∃ S : Set (E (N+1)), S ⊆ Ω ∧ m/(2*K) ≤ volume.real S ∧
      ∀ᵐ x ∂volume.restrict S, m / (2 * volume.real Ω) ≤ f x := by
  let μ := volume.restrict Ω
  let c := m / (2*volume.real Ω)
  have hp := volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1
  let v := hf.1.mk f
  let S := Ω ∩ {x | c ≤ v x}
  have hs : S ⊆ Ω := inter_subset_left
  have ho : MeasurableSet S := hΩ.1.measurableSet.inter
    (measurableSet_le measurable_const hf.1.measurable_mk)
  have ha : f =ᵐ[μ] v := hf.1.ae_eq_mk
  refine ⟨S,hs,?_,?_⟩
  · have hc : IntegrableOn (fun _ => c) Ω volume := integrableOn_const hΩ.2.2.1.measure_lt_top.ne
    have hi : IntegrableOn (S.indicator (fun _ => K)) Ω volume :=
      ((show IntegrableOn (fun _ => K) S volume from
        integrableOn_const (hΩ.2.2.1.subset hs).measure_lt_top.ne).integrable_indicator ho).integrableOn
    have hu : (∫ x in Ω, f x) ≤ ∫ x in Ω, c + S.indicator (fun _ => K) x := by
      apply integral_mono_ae hf (hc.add hi)
      filter_upwards [ha,hmax,ae_restrict_mem hΩ.1.measurableSet] with x hx hxK hxΩ
      change f x ≤ c + S.indicator (fun _ => K) x
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        exact hxK.trans (le_add_of_nonneg_left (by unfold c; positivity))
      · rw [indicator_of_notMem hxS, add_zero]
        exact le_of_not_ge (fun hle => hxS ⟨hxΩ,hle.trans hx.le⟩)
    rw [integral_add hc hi, setIntegral_const, setIntegral_indicator ho,
      inter_eq_self_of_subset_right hs, setIntegral_const, smul_eq_mul, smul_eq_mul] at hu
    have he : volume.real Ω * c = m/2 := by unfold c; field_simp
    rw [div_le_iff₀ (by positivity : 0 < 2*K)]
    linarith only [he,hM,hu]
  · filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) ha, ae_restrict_mem ho] with x hx hxS
    rw [hx]
    exact hxS.2
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def logRatio (K : ℝ) (u : E (N+1) × ℝ → ℝ) (p : E (N+1) × ℝ) : ℝ :=
  Real.log (K / u p)
structure LogFlow (Ω : Set (E (N+1))) (a b m K : ℝ) (u : E (N+1) × ℝ → ℝ)
    (Y : ℕ → ℝ → ℝ) : Prop where
  bounds : ∀ᵐ t ∂volume.restrict (Ioo a b), IntegrableOn (fun x => u (x,t)) Ω volume ∧
    m ≤ (∫ x in Ω, u (x,t)) ∧ ∀ᵐ x ∂volume.restrict Ω, 0 < u (x,t) ∧ u (x,t) ≤ K
  powers : PowerFlow Ω a b (logRatio K u) Y
  diss : ∃ D : ℝ → ℝ, Dissipates a b (Y 0) D ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ g : E (N+1) → Fin (N+1) → ℝ,
      InGraph Ω (fun x => logRatio K u (x,t)) g ∧ dirichlet Ω g ≤ D t
theorem log_mean_bound (hΩ : IsBoundedLipschitzDomain Ω)
    {m K : ℝ} (hm : 0 < m) (hK : 0 < K) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ (a b : ℝ) (u : E (N+1) × ℝ → ℝ) (Y : ℕ → ℝ → ℝ),
      LogFlow Ω a b m K u Y → ∀ t : ℝ, a < t → t ≤ b → Y 0 t ≤ B + 4*C/(t-a) := by
  obtain ⟨C,hC,hP⟩ := anchored_poincare hΩ (show 0 < m/(2*K) by positivity)
  let c := m / (2*volume.real Ω)
  let L := |Real.log (K/c)|
  have hp := volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨volume.real Ω*L,C, mul_nonneg hp.le (abs_nonneg _),hC,?_⟩
  intro a b u Y h t ht ht'
  obtain ⟨D,hd,hDG⟩ := h.diss
  refine mean_decay hC h.powers.mass hd ?_ ht ht'
  filter_upwards [h.bounds,h.powers.trace 0,hDG] with τ hτ hY hg
  obtain ⟨g,hg,hg'⟩ := hg
  obtain ⟨S,hs,hS,hl⟩ := mass_anchor hΩ hm hK hτ.1 hτ.2.1 (hτ.2.2.mono (fun _ hx => hx.2))
  let f (x) := logRatio K u (x,τ)
  have hl' : ∀ᵐ x ∂volume.restrict S, f x ≤ L := by
    filter_upwards [hl] with x hx
    have hux : c ≤ u (x,τ) := hx
    have hu := hc.trans_le hux
    exact (Real.log_le_log (div_pos hK hu) (div_le_div_of_nonneg_left hK.le hc hux)).trans
      (le_abs_self _)
  have he : Y 0 τ = ∫ x in Ω, f x := by
    rw [hY.2]
    apply integral_congr_ae
    filter_upwards [hτ.2.2] with x hx
    have hn : 0 ≤ f x := Real.log_nonneg ((one_le_div hx.1).mpr hx.2)
    change |f x| ^ (2^(0:ℕ) : ℕ) = f x
    rw [pow_zero, pow_one, abs_of_nonneg hn]
  rw [he]
  exact (hP f g hg S L hs hS hl').trans (mul_le_mul_of_nonneg_left hg' hC.le)
theorem positive_lower (hΩ : IsBoundedLipschitzDomain Ω)
    {m K δ : ℝ} (hm : 0 < m) (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a b : ℝ) (u : E (N+1) × ℝ → ℝ) (Y : ℕ → ℝ → ℝ),
      LogFlow Ω a b m K u Y → a+δ ≤ b →
      ∀ᵐ t ∂volume.restrict (Ioo (a+2*δ) b), ∀ᵐ x ∂volume.restrict Ω, c ≤ u (x,t) := by
  obtain ⟨B,C,hB,hC,hmean⟩ := log_mean_bound hΩ hm hK
  obtain ⟨P,hP,hup⟩ := positive_time_bound hΩ
  let M := P * (1/δ)^((N+1:ℝ)/2) * (B+4*C/δ)
  refine ⟨K / Real.exp M,div_pos hK (Real.exp_pos _),?_⟩
  intro a b u Y h hab
  have h1 := hmean a b u Y h (a+δ) (by linarith) hab
  rw [add_sub_cancel_left] at h1
  have h2 := hup (a+δ) b _ Y (h.powers.restrict (by linarith) le_rfl) δ hδ hδ'
  rw [show a+δ+δ = a+2*δ by ring] at h2
  have hs : Ioo (a+2*δ) b ⊆ Ioo a b := time_interval_sub (by linarith) le_rfl
  filter_upwards [h2,ae_mono (Measure.restrict_mono hs le_rfl) h.bounds] with t ht ht'
  filter_upwards [ht,ht'.2.2] with x hx hx'
  have hlog : Real.log (K/u (x,t)) ≤ M :=
    (le_abs_self _).trans (hx.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hK hx'.1)] at he
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hx'.1).mp he
end OMA.S_arxiv_2304_04329.Sobolev
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
structure BoundedFlow (Ω : Set (E (N+1))) (T : ℝ) (u₀ : E (N+1) → ℝ)
    (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (A : E (N+1) × ℝ → ℝ) (δ L : ℝ) : Prop where
  bounds : ∀ᵐ p ∂cylinder Ω T, δ ≤ u p ∧ u p ≤ L
  mass : ∀ᵐ t ∂timeMeasure T, (∫ x in Ω, u (x,t)) = ∫ x in Ω, u₀ x
  powers : ∃ Y, Sobolev.PowerFlow Ω 0 T u Y ∧ Y 0 0 = ∫ x in Ω, u₀ x
  logs : ∀ (a m K : ℝ), 0 ≤ a → a < T → 0 < m → 0 < K →
    m ≤ (∫ x in Ω, u₀ x) →
    (∀ᵐ t ∂volume.restrict (Ioo a T), ∀ᵐ x ∂volume.restrict Ω, u (x,t) ≤ K) →
    ∃ Y, Sobolev.LogFlow Ω a T m K u Y
  entropy : ∀ᵐ t ∂timeMeasure T,
    (∫ x in Ω, u (x,t) * Real.log (u (x,t))) ≤ ∫ x in Ω, u₀ x * Real.log (u₀ x)
  diss : (∑ i, ∫ p in spaceTime Ω T, A p / u p * (g p i)^2) ≤
    (∫ x in Ω, u₀ x * Real.log (u₀ x)) + volume.real Ω
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
def lift (s : ℝ) := Real.sqrt (1+s)
def rate (x y a : ℝ) := (1+y)/x * a^2
lemma lift_pos {x : ℝ} (hx : 0 < x) : 0 < lift x := by unfold lift; positivity
lemma lift_sq {x : ℝ} (hx : 0 < x) : lift x^2 = 1+x := Real.sq_sqrt (by positivity)
lemma lift_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 lift x :=
  (contDiffAt_const.add contDiffAt_id).sqrt (by change 1+x ≠ 0;positivity)
lemma lift_deriv {x : ℝ} (hx : 0 < x) : deriv lift x = 1/(2*lift x) := by
  have h : HasDerivAt (fun s : ℝ => 1+s) 1 x := (hasDerivAt_id' x).const_add _
  exact (h.sqrt (by positivity)).deriv
lemma lift_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    2 * (lift y * (deriv lift x * a)) ^ 2 ≤ rate x y a := by
  rw [lift_deriv hx,mul_pow,mul_pow,lift_sq hy,div_pow,one_pow,mul_pow,lift_sq hx,rate]
  field_simp
  nlinarith
lemma joint_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    (lift x * (deriv lift y*b) + lift y * (deriv lift x*a))^2 ≤ rate x y a + rate y x b := by
  have h₁ := lift_cost hx hy a
  have h₂ := lift_cost hy hx b
  nlinarith only [h₁,h₂,sq_nonneg (lift x*(deriv lift y*b)-lift y*(deriv lift x*a))]
lemma lift_l1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |lift x * lift y| ≤ (1+x)+(1+y) := by
  rw [abs_of_pos (mul_pos (lift_pos hx) (lift_pos hy))]
  nlinarith [lift_sq hx,lift_sq hy,sq_nonneg (lift x-lift y)]
lemma joint_drift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    let R := (lift x * lift y)^2
    x^2 ≤ R*x ∧ a^2 ≤ R*rate x y a ∧ ((1+y)*a)^2 ≤ R*rate x y a := by
  dsimp
  rw [mul_pow,lift_sq hx,lift_sq hy]
  have h : ((1+y)*a)^2 ≤ (1+x)*(1+y)*rate x y a := by
    unfold rate
    field_simp
    nlinarith
  refine ⟨?_,le_trans ?_ h,h⟩
  · nlinarith [mul_pos hx hy,mul_pos (sq_pos_of_pos hx) hy]
  · rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_nonneg y])
structure Regularized (Ω : Set (E (N+1))) (a : Bool → Sp N)
    (x : Bool → Field N) (y : Bool → Flow N) (δ L : ℝ) : Prop where
  positive : 0 < δ
  graph : ∀ i, InGraph Ω 1 (x i) (y i)
  law : ∀ i, Neumann Ω 1 (a i) (x i) (diagonalCurrent x y i)
  scalar : ∀ i, BoundedFlow Ω 1 (a i) (x i) (y i) (fun p => 1+x (!i) p) δ L
variable {a : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N} {δ L : ℝ}
def pairRoot (x : Bool → Field N) (i : Bool) (p : ST N) :=
  lift (x i p) * lift (x (!i) p)
def pairGrad (x : Bool → Field N) (y : Bool → Flow N) (i : Bool) (p : ST N) (k : Fin (N+1)) :=
  lift (x i p) * (deriv lift (x (!i) p) * y (!i) p k) +
  lift (x (!i) p) * (deriv lift (x i p) * y i p k)
def diss (x : Bool → Field N) (y : Bool → Flow N) (i : Bool) (k : Fin (N+1)) (p : ST N) :=
  rate (x i p) (x (!i) p) (y i p k)
lemma Regularized.pos (h : Regularized Ω a x y δ L) (i) :
    ∀ᵐ p ∂cylinder Ω 1, 0 < x i p :=
  (h.scalar i).bounds.mono fun _ hp => h.positive.trans_le hp.1
lemma Regularized.graph_root (h : Regularized Ω a x y δ L)
    (hΩ : IsBoundedLipschitzDomain Ω) (i : Bool) :
    InGraph Ω 1 (pairRoot x i) (pairGrad x y i) := by
  have hb (j) : ∀ᵐ p ∂cylinder Ω 1, |lift (x j p)| ≤ Real.sqrt (1+L) := by
    filter_upwards [(h.scalar j).bounds,h.pos j] with p hp hp'
    rw [abs_of_pos (lift_pos hp')]
    exact Real.sqrt_le_sqrt (add_le_add_right hp.2 _)
  have hg (j) := (h.graph j).compOn hΩ.2.2.1 (η := lift) (δ := δ) (L := L)
    (h.scalar j).bounds (fun _ ht => lift_smooth (h.positive.trans_le ht.1))
  exact (hg i).mul (hg (!i)) hΩ.2.2.1 (hb i) (hb (!i))
lemma Regularized.diss_pos (h : Regularized Ω a x y δ L) (i k) :
    ∀ᵐ p ∂cylinder Ω 1, 0 ≤ diss x y i k p := by
  filter_upwards [h.pos i,h.pos (!i)] with p hp hq
  unfold diss rate
  positivity
lemma Regularized.diss_int (h : Regularized Ω a x y δ L) (i k) :
    Integrable (diss x y i k) (cylinder Ω 1) := by
  have hm := (h.graph i).1.aestronglyMeasurable
  have hm' := (h.graph (!i)).1.aestronglyMeasurable
  apply ((h.graph i).2.1 k).integrable_sq.bdd_mul
    (f := fun p => (1+x (!i) p)/x i p) (c := (1+|L|)/δ)
    ((aestronglyMeasurable_const.add hm').div₀ hm)
  filter_upwards [h.pos i,h.pos (!i),(h.scalar i).bounds,(h.scalar (!i)).bounds] with p hp hq hi hj
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (1+x (!i) p)/x i p)]
  exact div_le_div₀ (by positivity) (add_le_add_right (hj.2.trans (le_abs_self L)) _) h.positive hi.1
def mass0 (Ω : Set (E (N+1))) (f : Sp N) := ∫ x in Ω, f x
def cost0 (Ω : Set (E (N+1))) (f : Sp N) := (∫ x in Ω, f x * Real.log (f x)) + volume.real Ω
lemma Regularized.diss_sum (h : Regularized Ω a x y δ L) (i) :
    (∑ k, ∫ p, diss x y i k p ∂cylinder Ω 1) ≤ cost0 Ω (a i) :=
  (h.scalar i).diss
lemma Regularized.diss_bd (h : Regularized Ω a x y δ L) (i k) :
    (∫ p, diss x y i k p ∂cylinder Ω 1) ≤ cost0 Ω (a i) :=
  (Finset.single_le_sum (f := fun k => ∫ p, diss x y i k p ∂cylinder Ω 1)
    (fun k _ => integral_nonneg_of_ae (h.diss_pos i k)) (Finset.mem_univ k)).trans (h.diss_sum i)
theorem Regularized.jointEnergy (h : Regularized Ω a x y δ L) (hΩ : IsBoundedLipschitzDomain Ω) (i) :
    gradCost Ω 1 (pairGrad x y i) ≤ cost0 Ω (a i) + cost0 Ω (a (!i)) := by
  refine le_trans ?_ (add_le_add (h.diss_sum i) (h.diss_sum (!i)))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← integral_add (h.diss_int i k) (h.diss_int (!i) k)]
  apply integral_mono_ae ((h.graph_root hΩ i).2.1 k).integrable_sq
    ((h.diss_int i k).add (h.diss_int (!i) k))
  filter_upwards [h.pos i,h.pos (!i)] with p hp hq
  simp only [pairGrad,Pi.add_apply,diss,Bool.not_not]
  exact joint_cost hp hq _ _
lemma Regularized.rootMass (h : Regularized Ω a x y δ L) (hΩ : IsBoundedLipschitzDomain Ω) (i) :
    ∀ᵐ t ∂timeMeasure 1, (∫ z in Ω, |pairRoot x i (z,t)|) ≤
      (volume.real Ω + mass0 Ω (a i)) + (volume.real Ω + mass0 Ω (a (!i))) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  filter_upwards [ae_slice_right (h.pos i),ae_slice_right (h.pos (!i)),
    (h.scalar i).mass,(h.scalar (!i)).mass,
    scalarSlice_ae (h.graph i).1,scalarSlice_ae (h.graph (!i)).1,
    scalarSlice_ae (h.graph_root hΩ i).1] with t hp hq hm hn hf hg hr
  have hi := (integrable_const (μ := volume.restrict Ω) (1:ℝ)).add (hf.integrable (by norm_num))
  have hj := (integrable_const (μ := volume.restrict Ω) (1:ℝ)).add (hg.integrable (by norm_num))
  refine le_trans (integral_mono_ae (hr.integrable (by norm_num)).abs (hi.add hj) ?_) (le_of_eq ?_)
  · filter_upwards [hp,hq] with z hp' hq'
    exact lift_l1 hp' hq'
  · rw [integral_add' hi hj]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hf.integrable (by norm_num)),
      integral_add (integrable_const _) (hg.integrable (by norm_num)),hm,hn]
    simp [mass0]
lemma Regularized.current_l2 (h : Regularized Ω a x y δ L) (i k) :
    MemLp (fun p => diagonalCurrent x y i p k) 2 (cylinder Ω 1) := by
  have hm := (h.graph (!i)).1.aestronglyMeasurable
  apply memL2_mul (b := fun p => 1+x (!i) p) (aestronglyMeasurable_const.add hm)
    (C := 1+L) _ ((h.graph i).2.1 k)
  filter_upwards [h.pos (!i),(h.scalar (!i)).bounds] with p hp hq
  rw [abs_of_pos (by positivity : 0 < 1+x (!i) p)]
  exact add_le_add_right hq.2 _
lemma neg_entropy {x : ℝ} (hx : 0 < x) : -1 ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne'] at hh
  linarith
lemma ent_bound {x : ℝ} (hx : 0 < x) :
    |x * Real.log x| ≤ x * Real.log x + 2 := by
  exact abs_le.mpr ⟨by linarith [neg_entropy hx],by linarith⟩
lemma Regularized.entropy (h : Regularized Ω a x y δ L) (hΩ : IsBoundedLipschitzDomain Ω) (i) :
    FluxIteration.EntAt Ω (x i) (cost0 Ω (a i) + volume.real Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := δ) (b := L)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  filter_upwards [(h.scalar i).entropy,ae_slice_right (h.scalar i).bounds,
    scalarSlice_ae (h.graph i).1] with t ht hb hm
  have hi : Integrable (fun z => x i (z,t) * Real.log (x i (z,t))) (volume.restrict Ω) :=
    Integrable.of_bound (Real.continuous_mul_log.comp_aestronglyMeasurable hm.1) B
      (hb.mono fun z hz => hB _ hz)
  refine ⟨hi,?_⟩
  have hj := integral_mono_ae hi.abs (hi.add (integrable_const (2:ℝ)))
    (hb.mono fun z hz => ent_bound (h.positive.trans_le hz.1))
  rw [integral_add' hi (integrable_const _),setIntegral_const,smul_eq_mul] at hj
  unfold cost0
  linarith
lemma Regularized.mass_abs (h : Regularized Ω a x y δ L) (i) :
    ∀ᵐ t ∂timeMeasure 1, (∫ z in Ω, |x i (z,t)|) = mass0 Ω (a i) := by
  filter_upwards [(h.scalar i).mass,ae_slice_right (h.pos i)] with t ht hp
  exact (integral_congr_ae (hp.mono fun z hz => abs_of_pos hz)).trans ht
lemma Regularized.mass_all (h : Regularized Ω a x y δ L) (i) :
    (∫ p, x i p ∂cylinder Ω 1) = mass0 Ω (a i) := unit_mass (h.law i)
lemma weighted_nash {t b M C u : ℝ} (ht : 0 < t) (hb : 0 < b) (hb' : b ≤ 1)
    (htb : t ≤ 2*b) (hM : 0 ≤ M) (hC : 0 < C)
    (hu : |u| ≤ C * (1/b)^((N+1:ℝ)/2)*M) :
    |clockWeight N t * u| ≤ 2^(N+1)*C*M := by
  have hr : (1/b)^((N+1:ℝ)/2) ≤ (1/b)^(N+1) := by
    rw [← Real.rpow_natCast, Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hb).mpr hb') (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [clockWeight,abs_mul,abs_of_pos (pow_pos ht _)]
  refine (mul_le_mul (pow_le_pow_left₀ ht.le htb (N+1)) (hu.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) hM))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,div_pow,one_pow]
  field_simp
lemma unslice {I : Set ℝ} {f : Field N} (hf : AEMeasurable f (volume.restrict (Ω ×ˢ I)))
    {b : ℝ} (h : ∀ᵐ t ∂volume.restrict I, ∀ᵐ z ∂volume.restrict Ω, f (z,t) ≤ b) :
    ∀ᵐ p ∂volume.restrict (Ω ×ˢ I), f p ≤ b := by
  let ν := (volume.restrict I).prod (volume.restrict Ω)
  have he : volume.restrict (Ω ×ˢ I) = ν.map Prod.swap := by
    rw [Measure.prod_swap,Measure.prod_restrict]
    rfl
  let F := hf.mk f
  have hm : Measurable F := hf.measurable_mk
  have hj : f =ᵐ[volume.restrict (Ω ×ˢ I)] F := hf.ae_eq_mk
  have hi : ∀ᵐ p ∂ν, f p.swap = F p.swap := by
    rw [he] at hj
    exact ae_of_ae_map measurable_swap.aemeasurable hj
  have hv : ∀ᵐ p ∂ν, F p.swap ≤ b := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (hm.comp measurable_swap) measurable_const)).mpr ?_
    filter_upwards [h,Measure.ae_ae_of_ae_prod hi] with t ht ht'
    filter_upwards [ht,ht'] with z hz hz'
    exact (show F (z,t) = f (z,t) from hz'.symm).trans_le hz
  have hh : ∀ᵐ p ∂volume.restrict (Ω ×ˢ I), F p ≤ b := by
    rw [he]
    exact (ae_map_iff measurable_swap.aemeasurable (measurableSet_le hm measurable_const)).mpr hv
  filter_upwards [hh,hj] with p hp hp'
  rwa [hp']
lemma upper_all (hΩ : IsBoundedLipschitzDomain Ω) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N}
      {δ L : ℝ}, Regularized Ω a x y δ L → ∀ i, mass0 Ω (a i) ≤ M →
        ∀ᵐ p ∂cylinder Ω 1, |weighted (x i) p| ≤ B := by
  obtain ⟨C,hC,h⟩ := Sobolev.positive_time_bound hΩ
  refine ⟨2^(N+1)*C*(M+1),by positivity,?_⟩
  intro a x y δ L hr i hm
  obtain ⟨Y,hY,he⟩ := (hr.scalar i).powers
  have h1 : Y 0 0 ≤ M+1 := he.trans_le (hm.trans (le_add_of_nonneg_right zero_le_one))
  have hu := (weighted_graph hΩ (hr.graph i)).1.aestronglyMeasurable.aemeasurable
  apply unslice (continuous_abs.measurable.comp_aemeasurable hu)
  have hh (q : {q : ℚ // (q:ℝ) ∈ Ioo 0 1}) :
      ∀ᵐ t ∂volume, t ∈ Ioo (q.val:ℝ) 1 → ∀ᵐ z ∂volume.restrict Ω,
        |x i (z,t)| ≤ C * (1/(q.val:ℝ)) ^ ((N+1:ℝ)/2) * Y 0 0 := by
    have ht := h 0 1 _ _ hY q.val q.property.1 q.property.2.le
    rw [zero_add] at ht
    exact (ae_restrict_iff' measurableSet_Ioo).mp ht
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh),ae_restrict_mem measurableSet_Ioo] with t ht h0
  obtain ⟨r,hr',hr''⟩ := exists_rat_btwn (half_lt_self h0.1)
  let q : {q : ℚ // (q:ℝ) ∈ Ioo 0 1} := ⟨r,(half_pos h0.1).trans hr',hr''.trans h0.2⟩
  filter_upwards [ht q ⟨hr'',h0.2⟩] with z hz
  apply weighted_nash (N := N) (b := q.val) h0.1 q.property.1 q.property.2.le
    (by change t ≤ 2*(r:ℝ);linarith) (by positivity) hC
  exact hz.trans (mul_le_mul_of_nonneg_left h1
    (mul_nonneg hC.le (Real.rpow_nonneg (one_div_nonneg.mpr q.property.1.le) _)))
structure ApproxFamily (Ω : Set (E (N+1))) (a : Bool → Sp N) (A : ℕ → Bool → Sp N)
    (X : ℕ → Bool → Field N) (Y : ℕ → Bool → Flow N) (D L : ℕ → ℝ) (M : ℝ) : Prop where
  data : ∀ i, WeakOne (volume.restrict Ω) (fun j => A j i) (a i)
  initial : ∀ j i, MemLp (A j i) 2 (volume.restrict Ω)
  reg : ∀ j, Regularized Ω (A j) (X j) (Y j) (D j) (L j)
  mpos : 0 ≤ M
  mass : ∀ j i, mass0 Ω (A j i) ≤ M
  cost : ∀ j i, cost0 Ω (A j i) ≤ M
variable {A : ℕ → Bool → Sp N} {X : ℕ → Bool → Field N} {Y : ℕ → Bool → Flow N}
    {D H : ℕ → ℝ} {M : ℝ}
theorem ApproxFamily.lower (h : ApproxFamily Ω a A X Y D H M) (hΩ : IsBoundedLipschitzDomain Ω)
    (i) (hm : 0 < (∫ x in Ω, a i x)) : LowerFamily Ω (fun j => X j i) := by
  intro b hb hb'
  let m := (∫ x in Ω, a i x)/2
  have hm' : 0 < m := half_pos hm
  have ht := (h.data i).continuous_test hΩ.2.2.1 hΩ.1.measurableSet (continuous_const (y := (1:ℝ)))
  simp only [mul_one] at ht
  have hh := ht.eventually_const_lt (half_lt_self hm)
  obtain ⟨C,hC,hc⟩ := Sobolev.positive_time_bound hΩ
  have hM := h.mpos
  let K := C * (1/(b/2)) ^ ((N+1:ℝ)/2) * (M+1)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨δ,hd,hδ⟩ := Sobolev.positive_lower hΩ hm' hK
    (show 0 < b/4 by positivity) (by linarith)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hh] with j hj
  have hr := (h.reg j).scalar i
  obtain ⟨Z,hZ,hmZ⟩ := hr.powers
  have hup := hc _ _ _ _ hZ (b/2) (half_pos hb) (by linarith)
  rw [zero_add] at hup
  have h1 : Z 0 0 ≤ M+1 := hmZ.trans_le ((h.mass j i).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨V,hV⟩ := hr.logs (b/2) m K (by positivity) (by linarith) hm' hK hj.le
    (hup.mono fun t hx => hx.mono fun z h' => (le_abs_self _).trans
      (h'.trans (mul_le_mul_of_nonneg_left h1 (by positivity))))
  have hl := hδ _ _ _ _ hV (by linarith)
  rw [show b/2+2*(b/4) = b by ring] at hl
  have hi := ((h.reg j).graph i).1.mono_measure (late_sub hb.le)
  have hz := unslice (f := fun p => -(X j i p)) (b := -δ)
    hi.aestronglyMeasurable.aemeasurable.neg (hl.mono fun t h' => h'.mono fun z h'' => neg_le_neg h'')
  exact hz.mono fun _ h' => neg_le_neg_iff.mp h'
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {a : Bool → Sp N} {A : ℕ → Bool → Sp N}
    {X : ℕ → Bool → Field N} {Y : ℕ → Bool → Flow N} {D H : ℕ → ℝ} {M : ℝ}
lemma ApproxFamily.densityBudget (h : ApproxFamily Ω a A X Y D H M)
    (hΩ : IsBoundedLipschitzDomain Ω) (i : Bool) :
    Budget Ω (fun j => X j i) := by
  have := finite_cylinder hΩ.2.2.1 1
  exact ⟨fun j => ((h.reg j).graph i).1.integrable (by norm_num),
    fun j => ((h.reg j).pos i).mono (fun _ h' => h'.le),
    M,fun j => ((h.reg j).mass_all i).trans_le (h.mass j i)⟩
lemma ApproxFamily.dissBudget (h : ApproxFamily Ω a A X Y D H M) (i k) :
    Budget Ω (fun j => diss (X j) (Y j) i k) :=
  ⟨fun j => (h.reg j).diss_int i k,fun j => (h.reg j).diss_pos i k,
    M,fun j => ((h.reg j).diss_bd i k).trans (h.cost j i)⟩
theorem ApproxFamily.layer (h : ApproxFamily Ω a A X Y D H M)
    (hΩ : IsBoundedLipschitzDomain Ω) (i : Bool) :
    Light (cylinder Ω 1) wt (fun j p => pairRoot (X j) i p ^ 2) :=
  light_square (G := fun j => pairGrad (X j) (Y j) i) hΩ
    (fun j => (h.reg j).graph_root hΩ i)
    (M := (volume.real Ω + M) + (volume.real Ω + M))
    (fun j => ((h.reg j).rootMass hΩ i).mono fun _ ht =>
      ht.trans (add_le_add (add_le_add_right (h.mass j i) _) (add_le_add_right (h.mass j (!i)) _)))
    (B := M+M) (fun j => ((h.reg j).jointEnergy hΩ i).trans (add_le_add (h.cost j i) (h.cost j (!i))))
lemma ApproxFamily.weightedPair (h : ApproxFamily Ω a A X Y D H M)
    (hΩ : IsBoundedLipschitzDomain Ω) (i : Bool) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ᵐ p ∂cylinder Ω 1, wt p^2 * pairRoot (X j) i p ^ 2 ≤ L := by
  obtain ⟨B,hB,hb⟩ := upper_all hΩ h.mpos
  refine ⟨(1+B)*(1+B),by positivity,fun j => ?_⟩
  have hh (k) := hb (h.reg j) k (h.mass j k)
  filter_upwards [hh i,hh (!i),(h.reg j).pos i,(h.reg j).pos (!i),wt_ae hΩ.1.measurableSet]
    with p h1 h2 hp hq hw
  rw [pairRoot,mul_pow,lift_sq hp,lift_sq hq]
  have hx {r : ℝ} (hr : |wt p * r| ≤ B) : wt p * (1+r) ≤ 1+B := by
    rw [mul_add,mul_one]
    exact add_le_add hw.2 ((le_abs_self _).trans hr)
  rw [sq (wt p),mul_mul_mul_comm]
  exact mul_le_mul (hx (r := X j i p) h1) (hx (r := X j (!i) p) h2)
    (mul_nonneg hw.1.le (by positivity)) (by positivity)
lemma ApproxFamily.point (h : ApproxFamily Ω a A X Y D H M) (i k j) :
    ∀ᵐ p ∂cylinder Ω 1,
      let R := pairRoot (X j) i p ^ 2
      (X j i p)^2 ≤ R * X j i p ∧ (Y j i p k)^2 ≤ R * diss (X j) (Y j) i k p ∧
      (diagonalCurrent (X j) (Y j) i p k)^2 ≤ R * diss (X j) (Y j) i k p := by
  filter_upwards [(h.reg j).pos i,(h.reg j).pos (!i)] with p hp hq
  exact joint_drift hp hq (Y j i p k)
theorem ApproxFamily.controls (h : ApproxFamily Ω a A X Y D H M) (hΩ : IsBoundedLipschitzDomain Ω) :
    Family Ω a A X Y (fun j => diagonalCurrent (X j) (Y j)) := by
  refine ⟨h.data,h.initial,fun j => (h.reg j).law,fun j => (h.reg j).graph,
    fun j => (h.reg j).current_l2,?_,?_,?_,?_⟩
  · exact fun i => ⟨M,fun j => ((h.reg j).mass_abs i).mono fun _ ht => ht.trans_le (h.mass j i)⟩
  · intro i
    obtain ⟨_,hL,hb⟩ := h.weightedPair hΩ i
    exact product_control hΩ (h.layer hΩ i) (h.densityBudget hΩ i) hL hb
      (fun j => ((h.reg j).graph i).1) (fun j => (h.point i 0 j).mono fun _ ht => ht.1)
  · intro i k
    obtain ⟨_,hL,hb⟩ := h.weightedPair hΩ i
    exact product_control hΩ (h.layer hΩ i) (h.dissBudget i k) hL hb
      (fun j => ((h.reg j).graph i).2.1 k) (fun j => (h.point i k j).mono fun _ ht => ht.2.1)
  · intro i k
    obtain ⟨_,hL,hb⟩ := h.weightedPair hΩ i
    exact product_control hΩ (h.layer hΩ i) (h.dissBudget i k) hL hb
      (fun j => (h.reg j).current_l2 i k) (fun j => (h.point i k j).mono fun _ ht => ht.2.2)
theorem ApproxFamily.limit (h : ApproxFamily Ω a A X Y D H M) (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ u g, Diagonal Ω a u g := by
  obtain ⟨B,_,hb⟩ := upper_all hΩ h.mpos
  apply diagonal_limit hΩ (h.controls hΩ)
  · exact fun i j => ((h.reg j).pos i).mono fun _ h' => h'.le
  · intro i
    refine ⟨M+volume.real Ω,fun j => ?_⟩
    filter_upwards [(h.reg j).entropy hΩ i] with t ht
    exact ⟨ht.1,ht.2.trans (add_le_add_left (h.cost j i) _)⟩
  · exact fun i => ⟨B,fun j => hb (h.reg j) i (h.mass j i)⟩
  · exact h.lower hΩ
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
def ceiling (n : ℕ) := (n:ℝ)+1
def truncData (n : ℕ) (f : Sp N) (x : E (N+1)) := max (level n) (min (f x) (ceiling n))
lemma ceiling_ge (n : ℕ) : 1 ≤ ceiling n := by unfold ceiling; simp
lemma level_le (n : ℕ) : level n ≤ 1 := one_div_le_one_div_of_le one_pos (ceiling_ge n) |>.trans (by norm_num)
lemma truncData_limits (f : Sp N) (x : E (N+1)) (n : ℕ) :
    level n ≤ truncData n f x ∧ truncData n f x ≤ ceiling n :=
  ⟨le_max_left _ _,max_le ((level_le n).trans (ceiling_ge n)) (min_le_right _ _)⟩
lemma truncData_abs (f : Sp N) (x : E (N+1)) (n : ℕ) : |truncData n f x| ≤ 1+|f x| := by
  rw [abs_of_pos ((level_pos n).trans_le (truncData_limits f x n).1)]
  exact max_le ((level_le n).trans (le_add_of_nonneg_right (abs_nonneg _)))
    ((min_le_left _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
lemma truncData_converges (f : Sp N) (x : E (N+1)) (hf : 0 ≤ f x) :
    Tendsto (fun n => truncData n f x) atTop (𝓝 (f x)) := by
  have hc : Tendsto ceiling atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := level_zero.max (tendsto_const_nhds (x := f x))
  rw [max_eq_right hf] at ht
  apply ht.congr'
  filter_upwards [hc.eventually (eventually_ge_atTop (f x))] with n hn
  rw [truncData,min_eq_left hn]
lemma truncData_ent (f : Sp N) (x : E (N+1)) (n : ℕ) :
    truncData n f x * Real.log (truncData n f x) ≤ |f x * Real.log (f x)| := by
  have hp := (level_pos n).trans_le (truncData_limits f x n).1
  rcases le_or_gt (truncData n f x) 1 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le h)).trans (abs_nonneg _)
  have hh : truncData n f x ≤ f x := by
    have h' : level n < truncData n f x := (level_le _).trans_lt h
    unfold truncData at h' ⊢
    rw [max_eq_right ((lt_max_iff.mp h').resolve_left (lt_irrefl _)).le]
    exact min_le_left _ _
  exact (mul_le_mul hh (Real.log_le_log hp hh) (Real.log_nonneg h.le) (hp.le.trans hh)).trans
    (le_abs_self _)
variable {f : Sp N}
lemma truncData_mem (hΩ : IsBoundedLipschitzDomain Ω) (hf : HasFiniteEntropy Ω f) (n : ℕ) :
    MemLp (truncData n f) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  have hm := hf.2.1.aestronglyMeasurable.aemeasurable
  apply MemLp.of_bound (f := truncData n f) _ (ceiling n)
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos ((level_pos n).trans_le (truncData_limits f x n).1)]
    exact (truncData_limits f x n).2
  · exact (aemeasurable_const.max (hm.min aemeasurable_const)).aestronglyMeasurable
lemma truncData_weak (hΩ : IsBoundedLipschitzDomain Ω) (hf : HasFiniteEntropy Ω f) :
    WeakOne (volume.restrict Ω) (fun n => truncData n f) f := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  refine ⟨fun n => (truncData_mem hΩ hf n).integrable (by norm_num),hf.2.1,?_⟩
  intro a ha B hb hB
  refine tendsto_integral_of_dominated_convergence (fun x => (1+|f x|)*B)
    (fun n => (truncData_mem hΩ hf n).1.mul ha)
    (((integrable_const (1:ℝ)).add hf.2.1.abs).mul_const B) ?_ ?_
  · intro n
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (truncData_abs f x n) hx (abs_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    exact (truncData_converges f x (hf.1 x hx)).mul_const _
def dataSize (Ω : Set (E (N+1))) (f : Sp N) :=
  (∫ x in Ω, |f x|) + (∫ x in Ω, |f x*Real.log (f x)|) + volume.real Ω
lemma dataSize_nn (Ω : Set (E (N+1))) (f : Sp N) : 0 ≤ dataSize Ω f := by
  unfold dataSize; positivity
lemma truncData_mass (hΩ : IsBoundedLipschitzDomain Ω) (hf : HasFiniteEntropy Ω f) (n : ℕ) :
    mass0 Ω (truncData n f) ≤ dataSize Ω f := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  have hi := (truncData_mem hΩ hf n).integrable (by norm_num)
  have hj := integrable_const (μ := volume.restrict Ω) (1:ℝ)
  have he := integral_mono hi (hj.add hf.2.1.abs)
    (show truncData n f ≤ _ from fun x => (le_abs_self _).trans (truncData_abs f x n))
  rw [integral_add' hj hf.2.1.abs,setIntegral_const,smul_eq_mul,mul_one] at he
  unfold dataSize mass0
  linarith [show 0 ≤ ∫ x in Ω, |f x*Real.log (f x)| by positivity]
lemma truncData_cost (hΩ : IsBoundedLipschitzDomain Ω) (hf : HasFiniteEntropy Ω f) (n : ℕ) :
    cost0 Ω (truncData n f) ≤ dataSize Ω f := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := level n) (b := ceiling n)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hi : Integrable (fun x => truncData n f x * Real.log (truncData n f x)) (volume.restrict Ω) :=
    Integrable.of_bound (Real.continuous_mul_log.comp_aestronglyMeasurable (truncData_mem hΩ hf n).1)
      B (Eventually.of_forall fun x => hB _ (truncData_limits f x n))
  have he := integral_mono hi hf.2.2.abs (fun x => truncData_ent f x n)
  exact add_le_add_left (le_add_of_nonneg_of_le (by positivity) he) _
def BoundedTheory (Ω : Set (E (N+1))) :=
  ∀ {u₀ : Sp N} {u A : Field N} {g : Flow N} {δ L Λ : ℝ},
    Neumann Ω 1 u₀ u (fun p k => A p * g p k) →
    MemLp u₀ 2 (volume.restrict Ω) → 0 < δ → (∀ᵐ z ∂volume.restrict Ω, δ ≤ u₀ z ∧ u₀ z ≤ L) →
    InGraph Ω 1 u g → Elliptic (cylinder Ω 1) A 1 Λ → BoundedFlow Ω 1 u₀ u g A δ L
theorem regularized_existence (hΩ : IsBoundedLipschitzDomain Ω) (hb : BoundedTheory Ω)
    {a : Bool → Sp N} (ha : ∀ i, MemLp (a i) 2 (volume.restrict Ω))
    {δ L : ℝ} (hd : 0 < δ) (hL : 0 ≤ L)
    (he : ∀ i, ∀ᵐ z ∂volume.restrict Ω, δ ≤ a i z ∧ a i z ≤ L) :
    ∃ x y, Regularized Ω a x y δ L := by
  obtain ⟨x,y,hxy⟩ := clipped_existence hΩ one_pos ha hL
  have hm (i) := (hxy i).1.1.aestronglyMeasurable
  have h1 (i) : Elliptic (cylinder Ω 1) (fun p => clipped L (x (!i) p)) 1 (1+L) :=
    ⟨(show Continuous (clipped L) by unfold clipped;fun_prop).comp_aestronglyMeasurable
      (hm (!i)),one_pos,Eventually.of_forall fun _ => clipped_bound hL _⟩
  have hc (i) := hb (hxy i).2 (ha i) hd (he i) (hxy i).1 (h1 i)
  have he' (i) : (fun p => clipped L (x (!i) p)) =ᵐ[cylinder Ω 1] fun p => 1+x (!i) p :=
    (hc (!i)).bounds.mono fun _ hp => clipped_eq ⟨hd.le.trans hp.1,hp.2⟩
  have h2 (i) : Elliptic (cylinder Ω 1) (fun p => 1+x (!i) p) 1 (1+L) := by
    refine ⟨aestronglyMeasurable_const.add (hm (!i)),one_pos,?_⟩
    filter_upwards [(h1 i).bounds,he' i] with p hp hp'
    rwa [← hp']
  have h3 (i) : Neumann Ω 1 (a i) (x i) (diagonalCurrent x y i) := by
    apply Neumann_ae (hxy i).2
    filter_upwards [he' i] with p hp
    funext k
    exact congrArg (· * y i p k) hp
  exact ⟨x,y,hd,fun i => (hxy i).1,h3,fun i => hb (A := fun p => 1+x (!i) p)
    (g := y i) (h3 i) (ha i) hd (he i) (hxy i).1 (h2 i)⟩
theorem diagonal_existence (hΩ : IsBoundedLipschitzDomain Ω) (hb : BoundedTheory Ω)
    {a : Bool → Sp N} (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    ∃ u g, Diagonal Ω a u g := by
  let A (j) (i) := truncData j (a i)
  have hm (j i) := truncData_mem hΩ (ha i) j
  have hreg (j) := regularized_existence (a := A j) hΩ hb (hm j) (level_pos j)
    (zero_le_one.trans (ceiling_ge j)) (fun i => Eventually.of_forall fun z => truncData_limits _ z _)
  choose X Y hxy using hreg
  let M := dataSize Ω (a false) + dataSize Ω (a true)
  have hM (i) : dataSize Ω (a i) ≤ M := by
    cases i
    · exact le_add_of_nonneg_right (dataSize_nn _ _)
    · exact le_add_of_nonneg_left (dataSize_nn _ _)
  have H : ApproxFamily Ω a A X Y level ceiling M :=
    ⟨fun i => truncData_weak hΩ (ha i),hm,hxy,
      (dataSize_nn Ω (a false)).trans (hM false),
      fun j i => (truncData_mass hΩ (ha i) j).trans (hM i),
      fun j i => (truncData_cost hΩ (ha i) j).trans (hM i)⟩
  exact H.limit hΩ
lemma finite_scaled {c : ℝ} (hc : 0 < c) (hf : HasFiniteEntropy Ω f) :
    HasFiniteEntropy Ω (fun z => c*f z) := by
  refine ⟨fun z hz => mul_nonneg hc.le (hf.1 z hz),hf.2.1.const_mul c,?_⟩
  apply ((hf.2.2.const_mul c).add (hf.2.1.const_mul (c * Real.log c))).congr
  filter_upwards with z
  simp only [Pi.add_apply]
  by_cases hz : f z = 0
  · simp [hz]
  · rw [Real.log_mul hc.ne' hz]
    ring
def scaled (Ω : Set (E (N+1))) (f : Sp N) (z : E (N+1)) := volume.real Ω * f z
lemma scaled_exists (hΩ : IsBoundedLipschitzDomain Ω) (hb : BoundedTheory Ω)
    {a : Bool → Sp N} (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    ∃ u g, Diagonal Ω (fun i => scaled Ω (a i)) u g :=
  diagonal_existence hΩ hb (fun i =>
    finite_scaled (Sobolev.volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1) (ha i))
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section
namespace FluxIteration
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {N : ℕ} {Ω : Set (E (N+1))} {a b : E (N+1) → ℝ}
structure Profile (N : ℕ) where
  r : Z N → ℝ
  m : Z N → ℝ
  gr : Vec N
  gm : Vec N
  q : Z N → E (N+1)
def Profile.s (p : Profile N) (z : Z N) := p.r z + p.m z
def extraWeight (s : ℝ) := 1 + 1/s
end FluxIteration
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open FluxIteration
variable {a b : Sp N} {u v : Field N} {g h F : Flow N}
variable {A : Bool → Sp N} {x X : Bool → Field N} {y Y : Bool → Flow N}
def diagonalProfile (x : Bool → Field N) (y : Bool → Flow N) : Profile N :=
  ⟨x false,x true,y false,y true,
    fun p => WithLp.toLp 2 (fun k => 2*(x true p*y false p k - x false p*y true p k))⟩
lemma Diagonal.qint (H : Diagonal Ω A x y) :
    Integrable (diagonalProfile x y).q (cyl Ω) := by
  apply integrable_piLp_iff.mpr
  exact fun k => ((H.integrable_product false k).sub (H.integrable_product true k)).const_mul 2
lemma frac_integral {f : Field N}
    (hu : Integrable u (cyl Ω)) (hv : Integrable v (cyl Ω)) (hf : Integrable f (cyl Ω))
    (hp : ∀ᵐ p ∂cyl Ω, 0 ≤ u p ∧ u p ≤ v p) :
    Integrable (fun p => (u p / v p)*f p) (cyl Ω) := by
  apply hf.bdd_mul (c := 1) (hu.aemeasurable.div hv.aemeasurable).aestronglyMeasurable
  filter_upwards [hp] with p hp
  rw [Pi.div_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp.1 (hp.1.trans hp.2))]
  rcases eq_or_lt_of_le (hp.1.trans hp.2) with h|h
  · simp [← h]
  · exact (div_le_one h).mpr hp.2
theorem diagonal_weighted (H : Diagonal Ω A x y) :
    Integrable (fun p => extraWeight ((diagonalProfile x y).s p)*‖(diagonalProfile x y).q p‖)
      (cyl Ω) := by
  let r := diagonalProfile x y
  have h₀ : ∀ᵐ p ∂cyl Ω, 0 ≤ x false p ∧ x false p ≤ r.s p := by
    filter_upwards [H.pos false,H.pos true] with p hp hq
    exact ⟨hp,le_add_of_nonneg_right hq⟩
  have h₁ : ∀ᵐ p ∂cyl Ω, 0 ≤ x true p ∧ x true p ≤ r.s p := by
    filter_upwards [H.pos false,H.pos true] with p hp hq
    exact ⟨hq,le_add_of_nonneg_left hp⟩
  have hs : Integrable r.s (cyl Ω) := (H.weak false).1.add (H.weak true).1
  have hi : Integrable (fun p => (r.s p)⁻¹ • r.q p) (cyl Ω) := by
    apply integrable_piLp_iff.mpr
    intro k
    have a₀ := frac_integral (H.weak false).1 hs ((H.weak true).2.1 k) h₀
    have a₁ := frac_integral (H.weak true).1 hs ((H.weak false).2.1 k) h₁
    apply ((a₁.sub a₀).const_mul 2).congr
    filter_upwards with p
    change 2*(x true p/r.s p*y false p k - x false p/r.s p*y true p k) =
      (r.s p)⁻¹ * (2*(x true p*y false p k - x false p*y true p k))
    simp only [div_eq_mul_inv]
    ring
  apply (H.qint.norm.add hi.norm).congr
  filter_upwards [h₀] with p hp
  change ‖r.q p‖ + ‖(r.s p)⁻¹ • r.q p‖ = extraWeight (r.s p) * ‖r.q p‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp.1.trans hp.2))]
  simp [extraWeight,add_mul]
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section BackwardQuotients
def bStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def bDiff (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := (f t - f (t-bStep n)) / bStep n
lemma bStep_pos (n : ℕ) : 0 < bStep n := by unfold bStep; positivity
lemma bStep_zero : Tendsto bStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma bDiff_tendsto {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    Tendsto (fun n => bDiff f n t) atTop (𝓝 d) := by
  have hh : Tendsto (fun n => -bStep n) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using bStep_zero.neg, Eventually.of_forall
      fun n => neg_ne_zero.mpr (bStep_pos n).ne'⟩
  apply (hf.tendsto_slope_zero.comp hh).congr
  intro n
  simp [bDiff, div_eq_mul_inv,sub_eq_add_neg]
  ring
lemma bDiff_continuous {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (bDiff f n) := (hf.sub (hf.comp (continuous_id.sub continuous_const))).div_const _
lemma bDiff_integral {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hab : a ≤ b) :
    Tendsto (fun n => ∫ t in Ioo a b, bDiff f n t) atTop (𝓝 (f b - f a)) := by
  let g := fun t => ∫ x in (0:ℝ)..t, f x
  have d (t : ℝ) : HasDerivAt g (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  apply ((bDiff_tendsto (d b)).sub (bDiff_tendsto (d a))).congr
  intro n
  have hc : Continuous (fun t => f (t-bStep n)) := hf.comp (continuous_id.sub continuous_const)
  simp only [bDiff]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_div, intervalIntegral.integral_sub (hf.intervalIntegrable a b)
      (hc.intervalIntegrable a b),
    intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 b)
      (hf.intervalIntegrable 0 a),
    ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (b-bStep n))
      (hf.intervalIntegrable 0 (a-bStep n))]
  unfold g
  ring
lemma integral_reverse_fatou_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d W : α → ℝ} {f : ℕ → α → ℝ} {r : ℝ}
    (hd : Integrable d μ) (hw : Integrable W μ) (hf : ∀ n, Integrable (f n) μ)
    (hl : Tendsto (fun n => ∫ t, f n t ∂μ) atTop (𝓝 r))
    (h : ∀ᵐ t ∂μ, (∀ n, f n t ≤ W t) ∧
      ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (d t)) ∧ ∀ᶠ n in atTop, f n t ≤ g n) :
    r ≤ ∫ t, d t ∂μ := by
  let F := fun n t => max (f n t) (d t)
  have hF (n) : Integrable (F n) μ := (hf n).sup hd
  have ht : Tendsto (fun n => ∫ t, F n t ∂μ) atTop (𝓝 (∫ t, d t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖W t‖ + ‖d t‖)
      (fun n => (hF n).aestronglyMeasurable) (hw.norm.add hd.norm)
    · intro n
      filter_upwards [h] with t h
      simp only [Real.norm_eq_abs, F, abs_le]
      exact ⟨(by linarith [neg_abs_le (d t), abs_nonneg (W t)] :
        -(|W t| + |d t|) ≤ d t).trans (le_max_right _ _),
        max_le ((h.1 n).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · filter_upwards [h] with t h'
      obtain ⟨g,hg,hfg⟩ := h'.2
      have lim : Tendsto (fun n => max (g n) (d t)) atTop (𝓝 (d t)) := by
        simpa only [max_self] using hg.max (tendsto_const_nhds (x := d t))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
        (Eventually.of_forall fun n => le_max_right _ _)
        (hfg.mono fun n hn => max_le_max hn le_rfl)
  exact le_of_tendsto_of_tendsto hl ht (Eventually.of_forall fun n =>
    integral_mono (hf n) (hF n) (fun _ => le_max_left _ _))
theorem integral_tangent_le {f d W : ℝ → ℝ} {a b T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hd : Integrable d (timeMeasure T))
    (hw : Integrable W (timeMeasure T)) (hw₀ : ∀ t, 0 ≤ W t)
    (h : ∀ᵐ t ∂timeMeasure T, ∃ g : ℝ → ℝ, HasDerivAt g (d t) t ∧
      ∀ s ∈ Icc 0 t, f t - f s ≤ g t - g s ∧ g t - g s ≤ (t-s) * W t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    f b - f a ≤ ∫ t in Ioo a b, d t := by
  have hT := ha.trans (hab.trans hb)
  let e := fun t => f (max 0 (min t T))
  have hc : Continuous e := hf.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun _ => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : e t = f t := by
    simp only [e, min_eq_left ht.2,max_eq_right ht.1]
  rw [← he a ⟨ha,hab.trans hb⟩, ← he b ⟨ha.trans hab,hb⟩]
  have hm : (volume.restrict (Ioo a b) : Measure ℝ) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  apply integral_reverse_fatou_bound (hd.mono_measure hm) (hw.mono_measure hm)
    (fun n => (bDiff_continuous hc n).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (bDiff_integral hc hab)
  filter_upwards [h.filter_mono (ae_mono hm), ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := a) (b := b))] with t ht ht'
  have ht₀ := ha.trans_lt ht'.1
  have htT := ht'.2.le.trans hb
  obtain ⟨g,hg,hl⟩ := ht
  have he' (n) : e (t-bStep n) = f (max 0 (t-bStep n)) := by
    exact congrArg (fun r => f (max 0 r))
      (min_eq_left ((sub_le_self _ (bStep_pos n).le).trans htT))
  constructor
  · intro n
    rw [bDiff,div_le_iff₀ (bStep_pos n),he t ⟨ht₀.le,htT⟩,he']
    have hs : max 0 (t-bStep n) ∈ Icc 0 t := ⟨le_max_left _ _,
      max_le ht₀.le (sub_le_self _ (bStep_pos n).le)⟩
    exact (hl _ hs).1.trans ((hl _ hs).2.trans (by
      rw [mul_comm (W t)]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_right (0:ℝ) (t - bStep n)]) (hw₀ t)))
  refine ⟨fun n => bDiff g n t, bDiff_tendsto hg,?_⟩
  filter_upwards [bStep_zero.eventually (gt_mem_nhds ht₀)] with n hn
  have hs : 0 ≤ t-bStep n := sub_nonneg.mpr hn.le
  rw [bDiff,bDiff,he t ⟨ht₀.le,htT⟩,he',max_eq_right hs]
  exact div_le_div_of_nonneg_right (hl _ ⟨hs,sub_le_self _ (bStep_pos n).le⟩).1
    (bStep_pos n).le
end BackwardQuotients
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {T a b s t : ℝ}
lemma timeSet_mono (ha : 0 ≤ a) (hb : b ≤ T) :
    (volume.restrict (Ioo a b) : Measure ℝ) ≤ timeMeasure T :=
  Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
lemma timeIntegral_diff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} (hf : Integrable f (timeMeasure T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in (0:ℝ)..b, f s) - (∫ s in (0:ℝ)..a, f s) = ∫ s in Ioo a b, f s := by
  rw [intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ha.trans hab)).mpr
      (hf.mono_measure (timeMeasure_le hb)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
      (hf.mono_measure (timeMeasure_le (hab.trans hb)))),
    intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
lemma timeIntegral_ac {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} (hf : Integrable f (timeMeasure T)) (hT : 0 ≤ T) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, f s) (Icc 0 T) :=
  (ac_primitive ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hf)).continuousOn.mono
    Icc_subset_uIcc
lemma integral_flux_young {F : ℝ → Y} (hF : MemLp F 2 (timeMeasure T))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    -2 * ⟪(∫ r in (0:ℝ)..t, F r) - (∫ r in (0:ℝ)..s, F r),y⟫ -
      ((∫ r in (0:ℝ)..t, ‖F r‖ ^ 2) - ∫ r in (0:ℝ)..s, ‖F r‖ ^ 2) ≤ (t-s) * ‖y‖ ^ 2 := by
  have hm := timeSet_mono hs ht
  have hF₁ := hF.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr (hF₁.mono_measure hm)
  have h₁ : IntegrableOn (fun r => ⟪F r,y⟫) (Ioo s t) :=
    (l2_inner_integrable hF (memLp_const y)).mono_measure hm
  have h₂ := time_norm_sq_integrable hF
  have h₃ : (∫ r in Ioo s t, -2 * ⟪F r,y⟫ - ‖F r‖ ^ 2) ≤ ∫ _ in Ioo s t, ‖y‖ ^ 2 := by
    refine integral_mono ((h₁.const_mul (-2)).sub (h₂.mono_measure hm)) (integrable_const _) ?_
    intro r
    have h := sq_nonneg ‖F r + y‖
    rw [norm_add_sq_real] at h
    change -2 * ⟪F r,y⟫ - ‖F r‖ ^ 2 ≤ ‖y‖ ^ 2
    linarith
  rw [integral_sub (h₁.const_mul (-2)) (h₂.mono_measure hm),integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
    ← interval_inner_left hi, setIntegral_const, Real.volume_real_Ioo_of_le hst,
    smul_eq_mul] at h₃
  rw [timeIntegral_diff h₂ hs hst ht, timeIntegral_diff hF₁ hs hst ht,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst]
  exact h₃
theorem convex_chain_ineq {F Z : ℝ → Y} {B : ℝ → ℝ}
    (hF : MemLp F 2 (timeMeasure T)) (hZ : MemLp Z 2 (timeMeasure T))
    (hB : ContinuousOn B (Icc 0 T))
    (h : ∀ᵐ t ∂timeMeasure T, ∀ s ∈ Icc 0 t, B t - B s ≤
      -⟪(∫ r in (0:ℝ)..t, F r) - (∫ r in (0:ℝ)..s, F r),Z t⟫)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    B b + (∫ t in Ioo a b, ⟪F t,Z t⟫) ≤ B a := by
  have hT := ha.trans (hab.trans hb)
  let P := fun t => ∫ r in (0:ℝ)..t, F r
  let J := fun t => ∫ r in (0:ℝ)..t, ‖F r‖ ^ 2
  have hP := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
    (hF.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞)))
  have hJ := time_norm_sq_integrable hF
  have hI := l2_inner_integrable hF hZ
  have hc : ContinuousOn (fun t => 2 * B t - J t) (Icc 0 T) :=
    (continuousOn_const.mul hB).sub (timeIntegral_ac hJ hT)
  have hd : Integrable (fun t => -2 * ⟪F t,Z t⟫ - ‖F t‖ ^ 2) (timeMeasure T) :=
    (hI.const_mul (-2)).sub hJ
  have hh : ∀ᵐ t ∂timeMeasure T,
      ∃ g : ℝ → ℝ, HasDerivAt g (-2 * ⟪F t,Z t⟫ - ‖F t‖ ^ 2) t ∧ ∀ s ∈ Icc 0 t,
        (2 * B t - J t) - (2 * B s - J s) ≤ g t - g s ∧
        g t - g s ≤ (t-s) * ‖Z t‖ ^ 2 := by
    filter_upwards [h,ae_time_primitive hP,
      ae_time_primitive ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hJ),
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T))]
      with t ht hdP hdJ ht'
    refine ⟨fun r => -2 * ⟪P r,Z t⟫ - J r,?_,?_⟩
    · have hu : HasDerivAt (fun r => ⟪P r,Z t⟫) ⟪F t,Z t⟫ t := by
        simpa only [inner_zero_right,zero_add] using hdP.inner ℝ (hasDerivAt_const t (Z t))
      exact (hu.const_mul _).sub hdJ
    intro s hs
    have h₁ : B t - B s ≤ -⟪P t - P s,Z t⟫ := ht s hs
    have h₂ : -2 * ⟪P t-P s,Z t⟫ - (J t-J s) ≤ (t-s) * ‖Z t‖ ^ 2 :=
      integral_flux_young hF hs.1 hs.2 ht'.2.le (Z t)
    rw [inner_sub_left] at h₁ h₂
    constructor <;> linarith
  have he := integral_tangent_le hc hd (time_norm_sq_integrable hZ) (fun _ => sq_nonneg _)
    hh ha hab hb
  have hm := timeSet_mono ha hb
  rw [integral_sub ((hI.mono_measure hm).const_mul (-2)) (hJ.mono_measure hm),
    integral_const_mul, ← timeIntegral_diff hJ ha hab hb] at he
  unfold J at he
  linarith
namespace EnergyGraph.Evolution
variable {G : EnergyGraph V H Y} {x : H} {v : ℝ → V} {F : ℝ → Y} {U : ℝ → H}
    (h : G.Evolution T x v F)
include h
lemma trace_weak (hU : ContinuousOn U (Icc 0 T))
    (hae : U =ᵐ[timeMeasure T] (fun t => G.j (v t))) (ht : t ∈ Icc 0 T) :
    (G.j†) (U t) = (G.j†) x - (G.k†) (∫ r in (0:ℝ)..t, F r) := by
  have e : (fun t => (G.j†) (U t)) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => (G.j†) x - (G.k†) (∫ r in (0:ℝ)..t, F r)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hae,h.weak] with t ht ht'
    exact (congrArg (G.j†) ht).trans ht'.symm
  exact Measure.eqOn_Icc_of_ae_eq volume h.pos.ne e
    ((G.j†).continuous.comp_continuousOn hU)
    (continuousOn_const.sub ((G.k†).continuous.comp_continuousOn
      (timeIntegral_ac (h.flux.integrable (by norm_num)) h.pos.le))) ht
lemma trace_increment (hU : ContinuousOn U (Icc 0 T))
    (hae : U =ᵐ[timeMeasure T] (fun t => G.j (v t))) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : V) :
    ⟪U t - U s,G.j z⟫ =
      -⟪(∫ r in (0:ℝ)..t, F r) - (∫ r in (0:ℝ)..s, F r),G.k z⟫ := by
  rw [← adjoint_inner_left, map_sub, h.trace_weak hU hae ht, h.trace_weak hU hae hs,
    sub_sub_sub_cancel_left, inner_sub_left, adjoint_inner_left, adjoint_inner_left,
    inner_sub_left, neg_sub]
theorem chain_le {Z : ℝ → Y} {B : ℝ → ℝ}
    (hU : ContinuousOn U (Icc 0 T)) (hae : U =ᵐ[timeMeasure T] (fun t => G.j (v t)))
    (hZ : MemLp Z 2 (timeMeasure T)) (hB : ContinuousOn B (Icc 0 T))
    (htan : ∀ᵐ t ∂timeMeasure T, ∃ z : V, G.k z = Z t ∧
      ∀ s ∈ Icc 0 T, B t - B s ≤ ⟪U t-U s,G.j z⟫)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    B b + (∫ t in Ioo a b, ⟪F t,Z t⟫) ≤ B a := by
  apply convex_chain_ineq h.flux hZ hB _ ha hab hb
  filter_upwards [htan,ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
  obtain ⟨z,hz,hzt⟩ := ht
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht'.2.le⟩
  rw [← hz,← h.trace_increment hU hae hs' (Ioo_subset_Icc_self ht') z]
  exact hzt s hs'
end EnergyGraph.Evolution
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {f f' : E (N+1) → ℝ} {d d' : E (N+1) → Fin (N+1) → ℝ}
    {l r : ℝ}
lemma spatial_congr (h : Sobolev.InGraph Ω f d) (he : f =ᵐ[volume.restrict Ω] f')
    (hd : ∀ i, ∀ᵐ x ∂volume.restrict Ω, d x i = d' x i) :
    Sobolev.InGraph Ω f' d' := by
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := h
  refine ⟨hu.ae_eq he,fun i => (hg i).ae_eq (hd i),φ,hφ,?_,?_⟩
  · apply hs.congr
    intro j
    exact integral_congr_ae (he.mono (fun p hp => by simp only [hp]))
  intro i
  apply (hs' i).congr
  intro j
  exact integral_congr_ae ((hd i).mono (fun p hp => by simp only [hp]))
lemma spatial_compOn (hΩ : Bornology.IsBounded Ω) (h : Sobolev.InGraph Ω f d)
    (hb : ∀ᵐ x ∂volume.restrict Ω, f x ∈ Icc l r)
    {η D : ℝ → ℝ} (hη : ∀ t ∈ Icc l r, HasDerivAt η (D t) t)
    (hD : ContinuousOn D (Icc l r)) :
    Sobolev.InGraph Ω (fun x => η (f x)) (fun x i => D (f x) * d x i) := by
  obtain ⟨F,C,hF,hC,he⟩ := c1_extend hη hD
  exact spatial_congr (h.comp hΩ hF hC) (hb.mono fun x hx => (he _ hx).1)
    (fun i => hb.mono fun x hx => congrArg (· * d x i) (he _ hx).2)
lemma spatial_limit (hΩ : Bornology.IsBounded Ω)
    {F : ℕ → E (N+1) → ℝ} {D : ℕ → E (N+1) → Fin (N+1) → ℝ}
    (h : ∀ n, Sobolev.InGraph Ω (F n) (D n))
    (hf : MemLp f 2 (volume.restrict Ω)) (hd : ∀ i, MemLp (fun x => d x i) 2 (volume.restrict Ω))
    (hl : Tendsto (fun n => ∫ x in Ω, (F n x - f x)^2) atTop (𝓝 0))
    (hl' : ∀ i, Tendsto (fun n => ∫ x in Ω, (D n x i - d x i)^2) atTop (𝓝 0)) :
    Sobolev.InGraph Ω f d := by
  have h₁ := (asL2_tendsto_iff F (fun n => (h n).1) hf).mpr hl
  have h₂ (i : Fin (N+1)) := (asL2_tendsto_iff (fun n x => D n x i)
    (fun n => (h n).2.1 i) (hd i)).mpr (hl' i)
  have h₃ : Tendsto
      (fun n => WithLp.toLp 2 (fun i => asL2 (volume.restrict Ω) (fun x => D n x i))) atTop
      (𝓝 (WithLp.toLp 2 (fun i => asL2 (volume.restrict Ω) (fun x => d x i)))) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h₂)
  have h₄ := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₃)
  have hw : Tendsto (fun n => stateData Ω (F n) (D n)) atTop (𝓝 (stateData Ω f d)) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₄)
  have hs : stateData Ω f d ∈ stateGraph hΩ :=
    (smoothStates hΩ).isClosed_topologicalClosure.mem_of_tendsto hw
      (Eventually.of_forall fun n => state_of_inGraph hΩ (h n))
  obtain ⟨φ,hφ,hm⟩ := state_approx (hΩ := hΩ) ⟨_,hs⟩
  refine ⟨hf,hd,φ,hφ,?_⟩
  exact jet_limit (F := φ) (V := fun n => Sobolev.grad (φ n))
    (fun n => memL2_continuous hΩ (hφ n).continuous) (fun n => grad_memL2 hΩ (hφ n))
    hf hd (((WithLp.continuous_snd 2 _ _).tendsto _).comp hm)
def posSlope (x : ℝ) : ℝ := if 0 < x then 1 else 0
lemma posSlope_measurable : Measurable posSlope :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
lemma posSlope_bound (x : ℝ) : |posSlope x| ≤ 1 := by
  unfold posSlope
  split <;> simp
def posSmooth (n : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (n*x) * x
lemma posSmooth_c1 (n : ℕ) : ContDiff ℝ 1 (posSmooth n) :=
  (Sobolev.transition_smooth.comp (contDiff_const.mul contDiff_id)).mul contDiff_id
lemma posSmooth_deriv (n : ℕ) (t : ℝ) :
    deriv (posSmooth n) t = deriv Real.smoothTransition (n*t) * (n*t) +
      Real.smoothTransition (n*t) := by
  have hd := ((Sobolev.transition_smooth.differentiable one_ne_zero _).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul (n:ℝ))).mul (hasDerivAt_id' t)
  simpa only [Function.comp_apply,one_mul,mul_one,mul_assoc] using! hd.deriv
lemma transition_d_left {t : ℝ} (h : t < 0) : deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds h] with x hx
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
  rw [he.deriv_eq,deriv_const]
lemma transition_d_right {t : ℝ} (h : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds h] with x hx
    exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
  rw [he.deriv_eq,deriv_const]
lemma posSmooth_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n t, |deriv (posSmooth n) t| ≤ C := by
  obtain ⟨A,hA,h⟩ := Sobolev.transition_bound
  refine ⟨A + 1,by linarith,fun n t => ?_⟩
  rw [posSmooth_deriv]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
                         exact Real.smoothTransition.le_one _)
  generalize (n:ℝ)*t = r
  rcases lt_or_ge r 0 with hn|hn
  · rw [transition_d_left hn,zero_mul,abs_zero]
    exact hA.le
  rcases lt_or_ge 1 r with hp|hp
  · rw [transition_d_right hp,zero_mul,abs_zero]
    exact hA.le
  rw [abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (h r)
lemma posSmooth_limit (t : ℝ) :
    Tendsto (fun n => posSmooth n t) atTop (𝓝 (max t 0)) ∧
    Tendsto (fun n => deriv (posSmooth n) t) atTop (𝓝 (posSlope t)) := by
  suffices hh : ∀ᶠ n in atTop, posSmooth n t = max t 0 ∧
      deriv (posSmooth n) t = posSlope t from
    ⟨tendsto_const_nhds.congr' (hh.mono fun _ h => h.1.symm),
      tendsto_const_nhds.congr' (hh.mono fun _ h => h.2.symm)⟩
  rcases lt_or_ge 0 t with ht|ht
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually
      (eventually_gt_atTop 1)] with n hn
    simp only [posSmooth_deriv,posSlope,if_pos ht,max_eq_left ht.le,
      transition_d_right hn,Real.smoothTransition.one_of_one_le hn.le,
      zero_mul,zero_add]
    simp only [posSmooth,Real.smoothTransition.one_of_one_le hn.le,one_mul,true_and]
  refine Eventually.of_forall fun n => ?_
  have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht
  rw [posSmooth_deriv, posSlope, if_neg ht.not_gt, max_eq_right ht]
  unfold posSmooth
  rw [Real.smoothTransition.zero_of_nonpos hn,zero_mul,add_zero]
  rcases hn.eq_or_lt with h|h
  · simp [h]
  simp [transition_d_left h]
lemma spatial_positive (hΩ : Bornology.IsBounded Ω) (h : Sobolev.InGraph Ω f d) :
    Sobolev.InGraph Ω (fun x => max (f x) 0) (fun x i => posSlope (f x) * d x i) := by
  obtain ⟨C,hC,hder⟩ := posSmooth_bound
  have hp : AEStronglyMeasurable (fun x => posSlope (f x)) (volume.restrict Ω) :=
    (posSlope_measurable.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable
  have hq (i) := Sobolev.mul_memLp_two hp (fun x => posSlope_bound (f x)) (h.2.1 i)
  have he (n) := h.comp hΩ (posSmooth_c1 n) (hder n)
  have hv : MemLp (fun x => max (f x) 0) 2 (volume.restrict Ω) := h.1.sup MemLp.zero
  apply spatial_limit hΩ he hv hq
  · have hz : (∫ _ in Ω, (0:ℝ)) = 0 := by simp
    rw [← congrArg nhds hz]
    apply tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
      (F := fun n x => (posSmooth n (f x) - max (f x) 0)^2) (fun x => 4 * (f x)^2)
      (fun n => ((he n).1.sub hv).integrable_sq.1) (h.1.integrable_sq.const_mul _)
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),show (4:ℝ) = 2^2 by norm_num,
        ← mul_pow]
      apply sq_le_sq.mpr
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),two_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [posSmooth,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
      · rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    exact Eventually.of_forall fun x => by
      simpa using (((posSmooth_limit (f x)).1.sub_const (max (f x) 0)).pow 2)
  intro i
  refine Sobolev.mul_sq_limit hp (fun n =>
    ((posSmooth_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable h.1.1)
    (fun x => (posSlope_bound (f x)).trans hC) (fun n x => hder n (f x))
    (Eventually.of_forall fun x => (posSmooth_limit (f x)).2) (h.2.1 i)
    (fun _ => h.2.1 i) ?_
  simp
lemma spatial_excess (hΩ : Bornology.IsBounded Ω) (h : Sobolev.InGraph Ω f d) (s k : ℝ) :
    Sobolev.InGraph Ω (fun x => max (s * f x - k) 0)
      (fun x i => posSlope (s * f x - k) * (s * d x i)) := by
  have he (t : ℝ) : deriv (fun r => s * r - k) t = s := by simp
  apply spatial_positive hΩ
  simpa only [he] using h.comp hΩ (η := fun r => s * r - k)
    ((contDiff_const.mul contDiff_id).sub contDiff_const) (A := |s|) (fun t => by rw [he])
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section PositivePart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
lemma pos_tangent_real (x y : ℝ) :
    (max x 0)^2 - (max y 0)^2 ≤ 2 * ((x-y) * max x 0) := by
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx]
    have hy := mul_le_mul_of_nonneg_right (le_max_left y 0) hx
    nlinarith [sq_nonneg (x - max y 0)]
  rw [max_eq_right hx]
  nlinarith [sq_nonneg (max y 0)]
lemma pos_tangent_l2 (x y : Lp ℝ 2 μ) :
    ‖(Lp.posPart x)‖ ^ 2 - ‖(Lp.posPart y)‖ ^ 2 ≤ 2 * ⟪x-y,(Lp.posPart x)⟫ := by
  have h₁ := asL2_norm_sq (Lp.memLp (Lp.posPart x))
  have h₂ := asL2_norm_sq (Lp.memLp (Lp.posPart y))
  have h₃ := asL2_inner (Lp.memLp (x-y)) (Lp.memLp (Lp.posPart x))
  simp only [asL2_coe] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,← integral_sub (Lp.memLp (Lp.posPart x)).integrable_sq
    (Lp.memLp (Lp.posPart y)).integrable_sq,← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp (Lp.posPart x)).integrable_sq.sub
    (Lp.memLp (Lp.posPart y)).integrable_sq)
    (((Lp.memLp (x-y)).integrable_mul (Lp.memLp (Lp.posPart x))).const_mul 2) ?_
  filter_upwards [Lp.coeFn_posPart x,Lp.coeFn_posPart y,Lp.coeFn_sub x y] with a hx hy hxy
  simp only [hx,hy,hxy,Pi.sub_apply]
  exact pos_tangent_real _ _
def posValue (s : ℝ) (k u : Lp ℝ 2 μ) := Lp.posPart (s • u - k)
lemma posValue_continuous (s : ℝ) (k : Lp ℝ 2 μ) :
    Continuous (posValue s k) :=
  Lp.continuous_posPart.comp (show Continuous (fun u : Lp ℝ 2 μ => s • u - k) by fun_prop)
lemma posValue_tangent (s : ℝ) (k x y : Lp ℝ 2 μ) :
    ‖posValue s k x‖^2 / 2 - ‖posValue s k y‖^2 / 2 ≤
      ⟪x-y,s • posValue s k x⟫ := by
  have he := pos_tangent_l2 (s • x - k) (s • y - k)
  rw [sub_sub_sub_cancel_right, ← smul_sub, real_inner_smul_left] at he
  rw [real_inner_smul_right]
  unfold posValue
  linarith
lemma asL2_repr {f : X → ℝ} (hf : MemLp f 2 μ) :
    (asL2 μ f : X → ℝ) =ᵐ[μ] f := by
  rw [asL2_eq hf]
  exact hf.coeFn_toLp
lemma posValue_rep (s : ℝ) {f k : X → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    posValue s (asL2 μ k) (asL2 μ f) = asL2 μ (fun x => max (s*f x - k x) 0) := by
  have hv : MemLp (fun x => max (s*f x - k x) 0) 2 μ :=
    ((hf.const_mul s).sub hk).sup MemLp.zero
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (s • asL2 μ f - asL2 μ k),
    Lp.coeFn_sub (s • asL2 μ f) (asL2 μ k),Lp.coeFn_smul s (asL2 μ f),
    asL2_repr hf,asL2_repr hk,asL2_repr hv] with x hp hd hs h₁ h₂ h₃
  exact hp.trans (by simp only [hd,hs,h₁,h₂,h₃,Pi.sub_apply,Pi.smul_apply,smul_eq_mul])
end PositivePart
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma EnergyGraph.Evolution.truncate_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : EnergyGraph V (Lp ℝ 2 μ) Y} {x k : Lp ℝ 2 μ} {v : ℝ → V}
    {F Z : ℝ → Y} {U : ℝ → Lp ℝ 2 μ} {a b T s : ℝ}
    (h : G.Evolution T x v F)
    (hU : ContinuousOn U (Icc 0 T)) (hae : U =ᵐ[timeMeasure T] (fun t => G.j (v t)))
    (hZ : MemLp Z 2 (timeMeasure T))
    (hz : ∀ᵐ t ∂timeMeasure T, ∃ z : V, G.k z = Z t ∧ G.j z = posValue s k (U t))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖posValue s k (U b)‖ ^ 2 + 2 * (∫ t in Ioo a b, s * ⟪F t,Z t⟫) ≤
      ‖posValue s k (U a)‖ ^ 2 := by
  have hc : ContinuousOn (fun t => ‖posValue s k (U t)‖ ^ 2 / 2) (Icc 0 T) :=
    (((posValue_continuous s k).comp_continuousOn hU).norm.pow 2).div_const _
  have hh : ∀ᵐ t ∂timeMeasure T, ∃ z : V, G.k z = s • Z t ∧ ∀ r ∈ Icc 0 T,
      ‖posValue s k (U t)‖^2 / 2 - ‖posValue s k (U r)‖^2 / 2 ≤ ⟪U t-U r,G.j z⟫ := by
    filter_upwards [hz] with t ht
    obtain ⟨z,hk,hj⟩ := ht
    refine ⟨s • z, by rw [map_smul,hk],fun r _ => ?_⟩
    rw [map_smul,hj]
    exact posValue_tangent s k _ _
  have he := h.chain_le hU hae (hZ.const_smul s) hc hh ha hab hb
  simp only [Pi.smul_apply,real_inner_smul_right] at he
  linarith
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
def excessGrad (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (s k : ℝ) (p : E (N+1) × ℝ) (i : Fin (N+1)) :=
  posSlope (s * u p - k) * (s * g p i)
lemma excess_graph {I : Set ℝ} (hΩ : Bornology.IsBounded Ω)
    (hI : Bornology.IsBounded I) (h : Sobolev.SliceGraph Ω I u g) (s k : ℝ) :
    Sobolev.SliceGraph Ω I (Sobolev.excess u s k) (excessGrad u g s k) := by
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ I)) :=
    isFiniteMeasure_restrict.mpr (hΩ.prod hI).measure_lt_top.ne
  have hm := (h.1.const_mul s).sub (memLp_const k)
  have hp : AEStronglyMeasurable (fun p => posSlope (s * u p - k)) (volume.restrict (Ω ×ˢ I)) :=
    (posSlope_measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  refine ⟨hm.sup MemLp.zero,fun i => Sobolev.mul_memLp_two hp
    (fun _ => posSlope_bound _) ((h.2.1 i).const_mul s),?_⟩
  exact h.2.2.mono (fun _ ht => spatial_excess hΩ ht s k)
lemma spatial_witness (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    {f : E (N+1) → ℝ} {d : E (N+1) → Fin (N+1) → ℝ} (h : Sobolev.InGraph Ω f d) :
    ∃ z : State hΩ, (spatialGraph hΩ ho).k z =
      jet (volume.restrict Ω) (volume.restrict Ω) f d ∧
      (spatialGraph hΩ ho).j z = asL2 (volume.restrict Ω) f :=
  ⟨⟨stateData Ω f d,state_of_inGraph hΩ h⟩,rfl,rfl⟩
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {κ Λ : ℝ}
lemma excess_nonneg (hΩ : Bornology.IsBounded Ω) (hu : InGraph Ω T u g)
    (hA : Elliptic (cylinder Ω T) A κ Λ) (s k : ℝ) :
    ∀ᵐ t ∂timeMeasure T, 0 ≤ s * ⟪graphSlice Ω 0 (fun p i => A p * g p i) t,
      graphSlice Ω (Sobolev.excess u s k) (excessGrad u g s k) t⟫ := by
  have hw := excess_graph hΩ (Metric.isBounded_Ioo 0 T) (hu.slices hΩ) s k
  have hF i := hA.mul (hu.2.1 i)
  filter_upwards [ae_slice_right hA.bounds, hw.2.2,
    vectorSlice_ae (g := fun p i => A p * g p i) hF] with t ht ht' ht''
  have hpair := block_zero_pair ht'.1 (d := fun x i => A (x,t) * g (x,t) i) ht'' ht'.2.1
  rw [show ⟪graphSlice Ω 0 (fun p i => A p * g p i) t,
      graphSlice Ω (Sobolev.excess u s k) (excessGrad u g s k) t⟫ = _ from hpair,
    ← integral_const_mul]
  apply integral_nonneg_of_ae
  filter_upwards [ht] with x hx
  rw [Finset.mul_sum]
  apply Finset.sum_nonneg
  intro i _
  have ha := hA.positive.le.trans hx.1
  unfold excessGrad posSlope
  split
  · exact (mul_nonneg ha (sq_nonneg (s * g (x,t) i))).trans_eq (by ring)
  simp
lemma excess_zero_of_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f k : X → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) {s : ℝ}
    (hb : ∀ᵐ x ∂μ, s * f x ≤ k x) :
    posValue s (asL2 μ k) (asL2 μ f) = 0 := by
  rw [posValue_rep s hf hk]
  have hm : MemLp (fun x => max (s * f x - k x) 0) 2 μ := ((hf.const_mul s).sub hk).sup MemLp.zero
  apply Lp.ext
  filter_upwards [asL2_repr hm,Lp.coeFn_zero ℝ 2 μ,hb] with x hx hx' hh
  exact hx.trans ((max_eq_right (sub_nonpos.mpr hh)).trans hx'.symm)
theorem Neumann.bound (h : Neumann Ω T u₀ u (fun p i => A p * g p i))
    (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : InGraph Ω T u g)
    (hA : Elliptic (cylinder Ω T) A κ Λ) {s k : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict Ω, s * u₀ x ≤ k) :
    ∀ᵐ p ∂cylinder Ω T, s * u p ≤ k := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hk : MemLp (fun _ => k) 2 (volume.restrict Ω) := memLp_const k
  let K := asL2 (volume.restrict Ω) (fun _ => k)
  let w := Sobolev.excess u s k
  let d := excessGrad u g s k
  let Z := graphSlice Ω w d
  have he := h.evolution hΩ ho hT hu₀ hu (fun i => hA.mul (hu.2.1 i))
  obtain ⟨U,hU,h₀,hae,_⟩ := he.continuous_representative
  have hrep : U =ᵐ[timeMeasure T] scalarSlice Ω u := by
    filter_upwards [hae,liftedState_ae hΩ (hu.slices hΩ)] with t ht ht'
    exact ht.trans ht'.1
  have hpos : (fun t => posValue s K (U t)) =ᵐ[timeMeasure T] scalarSlice Ω w := by
    filter_upwards [hrep,scalarSlice_ae hu.1] with t ht ht'
    rw [ht]
    exact posValue_rep s ht' hk
  have hw := excess_graph hΩ (Metric.isBounded_Ioo 0 T) (hu.slices hΩ) s k
  have hZ : MemLp Z 2 (timeMeasure T) := blockSlice_l2 hw.1 hw.2.1
  have hz : ∀ᵐ t ∂timeMeasure T, ∃ z : State hΩ, (spatialGraph hΩ ho).k z = Z t ∧
      (spatialGraph hΩ ho).j z = posValue s K (U t) := by
    filter_upwards [hpos,hw.2.2] with t ht ht'
    rw [ht]
    exact spatial_witness hΩ ho ht'
  have hi : posValue s K (U 0) = 0 := h₀.symm ▸ excess_zero_of_norm hu₀ hk hb
  have hz' : scalarSlice Ω w =ᵐ[timeMeasure T] scalarSlice Ω 0 := by
    filter_upwards [hpos, ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
    have hle := he.truncate_le hU hae hZ hz le_rfl ht'.1.le ht'.2.le
    have hn := integral_nonneg_of_ae (ae_time_mono ht'.2.le (excess_nonneg hΩ hu hA s k))
    rw [hi,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hle
    have hh : ‖posValue s K (U t)‖^2 = 0 := le_antisymm
      ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hn)).trans hle) (sq_nonneg _)
    exact ht.symm.trans ((norm_eq_zero.mp (sq_eq_zero_iff.mp hh)).trans (asL2_zero _).symm)
  filter_upwards [ae_eq_of_scalarSlice_eq hw.1 MemLp.zero hz'] with p hp
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hp)
theorem Neumann.bounds (h : Neumann Ω T u₀ u (fun p i => A p * g p i))
    (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : InGraph Ω T u g)
    (hA : Elliptic (cylinder Ω T) A κ Λ) {δ L : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict Ω, δ ≤ u₀ x ∧ u₀ x ≤ L) :
    ∀ᵐ p ∂cylinder Ω T, δ ≤ u p ∧ u p ≤ L := by
  have hl := h.bound hΩ ho hT hu₀ hu hA (s := -1) (k := -δ)
    (hb.mono fun x hx => by simpa only [neg_one_mul,neg_le_neg_iff] using hx.1)
  have hr := h.bound hΩ ho hT hu₀ hu hA (s := 1) (k := L)
    (hb.mono fun x hx => by simpa only [one_mul] using hx.2)
  filter_upwards [hl,hr] with p hp hp'
  simpa only [neg_one_mul,neg_le_neg_iff,one_mul] using And.intro hp hp'
theorem Neumann.mass {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (h : Neumann Ω T u₀ u F) (hΩ : Bornology.IsBounded Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : MemLp u 2 (cylinder Ω T))
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T)) :
    ∀ᵐ t ∂timeMeasure T, (∫ x in Ω, u (x,t)) = ∫ x in Ω, u₀ x := by
  filter_upwards [h.moment hΩ hT hu₀ hu hF (φ := fun _ => 1) contDiff_const] with t ht
  simpa [Sobolev.grad] using ht
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma time_translate (r a b : ℝ) : MeasurePreserving (fun t => r+t)
    (volume.restrict (Ioo a b)) (volume.restrict (Ioo (r+a) (r+b))) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) r).restrict_preimage
    (measurableSet_Ioo (a := r+a) (b := r+b))
  have e : (fun t => r+t) ⁻¹' Ioo (r+a) (r+b) = Ioo a b := by
    ext t
    simp
  rw [e] at h
  exact h
lemma time_shift (a b : ℝ) : MeasurePreserving (fun t => a+t)
    (timeMeasure (b-a)) (volume.restrict (Ioo a b)) := by
  simpa only [add_zero, add_sub_cancel] using time_translate a 0 (b-a)
lemma time_integral_translate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : ℝ → Y) (a s t : ℝ) :
    (∫ r in Ioo (s-a) (t-a), F (a+r)) = ∫ r in Ioo s t, F r := by
  have hi : MeasurableEmbedding (fun r : ℝ => a+r) :=
    (show Continuous (fun r : ℝ => a+r) by fun_prop).measurableEmbedding
      (fun _ _ h => add_left_cancel h)
  simpa only [add_sub_cancel] using (time_translate a (s-a) (t-a)).integral_comp hi F
lemma time_restrict_le {a b s t : ℝ} (ha : a ≤ s) (hb : t ≤ b) :
    (volume.restrict (Ioo s t) : Measure ℝ) ≤ volume.restrict (Ioo a b) :=
  Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
lemma time_primitive_diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ → Y} {a b s t : ℝ} (h : IntegrableOn F (Ioo a b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (∫ r in a..t, F r) - (∫ r in a..s, F r) = ∫ r in s..t, F r :=
  intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (h.mono_set (Ioo_subset_Ioo_right ht.2)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
      (h.mono_set (Ioo_subset_Ioo_right hs.2)))
namespace EnergyGraph
structure EvolutionOn (G : EnergyGraph V H Y) (a b : ℝ) (x : H)
    (v : ℝ → V) (F : ℝ → Y) : Prop where
  lt : a < b
  state : MemLp v 2 (volume.restrict (Ioo a b))
  flux : MemLp F 2 (volume.restrict (Ioo a b))
  weak : ∀ᵐ t ∂volume.restrict (Ioo a b),
    (G.j†) x - (G.k†) (∫ s in a..t, F s) = (G.j†) (G.j (v t))
variable {G : EnergyGraph V H Y} {a b s t T : ℝ} {x : H}
    {v : ℝ → V} {F : ℝ → Y} {U : ℝ → H}
lemma Evolution.restrict (h : G.Evolution T x v F) (hU : ContinuousOn U (Icc 0 T))
    (hae : U =ᵐ[timeMeasure T] (fun t => G.j (v t)))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    G.EvolutionOn a b (U a) v F := by
  have hm := timeSet_mono ha hb
  refine ⟨hab,h.state.mono_measure hm,h.flux.mono_measure hm,?_⟩
  filter_upwards [ae_mono hm h.weak, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := a) (b := b))] with t ht ht'
  have h₀ : a ∈ Icc 0 T := ⟨ha,hab.le.trans hb⟩
  have ht'' : t ∈ Icc 0 T := ⟨ha.trans ht'.1.le,ht'.2.le.trans hb⟩
  rw [h.trace_weak hU hae h₀,
    ← time_primitive_diff (h.flux.integrable (by norm_num)) h₀ ht'',map_sub, ← ht]
  abel
namespace EvolutionOn
variable (h : G.EvolutionOn a b x v F)
include h
lemma shift : G.Evolution (b-a) x (fun t => v (a+t)) (fun t => F (a+t)) := by
  refine ⟨sub_pos.mpr h.lt,h.state.comp_measurePreserving (time_shift a b),
    h.flux.comp_measurePreserving (time_shift a b),?_⟩
  filter_upwards [(time_shift a b).quasiMeasurePreserving.ae h.weak] with t ht
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  exact ht
lemma chain_le {Z : ℝ → Y} {B : ℝ → ℝ}
    (hU : ContinuousOn U (Icc a b))
    (hae : U =ᵐ[volume.restrict (Ioo a b)] (fun t => G.j (v t)))
    (hZ : MemLp Z 2 (volume.restrict (Ioo a b))) (hB : ContinuousOn B (Icc a b))
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ z : V, G.k z = Z t ∧
      ∀ s ∈ Icc a b, B t - B s ≤ ⟪U t-U s,G.j z⟫)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) :
    B t + (∫ r in Ioo s t, ⟪F r,Z r⟫) ≤ B s := by
  have hm : MapsTo (fun r => a+r) (Icc 0 (b-a)) (Icc a b) := by
    intro r hr
    exact ⟨le_add_of_nonneg_right hr.1,(add_le_add_right hr.2 a).trans_eq (add_sub_cancel a b)⟩
  have hc : ContinuousOn (fun r => a+r) (Icc 0 (b-a)) := by fun_prop
  have ht : ∀ᵐ t ∂timeMeasure (b-a), ∃ z : V, G.k z = Z (a+t) ∧
      ∀ s ∈ Icc 0 (b-a), B (a+t) - B (a+s) ≤ ⟪U (a+t)-U (a+s),G.j z⟫ := by
    filter_upwards [(time_shift a b).quasiMeasurePreserving.ae htan] with r hr
    obtain ⟨z,hz,hs⟩ := hr
    exact ⟨z,hz,fun w hw => hs _ (hm hw)⟩
  have he := h.shift.chain_le (U := fun t => U (a+t)) (B := fun t => B (a+t))
    (Z := fun t => Z (a+t)) (hU.comp hc hm) ((time_shift a b).quasiMeasurePreserving.ae hae)
    (hZ.comp_measurePreserving (time_shift a b)) (hB.comp hc hm) ht (sub_nonneg.mpr ha)
    (sub_le_sub hst le_rfl) (sub_le_sub hb le_rfl)
  rw [add_sub_cancel,add_sub_cancel,time_integral_translate (fun r => ⟪F r,Z r⟫) a s t] at he
  exact he
end EvolutionOn
end EnergyGraph
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
lemma window_scalar_l2 (hu : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    MemLp (scalarSlice Ω u) 2 (volume.restrict (Ioo a b)) := by
  rw [spatial_prod_eq] at hu
  exact asSlice_memL2 hu
lemma window_scalar_ae (hu : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), MemLp (fun x => u (x,t)) 2 (volume.restrict Ω) := by
  rw [spatial_prod_eq] at hu
  exact ae_memL2_slice hu
lemma window_vector_l2 (hg : ∀ i, MemLp (fun p => g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    MemLp (vectorSlice Ω g) 2 (volume.restrict (Ioo a b)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact l2_pi (F := fun t i => scalarSlice Ω (fun p => g p i) t)
    (fun i => window_scalar_l2 (hg i))
lemma window_vector_ae (hg : ∀ i, MemLp (fun p => g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i, MemLp (fun x => g (x,t) i) 2 (volume.restrict Ω) :=
  ae_all_iff.mpr (fun i => window_scalar_ae (hg i))
lemma window_block_l2 (hu : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
    (hg : ∀ i, MemLp (fun p => g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    MemLp (graphSlice Ω u g) 2 (volume.restrict (Ioo a b)) :=
  l2_prod (window_scalar_l2 hu) (window_vector_l2 hg)
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {a b : ℝ} {φ₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
    {F : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {D : Set (E (N+1))} {χ : E (N+1) → ℝ} {B : ℝ}
variable {v : E (N+1) × ℝ → ℝ} {d : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {κ Λ σ k s t : ℝ}
lemma Elliptic.restrict_measure {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {A : X → ℝ}
    (hA : Elliptic μ A κ Λ) (hm : ν ≤ μ) : Elliptic ν A κ Λ :=
  ⟨hA.measurable.mono_measure hm,hA.positive,ae_mono hm hA.bounds⟩
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
structure Density (l r : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  bend : ℝ → ℝ
  first : ∀ x ∈ Icc l r, HasDerivAt value (slope x) x
  second : ∀ x ∈ Icc l r, HasDerivAt slope (bend x) x
  continuous : ContinuousOn bend (Icc l r)
  convex : ∀ x ∈ Icc l r, 0 ≤ bend x
variable {l r : ℝ}
namespace Density
variable (P : Density l r)
lemma value_cont : ContinuousOn P.value (Icc l r) :=
  fun x hx => (P.first x hx).continuousAt.continuousWithinAt
lemma slope_cont : ContinuousOn P.slope (Icc l r) :=
  fun x hx => (P.second x hx).continuousAt.continuousWithinAt
lemma extension : ∃ (Q : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 Q ∧ (∀ x, |deriv Q x| ≤ C) ∧
    ∀ x ∈ Icc l r, Q x = P.slope x ∧ deriv Q x = P.bend x :=
  c1_extend P.second P.continuous
lemma slope_mono : MonotoneOn P.slope (Icc l r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r) P.slope_cont
  · exact fun x hx => (P.second x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(P.second x (interior_subset hx)).deriv]
  exact P.convex x (interior_subset hx)
lemma tangent {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    P.value x - P.value y ≤ (x-y) * P.slope x := by
  rcases lt_trichotomy x y with h|h|h
  · have hs := Icc_subset_Icc hx.1 hy.2
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope P.value P.slope h (P.value_cont.mono hs)
      (fun z hz => P.first z (hs (Ioo_subset_Icc_self hz)))
    have hm := P.slope_mono hx (hs (Ioo_subset_Icc_self ht)) ht.1.le
    rw [he] at hm
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hm]
  · rw [h,sub_self,sub_self,zero_mul]
  have hs := Icc_subset_Icc hy.1 hx.2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope P.value P.slope h (P.value_cont.mono hs)
    (fun z hz => P.first z (hs (Ioo_subset_Icc_self hz)))
  have hm := P.slope_mono (hs (Ioo_subset_Icc_self ht)) hx ht.2.le
  rw [he] at hm
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hm]
def entropy (l r : ℝ) (hl : 0 < l) : Density l r where
  value x := x * Real.log x
  slope x := Real.log x + 1
  bend x := x⁻¹
  first x hx := by
    have h := (hl.trans_le hx.1).ne'
    simpa [h] using! (hasDerivAt_id' x).mul (Real.hasDerivAt_log h)
  second x hx := (Real.hasDerivAt_log (hl.trans_le hx.1).ne').add_const 1
  continuous := continuousOn_id.inv₀ fun _ hx => (hl.trans_le hx.1).ne'
  convex x hx := (inv_pos.mpr (hl.trans_le hx.1)).le
lemma entropy_lower {x : ℝ} (hx : 0 < x) : -1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hx.ne'] at h
  linarith
end Density
structure PositiveDensity (l r : ℝ) extends Density l r where
  nonneg : ∀ x ∈ Icc l r, 0 ≤ value x
namespace PositiveDensity
def identity (l r : ℝ) (hl : 0 < l) : PositiveDensity l r where
  value x := x
  slope _ := 1
  bend _ := 0
  first x _ := hasDerivAt_id' x
  second x _ := hasDerivAt_const x 1
  continuous := continuousOn_const
  convex _ _ := le_rfl
  nonneg _ hx := hl.le.trans hx.1
def logarithm (l r : ℝ) (hl : 0 < l) (hr : 0 < r) : PositiveDensity l r where
  value x := Real.log (r / x)
  slope x := -(x⁻¹)
  bend x := (x⁻¹)^2
  first x hx := by
    have h := (hl.trans_le hx.1).ne'
    have he := ((hasDerivAt_const x r).div (hasDerivAt_id' x) h).log (div_ne_zero hr.ne' h)
    have hd : (0 * x - r * 1) / x^2 / (r / x) = -(x⁻¹) := by field_simp; ring
    rw [← hd]
    exact he
  second x hx := by
    have h := (hl.trans_le hx.1).ne'
    simpa [inv_pow,one_div,neg_div] using! ((hasDerivAt_id' x).inv h).neg
  continuous := (continuousOn_id.inv₀ fun _ hx => (hl.trans_le hx.1).ne').pow 2
  convex _ _ := sq_nonneg _
  nonneg x hx := Real.log_nonneg ((one_le_div (hl.trans_le hx.1)).mpr hx.2)
variable (P : PositiveDensity l r)
def square : PositiveDensity l r where
  value x := P.value x ^ 2
  slope x := 2 * P.value x * P.slope x
  bend x := 2 * P.slope x ^ 2 + 2 * P.value x * P.bend x
  first x hx := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one] using! (P.first x hx).pow 2
  second x hx := by
    have he : 2 * P.slope x ^ 2 + 2 * P.value x * P.bend x =
        2 * P.slope x * P.slope x + 2 * P.value x * P.bend x := by ring
    rw [he]
    exact ((P.first x hx).const_mul 2).mul (P.second x hx)
  continuous :=
    (continuousOn_const.mul (P.slope_cont.pow 2)).add
      ((continuousOn_const.mul P.value_cont).mul P.continuous)
  convex x hx := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (P.nonneg x hx)) (P.convex x hx))
  nonneg x _ := sq_nonneg _
lemma square_control (x) (hx : x ∈ Icc l r) : P.slope x ^ 2 ≤ P.square.bend x := by
  have h := mul_nonneg (P.nonneg x hx) (P.convex x hx)
  change _ ≤ 2 * P.slope x ^ 2 + 2 * P.value x * P.bend x
  linarith [sq_nonneg (P.slope x)]
def powers : ℕ → PositiveDensity l r
  | 0 => P
  | n+1 => (powers n).square
lemma powers_value (n : ℕ) {x : ℝ} (hx : x ∈ Icc l r) :
    (P.powers n).value x = |P.value x|^(2^n : ℕ) := by
  induction n with
  | zero => simp [powers,abs_of_nonneg (P.nonneg x hx)]
  | succ n ih =>
    change ((P.powers n).value x)^2 = _
    rw [ih,pow_succ (2:ℕ) n,pow_mul]
end PositiveDensity
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {l r : ℝ}
namespace Density
section Integration
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (P : Density l r)
def cost (u : Lp ℝ 2 μ) : ℝ := ∫ x, P.value (u x) ∂μ
lemma value_l2 {f : X → ℝ} (hf : MemLp f 2 μ) (hb : ∀ᵐ x ∂μ, f x ∈ Icc l r) :
    MemLp (fun x => P.value (f x)) 2 μ := by
  obtain ⟨Q,C,hQ,hC,he⟩ := c1_extend P.first P.slope_cont
  exact (Sobolev.comp_memLp_two hf hQ hC).ae_eq (hb.mono fun _ hx => (he _ hx).1)
lemma slope_l2 {f : X → ℝ} (hf : MemLp f 2 μ) (hb : ∀ᵐ x ∂μ, f x ∈ Icc l r) :
    MemLp (fun x => P.slope (f x)) 2 μ := by
  obtain ⟨Q,C,hQ,hC,he⟩ := P.extension
  exact (Sobolev.comp_memLp_two hf hQ hC).ae_eq (hb.mono fun _ hx => (he _ hx).1)
omit [IsFiniteMeasure μ] in
lemma cost_asL2 {f : X → ℝ} (hf : MemLp f 2 μ) :
    P.cost (asL2 μ f) = ∫ x, P.value (f x) ∂μ := by
  exact integral_congr_ae ((asL2_repr hf).mono fun _ hx => congrArg P.value hx)
lemma cost_tangent {u v : Lp ℝ 2 μ}
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc l r) (hv : ∀ᵐ x ∂μ, v x ∈ Icc l r) :
    P.cost u - P.cost v ≤ ⟪u-v,asL2 μ (fun x => P.slope (u x))⟫ := by
  have h₁ := P.value_l2 (Lp.memLp u) hu
  have h₂ := P.value_l2 (Lp.memLp v) hv
  have h₃ := P.slope_l2 (Lp.memLp u) hu
  have he := asL2_inner (Lp.memLp (u-v)) h₃
  rw [asL2_coe] at he
  unfold cost
  rw [he,← integral_sub (h₁.integrable (by norm_num)) (h₂.integrable (by norm_num))]
  apply integral_mono_ae ((h₁.sub h₂).integrable (by norm_num)) ((Lp.memLp (u-v)).integrable_mul h₃)
  filter_upwards [hu,hv,Lp.coeFn_sub u v] with x hx hy he'
  simp only [Pi.sub_apply,Pi.mul_apply,he']
  exact P.tangent hx hy
lemma cost_bound :
    ∃ C : ℝ, ∀ u v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, u x ∈ Icc l r) →
      (∀ᵐ x ∂μ, v x ∈ Icc l r) → P.cost u - P.cost v ≤ dist u v * C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn P.slope_cont
  have hc : MemLp (fun _ => C) 2 μ := memLp_const C
  refine ⟨‖asL2 μ (fun _ => C)‖,fun u v hu hv => ?_⟩
  have hs := P.slope_l2 (Lp.memLp u) hu
  have hle : ‖asL2 μ (fun x => P.slope (u x))‖ ≤ ‖asL2 μ (fun _ => C)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [asL2_norm_sq hs,asL2_norm_sq hc]
    apply integral_mono_ae hs.integrable_sq hc.integrable_sq
    filter_upwards [hu] with x hx
    exact sq_le_sq.mpr ((Real.norm_eq_abs _).symm.le.trans ((hC _ hx).trans (le_abs_self _)))
  rw [dist_eq_norm]
  refine (P.cost_tangent hu hv).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
lemma cost_continuous {a b : ℝ} {U : ℝ → Lp ℝ 2 μ}
    (hU : ContinuousOn U (Icc a b))
    (hb : ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, U t x ∈ Icc l r) :
    ContinuousOn (fun t => P.cost (U t)) (Icc a b) := by
  obtain ⟨C,hC⟩ := P.cost_bound (μ := μ)
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := (tendsto_iff_dist_tendsto_zero.mp (hU t ht)).mul_const C
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.dist_eq]
  have h₁ := hC (U s) (U t) (hb s hs) (hb t ht)
  have h₂ := hC (U t) (U s) (hb t ht) (hb s hs)
  rw [dist_comm] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩
end Integration
end Density
section BoundTrace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} {U : ℝ → Lp ℝ 2 μ}
lemma all_sign_bound (hab : a < b) (hU : ContinuousOn U (Icc a b))
    {σ k : ℝ} (h : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂μ, σ * U t x ≤ k) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, σ * U t x ≤ k := by
  let K := asL2 μ (fun _ => k)
  have hk : MemLp (fun _ => k) 2 μ := memLp_const k
  have hz : (fun t => posValue σ K (U t)) =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [h] with t ht
    have he := excess_zero_of_norm (Lp.memLp (U t)) hk ht
    rwa [asL2_coe] at he
  have hw := Measure.eqOn_Icc_of_ae_eq volume hab.ne hz
    ((posValue_continuous σ K).comp_continuousOn hU) continuousOn_const
  intro t ht
  have he : Lp.posPart (σ • U t - K) = 0 := hw ht
  have hh := Lp.coeFn_posPart (σ • U t - K)
  rw [he] at hh
  filter_upwards [hh,Lp.coeFn_zero ℝ 2 μ,Lp.coeFn_sub (σ • U t) K,
    Lp.coeFn_smul σ (U t), asL2_repr hk] with x hx hz' hd hs hk'
  have hkx : K x = k := hk'
  simp only [hz',hd,hs,hkx,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)
lemma all_range_bound (hab : a < b) (hU : ContinuousOn U (Icc a b))
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂μ, U t x ∈ Icc l r) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, U t x ∈ Icc l r := by
  have h₁ := all_sign_bound hab hU (σ := -1) (k := -l)
    (h.mono fun t ht => ht.mono fun x hx => by simpa only [neg_one_mul,neg_le_neg_iff] using hx.1)
  have h₂ := all_sign_bound hab hU (σ := 1) (k := r)
    (h.mono fun t ht => ht.mono fun x hx => by simpa only [one_mul] using hx.2)
  intro t ht
  filter_upwards [h₁ t ht,h₂ t ht] with x hx hx'
  simpa only [mem_Icc,neg_one_mul,neg_le_neg_iff,one_mul] using And.intro hx hx'
end BoundTrace
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
structure BoundedCurve (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (a b l r Λ : ℝ)
    (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (A : E (N+1) × ℝ → ℝ) (U : ℝ → ScalarSpace Ω) : Prop where
  graph : Sobolev.SliceGraph Ω (Ioo a b) u g
  coeff : Elliptic (volume.restrict (Ω ×ˢ Ioo a b)) A 1 Λ
  evolution : (spatialGraph hΩ ho).EvolutionOn a b (U a) (liftedState hΩ u g)
    (graphSlice Ω 0 (fun p i => A p * g p i))
  continuous : ContinuousOn U (Icc a b)
  repr : U =ᵐ[volume.restrict (Ioo a b)] scalarSlice Ω u
  range : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂volume.restrict Ω, u (x,t) ∈ Icc l r
variable {hΩ : Bornology.IsBounded Ω} {ho : IsOpen Ω}
    {a b l r Λ : ℝ} {U : ℝ → ScalarSpace Ω}
namespace BoundedCurve
variable (h : BoundedCurve hΩ ho a b l r Λ u g A U)
include h
lemma ae_repr : ∀ᵐ t ∂volume.restrict (Ioo a b), (U t : E (N+1) → ℝ) =ᵐ[volume.restrict Ω]
    (fun x => u (x,t)) := by
  filter_upwards [h.repr,h.graph.2.2] with t ht ht'
  rw [ht]
  exact asL2_repr ht'.1
lemma all_range : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict Ω, U t x ∈ Icc l r := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  apply all_range_bound h.evolution.lt h.continuous
  filter_upwards [h.ae_repr,h.range] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx'
  rw [hx]
  exact hx'
lemma state_repr : U =ᵐ[volume.restrict (Ioo a b)]
    (fun t => (spatialGraph hΩ ho).j (liftedState hΩ u g t)) := by
  filter_upwards [h.repr,liftedState_ae hΩ h.graph] with t ht ht'
  exact ht.trans ht'.1.symm
lemma flux_l2 (i : Fin (N+1)) : MemLp (fun p => A p * g p i) 2
    (volume.restrict (Ω ×ˢ Ioo a b)) := h.coeff.mul (h.graph.2.1 i)
lemma lower : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂volume.restrict Ω, 1 ≤ A (x,t) := by
  have hh := h.coeff.bounds
  rw [spatial_prod_eq] at hh
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (hh.mono fun _ hp => hp.1))
end BoundedCurve
theorem Neumann.curve (h : Neumann Ω T u₀ u (fun p i => A p * g p i))
    (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hu : InGraph Ω T u g)
    (hA : Elliptic (cylinder Ω T) A 1 Λ)
    (hb : ∀ᵐ p ∂cylinder Ω T, l ≤ u p ∧ u p ≤ r) :
    ∃ U : ℝ → ScalarSpace Ω, U 0 = asL2 (volume.restrict Ω) u₀ ∧ BoundedCurve hΩ ho 0 T l r Λ u g A U := by
  have he := h.evolution hΩ ho hT hu₀ hu (fun i => hA.mul (hu.2.1 i))
  obtain ⟨U,hU,h₀,hae,_⟩ := he.continuous_representative
  refine ⟨U,h₀,hu.slices hΩ,hA,he.restrict hU hae le_rfl hT le_rfl,
    hU,?_,ae_slice_right hb⟩
  filter_upwards [hae,liftedState_ae hΩ (hu.slices hΩ)] with t ht ht'
  exact ht.trans ht'.1
lemma BoundedCurve.later (h : BoundedCurve hΩ ho 0 T l r Λ u g A U)
    {K : ℝ} (ha : 0 ≤ a) (haT : a < T)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a T), ∀ᵐ x ∂volume.restrict Ω, u (x,t) ≤ K) :
    BoundedCurve hΩ ho a T l K Λ u g A U := by
  have he : (spatialGraph hΩ ho).Evolution T (U 0) (liftedState hΩ u g)
      (graphSlice Ω 0 (fun p i => A p * g p i)) :=
    ⟨h.evolution.lt,h.evolution.state,h.evolution.flux,h.evolution.weak⟩
  have hm := timeSet_mono ha (le_refl T)
  have hs : volume.restrict (Ω ×ˢ Ioo a T) ≤ cylinder Ω T :=
    Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left ha)) le_rfl
  refine ⟨⟨h.graph.1.mono_measure hs,fun i => (h.graph.2.1 i).mono_measure hs,
    ae_mono hm h.graph.2.2⟩,h.coeff.restrict_measure hs,
    he.restrict h.continuous h.state_repr ha haT le_rfl,
    h.continuous.mono (Icc_subset_Icc_left ha),ae_mono hm h.repr,?_⟩
  filter_upwards [ae_mono hm h.range,hK] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx'
  exact ⟨hx.1,hx'⟩
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {hΩ : Bornology.IsBounded Ω} {ho : IsOpen Ω}
    {a b l r Λ : ℝ} {U : ℝ → ScalarSpace Ω}
def Density.rate (P : Density l r) (Ω : Set (E (N+1)))
    (u : E (N+1) × ℝ → ℝ) (g : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (A : E (N+1) × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, (A (x,t) * g (x,t) i) * (P.bend (u (x,t)) * g (x,t) i)
def scalarTest (Ω : Set (E (N+1))) (Q : ℝ → ℝ) (u : E (N+1) × ℝ → ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : ℝ → SpatialSpace Ω :=
  graphSlice Ω (fun p => Q (u p)) (fun p i => deriv Q (u p) * g p i)
namespace BoundedCurve
variable (h : BoundedCurve hΩ ho a b l r Λ u g A U)
include h
lemma test_l2 {Q : ℝ → ℝ} (hQ : ContDiff ℝ 1 Q) {C : ℝ} (hC : ∀ x, |deriv Q x| ≤ C) :
    MemLp (scalarTest Ω Q u g) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (hΩ.prod (Metric.isBounded_Ioo a b)).measure_lt_top.ne
  have hm : AEStronglyMeasurable (fun p => deriv Q (u p)) (volume.restrict (Ω ×ˢ Ioo a b)) :=
    (hQ.continuous_deriv le_rfl).comp_aestronglyMeasurable h.graph.1.1
  exact window_block_l2 (Sobolev.comp_memLp_two h.graph.1 hQ hC)
    (g := fun p i => deriv Q (u p) * g p i)
    (fun i => Sobolev.mul_memLp_two hm (fun p => hC (u p)) (h.graph.2.1 i))
lemma test_pair (P : Density l r) {Q : ℝ → ℝ} (hQ : ContDiff ℝ 1 Q) {C : ℝ}
    (hC : ∀ x, |deriv Q x| ≤ C)
    (he : ∀ x ∈ Icc l r, Q x = P.slope x ∧ deriv Q x = P.bend x) :
    (fun t => ⟪graphSlice Ω 0 (fun p i => A p * g p i) t,scalarTest Ω Q u g t⟫)
      =ᵐ[volume.restrict (Ioo a b)] P.rate Ω u g A := by
  filter_upwards [window_vector_ae (g := fun p i => A p * g p i) h.flux_l2,
    h.graph.2.2,h.range] with t ht ht' hb
  have hw := ht'.comp hΩ hQ hC
  refine (block_zero_pair hw.1 (d := fun x i => A (x,t) * g (x,t) i)
    (d' := fun x i => deriv Q (u (x,t)) * g (x,t) i) ht hw.2.1).trans ?_
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  simp only [(he _ hx).2]
lemma test_tangent (P : Density l r) {Q : ℝ → ℝ} (hQ : ContDiff ℝ 1 Q) {C : ℝ}
    (hC : ∀ x, |deriv Q x| ≤ C)
    (he : ∀ x ∈ Icc l r, Q x = P.slope x ∧ deriv Q x = P.bend x) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ z : State hΩ,
      (spatialGraph hΩ ho).k z = scalarTest Ω Q u g t ∧
      ∀ s ∈ Icc a b, P.cost (U t) - P.cost (U s) ≤ ⟪U t-U s,(spatialGraph hΩ ho).j z⟫ := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  filter_upwards [h.ae_repr,h.graph.2.2,h.range,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with t ht ht' hb ht''
  have hw := ht'.comp hΩ hQ hC
  obtain ⟨z,hk,hj⟩ := spatial_witness hΩ ho hw
  have hh := h.all_range t (Ioo_subset_Icc_self ht'')
  have hs : asL2 (volume.restrict Ω) (fun x => Q (u (x,t))) =
      asL2 (volume.restrict Ω) (fun x => P.slope (U t x)) := by
    apply Lp.ext
    filter_upwards [asL2_repr hw.1,asL2_repr (P.slope_l2 (Lp.memLp (U t)) hh),ht,hb]
      with x hx hx' h₁ h₂
    exact hx.trans (((he _ h₂).1.trans (congrArg P.slope h₁.symm)).trans hx'.symm)
  refine ⟨z,hk,fun s hs' => ?_⟩
  rw [hj,hs]
  exact P.cost_tangent hh (h.all_range s hs')
theorem dissipates (P : Density l r) :
    Sobolev.Dissipates a b (fun t => P.cost (U t)) (P.rate Ω u g A) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨Q,C,hQ,hC,he⟩ := P.extension
  have hZ := h.test_l2 hQ hC
  have hp := h.test_pair P hQ hC he
  refine ⟨(l2_inner_integrable h.evolution.flux hZ).congr hp,?_⟩
  intro s t hs hst ht
  have hi := h.evolution.chain_le h.continuous h.state_repr hZ
    (P.cost_continuous h.continuous h.all_range) (h.test_tangent P hQ hC he) hs hst.le ht
  exact le_trans (le_of_eq (congrArg (_ + ·)
    (integral_congr_ae (hp.filter_mono (ae_mono (time_restrict_le hs ht)))).symm)) hi
lemma rate_nonneg (P : Density l r) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ P.rate Ω u g A t := by
  filter_upwards [h.lower,h.range] with t ht ht'
  apply integral_nonneg_of_ae
  filter_upwards [ht,ht'] with x hx hx'
  apply Finset.sum_nonneg
  intro i _
  exact (mul_nonneg (mul_nonneg (zero_le_one.trans hx) (P.convex _ hx'))
    (sq_nonneg (g (x,t) i))).trans_eq (by ring)
lemma cost_antitone (P : Density l r) :
    AntitoneOn (fun t => P.cost (U t)) (Icc a b) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  have hd := (h.dissipates P).2 _ _ hs.1 hst ht.2
  exact (le_add_of_nonneg_right (integral_nonneg_of_ae
    (ae_mono (time_restrict_le hs.1 ht.2) (h.rate_nonneg P)))).trans hd
end BoundedCurve
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {hΩ : Bornology.IsBounded Ω} {ho : IsOpen Ω}
    {a b l r Λ : ℝ} {U : ℝ → ScalarSpace Ω}
namespace BoundedCurve
variable (h : BoundedCurve hΩ ho a b l r Λ u g A U)
include h
lemma gradient_control (P Q : Density l r)
    (hle : ∀ x ∈ Icc l r, P.slope x ^ 2 ≤ Q.bend x) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ d : E (N+1) → Fin (N+1) → ℝ,
      Sobolev.InGraph Ω (fun x => P.value (u (x,t))) d ∧
      Sobolev.dirichlet Ω d ≤ Q.rate Ω u g A t := by
  filter_upwards [h.graph.2.2,h.range,h.lower,
    window_vector_ae (g := fun p i => A p * g p i) h.flux_l2] with t ht ht' ha hF
  have hP := spatial_compOn hΩ ht ht' P.first P.slope_cont
  have hQ := spatial_compOn hΩ ht ht' Q.second Q.continuous
  refine ⟨_,hP,?_⟩
  have h₁ : IntegrableOn (fun x => ∑ i, (P.slope (u (x,t)) * g (x,t) i)^2) Ω :=
    integrable_finsetSum _ fun i _ => (hP.2.1 i).integrable_sq
  have h₂ : IntegrableOn (fun x => ∑ i, (A (x,t) * g (x,t) i) *
      (Q.bend (u (x,t)) * g (x,t) i)) Ω :=
    integrable_finsetSum _ fun i _ => (hF i).integrable_mul (hQ.2.1 i)
  refine integral_mono_ae h₁ h₂ ?_
  filter_upwards [ht',ha] with x hx hx'
  apply Finset.sum_le_sum
  intro i _
  have he := (hle _ hx).trans (le_mul_of_one_le_left (Q.convex _ hx) hx')
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg (g (x,t) i))).trans_eq (by ring)
lemma cost_trace (P : Density l r) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      IntegrableOn (fun x => P.value (u (x,t))) Ω ∧
      P.cost (U t) = ∫ x in Ω, P.value (u (x,t)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  filter_upwards [h.graph.2.2,h.range,h.repr] with t ht ht' he
  rw [he]
  exact ⟨(P.value_l2 ht.1 ht').integrable (by norm_num),P.cost_asL2 ht.1⟩
theorem powerFlow (P : PositiveDensity l r) :
    Sobolev.PowerFlow Ω a b (fun p => P.value (u p))
      (fun n t => (P.powers n).cost (U t)) := by
  refine ⟨?_,h.cost_antitone P.toDensity,?_,?_⟩
  · intro n t ht
    apply integral_nonneg_of_ae
    filter_upwards [h.all_range t ht] with x hx
    exact (P.powers n).nonneg _ hx
  · intro n
    filter_upwards [h.cost_trace (P.powers n).toDensity,h.range] with t ht hb
    have he : (fun x => (P.powers n).value (u (x,t))) =ᵐ[volume.restrict Ω]
        (fun x => |P.value (u (x,t))|^(2^n : ℕ)) :=
      hb.mono (fun x hx => P.powers_value n hx)
    exact ⟨ht.1.congr he,ht.2.trans (integral_congr_ae he)⟩
  intro n
  let Q := P.powers n
  have hh := h.gradient_control Q.toDensity Q.square.toDensity Q.square_control
  refine ⟨_,h.dissipates Q.square.toDensity,?_⟩
  filter_upwards [hh,h.range] with t ht hb
  obtain ⟨d,hd,he⟩ := ht
  exact ⟨d,spatial_congr hd (hb.mono fun x hx => P.powers_value n hx)
    (fun _ => EventuallyEq.rfl),he⟩
theorem original_powers (h₀ : U a = asL2 (volume.restrict Ω) u₀)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hl : 0 < l) :
    ∃ Y, Sobolev.PowerFlow Ω a b u Y ∧ Y 0 a = ∫ x in Ω, u₀ x := by
  let P := PositiveDensity.identity l r hl
  refine ⟨_,h.powerFlow P,?_⟩
  rw [h₀]
  exact P.cost_asL2 hu₀
theorem logFlow {m : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hm : ∀ᵐ t ∂volume.restrict (Ioo a b), m ≤ (∫ x in Ω, u (x,t))) :
    ∃ Y, Sobolev.LogFlow Ω a b m r u Y := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let P := PositiveDensity.logarithm l r hl hr
  refine ⟨_,?_,h.powerFlow P,_,h.dissipates P.toDensity,?_⟩
  · filter_upwards [h.graph.2.2,h.range,hm] with t ht ht' hu
    exact ⟨ht.1.integrable (by norm_num),hu,
      ht'.mono fun x hx => ⟨hl.trans_le hx.1,hx.2⟩⟩
  apply h.gradient_control P.toDensity P.toDensity
  intro x _
  change (-(x⁻¹)) ^ 2 ≤ (x⁻¹)^2
  rw [neg_sq]
end BoundedCurve
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
variable {hΩ : Bornology.IsBounded Ω} {ho : IsOpen Ω}
    {a b l r Λ : ℝ} {U : ℝ → ScalarSpace Ω}
lemma inverse_gradient_l2 {δ : ℝ} (hδ : 0 < δ)
    (hu : MemLp u 2 (cylinder Ω T)) (hb : ∀ᵐ p ∂cylinder Ω T, δ ≤ u p)
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) (i) :
    MemLp (fun p => (u p)⁻¹ * g p i) 2 (cylinder Ω T) := by
  have hm : AEStronglyMeasurable (fun p => (u p)⁻¹) (cylinder Ω T) :=
    hu.aemeasurable.inv.aestronglyMeasurable
  apply memL2_mul hm (C := δ⁻¹) _ (hg i)
  filter_upwards [hb] with p hp
  rw [abs_of_pos (inv_pos.mpr (hδ.trans_le hp))]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hp
lemma entropy_integral (hl : 0 < l) (r : ℝ) (hu : InGraph Ω T u g)
    (hA : Elliptic (cylinder Ω T) A 1 Λ) (hb : ∀ᵐ p ∂cylinder Ω T, l ≤ u p) :
    (∑ i, ∫ p in spaceTime Ω T, A p / u p * (g p i)^2) =
      ∫ t in Ioo 0 T, (Density.entropy l r hl).rate Ω u g A t := by
  have hi (i) : Integrable (fun p => (A p * g p i) * ((u p)⁻¹ * g p i)) (cylinder Ω T) :=
    (hA.mul (hu.2.1 i)).integrable_mul (inverse_gradient_l2 hl hu.1 hb hu.2.1 i)
  have hs : Integrable (fun p => ∑ i, (A p * g p i) * ((u p)⁻¹ * g p i)) (cylinder Ω T) :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine Eq.trans (b := ∫ p, ∑ i, (A p * g p i) * ((u p)⁻¹ * g p i) ∂cylinder Ω T) ?_ ?_
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards with p
    rw [div_eq_mul_inv]
    ring
  rw [cylinder_prod] at hs ⊢
  exact integral_prod_symm _ hs
lemma BoundedCurve.entropy_estimate
    (h : BoundedCurve hΩ ho 0 T l r Λ u g A U)
    (h₀ : U 0 = asL2 (volume.restrict Ω) u₀)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (hl : 0 < l) :
    (∀ᵐ t ∂timeMeasure T, (∫ x in Ω, u (x,t) * Real.log (u (x,t))) ≤
      ∫ x in Ω, u₀ x * Real.log (u₀ x)) ∧
    (∫ t in Ioo 0 T, (Density.entropy l r hl).rate Ω u g A t) ≤
      (∫ x in Ω, u₀ x * Real.log (u₀ x)) + volume.real Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let P := Density.entropy l r hl
  have hT := h.evolution.lt
  have he : P.cost (U 0) = ∫ x in Ω, u₀ x * Real.log (u₀ x) := by
    rw [h₀]
    exact P.cost_asL2 hu₀
  constructor
  · filter_upwards [h.cost_trace P,ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
    exact ht.2.symm.trans_le ((h.cost_antitone P ⟨le_rfl,hT.le⟩ (Ioo_subset_Icc_self ht')
      ht'.1.le).trans_eq he)
  have hb := h.all_range T ⟨hT.le,le_rfl⟩
  have hi := (P.value_l2 (Lp.memLp (U T)) hb).integrable (by norm_num)
  have hlo : -volume.real Ω ≤ P.cost (U T) := by
    have hh : (∫ _ in Ω, (-1:ℝ)) ≤ P.cost (U T) :=
      integral_mono_ae (integrable_const _) hi
        (hb.mono fun x hx => Density.entropy_lower (hl.trans_le hx.1))
    simpa only [setIntegral_const,smul_eq_mul,mul_neg,mul_one] using hh
  have hle := (h.dissipates P).2 0 T le_rfl hT le_rfl
  simp only [he] at hle
  change (∫ t in Ioo 0 T, P.rate Ω u g A t) ≤ _
  linarith only [hle,hlo]
theorem Neumann.boundedFlow (h : Neumann Ω T u₀ u (fun p i => A p * g p i))
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) {δ L : ℝ} (hδ : 0 < δ)
    (hb : ∀ᵐ x ∂volume.restrict Ω, δ ≤ u₀ x ∧ u₀ x ≤ L)
    (hu : InGraph Ω T u g) (hA : Elliptic (cylinder Ω T) A 1 Λ) :
    BoundedFlow Ω T u₀ u g A δ L := by
  have hΩ' := hΩ.2.2.1
  have hs := h.bounds hΩ' hΩ.1 hT hu₀ hu hA hb
  have hm := h.mass hΩ' hT hu₀ hu.1 (fun i => hA.mul (hu.2.1 i))
  obtain ⟨U,h₀,hv⟩ := h.curve hΩ' hΩ.1 hT hu₀ hu hA hs
  obtain ⟨he,hd⟩ := hv.entropy_estimate h₀ hu₀ hδ
  refine ⟨hs,hm,hv.original_powers h₀ hu₀ hδ,?_,he,?_⟩
  · intro a m K ha haT _hm hK hm₀ hup
    exact (hv.later ha haT hup).logFlow hδ hK
      (ae_mono (timeSet_mono ha le_rfl) (hm.mono fun t ht => hm₀.trans_eq ht.symm))
  exact (entropy_integral hδ L hu hA (hs.mono fun _ hp => hp.1)).trans_le hd
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
theorem bounded_closed (hΩ : IsBoundedLipschitzDomain Ω) : BoundedTheory Ω := by
  intro u₀ u A g δ L Λ he hi hδ hb hu ha
  exact he.boundedFlow hΩ zero_lt_one hi hδ hb hu ha
theorem start_closed (hΩ : IsBoundedLipschitzDomain Ω) {a : Bool → Sp N}
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    ∃ x y, Diagonal Ω (fun i => scaled Ω (a i)) x y :=
  scaled_exists hΩ (bounded_closed hΩ) ha
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
section SpatialShift
local instance interior_addHaar (n : ℕ) :
    (volume : Measure (E (n+1) × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure (E (n+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
variable {S W : Set (E (N+1) × ℝ)} {w : E (N+1) × ℝ}
theorem shift_memL2 (hf : MemLp u 2 (volume.restrict W))
    (h : ∀ p ∈ S, p+w ∈ W) :
    MemLp (fun p => u (p+w)) 2 (volume.restrict S) := by
  have h' : (fun x => x+w) '' S ⊆ W := image_subset_iff.mpr h
  exact (hf.mono_measure (Measure.restrict_mono h' le_rfl)).comp_measurePreserving
    ((measurePreserving_add_right volume w).restrict_image_emb
      (MeasurableEquiv.addRight w).measurableEmbedding S)
theorem shift_integral (u : E (N+1) × ℝ → ℝ) (S : Set (E (N+1) × ℝ)) (w : E (N+1) × ℝ) :
    (∫ x in S, u (x+w)) = ∫ x in (fun y => y+w) '' S, u x :=
  ((measurePreserving_add_right volume w).setIntegral_image_emb
    (MeasurableEquiv.addRight w).measurableEmbedding u S).symm
theorem shift_square_le (hf : MemLp u 2 (volume.restrict W))
    (h : ∀ p ∈ S, p+w ∈ W) :
    (∫ p in S, u (p+w)^2) ≤ ∫ p in W, u p^2 := by
  rw [shift_integral (fun p => u p^2)]
  exact setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun x hx => (image_subset_iff.mpr h) hx)
theorem shift_fderiv (hφ : ContDiff ℝ 1 φ) (w p : E (N+1) × ℝ) :
    fderiv ℝ (fun x => φ (x+w)) p = fderiv ℝ φ (p+w) := by
  have h := ((hφ.differentiable one_ne_zero) (p+w)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const w)
  exact h.fderiv
theorem LocalGraph.shift (hu : LocalGraph D I u g)
    (hb : Bornology.IsBounded (D ×ˢ I)) (h : ∀ p ∈ D' ×ˢ I', p+w ∈ D ×ˢ I) :
    LocalGraph D' I' (fun p => u (p+w)) (fun p => g (p+w)) := by
  obtain ⟨hu,hg,F,hF,ht,hs⟩ := hu
  refine ⟨shift_memL2 hu h, fun i => shift_memL2 (hg i) h,
    fun n p => F n (p+w), fun n => (hF n).comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => shift_square_le ((memL2_continuous hb (hF n).continuous).sub hu) h)
  · intro i
    have h' (n : ℕ) (p : E (N+1) × ℝ) :
        partialX (fun y => F n (y+w)) p i = partialX (F n) (p+w) i := by
      rw [partialX, shift_fderiv (hF n)]
      rfl
    simp only [h']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs i)
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => shift_square_le
        ((memL2_continuous hb (continuous_partialX (hF n) i)).sub (hg i)) h)
end SpatialShift
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
def timeTranslate {Y : Type*} (a : ℝ) (f : E (N+1) × ℝ → Y) (p : E (N+1) × ℝ) :=
  f (p + (0,a))
section WindowAlgebra
variable {a b : ℝ} {u₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
theorem timeTranslate_smooth (hφ : ContDiff ℝ 1 φ) (a : ℝ) :
    ContDiff ℝ 1 (timeTranslate a φ) := hφ.comp (contDiff_id.add contDiff_const)
theorem timeTranslate_partialT (hφ : ContDiff ℝ 1 φ) (a : ℝ) :
    partialT (timeTranslate a φ) = timeTranslate a (partialT φ) := by
  funext p
  unfold partialT timeTranslate
  rw [shift_fderiv hφ]
theorem timeTranslate_partialX (hφ : ContDiff ℝ 1 φ) (a : ℝ) :
    partialX (timeTranslate a φ) = timeTranslate a (partialX φ) := by
  funext p i
  unfold partialX timeTranslate
  rw [shift_fderiv hφ]
theorem timeTranslate_window (Ω : Set (E (N+1))) (a b : ℝ) :
    (fun p => p + ((0,a) : E (N+1) × ℝ)) '' spaceTime Ω (b-a) = Ω ×ˢ Ioo a b := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨p - (0,a),?_,sub_add_cancel _ _⟩
    simp only [spaceTime,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
theorem timeTranslate_integral (Ω : Set (E (N+1))) (a b : ℝ) (f : E (N+1) × ℝ → ℝ) :
    (∫ p in spaceTime Ω (b-a), timeTranslate a f p) = ∫ p in Ω ×ˢ Ioo a b, f p := by
  unfold timeTranslate
  rw [shift_integral, timeTranslate_window]
theorem timeTranslate_memL2 (hf : MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
    MemLp (timeTranslate a u) 2 (cylinder Ω (b-a)) :=
  shift_memL2 hf (fun _ hp => timeTranslate_window Ω a b ▸ mem_image_of_mem _ hp)
theorem LocalGraph.timeTranslate (hg : LocalGraph Ω (Ioo a b) u g)
    (hb : Bornology.IsBounded Ω) :
    InGraph Ω (b-a) (timeTranslate a u) (timeTranslate a g) :=
  hg.shift (hb.prod (Metric.isBounded_Ioo _ _))
    (fun _ hp => timeTranslate_window Ω a b ▸ mem_image_of_mem _ hp)
end WindowAlgebra
section TimeMoments
variable {a b : ℝ} {u₀ : E (N+1) → ℝ} {η : ℝ → ℝ}
theorem window_integrable_mul {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {S : Set X} {f l : X → ℝ}
    (hb : Bornology.IsBounded S) (hm : MeasurableSet S)
    (hf : IntegrableOn f S μ) (hl : Continuous l) :
    IntegrableOn (fun p => f p * l p) S μ := by
  obtain ⟨K,hK⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hl.continuousOn
  exact hf.mul_bdd hl.aestronglyMeasurable
    (ae_restrict_of_forall_mem hm (fun p hp => hK p (subset_closure hp)))
def windowTest (φ : E (N+1) × ℝ → ℝ) (η : ℝ → ℝ) (p : E (N+1) × ℝ) :=
  φ p * η p.2
theorem windowTest_smooth (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) :
    ContDiff ℝ 1 (windowTest φ η) := hφ.mul (hη.comp contDiff_snd)
theorem windowTest_partialT (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (p : E (N+1) × ℝ) :
    partialT (windowTest φ η) p = partialT φ p * η p.2 + φ p * deriv η p.2 :=
  (time_derivative (windowTest_smooth hφ hη) p.1 p.2).unique
    ((time_derivative hφ p.1 p.2).mul (hη.differentiable one_ne_zero p.2).hasDerivAt)
theorem windowTest_partialX (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (windowTest φ η) p i = partialX φ p i * η p.2 := by
  rw [← slice_grad (windowTest_smooth hφ hη) p.1 p.2 i, ← slice_grad hφ p.1 p.2 i]
  have hf : ContDiff ℝ 1 (fun x => φ (x,p.2)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hd := ((hf.differentiable one_ne_zero p.1).hasFDerivAt.mul_const (η p.2)).fderiv
  unfold grad windowTest
  rw [hd, smul_apply, smul_eq_mul, mul_comm]
def windowFlux (F : E (N+1) × ℝ → Fin (N+1) → ℝ) (φ : E (N+1) × ℝ → ℝ)
    (p : E (N+1) × ℝ) := ∑ i, F p i * partialX φ p i
def windowDefect (u : E (N+1) × ℝ → ℝ) (F : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (φ : E (N+1) × ℝ → ℝ) (p : E (N+1) × ℝ) := windowFlux F φ p - u p * partialT φ p
theorem windowFlux_integrable (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T)) (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (windowFlux F φ) (spaceTime Ω T) := by
  apply integrable_finsetSum
  intro i _
  exact window_integrable_mul (cylinder_bounded hb _) (ho.prod isOpen_Ioo).measurableSet
    (hF i) (continuous_partialX hφ i)
theorem windowDefect_integrable (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T)) (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (windowDefect u F φ) (spaceTime Ω T) :=
  (windowFlux_integrable hb ho hF hφ).sub
    (window_integrable_mul (cylinder_bounded hb _) (ho.prod isOpen_Ioo).measurableSet
      hu (continuous_partialT hφ))
theorem windowDefect_test (u : E (N+1) × ℝ → ℝ)
    (F : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (p : E (N+1) × ℝ) :
    windowDefect u F (windowTest φ η) p =
      windowDefect u F φ p * η p.2 - (u p * φ p) * deriv η p.2 := by
  unfold windowDefect windowFlux
  rw [windowTest_partialT hφ hη]
  simp only [windowTest_partialX hφ hη, ← mul_assoc, ← Finset.sum_mul]
  ring
theorem Neumann.window_balance (h : Neumann Ω T u₀ u F) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T))
    (hφ : ContDiff ℝ 1 φ) (ht : ∀ x ∈ Ω, φ (x,T) = 0) :
    (∫ p in spaceTime Ω T, windowDefect u F φ p) = ∫ x in Ω, u₀ x * φ (x,0) := by
  unfold windowDefect
  rw [integral_sub (windowFlux_integrable hb ho hF hφ)
    (window_integrable_mul (cylinder_bounded hb _) (ho.prod isOpen_Ioo).measurableSet
      hu (continuous_partialT hφ)), h φ hφ ht]
  unfold windowFlux
  ring
end TimeMoments
section WindowEquation
variable {u₀ : E (N+1) → ℝ}
theorem window_separate {I : Set ℝ} (h : IntegrableOn u (Ω ×ˢ I)) :
    (∫ p in Ω ×ˢ I, u p) = ∫ t in I, ∫ x in Ω, u (x,t) := by
  unfold IntegrableOn at h
  rw [spatial_prod_eq] at h ⊢
  exact integral_prod_symm _ h
theorem Neumann.window_moment (h : Neumann Ω T u₀ u F) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hT : 0 < T) (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T))
    (hφ : ContDiff ℝ 1 φ) (ht : ∀ x ∈ Ω, φ (x,T) = 0) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T), (∫ x in Ω, u (x,a) * φ (x,a)) =
      (∫ x in Ω, u₀ x * φ (x,0)) - ∫ t in (0 : ℝ)..a, ∫ x in Ω, windowDefect u F φ (x,t) := by
  have hb' := cylinder_bounded hb T
  have hm : MeasurableSet (spaceTime Ω T) := (ho.prod isOpen_Ioo).measurableSet
  have h₁ := window_integrable_mul hb' hm hu hφ.continuous
  have h₂ := windowDefect_integrable hb ho hu hF hφ
  apply scalar_moment hT (time_integral_of_product h₁) (time_integral_of_product h₂)
  intro η hη _
  have htest := h.window_balance hb ho hu hF (windowTest_smooth hφ hη)
    (fun x hx => by simp only [windowTest,ht x hx,zero_mul])
  have h₃ := window_integrable_mul hb' hm h₁
    ((hη.continuous_deriv le_rfl).comp continuous_snd)
  have h₄ := window_integrable_mul hb' hm h₂ (hη.continuous.comp continuous_snd)
  have h₅ : (∫ x in Ω, u₀ x * windowTest φ η (x,0)) = (∫ x in Ω, u₀ x * φ (x,0)) * η 0 := by
    simp only [windowTest,← mul_assoc,integral_mul_const]
  simp only [Function.comp_def] at h₃ h₄
  simp_rw [windowDefect_test u F hφ hη] at htest
  rw [integral_sub h₄ h₃, h₅, spaceTime, time_separate h₄ (f := windowDefect u F φ) (z := η) (fun _ => rfl),
    time_separate h₃ (f := fun p => u p * φ p) (z := deriv η) (fun _ => rfl)] at htest
  linarith only [htest]
def WindowIdentity (Ω : Set (E (N+1))) (a T : ℝ)
    (u : E (N+1) × ℝ → ℝ) (F : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (φ : E (N+1) × ℝ → ℝ) : Prop :=
  (∫ p in Ω ×ˢ Ioo a T, u p * partialT φ p) =
    (∫ p in Ω ×ˢ Ioo a T, ∑ i, F p i * partialX φ p i) -
    (∫ x in Ω, u (x,a) * φ (x,a))
theorem Neumann.window_single_test (h : Neumann Ω T u₀ u F) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hT : 0 < T) (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T))
    (hφ : ContDiff ℝ 1 φ) (ht : ∀ x ∈ Ω, φ (x,T) = 0) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T), WindowIdentity Ω a T u F φ := by
  have h₁ := windowDefect_integrable hb ho hu hF hφ
  have hi := time_integral_of_product h₁
  have h₂ := h.window_balance hb ho hu hF hφ ht
  rw [spaceTime, window_separate h₁] at h₂
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h.window_moment hb ho hT hu hF hφ ht]
    with a ha h₃
  have hs := Ioo_subset_Ioo ha.1.le (le_refl T)
  have hw : Ω ×ˢ Ioo a T ⊆ spaceTime Ω T := Set.prod_mono (Subset.refl _) hs
  have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.1.le).mpr
    (hi.mono_set (Ioo_subset_Ioo le_rfl ha.2.le))
  have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2.le).mpr (hi.mono_set hs)
  have he := intervalIntegral.integral_add_adjacent_intervals hl hr
  rw [intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← window_separate (h₁.mono_set hw), h₂] at he
  have h₄ : (∫ p in Ω ×ˢ Ioo a T, windowDefect u F φ p) = ∫ x in Ω, u (x,a) * φ (x,a) := by
    rw [h₃]
    linarith
  have hi' := window_integrable_mul (cylinder_bounded hb T) (ho.prod isOpen_Ioo).measurableSet
    hu (continuous_partialT hφ)
  unfold windowDefect at h₄
  rw [integral_sub ((windowFlux_integrable hb ho hF hφ).mono_set hw) (hi'.mono_set hw)] at h₄
  unfold windowFlux at h₄
  unfold WindowIdentity
  linarith only [h₄]
end WindowEquation
section SeparableTesting
theorem window_dense_sequence {X Y : Type*} [Nonempty X] [MetricSpace Y]
    [SecondCountableTopology Y] (J : X → Y) :
    ∃ ψ : ℕ → X, ∀ φ : X, ∃ k : ℕ → ℕ,
      Tendsto (fun n => J (ψ (k n))) atTop (𝓝 (J φ)) := by
  let _ : Nonempty (Set.range J) := ⟨⟨J (Classical.arbitrary X), mem_range_self _⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Set.range J)
  choose ψ hψ using fun n => (d n).property
  refine ⟨ψ,?_⟩
  intro φ
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd ⟨J φ,mem_range_self _⟩)
  choose k hk using hs
  refine ⟨k,?_⟩
  have h₁ := (continuous_subtype_val.tendsto _).comp ht
  have h₂ : (fun n => J (ψ (k n))) = (fun n => (s n).val) :=
    funext fun n => (hψ _).trans (congrArg Subtype.val (hk n))
  rw [h₂]
  exact h₁
theorem window_integral_limit {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] {μ : Measure X}
    {S : Set X} {K : Set Y} [CompactSpace K] {τ : X → Y} {f l : X → ℝ} {v : ℕ → X → ℝ}
    {g : C(K, ℝ)} {j : ℕ → C(K, ℝ)}
    (hb : Bornology.IsBounded S) (hm : MeasurableSet S)
    (hf : IntegrableOn f S μ) (hl : Continuous l) (hv : ∀ n, Continuous (v n))
    (ht : ∀ x ∈ S, τ x ∈ K) (hs : ∀ x (hx : x ∈ S), l x = g ⟨τ x, ht x hx⟩)
    (hj : ∀ n x (hx : x ∈ S), v n x = j n ⟨τ x, ht x hx⟩)
    (he : Tendsto j atTop (𝓝 g)) :
    Tendsto (fun n => ∫ x in S, f x * v n x ∂μ) atTop
      (𝓝 (∫ x in S, f x * l x ∂μ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h₀ := (tendsto_iff_dist_tendsto_zero.mp he).const_mul (∫ x in S, ‖f x‖ ∂μ)
  rw [mul_zero] at h₀
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h₀
  intro n
  have hv' := window_integrable_mul hb hm hf (hv n)
  have hl' := window_integrable_mul hb hm hf hl
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hv' hl', ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hv'.sub hl').norm (hf.norm.mul_const _)
  filter_upwards [ae_restrict_mem hm] with x hx
  change ‖f x * v n x - f x * l x‖ ≤ ‖f x‖ * dist (j n) g
  rw [← mul_sub,norm_mul,← dist_eq_norm,hj n x hx,hs x hx]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (norm_nonneg _)
end SeparableTesting
section WindowJet
abbrev WindowTrial (Ω : Set (E (N+1))) (T : ℝ) :=
  {φ : E (N+1) × ℝ → ℝ // ContDiff ℝ 1 φ ∧ ∀ x ∈ Ω, φ (x,T) = 0}
def windowJet (K : Set (E (N+1) × ℝ)) (φ : WindowTrial Ω T) :
    C(K, ℝ) × C(K, ℝ) × (Fin (N+1) → C(K, ℝ)) :=
  (⟨fun p => φ.val p, φ.property.1.continuous.comp continuous_subtype_val⟩,
    ⟨fun p => partialT φ.val p, (continuous_partialT φ.property.1).comp continuous_subtype_val⟩,
    fun i => ⟨fun p => partialX φ.val p i,
      (continuous_partialX φ.property.1 i).comp continuous_subtype_val⟩)
variable {K : Set (E (N+1) × ℝ)} [CompactSpace K] {a : ℝ}
    {χ : WindowTrial Ω T} {Φ : ℕ → WindowTrial Ω T}
theorem window_limit (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hK : spaceTime Ω T ⊆ K) (ha : a ∈ Ioo 0 T)
    (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T))
    (hua : IntegrableOn (fun x => u (x,a)) Ω)
    (hlim : Tendsto (fun n => windowJet K (Φ n)) atTop (𝓝 (windowJet K χ)))
    (h : ∀ n, WindowIdentity Ω a T u F (Φ n).val) : WindowIdentity Ω a T u F χ.val := by
  let W := Ω ×ˢ Ioo a T
  have hw : W ⊆ spaceTime Ω T :=
    Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo ha.1.le le_rfl)
  have hb' := (cylinder_bounded hb T).subset hw
  have hm : MeasurableSet W := (ho.prod isOpen_Ioo).measurableSet
  have h₁ := window_integral_limit (τ := fun x => (x,a))
    (g := (windowJet K χ).1) (j := fun n => (windowJet K (Φ n)).1)
    hb ho.measurableSet hua
    (χ.property.1.continuous.comp (continuous_id.prodMk continuous_const))
    (fun n => (Φ n).property.1.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x hx => hK ⟨hx,ha⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) hlim.fst_nhds
  have h₂ := window_integral_limit (τ := id)
    (g := (windowJet K χ).2.1) (j := fun n => (windowJet K (Φ n)).2.1)
    hb' hm (hu.mono_set hw)
    (continuous_partialT χ.property.1) (fun n => continuous_partialT (Φ n).property.1)
    (fun x hx => hK (hw hx)) (fun _ _ => rfl) (fun _ _ _ => rfl) hlim.snd_nhds.fst_nhds
  have h₃ (i : Fin (N+1)) := window_integral_limit (τ := id)
    (g := (windowJet K χ).2.2 i) (j := fun n => (windowJet K (Φ n)).2.2 i)
    hb' hm ((hF i).mono_set hw)
    (continuous_partialX χ.property.1 i) (fun n => continuous_partialX (Φ n).property.1 i)
    (fun x hx => hK (hw hx)) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (tendsto_pi_nhds.mp hlim.snd_nhds.snd_nhds i)
  have h₄ (ψ : WindowTrial Ω T) :
      (∫ p in Ω ×ˢ Ioo a T, ∑ i, F p i * partialX ψ.val p i) =
        ∑ i, ∫ p in Ω ×ˢ Ioo a T, F p i * partialX ψ.val p i :=
    integral_finsetSum _ fun i _ => window_integrable_mul hb' hm ((hF i).mono_set hw)
      (continuous_partialX ψ.property.1 i)
  have h₅ := (tendsto_finsetSum Finset.univ (fun i _ => h₃ i)).sub h₁
  unfold WindowIdentity
  rw [h₄ χ]
  apply tendsto_nhds_unique h₂
  apply h₅.congr
  intro n
  rw [← h₄ (Φ n)]
  exact (h n).symm
end WindowJet
section WindowTranslation
variable {u₀ : E (N+1) → ℝ}
theorem Neumann.window_all_tests (h : Neumann Ω T u₀ u F)
    (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T)) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T), ∀ φ : E (N+1) × ℝ → ℝ, ContDiff ℝ 1 φ →
      (∀ x ∈ Ω, φ (x,T) = 0) → WindowIdentity Ω a T u F φ := by
  let K := closure (spaceTime Ω T)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (cylinder_bounded hb T).isCompact_closure
  let _ : Nonempty (WindowTrial Ω T) := ⟨⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩⟩
  obtain ⟨ψ,hψ⟩ := window_dense_sequence (windowJet (Ω := Ω) (T := T) K)
  have h₁ := ae_all_iff.mpr (fun n => h.window_single_test hb ho hT hu hF
    (ψ n).property.1 (ψ n).property.2)
  have h₂ : ∀ᵐ a ∂volume.restrict (Ioo 0 T), IntegrableOn (fun x => u (x,a)) Ω := by
    unfold IntegrableOn spaceTime at hu
    rw [spatial_prod_eq] at hu
    exact hu.prod_left_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h₁,h₂] with a ha h₁ h₂
  intro φ hφ ht
  let χ : WindowTrial Ω T := ⟨φ,hφ,ht⟩
  obtain ⟨k,hk⟩ := hψ χ
  exact window_limit (χ := χ) (Φ := fun n => ψ (k n)) hb ho subset_closure ha
    hu hF h₂ hk (fun n => h₁ (k n))
theorem window_translate
    (h : ∀ φ : E (N+1) × ℝ → ℝ, ContDiff ℝ 1 φ →
      (∀ x ∈ Ω, φ (x,T) = 0) → WindowIdentity Ω a T u F φ) :
    Neumann Ω (T-a) (fun x => u (x,a)) (timeTranslate a u) (timeTranslate a F) := by
  intro φ hφ ht
  have hψ := timeTranslate_smooth hφ (-a)
  have h₁ : ∀ x ∈ Ω, timeTranslate (-a) φ (x,T) = 0 := by
    intro x hx
    simpa only [timeTranslate,Prod.mk_add_mk,add_zero,← sub_eq_add_neg] using ht x hx
  have h₂ := h _ hψ h₁
  unfold WindowIdentity at h₂
  rw [← timeTranslate_integral Ω a T, ← timeTranslate_integral Ω a T] at h₂
  simp only [timeTranslate_partialT hφ, timeTranslate_partialX hφ, timeTranslate,
    add_assoc, Prod.mk_add_mk, add_neg_cancel, add_zero, Prod.mk_zero_zero] at h₂
  exact h₂
theorem Neumann.positive_windows (h : Neumann Ω T u₀ u F)
    (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T)) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T),
      Neumann Ω (T-a) (fun x => u (x,a)) (timeTranslate a u) (timeTranslate a F) :=
  (h.window_all_tests hb ho hT hu hF).mono fun _ ht => window_translate ht
end WindowTranslation
theorem positive_window_slices (hT : 0 < T)
    (hg : ∀ a ∈ Ioo 0 T, LocalGraph Ω (Ioo a T) u g) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T), MemLp (fun x => u (x,a)) 2 (volume.restrict Ω) := by
  let b (n : ℕ) := (1/2:ℝ)^n * (T/2)
  have hpos (n : ℕ) : b n ∈ Ioo 0 T := by
    unfold b
    exact ⟨by positivity,(mul_le_of_le_one_left (half_pos hT).le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (half_lt_self hT)⟩
  have hcover : Ioo 0 T = ⋃ n : ℕ, Ioo (b n) T := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos ha.1 (half_pos hT))
        (by norm_num : (1/2:ℝ) < 1)
      exact ⟨n,(lt_div_iff₀ (half_pos hT)).mp hn,ha.2⟩
    · rintro ⟨n,hn⟩
      exact ⟨(hpos n).1.trans hn.1,hn.2⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro n
  have h := (hg (b n) (hpos n)).1
  rw [spatial_prod_eq] at h
  exact ae_memL2_slice h
theorem Neumann.energy_windows {u₀ : E (N+1) → ℝ} (h : Neumann Ω T u₀ u F)
    (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hu : IntegrableOn u (spaceTime Ω T))
    (hF : ∀ i, IntegrableOn (fun p => F p i) (spaceTime Ω T))
    (hg : ∀ a ∈ Ioo 0 T, LocalGraph Ω (Ioo a T) u g)
    (hf : ∀ a ∈ Ioo 0 T, ∀ i, MemLp (fun p => F p i) 2 (volume.restrict (Ω ×ˢ Ioo a T))) :
    ∀ᵐ a ∂volume.restrict (Ioo 0 T),
      MemLp (fun x => u (x,a)) 2 (volume.restrict Ω) ∧
      InGraph Ω (T-a) (timeTranslate a u) (timeTranslate a g) ∧
      (∀ i, MemLp (fun p => timeTranslate a F p i) 2 (cylinder Ω (T-a))) ∧
      Neumann Ω (T-a) (fun x => u (x,a)) (timeTranslate a u) (timeTranslate a F) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,positive_window_slices hT hg,
    h.positive_windows hb ho hT hu hF] with a ha hm he
  exact ⟨hm,(hg a ha).timeTranslate hb,fun i => timeTranslate_memL2 (hf a ha i),he⟩
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω D D' U U' : Set (E (N+1))} {I I' : Set ℝ} {T : ℝ}
    {u v φ ψ A : E (N+1) × ℝ → ℝ} {g G F : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {z : E (N+1) × ℝ} {r R a : ℝ}
def PositiveEnergy (Ω : Set (E (N+1))) (T : ℝ)
    (u : E (N+1) × ℝ → ℝ) (g F : E (N+1) × ℝ → Fin (N+1) → ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict (Ioo 0 T),
    MemLp (fun x => u (x,a)) 2 (volume.restrict Ω) ∧
    InGraph Ω (T-a) (timeTranslate a u) (timeTranslate a g) ∧
    (∀ i, MemLp (fun p => timeTranslate a F p i) 2 (cylinder Ω (T-a))) ∧
    Neumann Ω (T-a) (fun x => u (x,a)) (timeTranslate a u) (timeTranslate a F)
namespace Compactness
variable {d : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N}
theorem Diagonal.positive_energy (h : Diagonal Ω d x y) (hΩ : IsBoundedLipschitzDomain Ω)
    (i : Bool) : PositiveEnergy Ω 1 (x i) (y i) (diagFlux (x (!i)) (y i)) :=
  (h.law i).energy_windows hΩ.2.2.1 hΩ.1 zero_lt_one (h.weak i).1 (h.flux i)
    (fun _ ha => late_graph hΩ ha.1 (h.graph i)) (fun _ ha => h.flux_late hΩ ha.1 i)
end Compactness
end CrossDiffusion.Parabolic
end
end

/- Construction of the auxiliary pair and its positive-time energy windows. -/
open MeasureTheory Set Filter OMA.S_arxiv_2304_04329
open CrossDiffusion.Parabolic CrossDiffusion.Parabolic.Compactness

theorem OMA.solution : OMA.R_arxiv_2304_04329_R1_H2_R1.H3 := by
  intro n Ω a hΩ ha
  obtain ⟨u,g,w⟩ := start_closed hΩ ha
  refine ⟨u,g,fun i => ?_⟩
  refine ⟨w.pos i,w.ent i,w.weak i,w.flux i,w.integrable_product i,w.law i,
    ?_,?_,?_,?_,diagonal_weighted w⟩
  · intro hm
    have h0 : (∫ x in Ω, scaled Ω (a i) x) ≤ 0 := by
      unfold scaled
      rw [integral_const_mul,hm,mul_zero]
    have hz := w.zero_of_mass (i := i) h0
    have hg := weighted_zero hΩ (w.graph i) hz
    filter_upwards [hz,hg] with p hp hq
    exact ⟨hp,hq⟩
  · intro t ht
    obtain ⟨C,_,hc⟩ := (w.upper i).late_bdd hΩ ht.1
    have hp := ae_mono (late_sub ht.1.le) (w.pos i)
    by_cases hm : 0 < (∫ x in Ω, a i x)
    · have h0 : 0 < ∫ x in Ω, scaled Ω (a i) x := by
        unfold scaled
        rw [integral_const_mul]
        exact mul_pos (Sobolev.volume_pos_of_open hΩ.1 hΩ.2.2.1 hΩ.2.1) hm
      obtain ⟨δ,hδ,hl⟩ := w.lower i h0 t ht.1 ht.2
      refine ⟨δ,C,hδ,?_⟩
      filter_upwards [hp,hc,hl] with p hn h h'
      exact ⟨hn,(le_abs_self _).trans h,fun _ => h'⟩
    · refine ⟨1,C,zero_lt_one,?_⟩
      filter_upwards [hp,hc] with p hn h
      exact ⟨hn,(le_abs_self _).trans h,fun h' => (hm h').elim⟩
  · exact fun _ ht => (late_graph hΩ ht.1 (w.graph i)).timeTranslate hΩ.2.2.1
  · filter_upwards [w.positive_energy hΩ i] with t h
    exact ⟨h.1,h.2.2.1,h.2.2.2⟩
