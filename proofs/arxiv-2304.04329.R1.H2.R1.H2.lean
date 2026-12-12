import OMAReductions.R_arxiv_2304_04329_R1_H2_R1

/-
Scalar correction for the sum equation on a translated time interval.
The statement takes exterior control as an explicit hypothesis. The proof
uses the clipped coefficient and returns a small continuous correction,
a small gradient error and a positive interval of exact early agreement.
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
theorem nash_support (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E (N+1) → ℝ) (S : Set (E (N+1))),
      ContDiff ℝ 1 f → MeasurableSet S → S ⊆ Ω → (∀ x ∈ Ω, x ∉ S → f x = 0) →
      (∫ x in Ω, f x ^ 2) ≤
        K * (dirichlet Ω (grad f) + (∫ x in Ω, f x ^ 2)) * (volume.real S) ^ (2 / (N+1:ℝ)) := by
  obtain ⟨K,hK,h⟩ := nash_smooth hΩ
  refine ⟨K,hK,?_⟩
  intro f S hf hS hs hz
  let Y := ∫ x in Ω, f x ^ 2
  let m := ∫ x in Ω, |f x|
  let D := dirichlet Ω (grad f)
  have hY : 0 ≤ Y := integral_nonneg (fun _ => sq_nonneg _)
  have hm : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
  have hD : 0 ≤ D := dirichlet_nonneg _ _
  have hV : 0 ≤ volume.real S := measureReal_nonneg
  have heq : m = ∫ x in S, |f x| := by
    change (∫ x in Ω, |f x|) = _
    have hs' : (∫ x in Ω, S.indicator (fun x => |f x|) x) = ∫ x in S, |f x| := by
      rw [setIntegral_indicator hS, inter_eq_self_of_subset_right hs]
    refine Eq.trans (setIntegral_congr_fun hΩ.1.measurableSet ?_) hs'
    intro x hx
    by_cases hxs : x ∈ S
    · simp [hxs]
    · simp [hxs, hz x hx hxs]
  have hsB := hΩ.2.2.1.subset hs
  have hm2 : m ^ 2 ≤ volume.real S * Y := by
    rw [heq]
    by_cases hv : volume S = 0
    · simp [Measure.restrict_eq_zero.mpr hv, measureReal_def, hv]
    have hp : 0 < volume.real S := ENNReal.toReal_pos hv hsB.measure_lt_top.ne
    have hi := sq_integral_le hsB.measure_lt_top hp
      (continuous_int hsB hf.continuous.abs) (continuous_int hsB (hf.continuous.abs.pow 2))
    simp only [sq_abs] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (continuous_int hΩ.2.2.1 (hf.continuous.pow 2))
        (Eventually.of_forall (fun x => sq_nonneg (f x)))
        (Eventually.of_forall (fun _ => @hs _))) hV)
  change Y ≤ K * (D + Y) * (volume.real S) ^ (2 / (N+1:ℝ))
  by_cases hy : Y = 0
  · rw [hy]; positivity
  have hYp : 0 < Y := lt_of_le_of_ne hY (Ne.symm hy)
  let α := 2 / (N+1:ℝ)
  have hα : 0 < α := by unfold α; positivity
  have he : m ^ (4 / (N+1:ℝ)) = (m^2) ^ α := by
    rw [← Real.rpow_natCast_mul hm, show (↑(2:ℕ):ℝ) * α = 4/(N+1:ℝ) by
      unfold α; push_cast; ring]
  have ha : Y ^ (1 + α) ≤ K * (D + Y) * m ^ (4 / (N+1:ℝ)) := h f hf
  rw [Real.rpow_add hYp, Real.rpow_one, he] at ha
  have hb := Real.rpow_le_rpow (sq_nonneg m) hm2 hα.le
  rw [Real.mul_rpow hV hY] at hb
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hYp α)
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
def moment (Ω : Set (E (N+1))) (f : E (N+1) → ℝ) (p : ℝ) : ℝ :=
  ∫ x in Ω, |f x| ^ p
theorem moment_nonneg (Ω : Set (E (N+1))) (f : E (N+1) → ℝ) (p : ℝ) : 0 ≤ moment Ω f p :=
  integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (f x)) _
theorem moment_two (Ω : Set (E (N+1))) (f : E (N+1) → ℝ) :
    moment Ω f 2 = ∫ x in Ω, f x ^ 2 := by simp [moment]
theorem continuous_moment {f : E (N+1) → ℝ} (hf : Continuous f) {p : ℝ} (hp : 0 < p) :
    Continuous (fun x => |f x| ^ p) :=
  hf.abs.rpow_const (fun _ => Or.inr hp.le)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def cutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((t^2-1)/3) * Real.smoothTransition ((64-t^2)/48)
theorem cutoff_smooth : ContDiff ℝ 1 cutoff := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact (h.comp (g := Real.smoothTransition) (f := fun t : ℝ => (t^2-1)/3) (by fun_prop)).mul
    (h.comp (f := fun t : ℝ => (64-t^2)/48) (by fun_prop))
theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem cutoff_le (t : ℝ) : cutoff t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)
theorem cutoff_zero_low {t : ℝ} (ht : |t| ≤ 1) : cutoff t = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t, abs_nonneg t]), zero_mul]
theorem cutoff_zero_high {t : ℝ} (ht : 8 ≤ |t|) : cutoff t = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (x := (64-t^2)/48)
    (by nlinarith [sq_abs t]), mul_zero]
theorem cutoff_plateau {t : ℝ} (h₁ : 2 ≤ |t|) (h₂ : |t| ≤ 4) : cutoff t = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (x := (t^2-1)/3)
    (by nlinarith [sq_abs t]), Real.smoothTransition.one_of_one_le (x := (64-t^2)/48)
    (by nlinarith [sq_abs t]), one_mul]
def trunc (b t : ℝ) : ℝ := b * cutoff (t / b)
theorem trunc_smooth (b : ℝ) : ContDiff ℝ 1 (trunc b) :=
  contDiff_const.mul (cutoff_smooth.comp (f := fun t => t/b) (by fun_prop))
theorem trunc_deriv {b : ℝ} (hb : 0 < b) (t : ℝ) :
    deriv (trunc b) t = deriv cutoff (t/b) := by
  have h1 := (hasDerivAt_id' t).div_const b
  have h2 := ((cutoff_smooth.differentiable one_ne_zero) (t/b)).hasDerivAt.comp t h1
  have h3 := (h2.const_mul b).deriv
  change deriv (trunc b) t = b * (deriv cutoff (t/b) * (1/b)) at h3
  rw [h3]
  field_simp
theorem trunc_zero_low {b t : ℝ} (hb : 0 < b) (ht : |t| ≤ b) : trunc b t = 0 := by
  have h : |t/b| ≤ 1 := by rw [abs_div, abs_of_pos hb, div_le_one hb]; exact ht
  rw [trunc, cutoff_zero_low h, mul_zero]
theorem trunc_zero_high {b t : ℝ} (hb : 0 < b) (ht : 8*b ≤ |t|) : trunc b t = 0 := by
  have h : 8 ≤ |t/b| := by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]; exact ht
  rw [trunc, cutoff_zero_high h, mul_zero]
theorem trunc_plateau {b t : ℝ} (hb : 0 < b) (h₁ : 2*b ≤ |t|) (h₂ : |t| ≤ 4*b) :
    trunc b t = b := by
  have ha : 2 ≤ |t/b| := by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]; exact h₁
  have hc : |t/b| ≤ 4 := by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h₂
  rw [trunc, cutoff_plateau ha hc, mul_one]
theorem trunc_le {b : ℝ} (hb : 0 < b) (t : ℝ) : |trunc b t| ≤ |t| := by
  by_cases ht : |t| ≤ b
  · rw [trunc_zero_low hb ht, abs_zero]; exact abs_nonneg _
  rw [trunc, abs_mul, abs_of_pos hb, abs_of_nonneg (cutoff_nonneg _)]
  exact (mul_le_of_le_one_right hb.le (cutoff_le _)).trans (le_of_not_ge ht)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def level (b t : ℝ) : ℝ := if b ≤ |t| then 1 else 0
def band (b t : ℝ) : ℝ := level b t - level (16*b) t
theorem band_one {b t : ℝ} (h₁ : b ≤ |t|) (h₂ : |t| < 16*b) :
    band b t = 1 := by simp [band, level, h₁, not_le.mpr h₂]
theorem band_zero_low {b t : ℝ} (hb : 0 < b) (ht : |t| < b) :
    band b t = 0 := by
  simp [band, level, not_le.mpr ht, show ¬ 16*b ≤ |t| by linarith]
theorem band_zero_high {b t : ℝ} (hb : 0 < b) (ht : 16*b ≤ |t|) :
    band b t = 0 := by
  simp [band, level, ht, show b ≤ |t| by linarith]
theorem deriv_trunc_zero_low {b t : ℝ} (hb : 0 < b) (ht : |t| < b) :
    deriv (trunc b) t = 0 := by
  have h : trunc b =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
    exact trunc_zero_low hb (le_of_lt hx)
  rw [h.deriv_eq, deriv_const]
theorem deriv_trunc_zero_high {b t : ℝ} (hb : 0 < b) (ht : 16*b ≤ |t|) :
    deriv (trunc b) t = 0 := by
  have h : trunc b =ᶠ[𝓝 t] (fun _ => 0) := by
    have h' : 8*b < |t| := by linarith
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h')] with x hx
    exact trunc_zero_high hb (le_of_lt hx)
  rw [h.deriv_eq, deriv_const]
theorem grad_comp {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (x : E (N+1)) (i : Fin (N+1)) :
    grad (h ∘ f) x i = deriv h (f x) * grad f x i := by
  have h' := ((hh.differentiable one_ne_zero) (f x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiable one_ne_zero) x).hasFDerivAt
  unfold grad
  rw [h'.fderiv]
  rfl
theorem energy_comp {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (x : E (N+1)) :
    energy (grad (h ∘ f)) x = deriv h (f x)^2 * energy (grad f) x := by
  simp only [energy, grad_comp hf hh, mul_pow, Finset.mul_sum]
theorem band_estimate :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ b : ℝ, 0 < b → ∀ t Y : ℝ, 0 ≤ Y →
      deriv (trunc b) t ^ 2 * Y + trunc b t ^ 2 ≤
      L * (Y + t ^ 2) * band b t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-16:ℝ)) (b := 16)).exists_bound_of_continuousOn
    (cutoff_smooth.continuous_deriv le_rfl).continuousOn
  refine ⟨C^2+1, by nlinarith [sq_nonneg C], ?_⟩
  intro b hb t Y hY
  by_cases h1 : b ≤ |t|
  · by_cases h2 : |t| < 16*b
    · rw [band_one h1 h2, mul_one, trunc_deriv hb]
      have hm : t/b ∈ Icc (-16:ℝ) 16 := by
        apply abs_le.mp
        rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
        exact h2.le
      have hd : deriv cutoff (t/b) ^ 2 ≤ C^2 := by
        have ha := hC _ hm
        rw [Real.norm_eq_abs] at ha
        exact sq_le_sq.mpr (ha.trans (le_abs_self _))
      have hT := sq_le_sq.mpr (trunc_le hb t)
      nlinarith [mul_le_mul_of_nonneg_right hd hY, mul_nonneg (sq_nonneg C) (sq_nonneg t)]
    · have h' := le_of_not_gt h2
      rw [band_zero_high hb h', deriv_trunc_zero_high hb h', trunc_zero_high hb (by linarith)]
      simp
  · have h' := lt_of_not_ge h1
    rw [band_zero_low hb h', deriv_trunc_zero_low hb h', trunc_zero_low hb h'.le]
    simp
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def scale (a : ℝ) (j : ℕ) : ℝ := 2 ^ j * a
theorem scale_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < scale a j := by
  unfold scale
  positivity
theorem scale_succ (a : ℝ) (j : ℕ) : scale a (j+1) = 2 * scale a j := by
  unfold scale
  rw [pow_succ]
  ring
theorem band_sum (a t : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, band (scale a j) t) ≤ 4 := by
  let L (j) := level (scale a j) t
  let W (j) := L j + L (j+1) + L (j+2) + L (j+3)
  have hlevel (j) : 0 ≤ L j ∧ L j ≤ 1 := by
    dsimp [L, level]
    split <;> norm_num
  have hstep (j : ℕ) : band (scale a j) t = W j - W (j+1) := by
    have heq : scale a (j+4) = 16 * scale a j := by
      simp only [scale, pow_add]; ring
    change level (scale a j) t - level (16 * scale a j) t = _
    rw [← heq]
    change L j - L (j+4) = (L j + L (j+1) + L (j+2) + L (j+3)) -
      (L (j+1) + L (j+2) + L (j+3) + L (j+4))
    ring
  simp_rw [hstep]
  rw [Finset.sum_range_sub']
  unfold W
  linarith only [(hlevel 0).2, (hlevel 1).2, (hlevel 2).2, (hlevel 3).2,
    (hlevel J).1, (hlevel (J+1)).1, (hlevel (J+2)).1, (hlevel (J+3)).1]
theorem scale_cover (a t : ℝ) (J : ℕ) (hl : 2*a ≤ |t|) (hu : |t| ≤ 4 * scale a J) :
    ∃ j ∈ Finset.range (J+1), 2 * scale a j ≤ |t| ∧ |t| ≤ 4 * scale a j := by
  induction J with
  | zero =>
    exact ⟨0, by simp, by simpa [scale] using hl, hu⟩
  | succ J ih =>
    by_cases h : |t| ≤ 4 * scale a J
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)), hj'⟩
    · exact ⟨J+1, Finset.mem_range.mpr (Nat.lt_succ_self _),
        by rw [scale_succ]; linarith, hu⟩
theorem dyadic_lower {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (t : ℝ) (J : ℕ)
    (hu : |t| ≤ 4 * scale a J) :
    |t| ^ (2+α) ≤ (2*a) ^ α * t ^ 2 +
      (4:ℝ) ^ (2+α) * ∑ j ∈ Finset.range (J+1),
        scale a j ^ α * trunc (scale a j) t ^ 2 := by
  have hsum (j : ℕ) (_ : j ∈ Finset.range (J+1)) :
      0 ≤ scale a j ^ α * trunc (scale a j) t ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (scale_pos ha j).le _) (sq_nonneg _)
  by_cases hlow : 2*a ≤ |t|
  · obtain ⟨j,hj,h1,h2⟩ := scale_cover a t J hlow hu
    have hb := scale_pos ha j
    apply le_add_of_nonneg_of_le (by positivity)
    refine le_trans (Real.rpow_le_rpow (abs_nonneg _) h2 (by positivity)) ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hb.le, Real.rpow_add hb, Real.rpow_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (Finset.single_le_sum hsum hj)
    rw [trunc_plateau hb h1 h2, mul_comm]
  · have h' := le_of_not_ge hlow
    rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2) hα.le,
      Real.rpow_two, sq_abs, mul_comm (t^2)]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h' hα.le) (sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg hsum))
theorem scale_large (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    ∃ J : ℕ, ∀ x ∈ Ω, |f x| ≤ 4 * scale a J := by
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨J, hJ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (M / (4*a)))).exists
  refine ⟨J, ?_⟩
  intro x hx
  have h := hM x (subset_closure hx)
  rw [Real.norm_eq_abs] at h
  have h' := (div_le_iff₀ (by positivity : 0 < 4*a)).mp hJ
  unfold scale
  linarith
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def Hsq (Ω : Set (E (N+1))) (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ) : ℝ :=
  dirichlet Ω g + ∫ x in Ω, f x ^ 2
theorem Hsq_nonneg (Ω : Set (E (N+1))) (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ) :
    0 ≤ Hsq Ω f g := add_nonneg (dirichlet_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)
def e (f : E (N+1) → ℝ) (x : E (N+1)) : ℝ :=
  energy (grad f) x + f x^2
theorem continuous_e {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (e f) :=
  (continuous_energy hf).add (hf.continuous.pow 2)
theorem integral_e (hΩ : Bornology.IsBounded Ω) {f : E (N+1) → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Ω, e f x) = Hsq Ω f (grad f) :=
  integral_add (continuous_int hΩ (continuous_energy hf)) (continuous_int hΩ (hf.continuous.pow 2))
theorem truncation_energy (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ), 0 < a → ∀ (J : ℕ) (f : E (N+1) → ℝ), ContDiff ℝ 1 f →
      (∑ j ∈ Finset.range J, Hsq Ω (trunc (scale a j) ∘ f) (grad (trunc (scale a j) ∘ f))) ≤
        C * Hsq Ω f (grad f) := by
  obtain ⟨L,hL,h⟩ := band_estimate
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨4*L, by positivity, ?_⟩
  intro a ha J f hf
  let F (j) := trunc (scale a j) ∘ f
  have hF (j) : ContDiff ℝ 1 (F j) := (trunc_smooth _).comp hf
  have hint (j) (_ : j ∈ Finset.range J) : IntegrableOn (e (F j)) Ω volume :=
    continuous_int hΩ (continuous_e (hF j))
  change (∑ j ∈ Finset.range J, Hsq Ω (F j) (grad (F j))) ≤ _
  simp_rw [← fun j => integral_e hΩ (hF j), ← integral_e hΩ hf]
  rw [← integral_finsetSum _ hint, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hint) ((continuous_int hΩ (continuous_e hf)).const_mul _)
  intro x
  have he : 0 ≤ e f x := add_nonneg (energy_nonneg _ _) (sq_nonneg _)
  calc
    (∑ j ∈ Finset.range J, e (F j) x) ≤
        ∑ j ∈ Finset.range J, L * e f x * band (scale a j) (f x) := by
      apply Finset.sum_le_sum
      intro j _
      unfold F e
      rw [energy_comp hf (trunc_smooth _)]
      exact h _ (scale_pos ha j) (f x) _ (energy_nonneg _ _)
    _ ≤ 4*L * e f x := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (band_sum a (f x) J) (mul_nonneg hL'.le he)]
theorem truncation_mass (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b p : ℝ), 0 < b → 0 < p →
      ∀ (f : E (N+1) → ℝ), ContDiff ℝ 1 f →
      b ^ (p * (2 / (N+1:ℝ))) * (∫ x in Ω, trunc b (f x) ^ 2) ≤
        K * (moment Ω f p) ^ (2 / (N+1:ℝ)) * Hsq Ω (trunc b ∘ f) (grad (trunc b ∘ f)) := by
  obtain ⟨K,hK,h⟩ := nash_support hΩ
  refine ⟨K,hK,?_⟩
  intro b p hb hp f hf
  let S := Ω ∩ {x | b ≤ |f x|}
  have hsub : S ⊆ Ω := inter_subset_left
  have hs : MeasurableSet S := hΩ.1.measurableSet.inter
    (isClosed_le continuous_const hf.continuous.abs).measurableSet
  have hz (x) (hx : x ∈ Ω) (hx' : x ∉ S) : (trunc b ∘ f) x = 0 := by
    have hlow : |f x| ≤ b := le_of_not_ge (fun hle => hx' ⟨hx,hle⟩)
    exact trunc_zero_low hb hlow
  have hB := hΩ.2.2.1.subset hsub
  have hmeasure : b ^ p * volume.real S ≤ moment Ω f p := by
    have hi := continuous_moment hf.continuous hp
    calc
      b ^ p * volume.real S = ∫ _x in S, b ^ p := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, |f x| ^ p := by
        apply setIntegral_mono_on (integrableOn_const hB.measure_lt_top.ne) (continuous_int hB hi) hs
        intro x hx
        exact Real.rpow_le_rpow hb.le hx.2 hp.le
      _ ≤ _ := setIntegral_mono_set (continuous_int hΩ.2.2.1 hi)
        (Eventually.of_forall (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
        (Eventually.of_forall (fun _ => @hsub _))
  let β := 2 / (N+1:ℝ)
  have hβ : 0 ≤ β := by unfold β; positivity
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hb.le p) measureReal_nonneg) hmeasure hβ
  rw [Real.mul_rpow (Real.rpow_nonneg hb.le p) measureReal_nonneg, ← Real.rpow_mul hb.le] at hpow
  let F := trunc b ∘ f
  have hN : (∫ x in Ω, F x ^ 2) ≤ K * Hsq Ω F (grad F) * (volume.real S)^β :=
    h F S ((trunc_smooth b).comp hf) hs hsub hz
  refine (mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hb.le (p * β))).trans ?_
  calc
    _ = K * (b ^ (p * β) * volume.real S ^ β) * Hsq Ω F (grad F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Hsq_nonneg _ _ _)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem dyadic_integral (hΩ : IsBoundedLipschitzDomain Ω) {f : E (N+1) → ℝ}
    (hf : Continuous f) {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∃ J : ℕ, moment Ω f (2+α) ≤ (2*a) ^ α * (∫ x in Ω, f x ^ 2) +
      (4:ℝ) ^ (2+α) * ∑ j ∈ Finset.range J,
        scale a j ^ α * (∫ x in Ω, trunc (scale a j) (f x) ^ 2) := by
  obtain ⟨J,hJ⟩ := scale_large hΩ.2.2.1 hf ha
  refine ⟨J+1,?_⟩
  let F (j : ℕ) (x : E (N+1)) := scale a j ^ α * trunc (scale a j) (f x) ^ 2
  have hF (j) (_ : j ∈ Finset.range (J+1)) : IntegrableOn (F j) Ω volume :=
    (continuous_int hΩ.2.2.1 (((trunc_smooth _).continuous.comp hf).pow 2)).const_mul _
  have h1 : IntegrableOn (fun x => (2*a) ^ α * f x ^ 2) Ω volume :=
    (continuous_int hΩ.2.2.1 (hf.pow 2)).const_mul _
  have h2 : IntegrableOn (fun x => (4:ℝ) ^ (2+α) * ∑ j ∈ Finset.range (J+1), F j x) Ω volume :=
    (integrable_finsetSum _ hF).const_mul _
  calc
    _ ≤ ∫ x in Ω, (2*a) ^ α * f x ^ 2 +
        (4:ℝ) ^ (2+α) * ∑ j ∈ Finset.range (J+1), F j x := by
      apply setIntegral_mono_on
        (continuous_int hΩ.2.2.1 (continuous_moment hf (by positivity : 0 < 2+α)))
        (h1.add h2) hΩ.1.measurableSet
      exact fun x hx => dyadic_lower ha hα (f x) J (hJ x hx)
    _ = _ := by
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_finsetSum _ hF]
      simp only [F, integral_const_mul]
theorem gn_smooth (hΩ : IsBoundedLipschitzDomain Ω) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E (N+1) → ℝ, ContDiff ℝ 1 f →
      moment Ω f (2+p*(2/(N+1:ℝ))) ≤ C * moment Ω f p ^ (2/(N+1:ℝ)) * Hsq Ω f (grad f) := by
  obtain ⟨K,hK,hM⟩ := truncation_mass hΩ
  obtain ⟨L,hL,hE⟩ := truncation_energy hΩ.2.2.1
  let β := 2/(N+1:ℝ)
  let α := p*β
  have hα : 0 < α := by unfold α β; positivity
  let C := (4:ℝ) ^ (2+α) * K * L
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro f hf
  let B := C * moment Ω f p ^ β * Hsq Ω f (grad f)
  let Y := ∫ x in Ω, f x ^ 2
  have hbound (a : ℝ) (ha : 0 < a) : moment Ω f (2+α) ≤ (2*a)^α * Y + B := by
    obtain ⟨J,hJ⟩ := dyadic_integral hΩ hf.continuous ha hα
    refine hJ.trans (add_le_add le_rfl ?_)
    have hM' := Finset.sum_le_sum (s := Finset.range J) (fun j _ =>
      hM _ p (scale_pos ha j) hp f hf)
    rw [← Finset.mul_sum] at hM'
    have hpow := Real.rpow_nonneg (moment_nonneg Ω f p) β
    have ht := hM'.trans (mul_le_mul_of_nonneg_left (hE a ha J f hf) (mul_nonneg hK.le hpow))
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4:ℝ)^(2+α))).trans ?_
    unfold B C
    dsimp only [α, β]
    exact le_of_eq (by ring)
  have hc : Continuous (fun a : ℝ => (2*a)^α * Y + B) :=
    (((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hα.le)).mul
      continuous_const).add continuous_const
  have ht : Tendsto (fun a : ℝ => (2*a)^α * Y + B) (𝓝[>] 0) (𝓝 B) := by
    simpa only [mul_zero, Real.zero_rpow hα.ne', zero_mul, zero_add] using
      hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin hbound)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem moment_limit (hΩ : Bornology.IsBounded Ω)
    {f : ℕ → E (N+1) → ℝ} {g : E (N+1) → ℝ} (hf : ∀ j, Continuous (f j))
    (hg : MemLp g 2 (volume.restrict Ω))
    (h : Tendsto (fun j => ∫ x in Ω, (f j x - g x)^2) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) {B : ℕ → ℝ} {b : ℝ} (hB : Tendsto B atTop (𝓝 b))
    (hb : ∀ j, moment Ω (f j) p ≤ B j) :
    IntegrableOn (fun x => |g x| ^ p) Ω volume ∧ moment Ω g p ≤ b := by
  obtain ⟨σ,hσ,hs⟩ := exists_ae_subseq (fun j => memLp_two hΩ (hf j)) hg h
  let μ := volume.restrict Ω
  let F (j : ℕ) (x : E (N+1)) := ENNReal.ofReal (|f (σ j) x| ^ p)
  have hF (j) : Measurable (F j) :=
    (continuous_moment (hf (σ j)) hp).measurable.ennreal_ofReal
  have lim : (∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ x, liminf (fun j => F j x) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hs] with x hx
        exact (ENNReal.tendsto_ofReal (hx.abs.rpow_const (Or.inr hp.le))).liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ x, F j x ∂μ) atTop := lintegral_liminf_le hF
      _ ≤ liminf (fun j => ENNReal.ofReal (B (σ j))) atTop := by
        refine liminf_le_liminf ?_
        apply Eventually.of_forall
        intro j
        have hI : Integrable (fun x => |f (σ j) x| ^ p) μ :=
          continuous_int hΩ (continuous_moment (hf (σ j)) hp)
        have hnn : 0 ≤ᵐ[μ] (fun x => |f (σ j) x| ^ p) :=
          Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
        exact (ofReal_integral_eq_lintegral_ofReal hI hnn).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hb (σ j)))
      _ = _ := (ENNReal.tendsto_ofReal (hB.comp hσ.tendsto_atTop)).liminf_eq
  have hnn : 0 ≤ᵐ[μ] (fun x => |g x| ^ p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hm : AEStronglyMeasurable (fun x => |g x| ^ p) μ :=
    (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).comp_aestronglyMeasurable hg.1
  have hb0 := ge_of_tendsto hB (Eventually.of_forall fun j =>
    (moment_nonneg Ω _ _).trans (hb j))
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hnn).mpr (lim.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  unfold moment
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal hb0 lim
theorem gn_of_moment_convergence (hΩ : IsBoundedLipschitzDomain Ω) (p : ℝ) (hp : 0 < p)
    (hconv : ∀ (φ : ℕ → E (N+1) → ℝ) (f : E (N+1) → ℝ), (∀ j, Continuous (φ j)) →
      MemLp f 2 (volume.restrict Ω) → Tendsto (fun j => ∫ x in Ω, (φ j x - f x)^2) atTop (𝓝 0) →
      Tendsto (fun j => moment Ω (φ j) p) atTop (𝓝 (moment Ω f p))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      IntegrableOn (fun x => |f x| ^ (2+p*(2/(N+1:ℝ)))) Ω volume ∧
      moment Ω f (2+p*(2/(N+1:ℝ))) ≤ C * moment Ω f p ^ (2/(N+1:ℝ)) * Hsq Ω f g := by
  obtain ⟨C,hC,h⟩ := gn_smooth hΩ p hp
  refine ⟨C,hC,?_⟩
  rintro f g ⟨hf,hg,φ,hφ,hφf,hφg⟩
  have hb := hΩ.2.2.1
  have hφc (j) := (hφ j).continuous
  have hE := (tendsto_dirichlet hb hφ hg hφg).add
    (tendsto_sq_int (fun j => memLp_two hb (hφc j)) hf hφf)
  have hL := (hconv φ f hφc hf hφf).rpow_const (p := 2/(N+1:ℝ)) (Or.inr (by positivity))
  exact moment_limit hb hφc hf hφf (by positivity) ((hL.const_mul C).mul hE)
    (fun j => h _ (hφ j))
theorem gn_two (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E (N+1) → ℝ) (g : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f g →
      IntegrableOn (fun x => |f x| ^ (2+4/(N+1:ℝ))) Ω volume ∧
      (∫ x in Ω, |f x| ^ (2+4/(N+1:ℝ))) ≤
        C * (∫ x in Ω, f x ^ 2) ^ (2/(N+1:ℝ)) * Hsq Ω f g := by
  have h := gn_of_moment_convergence hΩ 2 (by norm_num) (by
    intro φ f hφ hf hφf
    simp_rw [moment_two]
    exact tendsto_sq_int (fun j => memLp_two hΩ.2.2.1 (hφ j)) hf hφf)
  simpa only [show 2 * (2/(N+1:ℝ)) = 4/(N+1:ℝ) by ring, moment_two] using! h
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
lemma spatial_graph_j (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    (spatialGraph hΩ ho).j = stateValue hΩ := rfl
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
lemma integral_vector_pair (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => g p i) 2 (cylinder Ω T)) :
    (∫ s in Ioo 0 T, ⟪vectorSlice Ω F s, vectorSlice Ω g s⟫) =
      ∫ p in spaceTime Ω T, ∑ i, F p i * g p i := by
  have hi : Integrable (fun p => ∑ i, F p i * g p i) (cylinder Ω T) :=
    integrable_finsetSum _ fun i _ => (hF i).integrable_mul (hg i)
  change _ = ∫ p, ∑ i, F p i * g p i ∂cylinder Ω T
  rw [cylinder_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [vectorSlice_ae hF, vectorSlice_ae hg] with s hs hgs
  exact vector_pair (f := fun x => F (x,s)) (h := fun x => g (x,s)) hs hgs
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
theorem scalar_existence (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    {u₀ : Sp N} {G : Flow N}
    (h₀ : MemLp u₀ 2 (volume.restrict Ω))
    (hG : ∀ k, MemLp (fun p => G p k) 2 (cylinder Ω T))
    {A : ℝ → ℝ} (ha : Continuous A) {κ Λ : ℝ} (hk : 0 < κ)
    (hb : ∀ x, κ ≤ A x ∧ A x ≤ Λ) :
    ∃ (u : Field N) (g : Flow N), InGraph Ω T u g ∧
      Neumann Ω T u₀ u (flux (fun p => A (u p)) g G) := by
  let D : Data Ω T Unit := ⟨hΩ,hT,fun _ => u₀,fun _ => G,fun _ => A,id,κ,Λ,hk,fun _ => hb,
    fun _ => ha,fun _ => h₀,fun _ => hG⟩
  obtain ⟨u,g,h⟩ := nonlinear_existence D
  exact ⟨u (),g (),h.graph (),h.law ()⟩
def clipped (L : ℝ) (x : ℝ) := 1 + max 0 (min x L)
lemma clipped_bound {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 1 ≤ clipped L x ∧ clipped L x ≤ 1+L := by
  unfold clipped
  exact ⟨le_add_of_nonneg_right (le_max_left _ _),add_le_add_right (max_le hL (min_le_right _ _)) _⟩
lemma clipped_eq {L x : ℝ} (h : x ∈ Icc 0 L) : clipped L x = 1+x := by
  rw [clipped,min_eq_left h.2,max_eq_right h.1]
end CrossDiffusion.Parabolic.Compactness
end
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type} {U : ℕ → Field N} {u : Field N} {G : ℕ → Flow N} {g : Flow N}
lemma finite_cylinder (hΩ : Bornology.IsBounded Ω) (T : ℝ) : IsFiniteMeasure (cylinder Ω T) :=
  isFiniteMeasure_restrict.mpr (cylinder_bounded hΩ T).measure_lt_top.ne
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {ι : Type} {U : ℕ → Field N} {u : Field N}
    {G W : ℕ → Flow N} {g F : Flow N} {U₀ : ℕ → Sp N} {u₀ : Sp N}
lemma Neumann_ae {G : Flow N} (h : Neumann Ω T u₀ u F) (he : F =ᵐ[cylinder Ω T] G) :
    Neumann Ω T u₀ u G := by
  intro φ hφ ht
  rw [h φ hφ ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with p hp
  rw [hp]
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
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {a : ℝ} {u v : Field N} {g h : Flow N}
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
variable {d : Bool → Sp N} {x : Bool → Field N} {y : Bool → Flow N}
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
variable {I : Set ℝ} {u : E (N+1) × ℝ → ℝ} {g : E (N+1) × ℝ → Fin (N+1) → ℝ}
theorem volume_cylinder (Ω : Set (E (N+1))) (I : Set ℝ) :
    volume.restrict (Ω ×ˢ I) = (volume.restrict Ω).prod (volume.restrict I) := by
  rw [Measure.prod_restrict]
  rfl
def cylinderHsq (Ω : Set (E (N+1))) (I : Set ℝ) (u : E (N+1) × ℝ → ℝ)
    (g : E (N+1) × ℝ → Fin (N+1) → ℝ) : ℝ :=
  (∑ i, ∫ p in Ω ×ˢ I, g p i ^ 2) + (∫ p in Ω ×ˢ I, u p ^ 2)
theorem slice_energy (h : SliceGraph Ω I u g) :
    IntegrableOn (fun t => Hsq Ω (fun x => u (x,t)) (fun x => g (x,t))) I volume ∧
    (∫ t in I, Hsq Ω (fun x => u (x,t)) (fun x => g (x,t))) = cylinderHsq Ω I u g := by
  let μ := volume.restrict Ω
  let ν := volume.restrict I
  have hu : Integrable (fun p => u p ^ 2) (μ.prod ν) := by
    rw [← volume_cylinder]
    exact h.1.integrable_sq
  have hg (i) : Integrable (fun p => g p i ^ 2) (μ.prod ν) := by
    rw [← volume_cylinder]
    exact (h.2.1 i).integrable_sq
  let D (i : Fin (N+1)) (t : ℝ) := ∫ x in Ω, g (x,t) i ^ 2
  let F (t : ℝ) := ∫ x in Ω, u (x,t) ^ 2
  have hD (i) (_ : i ∈ Finset.univ) : Integrable (D i) ν := (hg i).integral_prod_right
  have hF : Integrable F ν := hu.integral_prod_right
  have he : (fun t => Hsq Ω (fun x => u (x,t)) (fun x => g (x,t))) =ᵐ[ν]
      (fun t => (∑ i, D i t) + F t) := by
    filter_upwards [h.2.2] with t ht
    exact congrArg (fun y => y + F t) (dirichlet_eq (g := fun x => g (x,t)) ht.2.1)
  refine ⟨((integrable_finsetSum _ hD).add hF).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (integrable_finsetSum _ hD) hF,
    integral_finsetSum _ hD, cylinderHsq, volume_cylinder]
  have heq (i : Fin (N+1)) : (∫ t, D i t ∂ν) = ∫ p, g p i ^ 2 ∂μ.prod ν :=
    (integral_prod_symm _ (hg i)).symm
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => heq i)
    (integral_prod_symm _ hu).symm
theorem cylinder_moment {q : ℝ} (hq : 0 < q) {B : ℝ → ℝ} (hB : IntegrableOn B I volume)
    (hu : AEStronglyMeasurable u (volume.restrict (Ω ×ˢ I)))
    (h : ∀ᵐ t ∂volume.restrict I, IntegrableOn (fun x => |u (x,t)| ^ q) Ω volume ∧
      moment Ω (fun x => u (x,t)) q ≤ B t) :
    IntegrableOn (fun p => |u p| ^ q) (Ω ×ˢ I) volume ∧
    (∫ p in Ω ×ˢ I, |u p| ^ q) ≤ ∫ t in I, B t := by
  let μ := volume.restrict Ω
  let ν := volume.restrict I
  let F (p) := |u p| ^ q
  have hm : AEStronglyMeasurable F (μ.prod ν) := by
    rw [← volume_cylinder]
    exact (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).comp_aestronglyMeasurable hu
  have hn (p) : 0 ≤ F p := Real.rpow_nonneg (abs_nonneg _) _
  have hnorm (p) : ‖F p‖ = F p := by rw [Real.norm_eq_abs, abs_of_nonneg (hn p)]
  have hM : Integrable (fun t => ∫ x, F (x,t) ∂μ) ν := by
    apply Integrable.mono' hB hm.prod_swap.integral_prod_right'
    filter_upwards [h] with t ht
    change ‖∫ x, F (x,t) ∂μ‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => hn _))]
    exact ht.2
  have hint : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hm).mpr
    refine ⟨h.mono (fun _ ht => ht.1), ?_⟩
    simp_rw [hnorm]
    exact hM
  unfold IntegrableOn
  rw [volume_cylinder]
  refine ⟨hint,?_⟩
  change (∫ p, F p ∂μ.prod ν) ≤ _
  rw [integral_prod_symm _ hint]
  exact integral_mono_ae hM hB (h.mono fun _ ht => ht.2)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem gn_time_transfer (Ω : Set (E (N+1))) {p q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (h : ∀ (f : E (N+1) → ℝ) (d : E (N+1) → Fin (N+1) → ℝ), InGraph Ω f d →
      IntegrableOn (fun x => |f x| ^ q) Ω volume ∧
      moment Ω f q ≤ C * moment Ω f p ^ (2/(N+1:ℝ)) * Hsq Ω f d)
    (G : SliceGraph Ω I u g) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict I, moment Ω (fun x => u (x,t)) p ≤ M) :
    IntegrableOn (fun z => |u z| ^ q) (Ω ×ˢ I) volume ∧
    (∫ z in Ω ×ˢ I, |u z| ^ q) ≤ C * M ^ (2/(N+1:ℝ)) * cylinderHsq Ω I u g := by
  obtain ⟨hi,he⟩ := slice_energy G
  rw [← he, ← integral_const_mul]
  apply cylinder_moment hq (hi.const_mul _) G.1.1
  filter_upwards [G.2.2,hM] with t ht hm
  obtain ⟨hint,hineq⟩ := h _ _ ht
  refine ⟨hint,hineq.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (moment_nonneg _ _ _) hm (by positivity)) hC.le)
    (Hsq_nonneg _ _ _)
theorem gn_time_two (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : E (N+1) × ℝ → ℝ)
      (g : E (N+1) × ℝ → Fin (N+1) → ℝ), SliceGraph Ω I u g → ∀ M : ℝ,
      (∀ᵐ t ∂volume.restrict I, (∫ x in Ω, u (x,t)^2) ≤ M) →
      IntegrableOn (fun z => |u z| ^ (2+4/(N+1:ℝ))) (Ω ×ˢ I) volume ∧
      (∫ z in Ω ×ˢ I, |u z| ^ (2+4/(N+1:ℝ))) ≤
        C * M ^ (2/(N+1:ℝ)) * cylinderHsq Ω I u g := by
  obtain ⟨C,hC,h⟩ := gn_two hΩ
  refine ⟨C,hC,?_⟩
  intro I u g G M hM
  apply gn_time_transfer Ω (p := 2) (by positivity) hC _ G
  · simpa only [moment_two] using hM
  · intro f d hfd
    rw [moment_two]
    exact h f d hfd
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
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
theorem exists_small_rpow {C ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C*r^δ ≤ ε := by
  have ht : Tendsto (fun x : ℝ => C * x ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h' := (h.rpow_const (Or.inr hδ.le)).const_mul C
    simpa only [Real.zero_rpow hδ.ne', mul_zero] using h'
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (ht.eventually_le_const hε)).exists
  exact ⟨x,hx,hx',he⟩
theorem dg_iteration {C B δ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : ℕ → ℝ, (∀ j, 0 ≤ Y j) → Y 0 ≤ ε →
      (∀ j, Y (j+1) ≤ C * B^j * (Y j)^(1+δ)) → Tendsto Y atTop (𝓝 0) := by
  obtain ⟨r,hr,hr',hBr⟩ := exists_small_rpow (C := B) zero_lt_one hδ
  obtain ⟨ε,hε,_,hCε⟩ := exists_small_rpow (C := C) hr hδ
  refine ⟨ε,hε,?_⟩
  intro Y hY hY₀ hrec
  have hbound (j : ℕ) : Y j ≤ ε*r^j := by
    induction j with
    | zero => simpa using hY₀
    | succ j ih =>
      refine (hrec j).trans ?_
      have hp := Real.rpow_le_rpow (hY j) ih (by positivity : 0 ≤ 1+δ)
      refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C*B^j)).trans ?_
      have hd : (r ^ j) ^ δ = (r ^ δ) ^ j := by
        rw [← Real.rpow_natCast_mul hr.le, mul_comm (j:ℝ), Real.rpow_mul_natCast hr.le]
      rw [Real.rpow_add (by positivity : 0 < ε * r^j), Real.rpow_one,
        Real.mul_rpow hε.le (by positivity), hd]
      calc
        _ = ε*r^j * (C*ε^δ) * (B*r^δ)^j := by rw [mul_pow]; ring
        _ ≤ ε*r^j * r * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCε (by positivity))
            (pow_le_one₀ (by positivity) hBr) (by positivity) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul ε
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hY hbound
theorem dg_iteration_exp {C B θ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hθ : 1 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : ℕ → ℝ, (∀ j, 0 ≤ Y j) → Y 0 ≤ ε →
      (∀ j, Y (j+1) ≤ C * B^j * (Y j)^θ) → Tendsto Y atTop (𝓝 0) := by
  simpa only [show 1+(θ-1) = θ by ring] using dg_iteration hC hB (sub_pos.mpr hθ)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
section Levels
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem tail_transfer [IsFiniteMeasure μ] {f : X → ℝ} {q r s : ℝ} (hq : 0 < q) (hrs : r < s)
    (hi : Integrable (fun x => (max (f x - r) 0)^q) μ) :
    (s-r)^q * μ.real {x | s < f x} ≤ ∫ x, (max (f x - r) 0)^q ∂μ := by
  let F (x) := (max (f x - r) 0)^q
  have hm : {x | s < f x} ⊆ {x | (s-r)^q ≤ F x} := by
    intro x hx
    have h : s < f x := hx
    exact Real.rpow_le_rpow (sub_nonneg.mpr hrs.le)
      ((sub_le_sub_right h.le _).trans (le_max_left _ _)) hq.le
  have hF : 0 ≤ᵐ[μ] F :=
    Eventually.of_forall fun x => Real.rpow_nonneg (le_max_right _ _) _
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hm (measure_lt_top _ _).ne)
    (Real.rpow_nonneg (sub_nonneg.mpr hrs.le) q)).trans
    (mul_meas_ge_le_integral_of_nonneg hF hi _)
theorem dg_level_bound {a b C q θ : ℝ} (hab : a < b) (hC : 0 ≤ C) (hq : 0 < q) (hθ : 1 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ),
      μ.real {x | a < f x} ≤ ε →
      (∀ r ∈ Ico a b, Integrable (fun x => (max (f x-r) 0)^q) μ ∧
        (∫ x, (max (f x-r) 0)^q ∂μ) ≤ C * μ.real {x | r < f x} ^ θ) →
      ∀ᵐ x ∂μ, f x ≤ b := by
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  obtain ⟨ε,hε,hiter⟩ := dg_iteration_exp
    (show 0 ≤ C * (2/D)^q by positivity) (show 0 ≤ (2:ℝ)^q by positivity) hθ
  refine ⟨ε,hε,?_⟩
  intro μ hμ f h₀ h
  let k (j : ℕ) := b - D / 2^j
  have hk (j) : k j ∈ Ico a b := by
    have hd := div_le_self hD.le (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2))
    exact ⟨by unfold k; unfold D at hd ⊢; linarith,
      sub_lt_self _ (by positivity)⟩
  let Y (j) := μ.real {x | k j < f x}
  have hinit : Y 0 ≤ ε := by simpa [Y,k,D] using h₀
  have hlim : Tendsto Y atTop (𝓝 0) := by
    apply hiter Y (fun _ => measureReal_nonneg) hinit
    intro j
    have heq : k (j+1) - k j = D / (2*2^j) := by
      unfold k
      rw [pow_succ]
      field_simp
      ring
    have hj : k j < k (j+1) := by rw [← sub_pos,heq]; positivity
    obtain ⟨hi,hb⟩ := h _ (hk j)
    have h1 : (k (j+1)-k j)^q * Y (j+1) ≤ C * Y j ^ θ := (tail_transfer hq hj hi).trans hb
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (sub_pos.mpr hj) q)
    refine h1.trans (le_of_eq ?_)
    have hp : ((2:ℝ)^q)^j = ((2:ℝ)^j)^q := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm q,Real.rpow_natCast_mul (by norm_num)]
    have hr : (k (j+1) - k j)^q * ((2/D)^q * ((2:ℝ)^j)^q) = 1 := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 2/D) (by positivity : 0 ≤ (2:ℝ)^j),
        ← Real.mul_rpow (sub_nonneg.mpr hj.le) (by positivity),heq,
        show D/(2*2^j)*(2/D*2^j)=1 by field_simp,Real.one_rpow]
    rw [hp]
    exact (one_mul _).symm.trans ((congrArg (fun z => z*(C*Y j^θ)) hr.symm).trans (by ring))
  have ht : μ.real {x | b < f x} ≤ 0 := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun j => measureReal_mono (fun x hx =>
      lt_trans (hk j).2 (show b < f x from hx)) (measure_lt_top _ _).ne
  have hz := (measureReal_eq_zero_iff (measure_lt_top μ _).ne).mp (le_antisymm ht measureReal_nonneg)
  rwa [ae_iff, show {x | ¬f x ≤ b} = {x | b < f x} by ext; simp]
end Levels
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
def exceedance (Ω : Set (E (N+1))) (I : Set ℝ)
    (u : E (N+1) × ℝ → ℝ) (s r : ℝ) : ℝ :=
  (volume.restrict (Ω ×ˢ I)).real {z | r < s * u z}
def LevelEnergy (Ω : Set (E (N+1))) (I : Set ℝ)
    (u : E (N+1) × ℝ → ℝ) (a b C α : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → ∀ r ∈ Ico a b,
    ∃ g : E (N+1) × ℝ → Fin (N+1) → ℝ, SliceGraph Ω I (excess u s r) g ∧
      (∀ᵐ t ∂volume.restrict I, (∫ x in Ω, excess u s r (x,t)^2) ≤
        C * exceedance Ω I u s r ^ α) ∧
      (∑ i, ∫ z in Ω ×ˢ I, g z i ^ 2) ≤ C * exceedance Ω I u s r ^ α
theorem cylinderL2_le {I : Set ℝ} (hI : volume I < ∞)
    {u : E (N+1) × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ω ×ˢ I))) {M : ℝ}
    (h : ∀ᵐ t ∂volume.restrict I, (∫ x in Ω, u (x,t)^2) ≤ M) :
    (∫ z in Ω ×ˢ I, u z^2) ≤ volume.real I * M := by
  rw [volume_cylinder] at hu ⊢
  have hi := hu.integrable_sq
  rw [integral_prod_symm _ hi, ← smul_eq_mul, ← setIntegral_const]
  have hM : IntegrableOn (fun _ => M) I volume := integrableOn_const hI.ne
  exact integral_mono_ae hi.integral_prod_right hM h
theorem level_moment (hΩ : IsBoundedLipschitzDomain Ω)
    {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (α : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Set ℝ) (u : E (N+1) × ℝ → ℝ) (a b : ℝ),
      volume I < ∞ → volume.real I ≤ T → LevelEnergy Ω I u a b C α →
      ∀ s : ℝ, |s| = 1 → ∀ r ∈ Ico a b,
      IntegrableOn (fun z => (excess u s r z)^(2 + 4/(N+1:ℝ))) (Ω ×ˢ I) volume ∧
      (∫ z in Ω ×ˢ I, (excess u s r z)^(2 + 4/(N+1:ℝ))) ≤
        K * exceedance Ω I u s r ^ (α * (1+2/(N+1:ℝ))) := by
  obtain ⟨G,hG,hGN⟩ := gn_time_two hΩ
  let β := 2/(N+1:ℝ)
  refine ⟨G * C^β * ((1+T)*C), by positivity, ?_⟩
  intro I u a b hI hIT h s hs r hr
  obtain ⟨g,hg,hmax,hD⟩ := h s hs r hr
  let V := exceedance Ω I u s r
  have hV : 0 ≤ V := measureReal_nonneg
  let M := C*V^α
  have hM : 0 ≤ M := mul_nonneg hC.le (Real.rpow_nonneg hV _)
  have hL := cylinderL2_le hI hg.1 hmax
  have hH : cylinderHsq Ω I (excess u s r) g ≤ (1+T)*M := by
    unfold cylinderHsq
    refine (add_le_add hD (hL.trans (mul_le_mul_of_nonneg_right hIT hM))).trans ?_
    rw [add_mul,one_mul]
  have hnn (z) : 0 ≤ excess u s r z := le_max_right _ _
  obtain ⟨hi,hg'⟩ := hGN I _ g hg M hmax
  simp only [abs_of_nonneg (hnn _)] at hi hg'
  refine ⟨hi,hg'.trans ((mul_le_mul_of_nonneg_left hH
    (mul_nonneg hG.le (Real.rpow_nonneg hM _))).trans (le_of_eq ?_))⟩
  change G * (C * V^α)^β * ((1+T)*(C*V^α)) = G * C^β * ((1+T)*C) * V ^ (α * (1+β))
  have hβ : 0 < β := by unfold β; positivity
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hV _), Real.rpow_mul hV α (1+β),
    Real.rpow_add_of_nonneg (Real.rpow_nonneg hV α) zero_le_one hβ.le, Real.rpow_one]
  ring
theorem parabolic_level_bound (hΩ : IsBoundedLipschitzDomain Ω)
    {a b C T α : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 < C) (hT : 0 < T)
    (hα : 1 < α * (1+2/(N+1:ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Set ℝ) (u : E (N+1) × ℝ → ℝ),
      Bornology.IsBounded I → volume.real I ≤ T → MemLp u 2 (volume.restrict (Ω ×ˢ I)) →
      (∫ z in Ω ×ˢ I, u z ^ 2) ≤ δ → LevelEnergy Ω I u a b C α →
      ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), |u z| ≤ b := by
  obtain ⟨K,hK,hL⟩ := level_moment hΩ hC hT α
  obtain ⟨ε,hε,hDG⟩ := dg_level_bound (X := E (N+1) × ℝ) hab hK.le
    (by positivity : 0 < 2+4/(N+1:ℝ)) hα
  refine ⟨a^2 * ε, by positivity, ?_⟩
  intro I u hb hIT hu hsmall he
  let μ := volume.restrict (Ω ×ˢ I)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hΩ.2.2.1.prod hb).measure_lt_top.ne
  have hsigned (s : ℝ) (hs : |s| = 1) : ∀ᵐ z ∂μ, s * u z ≤ b := by
    apply hDG μ (fun z => s * u z) _ (hL I u a b hb.measure_lt_top hIT he s hs)
    have hsub : {z | a < s * u z} ⊆ {z | a^2 ≤ u z^2} := by
      intro z hz
      have hx : a ≤ |s*u z| := (le_of_lt hz).trans (le_abs_self _)
      rw [abs_mul,hs,one_mul] at hx
      change a^2 ≤ u z^2
      exact sq_le_sq.mpr ((abs_of_pos ha).le.trans hx)
    have hm := measureReal_mono (μ := μ) hsub (measure_lt_top _ _).ne
    have h2 := sq_pos_of_pos ha
    apply le_of_mul_le_mul_left _ h2
    exact (mul_le_mul_of_nonneg_left hm h2.le).trans
      ((mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall (fun _ => sq_nonneg _)) hu.integrable_sq _).trans hsmall)
  filter_upwards [hsigned 1 (by simp),hsigned (-1) (by simp)] with z h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem repair_bound (hΩ : IsBoundedLipschitzDomain Ω)
    {η C T p : ℝ} (hη : 0 < η) (hC : 0 < C) (hT : 0 < T) (hp : (N+1:ℝ)+2 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Set ℝ) (u : E (N+1) × ℝ → ℝ),
      Bornology.IsBounded I → volume.real I ≤ T → MemLp u 2 (volume.restrict (Ω ×ˢ I)) →
      (∫ z in Ω ×ˢ I, u z ^ 2) ≤ δ → LevelEnergy Ω I u (η/2) η C (1-2/p) →
      ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), |u z| ≤ η := by
  apply parabolic_level_bound hΩ (half_pos hη) (by linarith) hC hT
  have hp' : 0 < p := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  field_simp
  linarith
end OMA.S_arxiv_2304_04329.Sobolev
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
end
section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left)
variable {u P s d D : Field N} {g F h : Flow N}
lemma primitive_project {t : ℝ} (ht : t ∈ Icc 0 T)
    (hF : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T)) :
    ⟪∫ r in (0:ℝ)..t, graphSlice Ω 0 F r, graphSlice Ω P F t⟫ =
    ⟪∫ r in (0:ℝ)..t, graphSlice Ω 0 F r, graphSlice Ω 0 F t⟫ := by
  have hi := blockSlice_l2 (u := 0) MemLp.zero hF
  have hin : IntervalIntegrable (graphSlice Ω 0 F) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hi.integrable (by norm_num)).mono_measure (timeMeasure_le ht.2))
  rw [interval_inner_left hin,interval_inner_left hin]
  congr 1
  funext r
  rw [graphSlice,graphSlice,graphSlice,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  have hz : scalarSlice Ω 0 r = 0 := asL2_zero _
  change ⟪scalarSlice Ω 0 r,scalarSlice Ω P t⟫ + _ = ⟪scalarSlice Ω 0 r,scalarSlice Ω 0 t⟫ + _
  rw [hz,inner_zero_left,inner_zero_left]
lemma dual_pair_zero {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {G : EnergyGraph V H Y} {v : ℝ → V} {B : ℝ → Y}
    (h : G.Evolution T 0 v B) (w : ℝ → V) :
    ∀ᵐ t ∂timeMeasure T, -⟪∫ r in (0:ℝ)..t, B r,G.k (w t)⟫ =
      ⟪G.j (v t),G.j (w t)⟫ := by
  filter_upwards [h.weak] with t ht
  have hh := congrArg (fun c => ⟪c,w t⟫) ht
  rw [map_zero,zero_sub,inner_neg_left,adjoint_inner_left,adjoint_inner_left] at hh
  exact hh
set_option maxHeartbeats 1400000 in
theorem pressure_nonpos (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (he : Neumann Ω T 0 u F) (hu : InGraph Ω T u g) (hp : InGraph Ω T P F)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ p, u p * P p ∂cylinder Ω t) ≤ 0 := by
  let B := graphSlice Ω 0 F
  let Q (w : ℝ) := ∫ r in (0:ℝ)..w, B r
  have hb := hΩ.2.2.1
  have hd := he.evolution hb hΩ.1 hT MemLp.zero hu hp.2.1
  rw [asL2_zero] at hd
  have hi := time_integrable hT hd.flux
  have hx : (∫ w in Ioo 0 t, -(2*(∫ x in Ω, u (x,w)*P (x,w)))) = ‖Q t‖^2 - ‖Q 0‖^2 := by
    apply ac_time_ftc (ac_comp (ac_primitive hi) (contDiff_norm_sq ℝ)) _ ht
    filter_upwards [ae_time_primitive hi,dual_pair_zero hd (liftedState hb P F),scalarSlice_ae hu.1,scalarSlice_ae hp.1,
      liftedState_ae hb (hu.slices hb),liftedState_ae hb (hp.slices hb),
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T))]
      with w hw he' hu' hp' hu'' hp'' hw'
    have hh := he'
    rw [spatial_graph_j,spatial_graph_k,hu''.1,hp''.1,hp''.2,
      primitive_project (Ioo_subset_Icc_self hw') hp.2.1] at hh
    have hj : -⟪Q w, B w⟫ = (∫ x in Ω, u (x,w) * P (x,w)) := hh.trans (asL2_inner hu' hp')
    convert hw.norm_sq using 1
    rw [← hj,mul_neg,neg_neg]
  have hz : Q 0 = 0 := intervalIntegral.integral_same
  rw [integral_neg,integral_const_mul,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hx
  have hm : Integrable (fun p => u p * P p) (cylinder Ω t) := (hu.1.integrable_mul hp.1).mono_measure (cylinder_le ht.2 Ω)
  rw [cylinder_prod] at hm ⊢
  rw [integral_prod_symm _ hm]
  change (∫ w in Ioo 0 t, ∫ x in Ω, u (x,w)*P (x,w)) ≤ 0
  nlinarith [sq_nonneg ‖Q t‖]
variable {v : Field N} {G : Flow N} {a : Sp N}
lemma graph_minus (hb : Bornology.IsBounded Ω) (hu : InGraph Ω T u g)
    (hv : InGraph Ω T v h) : InGraph Ω T (u-v) (g-h) := by
  have hh := hu.add (hv.scale (-1)) hb
  simpa only [neg_mul,one_mul,sub_eq_add_neg,Pi.neg_def,Pi.add_def] using hh
lemma neumann_minus (hb : Bornology.IsBounded Ω) (hu : MemLp u 2 (cylinder Ω T))
    (hv : MemLp v 2 (cylinder Ω T))
    (hf : ∀ i, MemLp (fun p => F p i) 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => G p i) 2 (cylinder Ω T))
    (he : Neumann Ω T a u F) (he' : Neumann Ω T a v G) :
    Neumann Ω T 0 (u-v) (F-G) := by
  intro φ hφ ht
  have h1 {w : Field N} (hw : MemLp w 2 (cylinder Ω T)) :
      Integrable (fun p => w p * partialT φ p) (cylinder Ω T) :=
    hw.integrable_mul (memL2_continuous (cylinder_bounded hb T) (continuous_partialT hφ))
  have h2 {j : Flow N} (hj : ∀ i, MemLp (fun p => j p i) 2 (cylinder Ω T)) :
      Integrable (fun p => ∑ i, j p i * partialX φ p i) (cylinder Ω T) :=
    integrable_finsetSum _ fun i _ => (hj i).integrable_mul
      (memL2_continuous (cylinder_bounded hb T) (continuous_partialX hφ i))
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply,zero_mul,integral_zero,sub_zero]
  rw [integral_sub (h1 hu) (h1 hv),integral_sub (h2 hf) (h2 hg),he φ hφ ht,he' φ hφ ht]
  ring
lemma energy_l2_compare (hu : MemLp u 2 (cylinder Ω T))
    (hp : MemLp P 2 (cylinder Ω T)) (hd : MemLp d 2 (cylinder Ω T))
    (he : (∫ p, u p * P p ∂cylinder Ω T) ≤ 0)
    (hm : ∀ᵐ p ∂cylinder Ω T, u p ^ 2 ≤ u p * (P p + d p)) :
    (∫ p, u p ^ 2 ∂cylinder Ω T) ≤ ∫ p, d p ^ 2 ∂cylinder Ω T := by
  have hw : Integrable (fun p => 2*(u p*P p)) (cylinder Ω T) :=
    (hu.integrable_mul hp).const_mul 2
  have hc : (∫ p, u p ^ 2 ∂cylinder Ω T) ≤
      ∫ p, 2*(u p * P p)+d p ^ 2 ∂cylinder Ω T := by
    apply integral_mono_ae hu.integrable_sq (hw.add hd.integrable_sq)
    filter_upwards [hm] with p h
    simp only [Pi.add_apply]
    nlinarith only [h,sq_nonneg (u p-d p)]
  rw [integral_add hw hd.integrable_sq,integral_const_mul] at hc
  linarith
theorem pressure_estimate (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hu : InGraph Ω T u g) (hv : InGraph Ω T v h)
    (hp : InGraph Ω T P F) (hq : InGraph Ω T s G)
    (he : Neumann Ω T a u F) (he' : Neumann Ω T a v G)
    (hd : MemLp d 2 (cylinder Ω T))
    (hm : ∀ᵐ p ∂cylinder Ω T, (u p-v p)^2 ≤ (u p-v p)*(P p-s p+d p))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ p, (u p-v p)^2 ∂cylinder Ω t) ≤ ∫ p, d p^2 ∂cylinder Ω t := by
  have hb := hΩ.2.2.1
  have hc := cylinder_le ht.2 Ω
  have h1 := graph_minus hb hu hv
  have h2 := graph_minus hb hp hq
  have hn := neumann_minus hb hu.1 hv.1 hp.2.1 hq.2.1 he he'
  exact energy_l2_compare (h1.1.mono_measure hc) (h2.1.mono_measure hc)
    (hd.mono_measure hc) (pressure_nonpos hΩ hT hn h1 h2 ht) (ae_mono hc hm)
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
def diffusivity (K x : ℝ) := clipped (K/2) (x/2)
def potential (K x : ℝ) := ∫ z in (0:ℝ)..x, diffusivity K z
lemma diff_cont (K : ℝ) : Continuous (diffusivity K) := by
  unfold diffusivity clipped
  fun_prop
lemma diff_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    1 ≤ diffusivity K x ∧ diffusivity K x ≤ 1+K/2 :=
  clipped_bound (div_nonneg hK (by norm_num)) _
lemma diff_exact {x K : ℝ} (hx : x ∈ Icc 0 K) : diffusivity K x = 1+x/2 :=
  clipped_eq ⟨div_nonneg hx.1 (by norm_num),div_le_div_of_nonneg_right hx.2 (by norm_num)⟩
lemma potential_diff (K x : ℝ) : HasDerivAt (potential K) (diffusivity K x) x :=
  intervalIntegral.integral_hasDerivAt_right ((diff_cont K).intervalIntegrable _ _)
    ((diff_cont K).stronglyMeasurable.stronglyMeasurableAtFilter) (diff_cont K).continuousAt
lemma potential_reg (K : ℝ) : ContDiff ℝ 1 (potential K) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (potential_diff K x).differentiableAt,
    (funext (fun x => (potential_diff K x).deriv) : deriv (potential K) = diffusivity K).symm ▸ diff_cont K⟩
lemma potential_coercive {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    (x-y)^2 ≤ (x-y)*(potential K x-potential K y) := by
  have hd (x) := (potential_diff K x).sub (hasDerivAt_id' x)
  have hm : Monotone (fun x => potential K x - x) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv.symm ▸ sub_nonneg.mpr (diff_le hK x).1)
  rcases le_total x y with h|h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))]
variable {K L t : ℝ} {u v d D : Field N} {g g' h h' : Flow N} {a : Sp N}
def pressure (K : ℝ) (u d : Field N) (p : ST N) :=
  potential K (u p) - d p ^ 2 / 4
def pressureFlux (K : ℝ) (u d : Field N) (g h : Flow N) (p : ST N) (i : Fin (N+1)) :=
  diffusivity K (u p) * g p i - d p * h p i / 2
def actualFlux (u d : Field N) (g h : Flow N) (p : ST N) (i : Fin (N+1)) :=
  (1+u p/2) * g p i - d p * h p i / 2
lemma pressure_graph (hb : Bornology.IsBounded Ω) (hK : 0 ≤ K)
    (hu : InGraph Ω T u g) (hd : InGraph Ω T d h)
    (hL : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L) :
    InGraph Ω T (pressure K u d) (pressureFlux K u d g h) := by
  have hh (x) : |deriv (potential K) x| ≤ 1+K/2 := by
    rw [(potential_diff K x).deriv,abs_of_nonneg (zero_le_one.trans (diff_le hK x).1)]
    exact (diff_le hK x).2
  apply ((hu.comp hb (potential_reg K) hh).add ((hd.sq hb hL).scale (-1/4)) hb).congr
  · filter_upwards with p
    unfold pressure
    ring
  · intro i
    filter_upwards with p
    simp only [pressureFlux,(potential_diff K _).deriv]
    ring
lemma pressure_law (he : Neumann Ω T a u (actualFlux u d g h))
    (hK : ∀ᵐ p ∂cylinder Ω T, u p ∈ Icc 0 K) :
    Neumann Ω T a u (pressureFlux K u d g h) := by
  apply Neumann_ae he
  filter_upwards [hK] with p hp
  funext i
  simp only [actualFlux,pressureFlux,diff_exact hp]
lemma actual_law (he : Neumann Ω T a u (pressureFlux K u d g h))
    (hK : ∀ᵐ p ∂cylinder Ω T, u p ∈ Icc 0 K) :
    Neumann Ω T a u (actualFlux u d g h) := by
  apply Neumann_ae he
  filter_upwards [hK] with p hp
  funext i
  simp only [actualFlux,pressureFlux,diff_exact hp]
def shiftSq (D d : Field N) (p : ST N) := (D p^2-d p^2)/4
lemma shiftSq_l2 (hb : Bornology.IsBounded Ω) (hd : InGraph Ω T d h) (hD : InGraph Ω T D h')
    {L' : ℝ} (hL : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L)
    (hL' : ∀ᵐ p ∂cylinder Ω T, |D p| ≤ L') :
    MemLp (shiftSq D d) 2 (cylinder Ω T) := by
  apply (((hD.sq hb hL').1.sub (hd.sq hb hL).1).const_mul (1/4 : ℝ)).ae_eq
  filter_upwards with p
  simp only [Pi.sub_apply,shiftSq]
  ring
theorem negative_norm (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T) (hK : 0 ≤ K)
    (hu : InGraph Ω T u g) (hv : InGraph Ω T v g')
    (hd : InGraph Ω T d h) (hD : InGraph Ω T D h')
    {L' : ℝ} (hL : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L)
    (hL' : ∀ᵐ p ∂cylinder Ω T, |D p| ≤ L')
    (he : Neumann Ω T a u (pressureFlux K u D g h'))
    (he' : Neumann Ω T a v (pressureFlux K v d g' h))
    (ht : t ∈ Icc 0 T) :
    (∫ p, (u p-v p)^2 ∂cylinder Ω t) ≤ ∫ p, shiftSq D d p^2 ∂cylinder Ω t := by
  have hb := hΩ.2.2.1
  apply pressure_estimate hΩ hT hu hv (pressure_graph hb hK hu hD hL')
    (pressure_graph hb hK hv hd hL) he he' (shiftSq_l2 hb hd hD hL hL') _ ht
  filter_upwards with p
  unfold shiftSq pressure
  nlinarith only [potential_coercive hK (u p) (v p)]
lemma graph_early (hb : Bornology.IsBounded Ω) (hu : InGraph Ω T u g) (ht : t ≤ T) : InGraph Ω t u g := by
  have hm := cylinder_le ht Ω
  obtain ⟨h,hg,φ,hφ,hx,hy⟩ := hu
  refine ⟨h.mono_measure hm,fun k => (hg k).mono_measure hm,φ,hφ,?_,?_⟩
  · exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun j => integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _)
        (((memL2_continuous (cylinder_bounded hb T)
          (hφ j).continuous).sub h).integrable_sq)) hx
  · intro i
    exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun j => integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _)
        (((memL2_continuous (cylinder_bounded hb T)
          (continuous_partialX (hφ j) i)).sub (hg i)).integrable_sq)) (hy i)
theorem repair_exists (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T) (hK : 0 ≤ K)
    (ha : MemLp a 2 (volume.restrict Ω)) (hv : InGraph Ω T v g')
    (hd : InGraph Ω T d h) (hD : InGraph Ω T D h')
    {L' : ℝ} (hL : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L)
    (hL' : ∀ᵐ p ∂cylinder Ω T, |D p| ≤ L')
    (he : Neumann Ω T a v (actualFlux v d g' h))
    (hvK : ∀ᵐ p ∂cylinder Ω T, v p ∈ Icc 0 K) :
    ∃ u g, InGraph Ω T u g ∧ Neumann Ω T a u (pressureFlux K u D g h') ∧
      (∫ p, (u p-v p)^2 ∂cylinder Ω T) ≤ (∫ p, shiftSq D d p^2 ∂cylinder Ω T) ∧
      ∀ t ∈ Icc 0 T, D =ᵐ[cylinder Ω t] d → u =ᵐ[cylinder Ω t] v ∧ g =ᵐ[cylinder Ω t] g' := by
  let G : Flow N := fun p i => -(D p * h' p i / 2)
  have hG (k) : MemLp (fun p => G p k) 2 (cylinder Ω T) := by
    apply ((memL2_mul hD.1.aestronglyMeasurable hL' (hD.2.1 k)).const_mul (-1/2 : ℝ)).ae_eq
    filter_upwards with p
    unfold G
    ring
  obtain ⟨u,g,hu,hh⟩ := scalar_existence hΩ hT ha hG (diff_cont K) zero_lt_one (diff_le hK)
  have hw : Neumann Ω T a u (pressureFlux K u D g h') := by
    apply Neumann_ae hh
    filter_upwards with p
    funext i
    simp only [pressureFlux,G,flux,sub_eq_add_neg]
  have hnorm {t : ℝ} := negative_norm (t := t) hΩ hT hK hu hv hd hD hL hL' hw (pressure_law he hvK)
  refine ⟨u,g,hu,hw,hnorm (t := T) ⟨hT.le,le_rfl⟩,?_⟩
  intro t ht hsame
  have heq : u =ᵐ[cylinder Ω t] v := by
    have hz : (∫ p, shiftSq D d p^2 ∂cylinder Ω t) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hsame] with p hp
      simp [shiftSq,hp]
    have hj := (hu.1.sub hv.1).mono_measure (cylinder_le ht.2 Ω)
    have hk : (fun p => (u p-v p)^2) =ᵐ[cylinder Ω t] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hj.integrable_sq).mp
        (le_antisymm ((hnorm ht).trans_eq hz) (integral_nonneg fun _ => sq_nonneg _))
    filter_upwards [hk] with p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  exact ⟨heq,graph_unique hΩ (graph_early hΩ.2.2.1 hu ht.2) (graph_early hΩ.2.2.1 hv ht.2) heq⟩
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
variable {f : ST N × ℝ → ℝ} {w : Field N} {gw : Flow N}
def kSlope (f : ST N × ℝ → ℝ) (x : ST N × ℝ) := deriv (fun y => f (x.1,y)) x.2
def kGrad (f : ST N × ℝ → ℝ) (i : Fin (N+1)) (x : ST N × ℝ) :=
  partialX (fun q => f (q,x.2)) x.1 i
lemma kSlope_eq (hf : ContDiff ℝ 1 f) (x) :
    kSlope f x = fderiv ℝ f x (0,1) := by
  have hd := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  exact ((hf.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt x.2 hd).deriv
lemma kGrad_eq (hf : ContDiff ℝ 1 f) (i) (x) :
    kGrad f i x = fderiv ℝ f x ((EuclideanSpace.single i 1,0),0) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1 (𝕜 := ℝ))
  unfold kGrad partialX
  rw [show (fun q => f (q,x.2)) = f ∘ (fun q => (id q,x.2)) from rfl,
    ((hf.differentiable one_ne_zero x).hasFDerivAt.comp x.1 hd).fderiv]
  rfl
lemma partialX_variable (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w)
    (p : ST N) (i : Fin (N+1)) :
    partialX (fun q => f (q,w q)) p i =
      kGrad f i (p,w p) + kSlope f (p,w p) * partialX w p i := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hw.differentiable one_ne_zero p).hasFDerivAt
  rw [kGrad_eq hf,kSlope_eq hf]
  unfold partialX
  rw [show (fun q => f (q,w q)) = f ∘ (fun q => (id q,w q)) from rfl,
    ((hf.differentiable one_ne_zero (p,w p)).hasFDerivAt.comp p hd).fderiv]
  let e : ST N := (EuclideanSpace.single i 1,0)
  let A := fderiv ℝ f (p,w p)
  change A (e,fderiv ℝ w p e) = A (e,0) + A (0,1)*fderiv ℝ w p e
  have he : (e,fderiv ℝ w p e) = (e,(0:ℝ)) + (fderiv ℝ w p e) • ((0:ST N), (1:ℝ)) := by
    ext <;> simp
  rw [he,map_add,map_smul,smul_eq_mul,mul_comm]
lemma kSlope_cont (hf : ContDiff ℝ 1 f) : Continuous (kSlope f) := by
  simp_rw [funext (kSlope_eq hf)]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
lemma kGrad_cont (hf : ContDiff ℝ 1 f) (i) : Continuous (kGrad f i) := by
  simp_rw [funext (kGrad_eq hf i)]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
lemma kSupport (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    HasCompactSupport (kSlope f) ∧ ∀ i, HasCompactSupport (kGrad f i) := by
  have ha (v : ST N × ℝ) : HasCompactSupport (fun x => fderiv ℝ f x v) :=
    (hc.fderiv ℝ).comp_left (g := fun c : (ST N × ℝ) →L[ℝ] ℝ => c v) rfl
  constructor
  · rw [funext (kSlope_eq hf)]
    exact ha _
  · intro i
    rw [funext (kGrad_eq hf i)]
    exact ha _
lemma lift_mem [IsFiniteMeasure (cylinder Ω T)]
    (hf : Continuous f) (hc : HasCompactSupport f) (hw : MemLp w 2 (cylinder Ω T)) :
    MemLp (fun p => f (p,w p)) 2 (cylinder Ω T) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact MemLp.of_bound (hf.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hw.1)) C (Eventually.of_forall fun p => hC (p,w p))
lemma lift_limit [IsFiniteMeasure (cylinder Ω T)] {φ : ℕ → Field N}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hw : MemLp w 2 (cylinder Ω T)) (hφ : ∀ j, MemLp (φ j) 2 (cylinder Ω T))
    (ht : ∀ᵐ p ∂cylinder Ω T, Tendsto (fun j => φ j p) atTop (𝓝 (w p))) :
    Tendsto (fun j => ∫ p, (f (p,φ j p)-f (p,w p))^2 ∂cylinder Ω T) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  have h0 := (memLp_const (μ := cylinder Ω T) (p := 2) (1 : ℝ))
  have hx (v : Field N) (hv : MemLp v 2 (cylinder Ω T)) :=
    (lift_mem hf hc hv).aestronglyMeasurable
  have hB (p) : |f p| ≤ C := by simpa only [Real.norm_eq_abs] using hC p
  have he : Tendsto (fun _ : ℕ => ∫ _p, ((1:ℝ) - 1)^2 ∂cylinder Ω T) atTop (𝓝 0) := by simp
  have HH := Sobolev.mul_sq_limit (hx w hw) (fun j => hx (φ j) (hφ j))
    (fun z => hB _) (fun j z => hB _) (ht.mono (fun p hp => (hf.tendsto (p,w p)).comp
      (tendsto_const_nhds.prodMk_nhds hp))) h0 (fun _ => h0) he
  simpa only [mul_one] using HH
lemma compose_compact (hb : Bornology.IsBounded Ω) (hw : InGraph Ω T w gw)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    InGraph Ω T (fun p => f (p,w p))
      (fun p i => kGrad f i (p,w p) + kSlope f (p,w p) * gw p i) := by
  have := finite_cylinder hb T
  obtain ⟨hm,hg,φ,hφ,hs,hs'⟩ := hw
  have hi j := memL2_cyl (T := T) hb (hφ j).continuous
  obtain ⟨σ,hσ,ht⟩ := Sobolev.exists_ae_subseq hi hm hs
  have hD := kSupport hf hc
  have hk := kSlope_cont hf
  obtain ⟨C,hC⟩ := hD.1.exists_bound_of_continuous hk
  have hB (p) : |kSlope f p| ≤ C := by simpa only [Real.norm_eq_abs] using hC p
  have hM := (lift_mem hk hD.1 hm).aestronglyMeasurable
  have ha i := lift_mem (kGrad_cont hf i) (hD.2 i) hm
  have hd i := Sobolev.mul_memLp_two hM (fun x => hB _) (hg i)
  refine ⟨lift_mem hf.continuous hc hm,fun i => (ha i).add (hd i),
    fun j p => f (p,φ (σ j) p), fun j => hf.comp (contDiff_id.prodMk (hφ _)),
    lift_limit hf.continuous hc hm (fun j => hi (σ j)) ht,?_⟩
  intro i
  simp_rw [fun j p => partialX_variable hf (hφ (σ j)) p i]
  have hJ (j) := (lift_mem hk hD.1 (hi (σ j))).aestronglyMeasurable
  have ht' : ∀ᵐ p ∂cylinder Ω T, Tendsto (fun j => kSlope f (p,φ (σ j) p)) atTop
      (𝓝 (kSlope f (p,w p))) := ht.mono fun p hp => (hk.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds hp)
  exact Sobolev.add_sq_limit (ha i) (hd i)
    (fun j => lift_mem (kGrad_cont hf i) (hD.2 i) (hi (σ j)))
    (fun j => Sobolev.mul_memLp_two (hJ j) (fun x => hB _) (memL2_dx hb (hφ (σ j)) i))
    (lift_limit (kGrad_cont hf i) (hD.2 i) hm (fun j => hi (σ j)) ht)
    (Sobolev.mul_sq_limit hM hJ (fun _ => hB _) (fun _ _ => hB _) ht' (hg i)
      (fun j => memL2_dx hb (hφ (σ j)) i) ((hs' i).comp hσ.tendsto_atTop))
theorem compose_graph (hb : Bornology.IsBounded Ω) (hw : InGraph Ω T w gw)
    {B : ℝ} (hB : ∀ᵐ p ∂cylinder Ω T, |w p| ≤ B)
    (hf : ContDiff ℝ 1 f) :
    InGraph Ω T (fun p => f (p,w p))
      (fun p i => partialX (fun q => f (q,w p)) p i + deriv (fun y => f (p,y)) (w p) * gw p i) := by
  have hb' := (cylinder_bounded hb T).closure.prod (isBounded_Icc (-B) B)
  obtain ⟨R,hR,hsub⟩ := hb'.subset_ball_lt 0 0
  let c : ContDiffBump (0 : ST N × ℝ) := ⟨R,R+1,hR,by linarith⟩
  let F : ST N × ℝ → ℝ := c * f
  have hF : ContDiff ℝ 1 F := c.contDiff.mul hf
  have h0 : HasCompactSupport F := c.hasCompactSupport.mul_right
  have ha : ∀ᵐ p ∂cylinder Ω T, p ∈ closure (spaceTime Ω T) := by
    exact ae_mono (Measure.restrict_mono_set _ subset_closure)
      (ae_restrict_mem isClosed_closure.measurableSet)
  have he : ∀ᵐ p ∂cylinder Ω T, F =ᶠ[𝓝 (p,w p)] f := by
    filter_upwards [ha,hB] with p hp hB'
    have hmem : (p,w p) ∈ ball (0 : ST N × ℝ) c.rIn :=
      hsub ⟨hp,abs_le.mp hB'⟩
    filter_upwards [c.eventuallyEq_one_of_mem_ball hmem] with q hq
    simp only [F,Pi.mul_apply,hq,Pi.one_apply,one_mul]
  apply (compose_compact hb hw hF h0).congr
  · exact he.mono fun p hp => hp.eq_of_nhds
  · intro i
    filter_upwards [he] with p hp
    change kGrad F i (p,w p) + kSlope F (p,w p) * gw p i =
      kGrad f i (p,w p) + kSlope f (p,w p) * gw p i
    rw [kGrad_eq hF,kGrad_eq hf,kSlope_eq hF,kSlope_eq hf,hp.fderiv_eq]
structure LevelProfile (h : ST N × ℝ → ℝ) : Prop where
  reg : ContDiff ℝ 1 h
  bounds : ∀ p k, 1/2 ≤ deriv (fun y => h (p,y)) k ∧ deriv (fun y => h (p,y)) k ≤ 3/2
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
variable {h : ST N × ℝ → ℝ}
lemma LevelProfile.slope (H : LevelProfile h) (p) {k r : ℝ} (hkr : k ≤ r) :
    (r-k)/2 ≤ h (p,r)-h (p,k) ∧ h (p,r)-h (p,k) ≤ 3*(r-k)/2 := by
  rcases hkr.eq_or_lt with e|e
  · rw [e]; simp
  have hf : ContDiff ℝ 1 (fun y => h (p,y)) := H.reg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope _ e hf.continuous.continuousOn
    (hf.differentiable one_ne_zero).differentiableOn
  have hb := H.bounds p z
  rw [hz] at hb
  constructor <;> linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp hb.1,
    (div_le_iff₀ (sub_pos.mpr e)).mp hb.2]
lemma LevelProfile.lower (H : LevelProfile h) (p k r) :
    |k-r| ≤ 2*|h (p,k)-h (p,r)| := by
  rcases le_total k r with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linarith only [(H.slope p e).1,neg_le_abs (h (p,k)-h (p,r))]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [(H.slope p e).1,le_abs_self (h (p,k)-h (p,r))]
lemma LevelProfile.inj (H : LevelProfile h) (p) :
    Function.Injective (fun k => h (p,k)) := by
  intro x y he
  have hu := H.lower p x y
  rw [show h (p,x) = h (p,y) from he,sub_self,abs_zero,mul_zero] at hu
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hu (abs_nonneg _)))
lemma LevelProfile.exists (H : LevelProfile h) (p b) : ∃ k, h (p,k) = b := by
  let A := 2*|b-h (p,0)|
  have hp : 0 ≤ A := by unfold A; positivity
  have ha : h (p,-A) ≤ b := by
    have := (H.slope p (neg_nonpos.mpr hp)).1
    unfold A at *
    linarith [neg_le_abs (b-h (p,0))]
  have hb : b ≤ h (p,A) := by
    have := (H.slope p hp).1
    unfold A at *
    linarith [le_abs_self (b-h (p,0))]
  have hc : Continuous (fun k => h (p,k)) := H.reg.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨k,_,hk⟩ := intermediate_value_Icc ((neg_nonpos.mpr hp).trans hp) hc.continuousOn ⟨ha,hb⟩
  exact ⟨k,hk⟩
def LevelProfile.param (H : LevelProfile h) (x : ST N × ℝ) : ℝ :=
  Classical.choose (H.exists x.1 x.2)
lemma LevelProfile.right (H : LevelProfile h) (p b) : h (p,H.param (p,b)) = b :=
  Classical.choose_spec (H.exists p b)
lemma invertible_scalar (A : ℝ →L[ℝ] ℝ) (hA : A 1 ≠ 0) : A.IsInvertible := by
  have h (x : ℝ) : A x = x * A 1 := by simpa using A.map_smul x (1:ℝ)
  let B := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
  · ext
    rw [ContinuousLinearMap.comp_apply,h]
    simp only [B,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    field_simp
  · ext
    rw [ContinuousLinearMap.comp_apply,h]
    simp only [B,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    field_simp
theorem LevelProfile.smooth_parameter (H : LevelProfile h) :
    ContDiff ℝ 1 H.param := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let F : (ST N × ℝ) × ℝ → ℝ := fun x => h (x.1.1,x.2) - x.1.2
  let x : (ST N × ℝ) × ℝ := (z,H.param z)
  have hc : ContDiff ℝ 1 F := (H.reg.comp ((contDiff_fst.fst).prodMk contDiff_snd)).sub
    contDiff_fst.snd
  have h' := hc.contDiffAt (x := x)
  have he : F x = 0 := sub_eq_zero.mpr (H.right z.1 z.2)
  have hi : (fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ (ST N × ℝ) ℝ).IsInvertible := by
    apply invertible_scalar
    have hd := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
    have ha := (hc.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt x.2 hd
    have hm : Differentiable ℝ (fun y => h (z.1,y)) :=
      (H.reg.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have hb : HasDerivAt (fun y => F (z,y)) (deriv (fun y => h (z.1,y)) x.2) x.2 :=
      (hm x.2).hasDerivAt.sub_const z.2
    have hu : fderiv ℝ F x (0,1) = deriv (fun y => h (z.1,y)) x.2 := ha.unique hb
    change fderiv ℝ F x (0,1) ≠ 0
    rw [hu]
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (H.bounds z.1 x.2).1).ne'
  apply (h'.contDiffAt_implicitFunction one_ne_zero hi).congr_of_eventuallyEq
  filter_upwards [h'.eventually_apply_implicitFunction one_ne_zero hi] with v hv
  rw [he] at hv
  apply H.inj v.1
  exact (H.right v.1 v.2).trans (sub_eq_zero.mp hv).symm
def LevelProfile.level (H : LevelProfile h) (w : Field N) (p : ST N) := H.param (p,w p)
lemma LevelProfile.compose (H : LevelProfile h) (w : Field N) (p : ST N) :
    h (p,H.level w p) = w p := H.right _ _
lemma LevelProfile.continuous {s : Set (ST N)} {w : Field N}
    (H : LevelProfile h) (hw : ContinuousOn w s) : ContinuousOn (H.level w) s :=
  H.smooth_parameter.continuous.comp_continuousOn (continuousOn_id.prodMk hw)
lemma cylinder_compact (hb : Bornology.IsBounded Ω) (T : ℝ) :
    IsCompact (closure Ω ×ˢ Icc 0 T) :=
  (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩).prod isCompact_Icc
lemma bounded_from_closure (hΩ : IsBoundedLipschitzDomain Ω) {w : Field N}
    (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T)) :
    ∃ B : ℝ, ∀ᵐ p ∂cylinder Ω T, |w p| ≤ B := by
  obtain ⟨B,hB⟩ := (cylinder_compact hΩ.2.2.1 T).exists_bound_of_continuousOn hw
  refine ⟨B,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume)
    (hΩ.1.measurableSet.prod (measurableSet_Ioo (a := (0:ℝ)) (b := T)))] with p hp
  simpa only [Real.norm_eq_abs] using hB p ⟨subset_closure hp.1,Ioo_subset_Icc_self hp.2⟩
theorem LevelProfile.recover {w : Field N} {gw : Flow N}
    (H : LevelProfile h) (hΩ : IsBoundedLipschitzDomain Ω) (hw : InGraph Ω T w gw)
    (hc : ContinuousOn w (closure Ω ×ˢ Icc 0 T)) :
    ∃ gz, InGraph Ω T (H.level w) gz ∧
      ∀ᵐ p ∂cylinder Ω T, ∀ i,
        gw p i = kGrad h i (p,H.level w p) + kSlope h (p,H.level w p) * gz p i := by
  have hb := hΩ.2.2.1
  obtain ⟨_,hB⟩ := bounded_from_closure hΩ hc
  obtain ⟨_,hZ⟩ := bounded_from_closure hΩ (H.continuous hc)
  have hz := compose_graph hb hw hB H.smooth_parameter
  refine ⟨_,hz,?_⟩
  have hh := compose_graph hb hz hZ H.reg
  have he : w =ᵐ[cylinder Ω T] (fun p => h (p,H.level w p)) :=
    Eventually.of_forall fun p => (H.compose w p).symm
  filter_upwards [graph_unique hΩ hw hh he] with p hp
  exact fun i => congrFun hp i
lemma LevelProfile.level_error (H : LevelProfile h) (w : Field N) (p : ST N) :
    |H.level w p| ≤ 2*(|w p| + |h (p,0)|) := by
  have he := H.lower p (H.level w p) 0
  rw [sub_zero,H.compose] at he
  exact he.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))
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
variable {h : ST N × ℝ → ℝ} {s d S D : Field N} {g b G B : Flow N} {K : ℝ}
  {V : ST N × ℝ → Fin (N+1) → ℝ}
def layerValue (s : Field N) (h : ST N × ℝ → ℝ) (p : ST N) (k : ℝ) := s p + h (p,k)
def layerFlux (K : ℝ) (h : ST N × ℝ → ℝ) (s D : Field N) (g B : Flow N)
    (p : ST N) (k : ℝ) (i : Fin (N+1)) :=
  diffusivity K (layerValue s h p k) * (g p i + kGrad h i (p,k)) - D p * B p i / 2
def shiftedFlux (K : ℝ) (h : ST N × ℝ → ℝ) (s d D : Field N) (g b B : Flow N)
    (V : ST N × ℝ → Fin (N+1) → ℝ) (p : ST N) (k : ℝ) (i : Fin (N+1)) :=
  V (p,k) i - (layerFlux K h s D g B p k i - actualFlux s d g b p i)
def paramCoeff (K : ℝ) (h : ST N × ℝ → ℝ) (S z : Field N) (p : ST N) :=
  diffusivity K (S p) * kSlope h (p,z p)
lemma paramCoeff_bound (H : LevelProfile h) (hK : 0 ≤ K) (S z : Field N) (p : ST N) :
    1/2 ≤ paramCoeff K h S z p ∧ paramCoeff K h S z p ≤ (1+K/2)*(3/2) := by
  have hd := diff_le hK (S p)
  have hk : 1/2 ≤ kSlope h (p,z p) ∧ kSlope h (p,z p) ≤ 3/2 := H.bounds p (z p)
  unfold paramCoeff
  exact ⟨by nlinarith only [hd.1,hk.1],mul_le_mul hd.2 hk.2 (by linarith) (by linarith)⟩
lemma paramCoeff_elliptic (H : LevelProfile h) (hK : 0 ≤ K) {z : Field N}
    (hS : AEStronglyMeasurable S (cylinder Ω T))
    (hz : AEStronglyMeasurable z (cylinder Ω T)) :
    Elliptic (cylinder Ω T) (paramCoeff K h S z) (1/2) ((1+K/2)*(3/2)) :=
  ⟨((diff_cont K).comp_aestronglyMeasurable hS).mul
    ((kSlope_cont H.reg).comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hz)), by norm_num,
    Eventually.of_forall (paramCoeff_bound H hK S z)⟩
lemma layer_identity (H : LevelProfile h) (S s : Field N) (p : ST N) :
    layerValue s h p (H.level (S-s) p) = S p := by
  rw [layerValue,H.compose,Pi.sub_apply]
  ring
theorem repair_variables (H : LevelProfile h) (hΩ : IsBoundedLipschitzDomain Ω)
    (hS : InGraph Ω T S G) (hs : InGraph Ω T s g)
    (hc : ContinuousOn (S-s) (closure Ω ×ˢ Icc 0 T))
    (K : ℝ) (D d : Field N) (B b : Flow N) (V : ST N × ℝ → Fin (N+1) → ℝ) :
    let z := H.level (S-s)
    ∃ gz, InGraph Ω T z gz ∧
      (∀ᵐ p ∂cylinder Ω T, ∀ i, G p i =
        g p i + kGrad h i (p,z p) + kSlope h (p,z p)*gz p i) ∧
      (∀ᵐ p ∂cylinder Ω T, ∀ i, pressureFlux K S D G B p i - actualFlux s d g b p i =
        V (p,z p) i + paramCoeff K h S z p * gz p i -
        shiftedFlux K h s d D g b B V p (z p) i) := by
  intro z
  obtain ⟨gz,hgz,he⟩ := H.recover hΩ (graph_minus hΩ.2.2.1 hS hs) hc
  have hr : ∀ᵐ p ∂cylinder Ω T, ∀ i, G p i =
      g p i + kGrad h i (p,z p) + kSlope h (p,z p)*gz p i := by
    filter_upwards [he] with p hp
    intro i
    have hh : G p i - g p i = kGrad h i (p,z p) + kSlope h (p,z p)*gz p i := hp i
    linarith only [hh]
  refine ⟨gz,hgz,hr,?_⟩
  filter_upwards [hr] with p hp
  intro i
  have hw : layerValue s h p (z p) = S p := layer_identity H S s p
  unfold pressureFlux shiftedFlux layerFlux paramCoeff
  rw [hp i,hw]
  ring
lemma shift_integrable (H : LevelProfile h) (hΩ : IsBoundedLipschitzDomain Ω) (hK : 0 ≤ K)
    (hS : InGraph Ω T S G) (hs : InGraph Ω T s g)
    (hd : InGraph Ω T d b) (hD : InGraph Ω T D B)
    {L : ℝ} (hl : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L ∧ |D p| ≤ L ∧ s p ∈ Icc 0 K)
    (hc : ContinuousOn (S-s) (closure Ω ×ˢ Icc 0 T))
    (hv : ∀ i, Continuous (fun x => V x i)) (i : Fin (N+1)) :
    MemLp (fun p => shiftedFlux K h s d D g b B V p (H.level (S-s) p) i) 2 (cylinder Ω T) := by
  let z := H.level (S-s)
  have hb := hΩ.2.2.1
  obtain ⟨gz,hgz,_,he⟩ := repair_variables H hΩ hS hs hc K D d B b V
  have hv' : MemLp (fun p => V (p,z p) i) 2 (cylinder Ω T) := by
    have hc' : ContinuousOn (fun p => V (p,z p) i) (closure Ω ×ˢ Icc 0 T) :=
      (hv i).comp_continuousOn (continuousOn_id.prodMk (H.continuous hc))
    have := finite_cylinder hb T
    obtain ⟨C,hC⟩ := bounded_from_closure hΩ hc'
    exact MemLp.of_bound ((hv i).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hgz.1.1)) C (hC.mono fun p hp => Real.norm_eq_abs _ |>.trans_le hp)
  have h1 := (pressure_graph hb hK hS hD (hl.mono fun _ hh => hh.2.1)).2.1 i
  have h2 := (pressure_graph hb hK hs hd (hl.mono fun _ hh => hh.1)).2.1 i
  have ha := (paramCoeff_elliptic H hK hS.1.1 hgz.1.1).mul (hgz.2.1 i)
  apply ((hv'.add ha).sub (h1.sub h2)).ae_eq
  filter_upwards [he,hl] with p hp h1
  have hh := hp i
  simp only [Pi.sub_apply,Pi.add_apply,pressureFlux,actualFlux,diff_exact h1.2.2] at hh ⊢
  linarith only [hh]
lemma level_control (H : LevelProfile h) (hΩ : IsBoundedLipschitzDomain Ω)
    (hu : InGraph Ω T S G) (hs : InGraph Ω T s g)
    (hc : ContinuousOn (S-s) (closure Ω ×ˢ Icc 0 T))
    {A : ℝ} (he : (∫ p, (S p-s p)^2 ∂cylinder Ω T) ≤ A) :
    (∫ p, H.level (S-s) p ^ 2 ∂cylinder Ω T) ≤
      8 * (A + ∫ p, h (p,0) ^ 2 ∂cylinder Ω T) := by
  have hb := hΩ.2.2.1
  have hh : MemLp (fun p => h (p,0)) 2 (cylinder Ω T) :=
    memL2_cyl hb (H.reg.continuous.comp (continuous_id.prodMk continuous_const))
  have hw := graph_minus hb hu hs
  obtain ⟨gz,hz,_⟩ := H.recover hΩ hw hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left he
    (∫ p, h (p,0)^2 ∂cylinder Ω T)) (by norm_num : (0:ℝ) ≤ 8))
  have hi : Integrable (fun p => (S p-s p)^2) (cylinder Ω T) := hw.1.integrable_sq
  rw [← integral_add hi hh.integrable_sq,← integral_const_mul]
  apply integral_mono hz.1.integrable_sq ((hi.add hh.integrable_sq).const_mul 8)
  intro p
  have hx := H.level_error (S-s) p
  have hn := pow_le_pow_left₀ (abs_nonneg _) hx 2
  simp only [Pi.sub_apply,Pi.add_apply,sq_abs] at hn ⊢
  nlinarith only [hn,sq_nonneg (|S p-s p|-|h (p,0)|),sq_abs (S p - s p),sq_abs (h (p,0))]
lemma level_neumann (hΩ : IsBoundedLipschitzDomain Ω) (hK : 0 ≤ K)
    (hS : InGraph Ω T S G) (hs : InGraph Ω T s g)
    (hd : InGraph Ω T d b) (hD : InGraph Ω T D B)
    {L : ℝ} (hl : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L ∧ |D p| ≤ L ∧ s p ∈ Icc 0 K)
    {a : Sp N} (he : Neumann Ω T a S (pressureFlux K S D G B))
    (he' : Neumann Ω T a s (actualFlux s d g b)) :
    Neumann Ω T 0 (S-s) (pressureFlux K S D G B - actualFlux s d g b) := by
  have hb := hΩ.2.2.1
  have h1 := pressure_graph hb hK hS hD (hl.mono fun _ hh => hh.2.1)
  have h2 := pressure_graph hb hK hs hd (hl.mono fun _ hh => hh.1)
  apply neumann_minus hb hS.1 hs.1 h1.2.1 _ he he'
  intro i
  apply (h2.2.1 i).ae_eq
  filter_upwards [hl] with p hp
  simp only [pressureFlux,diff_exact hp.2.2,actualFlux]
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
variable {z : E (N+1) × ℝ} {I : Set ℝ} {u : E (N+1) × ℝ → ℝ}
  {g : E (N+1) × ℝ → Fin (N+1) → ℝ} {Λ R r d : ℝ}
theorem mono_sq_set {X : Type*} [MeasurableSpace X] {μ : Measure X} {S W : Set X}
    {f : X → ℝ} (hs : S ⊆ W) (hf : MemLp f 2 (μ.restrict W)) :
    (∫ x in S, f x^2 ∂μ) ≤ ∫ x in W, f x^2 ∂μ :=
  setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hs _)
end OMA.S_arxiv_2304_04329.Sobolev
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace
namespace OMA.S_arxiv_2304_04329.Sobolev
variable {N : ℕ} {Ω : Set (E (N+1))}
variable {z w : E (N+1) × ℝ} {I : Set ℝ} {S : Set (E (N+1) × ℝ)}
  {u : E (N+1) × ℝ → ℝ} {β K R r d : ℝ}
variable {T τ F Λ : ℝ}
def slab (Ω : Set (E (N+1))) (τ T : ℝ) := closure Ω ×ˢ Icc τ T
end OMA.S_arxiv_2304_04329.Sobolev
end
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
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
section PositivePart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
lemma asL2_repr {f : X → ℝ} (hf : MemLp f 2 μ) :
    (asL2 μ f : X → ℝ) =ᵐ[μ] f := by
  rw [asL2_eq hf]
  exact hf.coeFn_toLp
end PositivePart
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
    {u₀ : E (N+1) → ℝ} {u φ ψ A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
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
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
end
section
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
def levelSource (h : ST N × ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ)
    (p : ST N) (k : ℝ) : ℝ :=
  partialT (fun q => h (q,k)) p - ∑ i, partialX (fun q => V (q,k) i) p i
structure LevelSystem (Ω : Set (E (N+1))) (T : ℝ)
    (h : ST N × ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ)
    (w₀ : E (N+1) → ℝ) (w : Field N) (gw J : Flow N) (z : Field N) (gz : Flow N) : Prop where
  bounded : Bornology.IsBounded Ω
  isOpen : IsOpen Ω
  time : 0 < T
  profile : LevelProfile h
  flux_reg : ∀ i, ContDiff ℝ 1 (fun r => V r i)
  support : ∃ K : Set (E (N+1)), IsCompact K ∧ K ⊆ Ω ∧
    ∀ p k i, p.1 ∉ K → V (p,k) i = 0
  initial : MemLp w₀ 2 (volume.restrict Ω)
  state : InGraph Ω T w gw
  flux : ∀ i, MemLp (fun p => J p i) 2 (cylinder Ω T)
  equation : Neumann Ω T w₀ w J
  levels : InGraph Ω T z gz
  cont : ContinuousOn z (closure Ω ×ˢ Icc 0 T)
  value : w =ᵐ[cylinder Ω T] fun p => h (p,z p)
  zero : ∀ x ∈ Ω, z (x,0) = 0
structure LevelBounds (Ω : Set (E (N+1))) (L : ℝ)
    (h : ST N × ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ)
    (J : Flow N) (z : Field N) (gz : Flow N)
    (a : Field N) (R : Flow N) (κ Λ : ℝ) (g : ℝ → ℝ) : Prop where
  elliptic : Elliptic (cylinder Ω L) a κ Λ
  error : ∀ i, MemLp (fun p => R p i) 2 (cylinder Ω L)
  split : ∀ᵐ p ∂cylinder Ω L, ∀ i, J p i = V (p,z p) i + a p * gz p i - R p i
  source : ∀ᵐ p ∂cylinder Ω L, ∀ k, |k| ≤ |z p| → |levelSource h V p k| ≤ g p.2
  integrable : Integrable (fun p => g p.2) (cylinder Ω L)
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ}
abbrev LevelFlow (N : ℕ) := ST N × ℝ → Fin (N+1) → ℝ
variable {h : ST N × ℝ → ℝ} {s d S D : Field N} {g b G B : Flow N} {K : ℝ}
  {V : LevelFlow N}
def residual (K : ℝ) (h : ST N × ℝ → ℝ) (s d D : Field N) (g b B : Flow N)
    (V : LevelFlow N) (z : Field N) (p : ST N) (i : Fin (N+1)) :=
  shiftedFlux K h s d D g b B V p (z p) i
def newFlux (K : ℝ) (S s d D : Field N) (G g b B : Flow N) :=
  pressureFlux K S D G B - actualFlux s d g b
structure MovingProfile (Ω : Set (E (N+1))) (h : ST N × ℝ → ℝ) (V : LevelFlow N) : Prop extends LevelProfile h where
  flux : ∀ i, ContDiff ℝ 1 (fun r => V r i)
  support : ∃ K₀ : Set (E (N+1)), IsCompact K₀ ∧ K₀ ⊆ Ω ∧ ∀ p k i, p.1 ∉ K₀ → V (p,k) i = 0
  zero : ∀ x ∈ Ω, h ((x,0),0) = 0
  law : ∀ p k, levelSource h V p k = 0
structure PressurePair (Ω : Set (E (N+1))) (T K : ℝ) (s d S D : Field N) (g b G B : Flow N) :
    Prop where
  dom : IsBoundedLipschitzDomain Ω
  time : 0 < T
  cutoff : 0 ≤ K
  regS : InGraph Ω T S G
  regs : InGraph Ω T s g
  regd : InGraph Ω T d b
  regD : InGraph Ω T D B
  bound : ∃ L, ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L ∧ |D p| ≤ L ∧ s p ∈ Icc 0 K
  cont : ContinuousOn (S-s) (closure Ω ×ˢ Icc 0 T)
  initial : ∀ x ∈ Ω, S (x,0) = s (x,0)
  old : ∃ a, Neumann Ω T a s (actualFlux s d g b) ∧ Neumann Ω T a S (pressureFlux K S D G B)
lemma PressurePair.flux (P : PressurePair Ω T K s d S D g b G B) (i : Fin (N+1)) :
    MemLp (fun p => newFlux K S s d D G g b B p i) 2 (cylinder Ω T) := by
  obtain ⟨L,hL⟩ := P.bound
  have hb := P.dom.2.2.1
  have hx := (pressure_graph hb P.cutoff P.regS P.regD (hL.mono fun _ h => h.2.1)).2.1 i
  have hy := (pressure_graph hb P.cutoff P.regs P.regd (hL.mono fun _ h => h.1)).2.1 i
  apply (hx.sub hy).ae_eq
  filter_upwards [hL] with p hp
  simp only [newFlux,Pi.sub_apply,pressureFlux,actualFlux,diff_exact hp.2.2]
theorem level_system_exists (H : MovingProfile Ω h V) (P : PressurePair Ω T K s d S D g b G B) :
    let z := H.toLevelProfile.level (S-s)
    let J := newFlux K S s d D G g b B
    ∃ gz, LevelSystem Ω T h V 0 (S-s) (G-g) J z gz ∧
      LevelBounds Ω T h V J z gz (paramCoeff K h S z) (residual K h s d D g b B V z)
        (1/2) ((1+K/2)*(3/2)) 0 ∧
      (∀ᵐ p ∂cylinder Ω T, ∀ i, G p i =
        g p i + kGrad h i (p,z p) + kSlope h (p,z p) * gz p i) := by
  intro z J
  have hd := P.dom
  have hb := hd.2.2.1
  obtain ⟨L,hL⟩ := P.bound
  obtain ⟨a,ha,hA⟩ := P.old
  have hn := level_neumann hd P.cutoff P.regS P.regs P.regd P.regD hL hA ha
  obtain ⟨gz,hgz,hg,he⟩ := repair_variables H.toLevelProfile hd P.regS P.regs P.cont K D d B b V
  refine ⟨gz,⟨hb,hd.1,P.time,H.toLevelProfile,H.flux,H.support,MemLp.zero,
      graph_minus hb P.regS P.regs,P.flux,hn,hgz,H.continuous P.cont,
      Eventually.of_forall (fun p => (H.compose _ p).symm),?_⟩,
    ⟨paramCoeff_elliptic H.toLevelProfile P.cutoff P.regS.1.1 hgz.1.1,
      shift_integrable H.toLevelProfile hd P.cutoff P.regS P.regs P.regd P.regD hL
        P.cont (fun i => (H.flux i).continuous),he,?_,integrable_zero _ _ _⟩,hg⟩
  · intro x hx
    apply H.inj (x,0)
    change h ((x,0),H.toLevelProfile.level (S-s) (x,0)) = h ((x,0),0)
    rw [H.compose,H.zero x hx,Pi.sub_apply,P.initial x hx,sub_self]
  · filter_upwards with p
    intro k _
    simp only [H.law,abs_zero,Pi.zero_apply,le_refl]
def axis (i : Fin (N+1)) : ST N := (EuclideanSpace.single i 1,0)
def dbase (f : ST N × ℝ → ℝ) (v : ST N) (x : ST N × ℝ) := fderiv ℝ f x (v,0)
def shiftProfile (Φ : LevelFlow N) (x : ST N × ℝ) :=
  x.2 + ∑ i, dbase (fun z => Φ z i) (axis i) x
def shiftVector (Φ : LevelFlow N) (x : ST N × ℝ) (i : Fin (N+1)) :=
  dbase (fun z => Φ z i) (0,1) x
variable {Φ : LevelFlow N}
lemma dbase_cont {f : ST N × ℝ → ℝ} (hc : ContDiff ℝ 2 f) (v : ST N) :
    ContDiff ℝ 1 (dbase f v) :=
  (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply
    (contDiff_const (c := (v,0)))
lemma dbase_eq {f : ST N × ℝ → ℝ} (hc : ContDiff ℝ 1 f) (v p : ST N) (k : ℝ) :
    fderiv ℝ (fun q => f (q,k)) p v = dbase f v (p,k) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const k p (𝕜 := ℝ))
  rw [show (fun q => f (q,k)) = f ∘ (fun q => (id q,k)) from rfl,
    ((hc.differentiable one_ne_zero (p,k)).hasFDerivAt.comp p hd).fderiv]
  rfl
open ContinuousLinearMap in
lemma dbase_swap {f : ST N × ℝ → ℝ} (hc : ContDiff ℝ 2 f) (u v : ST N) (x) :
    dbase (dbase f u) v x = dbase (dbase f v) u x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hc.fderiv_right (by norm_num)
  have he := hd.differentiable one_ne_zero x
  unfold dbase
  rw [fderiv_clm_apply he (differentiableAt_const (u,(0:ℝ))),
    fderiv_clm_apply he (differentiableAt_const (v,(0:ℝ)))]
  simp only [fderiv_const_apply,add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add]
  exact (hc.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (v,0) (u,0)
lemma shiftProfile_reg (hc : ∀ i, ContDiff ℝ 2 (fun x => Φ x i)) :
    ContDiff ℝ 1 (shiftProfile Φ) :=
  contDiff_snd.add (ContDiff.sum fun i _ => dbase_cont (hc i) (axis i))
open ContinuousLinearMap in
theorem no_source (hc : ∀ i, ContDiff ℝ 2 (fun x => Φ x i)) (p : ST N) (k : ℝ) :
    levelSource (shiftProfile Φ) (shiftVector Φ) p k = 0 := by
  unfold levelSource
  apply sub_eq_zero.mpr
  have he i := dbase_cont (hc i) (axis i)
  have hd i := dbase_cont (hc i) (0,1)
  have hm (i : Fin (N+1)) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun q => dbase (fun z => Φ z i) (axis i) (q,k)) p :=
    ((he i).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p
  unfold partialT shiftProfile partialX shiftVector
  rw [fderiv_const_add,fderiv_fun_sum hm,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [dbase_eq (he i), dbase_eq (hd i)]
  exact dbase_swap (hc i) (axis i) (0,1) (p,k)
lemma dbase_off {A : Set (ST N)} (hA : IsClosed A)
    (hzero : ∀ p k, p ∉ A → ∀ i, Φ (p,k) i = 0)
    {p : ST N} (hp : p ∉ A) (k : ℝ) (i : Fin (N+1)) (v : ST N) :
    dbase (fun x => Φ x i) v (p,k) = 0 := by
  have hx : (fun x => Φ x i) =ᶠ[𝓝 (p,k)] fun _ => (0 : ℝ) := by
    filter_upwards [continuousAt_fst.eventually (hA.isOpen_compl.mem_nhds hp)] with x h
    exact hzero x.1 x.2 h i
  rw [dbase,hx.fderiv_eq]
  simp
theorem moving_of_divergence (hc : ∀ i, ContDiff ℝ 2 (fun x => Φ x i)) {A : Set (ST N)}
    (hA : IsCompact A) (hsub : A ⊆ spaceTime Ω T)
    (hzero : ∀ p k, p ∉ A → ∀ i, Φ (p,k) i = 0)
    (hs : ∀ p k, 1/2 ≤ deriv (fun y => shiftProfile Φ (p,y)) k ∧
      deriv (fun y => shiftProfile Φ (p,y)) k ≤ 3/2) :
    MovingProfile Ω (shiftProfile Φ) (shiftVector Φ) := by
  refine ⟨⟨shiftProfile_reg hc,hs⟩,fun i => dbase_cont (hc i) _,?_,?_,no_source hc⟩
  · refine ⟨Prod.fst '' A,hA.image continuous_fst,?_,?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (hsub hp).1
    · intro p k i hx
      exact dbase_off hA.isClosed hzero (fun hp => hx ⟨p,hp,rfl⟩) k i _
  · intro x _
    have h0 : (x,(0:ℝ)) ∉ A := fun hx => (lt_irrefl (0:ℝ)) (hsub hx).2.1
    rw [shiftProfile,Finset.sum_eq_zero (fun i _ => dbase_off hA.isClosed hzero h0 0 i _)]
    simp
end CrossDiffusion.Parabolic.Compactness
end
open MeasureTheory
open MeasureTheory Function
open scoped ContDiff NNReal Topology
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2304_04329
open scoped ENNReal
open MeasureTheory Set Filter Topology
open scoped ContDiff
open MeasureTheory Set Filter Topology
open scoped ContDiff
open MeasureTheory Set Filter Topology
open scoped ContDiff
open MeasureTheory Set Filter Topology
open scoped ContDiff
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal RealInnerProductSpace ContDiff
end
section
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
section ReverseTime
variable {T a b : ℝ}
lemma reflect_time (T : ℝ) :
    MeasurePreserving (fun t => T-t) (timeMeasure T) (timeMeasure T) := by
  have h := (volume.measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))
  have e : (fun t => T-t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [e] at h
  exact h
lemma integral_reverse_tangent {f d W : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hd : Integrable d (timeMeasure T))
    (hw : Integrable W (timeMeasure T)) (hw₀ : ∀ t, 0 ≤ W t)
    (h : ∀ᵐ t ∂timeMeasure T, ∃ g : ℝ → ℝ, HasDerivAt g (d t) t ∧
      ∀ s ∈ Icc t T, f t - f s ≤ g t - g s ∧ g t - g s ≤ (s-t) * W t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    f a - f b ≤ -(∫ t in Ioo a b, d t) := by
  have hr := reflect_time T
  have hc : ContinuousOn (fun t => f (T-t)) (Icc 0 T) :=
    hf.comp (continuousOn_const.sub continuousOn_id)
      (fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have hi : Integrable (fun t => - d (T-t)) (timeMeasure T) :=
    (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hd).comp_measurePreserving hr)).neg
  have hh : ∀ᵐ t ∂timeMeasure T, ∃ g : ℝ → ℝ, HasDerivAt g (-d (T-t)) t ∧
      ∀ s ∈ Icc 0 t, f (T-t) - f (T-s) ≤ g t - g s ∧
        g t - g s ≤ (t-s) * W (T-t) := by
    filter_upwards [hr.quasiMeasurePreserving.ae h] with t ht
    obtain ⟨g,hg,hl⟩ := ht
    refine ⟨fun r => g (T-r),?_,fun s hs => ?_⟩
    · simpa only [mul_neg_one] using! hg.comp t ((hasDerivAt_id' t).const_sub T)
    have hh := hl (T-s) ⟨sub_le_sub le_rfl hs.2,sub_le_self _ hs.1⟩
    rw [sub_sub_sub_cancel_left] at hh
    exact hh
  have hst := sub_le_sub_left hab T
  have he := integral_tangent_le hc hi (memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hw).comp_measurePreserving hr)) (fun _ => hw₀ _) hh
    (sub_nonneg.mpr hb) hst (sub_le_self _ ha)
  rw [sub_sub_cancel,sub_sub_cancel,integral_neg,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hst,intervalIntegral.integral_comp_sub_left,
    sub_sub_cancel,sub_sub_cancel, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo] at he
  exact he
end ReverseTime
section MovingPotential
variable {T a b C : ℝ} {B D : ℝ → ℝ} {F Z : ℝ → Y}
theorem moving_potential_chain
    (hF : MemLp F 2 (timeMeasure T)) (hZ : MemLp Z 2 (timeMeasure T))
    (hB : ContinuousOn B (Icc 0 T)) (hD : Integrable D (timeMeasure T))
    (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂timeMeasure T, ∃ I : ℝ → ℝ, HasDerivAt I (D t) t ∧
      ∀ s ∈ Icc 0 T, |I t-I s| ≤ C * |t-s| ∧
        B t - B s ≤ -⟪(∫ r in (0:ℝ)..t, F r) - (∫ r in (0:ℝ)..s, F r),Z t⟫ -
          (I t - I s))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    B b + (∫ t in Ioo a b, (⟪F t,Z t⟫ + D t)) = B a := by
  have hT := ha.trans (hab.trans hb)
  let P := fun t => ∫ r in (0:ℝ)..t, F r
  let J := fun t => ∫ r in (0:ℝ)..t, ‖F r‖ ^ 2
  let d := fun t => ⟪F t,Z t⟫ + D t
  let W := fun t => ‖Z t‖ ^ 2 + 2 * C
  have hP := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
    (hF.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞)))
  have hJ := time_norm_sq_integrable hF
  have hd : Integrable d (timeMeasure T) := (l2_inner_integrable hF hZ).add hD
  have hW : Integrable W (timeMeasure T) := (time_norm_sq_integrable hZ).add (integrable_const _)
  have hw (t) : 0 ≤ W t := add_nonneg (sq_nonneg _) (by positivity)
  have hI : ∀ᵐ t ∂timeMeasure T, ∃ I : ℝ → ℝ, HasDerivAt I (d t) t ∧
      HasDerivAt J (‖F t‖ ^ 2) t ∧ ∀ s ∈ Icc 0 T,
        B t - B s ≤ -(I t - I s) ∧
        -C * |t-s| + ⟪P t-P s,Z t⟫ ≤ I t-I s := by
    filter_upwards [h,ae_time_primitive hP,
      ae_time_primitive ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hJ)]
      with t ht hdP hdJ
    obtain ⟨I,hi,hb⟩ := ht
    have hu : HasDerivAt (fun r => ⟪P r,Z t⟫) ⟪F t,Z t⟫ t := by
      simpa only [inner_zero_right,zero_add] using hdP.inner ℝ (hasDerivAt_const t (Z t))
    refine ⟨fun r => ⟪P r,Z t⟫ + I r,hu.add hi,hdJ,fun s hs => ?_⟩
    have h₁ : B t - B s ≤ -⟪P t-P s,Z t⟫ - (I t-I s) := (hb s hs).2
    have h₂ := (abs_le.mp (hb s hs).1).1
    rw [inner_sub_left] at h₁ ⊢
    constructor <;> linarith
  have hm := timeSet_mono ha hb
  have hc := timeIntegral_ac hJ hT
  have h₁ : Integrable (fun t => -2 * d t) (timeMeasure T) := hd.const_mul _
  have h₂ := h₁.mono_measure hm
  change B b + (∫ t in Ioo a b, d t) = B a
  apply le_antisymm
  · have hl := integral_tangent_le (a := a) (b := b) (f := fun t => 2 * B t - J t)
      (d := fun t => -2 * d t - ‖F t‖ ^ 2)
      ((continuousOn_const.mul hB).sub hc) (h₁.sub hJ) hW hw
    have he : 2 * B b - J b - (2 * B a - J a) ≤
        ∫ t in Ioo a b, -2 * d t - ‖F t‖ ^ 2 := by
      refine hl ?_ ha hab hb
      filter_upwards [hI,ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
      obtain ⟨I,hi,hj,he⟩ := ht
      refine ⟨fun r => -2 * I r - J r,(hi.const_mul _).sub hj,fun s hs => ?_⟩
      obtain ⟨h₃,h₄⟩ := he s ⟨hs.1,hs.2.trans ht'.2.le⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at h₄
      have h₅ : -2 * ⟪P t-P s,Z t⟫ - (J t-J s) ≤ (t-s) * ‖Z t‖ ^ 2 :=
        integral_flux_young hF hs.1 hs.2 ht'.2.le (Z t)
      unfold W
      constructor <;> linarith
    rw [integral_sub h₂ (hJ.mono_measure hm), integral_const_mul,
      ← timeIntegral_diff hJ ha hab hb] at he
    unfold J at he
    linarith
  have hl := integral_reverse_tangent (a := a) (b := b) (f := fun t => 2 * B t + J t)
    (d := fun t => -2 * d t + ‖F t‖ ^ 2)
    ((continuousOn_const.mul hB).add hc) (h₁.add hJ) hW hw
  have he : 2 * B a + J a - (2 * B b + J b) ≤
      -(∫ t in Ioo a b, -2 * d t + ‖F t‖ ^ 2) := by
    refine hl ?_ ha hab hb
    filter_upwards [hI,ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
    obtain ⟨I,hi,hj,he⟩ := ht
    refine ⟨fun r => -2 * I r + J r,(hi.const_mul _).add hj,fun s hs => ?_⟩
    obtain ⟨h₃,h₄⟩ := he s ⟨ht'.1.le.trans hs.1,hs.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hs.1),inner_sub_left] at h₄
    have h₅ : -2 * ⟪P s-P t,-Z t⟫ - (J s-J t) ≤ (s-t) * ‖-Z t‖ ^ 2 :=
      integral_flux_young hF ht'.1.le hs.1 hs.2 (-Z t)
    rw [inner_neg_right,inner_sub_left,norm_neg] at h₅
    unfold W
    constructor <;> linarith
  rw [integral_add h₂ (hJ.mono_measure hm),integral_const_mul,
    ← timeIntegral_diff hJ ha hab hb] at he
  unfold J at he
  linarith
theorem EnergyGraph.Evolution.moving_chain {G : EnergyGraph V H Y}
    {x : H} {v : ℝ → V} {U : ℝ → H} (h : G.Evolution T x v F)
    (hU : ContinuousOn U (Icc 0 T)) (hae : U =ᵐ[timeMeasure T] fun t => G.j (v t))
    (hZ : MemLp Z 2 (timeMeasure T)) (hB : ContinuousOn B (Icc 0 T))
    (hD : Integrable D (timeMeasure T)) (hC : 0 ≤ C)
    (ht : ∀ᵐ t ∂timeMeasure T, ∃ (z : V) (I : ℝ → ℝ),
      G.k z = Z t ∧ HasDerivAt I (D t) t ∧
      ∀ s ∈ Icc 0 T, |I t-I s| ≤ C * |t-s| ∧ B t-B s ≤ ⟪U t-U s,G.j z⟫ - (I t-I s))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    B b + (∫ t in Ioo a b, (⟪F t,Z t⟫ + D t)) = B a := by
  apply moving_potential_chain h.flux hZ hB hD hC _ ha hab hb
  filter_upwards [ht,ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t hh ht'
  obtain ⟨z,I,hz,hi,he⟩ := hh
  refine ⟨I,hi,fun s hs => ?_⟩
  rw [← hz,← h.trace_increment hU hae hs (Ioo_subset_Icc_self ht') z]
  exact he s hs
end MovingPotential
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
section LevelPrimitive
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {q : ℝ → ℝ} {F : X × ℝ → ℝ}
def levelPrimitive (q : ℝ → ℝ) (F : X × ℝ → Y) (p : X × ℝ) : Y :=
  ∫ k in (0:ℝ)..p.2, q k • F (p.1,k)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] in
lemma levelPrimitive_real (q : ℝ → ℝ) (F : X × ℝ → ℝ) (p : X × ℝ) :
    levelPrimitive q F p = ∫ k in (0:ℝ)..p.2, q k * F (p.1,k) := rfl
omit [NormedSpace ℝ X] [CompleteSpace Y] in
lemma levelPrimitive_continuous {F : X × ℝ → Y} (hq : Continuous q)
    (hF : Continuous F) : Continuous (levelPrimitive q F) := by
  let K : (X × ℝ) → ℝ → Y := fun p t => q (p.2*t) • F (p.1,p.2*t)
  have hK : Continuous (Function.uncurry K) := by
    unfold K Function.uncurry
    fun_prop
  have hI := continuous_parametric_integral_of_continuous (μ := volume) hK
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  apply (continuous_snd.smul hI).congr
  intro p
  change p.2 • (∫ t in Icc (0:ℝ) 1, K p t) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  by_cases hp : p.2 = 0
  · simp [levelPrimitive,hp]
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun k => q k • F (p.1,k)) hp
  change (∫ t in (0:ℝ)..1, K p t) = _ at he
  rw [he,mul_zero,mul_one,smul_inv_smul₀ hp]
  rfl
omit [ProperSpace X] in
lemma movingEndpoint_hasFDerivAt (hq : Continuous q) (hF : Continuous F) (p : X × ℝ) :
    HasFDerivAt (fun r : X × ℝ => ∫ k in p.2..r.2, q k * F (r.1,k))
      ((q p.2 * F p) • ContinuousLinearMap.snd ℝ X ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun r : X × ℝ => q r.2 * F r) := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := p)) ε hε
  filter_upwards [Metric.ball_mem_nhds p hδ] with r hr
  have he : ∀ k ∈ uIoc p.2 r.2, ‖q k * F (r.1,k) - q p.2 * F p‖ ≤ ε := by
    intro k hk
    rw [← dist_eq_norm]
    apply le_of_lt (hd (x := (r.1,k)) _)
    have hk' := Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hk) left_mem_uIcc
    rw [dist_comm p.2] at hk'
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hr
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hr.1,lt_of_le_of_lt hk' hr.2⟩
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const he
  have hi : Continuous (fun k => q k * F (r.1,k)) := by fun_prop
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hb
  simp only [intervalIntegral.integral_same,sub_zero]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rw [← Real.dist_eq,← dist_eq_norm,Prod.dist_eq]
  exact le_max_right _ _
def levelDiff (F : X × ℝ → ℝ) (p : X × ℝ) : (X × ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp ((ContinuousLinearMap.fst ℝ X ℝ).prod (0 : (X × ℝ) →L[ℝ] ℝ))
omit [ProperSpace X] in
lemma levelDiff_continuous (hF : ContDiff ℝ 1 F) : Continuous (levelDiff F) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
lemma fixedEndpoint_hasFDerivAt (hq : Continuous q) (hF : ContDiff ℝ 1 F) (p : X × ℝ) :
    HasFDerivAt (fun r : X × ℝ => ∫ k in (0:ℝ)..p.2, q k * F (r.1,k))
      (levelPrimitive q (levelDiff F) p) p := by
  let D : X × ℝ → (X × ℝ) →L[ℝ] ℝ := fun r => q r.2 • levelDiff F r
  have hd : Continuous D := (hq.comp continuous_snd).smul (levelDiff_continuous hF)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p.1 1).prod
      (isCompact_uIcc (a := 0) (b := p.2))).exists_bound_of_continuousOn hd.continuousOn
  have hk (r : X × ℝ) : Continuous (fun k => q k * F (r.1,k)) := by
    have := hF.continuous
    fun_prop
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun r : X × ℝ => fun k => q k * F (r.1,k))
    (F' := fun r : X × ℝ => fun k => D (r.1,k)) (bound := fun _ => C)
    (closedBall_mem_nhds p zero_lt_one)
    (Eventually.of_forall fun r => (hk r).aestronglyMeasurable)
    ((hk p).intervalIntegrable _ _) ?_ ?_ intervalIntegrable_const ?_
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun k hk' r hr => hC _ ⟨?_,uIoc_subset_uIcc hk'⟩
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hr
    exact hr.1
  · refine Eventually.of_forall fun k _ r _ => ?_
    have he := (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt (x := r)
    exact ((hF.differentiable one_ne_zero (r.1,k)).hasFDerivAt.comp r
      (he.prodMk (hasFDerivAt_const k r (𝕜 := ℝ)))).const_smul (q k)
theorem levelPrimitive_hasFDerivAt (hq : Continuous q) (hF : ContDiff ℝ 1 F) (p : X × ℝ) :
    HasFDerivAt (levelPrimitive q F)
      (levelPrimitive q (levelDiff F) p + (q p.2 * F p) • ContinuousLinearMap.snd ℝ X ℝ) p := by
  have hd := (fixedEndpoint_hasFDerivAt hq hF p).add (movingEndpoint_hasFDerivAt hq hF.continuous p)
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun r => ?_
  have hi : Continuous (fun k => q k * F (r.1,k)) := by
    have := hF.continuous
    fun_prop
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)).symm
theorem levelPrimitive_c1 (hq : Continuous q) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (levelPrimitive q F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (levelPrimitive_hasFDerivAt hq hF p).differentiableAt, ?_⟩
  have hh := (levelPrimitive_continuous hq (levelDiff_continuous hF)).add
    (((hq.comp continuous_snd).mul hF.continuous).smul
      (continuous_const (y := ContinuousLinearMap.snd ℝ X ℝ)))
  exact hh.congr (fun p => (levelPrimitive_hasFDerivAt hq hF p).fderiv.symm)
lemma levelPrimitive_fderiv (hq : Continuous q) (hF : ContDiff ℝ 1 F) (p e : X × ℝ) :
    fderiv ℝ (levelPrimitive q F) p e =
      (∫ k in (0:ℝ)..p.2, q k * fderiv ℝ F (p.1,k) (e.1,0)) + q p.2 * F p * e.2 := by
  rw [(levelPrimitive_hasFDerivAt hq hF p).fderiv]
  change levelPrimitive q (levelDiff F) p e + q p.2 * F p * e.2 = _
  congr 1
  have hi : Continuous (fun k => q k • levelDiff F (p.1,k)) :=
    hq.smul ((levelDiff_continuous hF).comp (continuous_const.prodMk continuous_id))
  exact ((ContinuousLinearMap.apply ℝ ℝ e).intervalIntegral_comp_comm
    (hi.intervalIntegrable _ _)).symm
omit [ProperSpace X] in
lemma levelPrimitive_slope (hq : Continuous q) (hF : ContDiff ℝ 1 F) (p : X × ℝ) :
    deriv (fun y => levelPrimitive q F (p.1,y)) p.2 = q p.2 * F p := by
  have hi : Continuous (fun k => q k * F (p.1,k)) := by
    have := hF.continuous
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 p.2)
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).deriv
end LevelPrimitive
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
def kTime (h : ST N × ℝ → ℝ) (r : ST N × ℝ) := partialT (fun p => h (p,r.2)) r.1
lemma kTime_eq (hh : ContDiff ℝ 1 h) (r : ST N × ℝ) :
    kTime h r = fderiv ℝ h r ((0,1),0) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) r.1).prodMk (hasFDerivAt_const r.2 r.1 (𝕜 := ℝ))
  unfold kTime partialT
  rw [show (fun p => h (p,r.2)) = h ∘ (fun p => (id p,r.2)) from rfl,
    ((hh.differentiable one_ne_zero r).hasFDerivAt.comp r.1 hd).fderiv]
  rfl
lemma kTime_cont (hh : ContDiff ℝ 1 h) : Continuous (kTime h) := by
  simp_rw [show kTime h = fun r => fderiv ℝ h r ((0,1),0) from funext (kTime_eq hh)]
  exact (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma levelPrimitive_time (hq : Continuous q) (hh : ContDiff ℝ 1 h) (r : ST N × ℝ) :
    kTime (levelPrimitive q h) r = levelPrimitive q (kTime h) r := by
  rw [kTime_eq (levelPrimitive_c1 hq hh), levelPrimitive_fderiv hq hh,levelPrimitive_real]
  simp only [mul_zero,add_zero,kTime_eq hh]
lemma levelPrimitive_grad (hq : Continuous q) (hh : ContDiff ℝ 1 h)
    (i : Fin (N+1)) (r : ST N × ℝ) :
    kGrad (levelPrimitive q h) i r = levelPrimitive q (kGrad h i) r := by
  rw [kGrad_eq (levelPrimitive_c1 hq hh), levelPrimitive_fderiv hq hh,levelPrimitive_real]
  simp only [mul_zero,add_zero,kGrad_eq hh]
lemma levelPrimitive_graph (hΩ : Bornology.IsBounded Ω) (hz : InGraph Ω T z gz)
    {B : ℝ} (hB : ∀ᵐ p ∂cylinder Ω T, |z p| ≤ B)
    (hq : Continuous q) (hh : ContDiff ℝ 1 h) :
    InGraph Ω T (fun p => levelPrimitive q h (p,z p)) (fun p i =>
      levelPrimitive q (kGrad h i) (p,z p) + q (z p) * h (p,z p) * gz p i) := by
  refine (compose_graph hΩ hz hB (levelPrimitive_c1 hq hh)).congr EventuallyEq.rfl ?_
  intro i
  refine Eventually.of_forall fun p => ?_
  change kGrad (levelPrimitive q h) i (p,z p) +
    deriv (fun y => levelPrimitive q h (p,y)) (z p) * gz p i = _
  rw [levelPrimitive_grad hq hh,levelPrimitive_slope hq hh (p,z p)]
lemma level_cutoff (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    {K : Set (E (N+1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ψ : E (N+1) → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ∀ x ∈ K, ψ x = 1 ∧ ∀ i, Sobolev.grad ψ x i = 0 := by
  obtain ⟨ψ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (E (N+1))) (n := 1) ho.isClosed_compl hK.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr hKΩ)
  have hs : tsupport ⇑ψ ⊆ Ω := by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (h0.filter_mono (nhds_le_nhdsSet (show x ∈ Ωᶜ from hn)))) hx
  refine ⟨ψ,contMDiff_iff_contDiff.mp ψ.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hΩ.isCompact_closure
      (subset_tsupport _ |>.trans (hs.trans subset_closure)),hs,?_⟩
  intro x hx
  have eh : ⇑ψ =ᶠ[𝓝 x] fun _ => (1:ℝ) := h1.filter_mono (nhds_le_nhdsSet hx)
  refine ⟨eh.eq_of_nhds,fun i => ?_⟩
  unfold Sobolev.grad
  rw [eh.fderiv_eq]
  simp
lemma compact_gradient_integral (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    {K : Set (E (N+1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {v : E (N+1) → ℝ} {d : E (N+1) → Fin (N+1) → ℝ} (hv : Sobolev.InGraph Ω v d)
    (i : Fin (N+1)) (hs : ∀ x ∉ K, v x = 0 ∧ d x i = 0) :
    (∫ x in Ω, d x i) = 0 := by
  obtain ⟨ψ,hψ,hc,hs',hk⟩ := level_cutoff hΩ ho hK hKΩ
  have h := sobolev_ibp hΩ hv hψ hc hs' i
  have hl : (fun x => v x * Sobolev.grad ψ x i) = fun _ => (0:ℝ) := by
    ext x
    by_cases hx : x ∈ K
    · simp [(hk x hx).2 i]
    · simp [(hs x hx).1]
  have hr : (fun x => d x i * ψ x) = fun x => d x i := by
    ext x
    by_cases hx : x ∈ K
    · simp [(hk x hx).1]
    · simp [(hs x hx).2]
  rw [hl,hr,integral_zero] at h
  exact neg_eq_zero.mp h.symm
lemma levelPrimitive_compact (hq : Continuous q) (hh : ContDiff ℝ 1 h)
    {K : Set (E (N+1))} (hK : IsCompact K) (hs : ∀ p k, p.1 ∉ K → h (p,k) = 0)
    (i : Fin (N+1)) (r : ST N × ℝ) (hr : r.1.1 ∉ K) :
    levelPrimitive q h r = 0 ∧ levelPrimitive q (kGrad h i) r = 0 := by
  have hv (p : ST N × ℝ) (hp : p.1.1 ∉ K) : levelPrimitive q h p = 0 := by
    simp [levelPrimitive_real,hs p.1 _ hp]
  refine ⟨hv r hr,?_⟩
  have he : levelPrimitive q h =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
    have hmem : ∀ᶠ x : ST N × ℝ in 𝓝 r, x.1.1 ∈ Kᶜ :=
      (continuous_fst.fst.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hr))
    exact hmem.mono fun x hx => hv x hx
  rw [← levelPrimitive_grad hq hh, kGrad_eq (levelPrimitive_c1 hq hh), he.fderiv_eq]
  simp
lemma levelPrimitive_integral (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hz : InGraph Ω T z gz) {B : ℝ} (hB : ∀ᵐ p ∂cylinder Ω T, |z p| ≤ B)
    (hq : Continuous q) (hh : ContDiff ℝ 1 h)
    {K : Set (E (N+1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hs : ∀ p k, p.1 ∉ K → h (p,k) = 0) (i : Fin (N+1)) (hL : L ≤ T) :
    let d := fun p => levelPrimitive q (kGrad h i) (p,z p) + q (z p) * h (p,z p) * gz p i
    Integrable d (cylinder Ω L) ∧ (∫ p, d p ∂cylinder Ω L) = 0 := by
  intro d
  have hv := levelPrimitive_graph hΩ hz hB hq hh
  let :=  finite_cylinder hΩ L
  have hd : Integrable d (cylinder Ω L) :=
    ((hv.2.1 i).mono_measure (cylinder_le hL Ω)).integrable one_le_two
  refine ⟨hd,?_⟩
  rw [cylinder_prod] at hd ⊢
  rw [integral_prod_symm _ hd]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_time_mono hL (hv.slices hΩ).2.2] with t ht
  apply compact_gradient_integral hΩ ho hK hKΩ ht i
  intro x hx
  obtain ⟨h1,h2⟩ := levelPrimitive_compact hq hh hK hs i ((x,t),z (x,t)) hx
  refine ⟨h1,?_⟩
  rw [h2,hs (x,t) _ hx]
  ring
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
def levelError (h : ST N × ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ) (r : ST N × ℝ) : ℝ :=
  levelSource h V r.1 r.2
lemma levelPrimitive_source (hq : Continuous q) (hh : ContDiff ℝ 1 h)
    (hV : ∀ i, ContDiff ℝ 1 (fun r => V r i)) (r : ST N × ℝ) :
    levelPrimitive q (levelError h V) r = levelPrimitive q (kTime h) r -
      ∑ i, levelPrimitive q (kGrad (fun x => V x i) i) r := by
  let B := fun i => kGrad (fun x => V x i) i
  have hi : Continuous (fun k => q k * kTime h (r.1,k)) :=
    hq.mul ((kTime_cont hh).comp (continuous_const.prodMk continuous_id))
  have hj (i) : Continuous (fun k => q k * B i (r.1,k)) :=
    hq.mul ((kGrad_cont (hV i) i).comp (continuous_const.prodMk continuous_id))
  have eq : levelError h V = fun y => kTime h y - ∑ i, B i y := rfl
  simp only [levelPrimitive_real,eq,mul_sub,Finset.mul_sum]
  rw [intervalIntegral.integral_sub
    (hi.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _ => hj i)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (hj i).intervalIntegrable _ _)]
def levelDissipation (q : ℝ → ℝ) (h : ST N × ℝ → ℝ)
    (V : ST N × ℝ → Fin (N+1) → ℝ) (J : Flow N) (z : Field N) (gz : Flow N)
    (p : ST N) : ℝ :=
  (∑ i, (J p i - V (p,z p) i) * (q (z p) * gz p i)) +
    levelPrimitive q (levelError h V) (p,z p)
def levelRaw (q : ℝ → ℝ) (h : ST N × ℝ → ℝ)
    (J : Flow N) (z : Field N) (gz : Flow N) (p : ST N) : ℝ :=
  (∑ i, J p i * (q (z p) * gz p i)) + levelPrimitive q (kTime h) (p,z p)
lemma level_cancellation (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hz : InGraph Ω T z gz) {B : ℝ} (hB : ∀ᵐ p ∂cylinder Ω T, |z p| ≤ B)
    (hq : Continuous q) (hh : ContDiff ℝ 1 h)
    (hV : ∀ i, ContDiff ℝ 1 (fun r => V r i))
    (hs : ∃ K : Set (E (N+1)), IsCompact K ∧ K ⊆ Ω ∧ ∀ p k i, p.1 ∉ K → V (p,k) i = 0)
    (hL : L ≤ T) (hI : Integrable (levelRaw q h J z gz) (cylinder Ω L)) :
    Integrable (levelDissipation q h V J z gz) (cylinder Ω L) ∧
      (∫ p, levelDissipation q h V J z gz p ∂cylinder Ω L) =
        ∫ p, levelRaw q h J z gz p ∂cylinder Ω L := by
  obtain ⟨K,hK,hKΩ,hK'⟩ := hs
  let D : Fin (N+1) → Field N := fun i p =>
    levelPrimitive q (kGrad (fun r => V r i) i) (p,z p) + q (z p) * V (p,z p) i * gz p i
  have hD (i) : Integrable (D i) (cylinder Ω L) ∧ (∫ p, D i p ∂cylinder Ω L) = 0 :=
    levelPrimitive_integral hΩ ho hz hB hq (hV i) hK hKΩ (fun p k => hK' p k i) i hL
  have hsum := integrable_finsetSum Finset.univ fun i _ => (hD i).1
  have heq : levelDissipation q h V J z gz =
      fun p => levelRaw q h J z gz p - ∑ i, D i p := by
    ext p
    have hv (i) : V (p,z p) i * (q (z p) * gz p i) = q (z p) * V (p,z p) i * gz p i := by ring
    simp only [levelDissipation,levelRaw,D,levelPrimitive_source hq hh hV,
      sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,hv]
    ring
  rw [heq]
  refine ⟨hI.sub hsum,?_⟩
  rw [integral_sub hI hsum,integral_finsetSum Finset.univ (fun i _ => (hD i).1)]
  simp only [fun i => (hD i).2,Finset.sum_const_zero,sub_zero]
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
lemma LevelProfile.reg_level (hh : LevelProfile h) (p : ST N) :
    ContDiff ℝ 1 (fun y => h (p,y)) :=
  hh.reg.comp (contDiff_const.prodMk contDiff_id)
lemma LevelProfile.mono (hh : LevelProfile h) (p : ST N) :
    Monotone (fun y => h (p,y)) :=
  monotone_of_deriv_nonneg ((hh.reg_level p).differentiable one_ne_zero)
    (fun y => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hh.bounds p y).1)
def levelEnergy (f : ℝ → ℝ) (h : ST N × ℝ → ℝ) (z : Field N) (p : ST N) : ℝ :=
  f (z p) * h (p,z p) - levelPrimitive (deriv f) h (p,z p)
lemma levelEnergy_integral (hh : LevelProfile h) (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (z : Field N) (p : ST N) :
    levelEnergy f h z p =
      ∫ k in (0:ℝ)..z p, f k * deriv (fun y => h (p,y)) k := by
  have h' := hh.reg_level p
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := z p) (u := f) (v := fun y => h (p,y))
    (fun k _ => (hf.differentiable one_ne_zero k).hasDerivAt)
    (fun k _ => (h'.differentiable one_ne_zero k).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((h'.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [he,hf0,zero_mul,sub_zero]
  rfl
lemma levelEnergy_lower (hh : LevelProfile h) (z : Field N) (p : ST N) :
    z p ^ 2 / 4 ≤ levelEnergy id h z p := by
  rw [levelEnergy_integral hh contDiff_id rfl]
  have he : z p ^ 2 / 4 = ∫ k in (0:ℝ)..z p, k * (1/2 : ℝ) := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [he]
  have h1 : Continuous (fun k : ℝ => k * (1/2 : ℝ)) := by fun_prop
  have h2 := continuous_id.mul ((hh.reg_level p).continuous_deriv le_rfl)
  rcases le_total 0 (z p) with hp|hp
  · exact intervalIntegral.integral_mono_on hp (h1.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _) (fun k hk => mul_le_mul_of_nonneg_left (hh.bounds p k).1 hk.1)
  · conv_lhs => rw [intervalIntegral.integral_symm]
    conv_rhs => rw [intervalIntegral.integral_symm]
    rw [neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on hp (h2.intervalIntegrable _ _)
      (h1.intervalIntegrable _ _) (fun k hk => mul_le_mul_of_nonpos_left (hh.bounds p k).1 hk.2)
lemma levelPrimitive_tangent (hh : LevelProfile h) (hf : ContDiff ℝ 1 f)
    (hm : Monotone f) (p : ST N) (x y : ℝ) :
    (f y - f x) * h (p,x) ≤
      levelPrimitive (deriv f) h (p,y) - levelPrimitive (deriv f) h (p,x) := by
  have hd := hf.continuous_deriv le_rfl
  have h1 := hd.mul (continuous_const (y := h (p,x)))
  have h2 : Continuous (fun k => deriv f k * h (p,k)) := hd.mul (hh.reg_level p).continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
    (fun k _ => (hf.differentiable one_ne_zero k).hasDerivAt)
    (hd.intervalIntegrable _ _)
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h2.intervalIntegrable 0 x) (h2.intervalIntegrable x y)
  simp only [levelPrimitive_real]
  rw [← he,← intervalIntegral.integral_mul_const,← hi,add_sub_cancel_left]
  rcases le_total x y with hxy|hxy
  · exact intervalIntegral.integral_mono_on hxy (h1.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _)
      (fun k hk => mul_le_mul_of_nonneg_left (hh.mono p hk.1) hm.deriv_nonneg)
  · conv_lhs => rw [intervalIntegral.integral_symm]
    conv_rhs => rw [intervalIntegral.integral_symm]
    rw [neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on hxy (h2.intervalIntegrable _ _)
      (h1.intervalIntegrable _ _)
      (fun k hk => mul_le_mul_of_nonneg_left (hh.mono p hk.2) hm.deriv_nonneg)
def LevelContact (Ω : Set (E (N+1))) (T : ℝ) (f : ℝ → ℝ)
    (h : ST N × ℝ → ℝ) (w z : Field N) : Prop :=
  ∀ p ∈ Ω ×ˢ Icc 0 T, f (z p) * (w p - h (p,z p)) = 0 ∧
    ∀ r ∈ Ω ×ˢ Icc 0 T, f (z r) * (w p - h (p,z p)) ≤ 0
lemma levelEnergy_tangent (hh : LevelProfile h) (hf : ContDiff ℝ 1 f)
    (hm : Monotone f) (hc : LevelContact Ω T f h w z)
    {p r : ST N} (hp : p ∈ Ω ×ˢ Icc 0 T) (hr : r ∈ Ω ×ˢ Icc 0 T) :
    levelEnergy f h z r - levelEnergy f h z p ≤
      (w r - w p) * f (z r) -
        (levelPrimitive (deriv f) h (r,z r) - levelPrimitive (deriv f) h (p,z r)) := by
  unfold levelEnergy
  linarith only [levelPrimitive_tangent hh hf hm p (z p) (z r), (hc r hr).1, (hc p hp).2 r hr]
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
lemma slab_slice_cont (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x => z (x,t)) (closure Ω) :=
  hz.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
lemma slab_slice_l2 (hΩ : Bornology.IsBounded Ω) (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun x => z (x,t)) 2 (volume.restrict Ω) := by
  have hs := slab_slice_cont hz ht
  have hh : MemLp (fun x => z (x,t)) 2 (volume.restrict (closure Ω)) := by
    rw [memLp_two_iff_integrable_sq (hs.aestronglyMeasurable isClosed_closure.measurableSet)]
    exact (hs.pow 2).integrableOn_compact hΩ.isCompact_closure
  exact hh.mono_measure (Measure.restrict_mono subset_closure le_rfl)
lemma slab_bound (hΩ : Bornology.IsBounded Ω) (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    ∃ B : ℝ, ∀ᵐ p ∂cylinder Ω T, |z p| ≤ B := by
  obtain ⟨B,hB⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hz
  refine ⟨B,?_⟩
  have hs : spaceTime Ω T ⊆ closure Ω ×ˢ Icc 0 T :=
    Set.prod_mono subset_closure Ioo_subset_Icc_self
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl)
    (ae_restrict_mem (μ := volume) (isClosed_closure.prod isClosed_Icc).measurableSet)]
    with p hp
  exact hB p hp
lemma slab_integrable (hΩ : Bornology.IsBounded Ω) (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    Integrable z (cylinder Ω T) :=
  (hz.integrableOn_compact (hΩ.isCompact_closure.prod isCompact_Icc)).mono_set
    (Set.prod_mono subset_closure Ioo_subset_Icc_self)
lemma slab_integral_cont (hΩ : Bornology.IsBounded Ω) (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in Ω, z (x,t)) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hz
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have ha : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  refine continuousOn_of_dominated (F := fun t x => z (x,t)) (bound := fun _ => C)
    (fun t ht => (slab_slice_l2 hΩ hz ht).1) ?_ (integrable_const _) ?_
  · intro t ht
    exact ha.mono fun x hx => hC (x,t) ⟨hx,ht⟩
  · exact ha.mono fun x hx =>
      hz.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
lemma slab_scalarSlice_cont (hΩ : Bornology.IsBounded Ω)
    (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    ContinuousOn (scalarSlice Ω z) (Icc 0 T) := by
  intro t ht
  let d : Field N := fun p => (z p - z (p.1,t))^2
  have hd : ContinuousOn d (closure Ω ×ˢ Icc 0 T) :=
    (hz.sub ((slab_slice_cont hz ht).comp continuous_fst.continuousOn
      (fun _ h => h.1))).pow 2
  have hi := (slab_integral_cont hΩ hd).continuousWithinAt ht
  have he : (∫ x in Ω, d (x,t)) = 0 := by simp [d]
  unfold ContinuousWithinAt at hi ⊢
  simp only [he] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hj := hi.sqrt
  rw [Real.sqrt_zero] at hj
  apply hj.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 := slab_slice_l2 hΩ hz hs
  have h2 := slab_slice_l2 hΩ hz ht
  change Real.sqrt (∫ x in Ω, (z (x,s) - z (x,t))^2) = _
  rw [← show ‖scalarSlice Ω z s - scalarSlice Ω z t‖^2 =
    ∫ x in Ω, (z (x,s) - z (x,t))^2 by
      unfold scalarSlice asSlice
      rw [← asL2_sub h1 h2]
      exact asL2_norm_sq (h1.sub h2)]
  exact Real.sqrt_sq (norm_nonneg _)
def fixedSliceIntegral (q : ℝ → ℝ) (h : ST N × ℝ → ℝ) (Ω : Set (E (N+1)))
    (y : E (N+1) → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ω, levelPrimitive q h ((x,s),y x)
lemma fixedSlice_integrable (hΩ : Bornology.IsBounded Ω) (hq : Continuous q)
    (hh : Continuous h) {y : E (N+1) → ℝ} (hy : ContinuousOn y (closure Ω)) (s : ℝ) :
    Integrable (fun x => levelPrimitive q h ((x,s),y x)) (volume.restrict Ω) := by
  have hc : ContinuousOn (fun x => levelPrimitive q h ((x,s),y x)) (closure Ω) :=
    (levelPrimitive_continuous hq hh).comp_continuousOn
      ((continuousOn_id.prodMk continuousOn_const).prodMk hy)
  exact (hc.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
lemma fixedSlice_hasDerivAt (hΩ : Bornology.IsBounded Ω) (hq : Continuous q)
    (hh : ContDiff ℝ 1 h) {y : E (N+1) → ℝ} (hy : ContinuousOn y (closure Ω)) (s : ℝ) :
    HasDerivAt (fixedSliceIntegral q h Ω y) (fixedSliceIntegral q (kTime h) Ω y s) s := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hc := levelPrimitive_continuous hq (kTime_cont hh)
  obtain ⟨C,hC⟩ := ((hΩ.isCompact_closure.prod (isCompact_closedBall s 1)).prod
    (hΩ.isCompact_closure.image_of_continuousOn hy)).exists_bound_of_continuousOn hc.continuousOn
  have ha : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => levelPrimitive q h ((x,r),y x))
    (F' := fun r x => levelPrimitive q (kTime h) ((x,r),y x))
    (bound := fun _ => C) (closedBall_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun r => (fixedSlice_integrable hΩ hq hh.continuous hy r).1)
    (fixedSlice_integrable hΩ hq hh.continuous hy s)
    (fixedSlice_integrable hΩ hq (kTime_cont hh) hy s).1
    ?_ (integrable_const _) ?_).2
  · exact ha.mono fun x hx r hr => hC _ ⟨⟨hx,hr⟩,mem_image_of_mem _ hx⟩
  · refine Eventually.of_forall fun x r _ => ?_
    have hd := ((hasDerivAt_const r x).prodMk (hasDerivAt_id' r)).prodMk
      (hasDerivAt_const r (y x))
    rw [← levelPrimitive_time hq hh,kTime_eq (levelPrimitive_c1 hq hh)]
    exact ((levelPrimitive_c1 hq hh).differentiable one_ne_zero
      ((x,r),y x)).hasFDerivAt.comp_hasDerivAt r hd
lemma fixedSlice_lipschitz (hΩ : Bornology.IsBounded Ω) (hq : Continuous q)
    (hh : ContDiff ℝ 1 h) (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      |fixedSliceIntegral q h Ω (fun x => z (x,t)) t -
        fixedSliceIntegral q h Ω (fun x => z (x,t)) s| ≤ C * |t-s| := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hc := levelPrimitive_continuous hq (kTime_cont hh)
  have hk := hΩ.isCompact_closure.prod (isCompact_Icc (a := (0:ℝ)) (b := T))
  obtain ⟨B,hB⟩ := (hk.prod (hk.image_of_continuousOn hz)).exists_bound_of_continuousOn
    hc.continuousOn
  let C := |B| * (volume.restrict Ω).real univ
  refine ⟨C,mul_nonneg (abs_nonneg _) measureReal_nonneg,?_⟩
  intro t ht s hs
  have hd (r : ℝ) := fixedSlice_hasDerivAt hΩ hq hh (slab_slice_cont hz ht) r
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖fixedSliceIntegral q (kTime h) Ω (fun x => z (x,t)) r‖ ≤ C := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_mono (Measure.restrict_mono (subset_closure (s := Ω)) le_rfl)
      (ae_restrict_mem (μ := volume) isClosed_closure.measurableSet)] with x hx
    exact (hB ((x,r),z (x,t)) ⟨⟨hx,hr⟩,mem_image_of_mem z ⟨hx,ht⟩⟩).trans (le_abs_self _)
  exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hb hs ht
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
lemma levelEnergy_cont (hh : LevelProfile h) (hf : ContDiff ℝ 1 f)
    (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) :
    ContinuousOn (levelEnergy f h z) (closure Ω ×ˢ Icc 0 T) := by
  have he := continuousOn_id.prodMk hz
  exact ((hf.continuous.comp_continuousOn hz).mul
    (hh.reg.continuous.comp_continuousOn he)).sub
      ((levelPrimitive_continuous (hf.continuous_deriv le_rfl)
        hh.reg.continuous).comp_continuousOn he)
def spatialEnergy (Ω : Set (E (N+1))) (f : ℝ → ℝ) (h : ST N × ℝ → ℝ)
    (z : Field N) (t : ℝ) := ∫ x in Ω, levelEnergy f h z (x,t)
lemma slice_tangent (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hh : LevelProfile h) (hf : ContDiff ℝ 1 f) (hm : Monotone f)
    (hc : LevelContact Ω T f h w z) (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T))
    (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    spatialEnergy Ω f h z t - spatialEnergy Ω f h z s ≤
      ⟪scalarSlice Ω w t - scalarSlice Ω w s,scalarSlice Ω (fun p => f (z p)) t⟫ -
        (fixedSliceIntegral (deriv f) h Ω (fun x => z (x,t)) t -
          fixedSliceIntegral (deriv f) h Ω (fun x => z (x,t)) s) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have he (r : ℝ) (hr : r ∈ Icc 0 T) :=
    (slab_slice_l2 hΩ (levelEnergy_cont hh hf hz) hr).integrable one_le_two
  have hi := fixedSlice_integrable hΩ (hf.continuous_deriv le_rfl) hh.reg.continuous
    (slab_slice_cont hz ht)
  have h1 := slab_slice_l2 hΩ hw ht
  have h2 := slab_slice_l2 hΩ hw hs
  have h3 : MemLp (fun x => f (z (x,t))) 2 (volume.restrict Ω) := slab_slice_l2 hΩ (hf.continuous.comp_continuousOn hz) ht
  unfold scalarSlice asSlice spatialEnergy fixedSliceIntegral
  simp only []
  rw [← asL2_sub h1 h2,asL2_inner (h1.sub h2) h3,← integral_sub (he t ht) (he s hs),
    ← integral_sub (hi t) (hi s)]
  erw [← integral_sub ((h1.sub h2).integrable_mul h3) ((hi t).sub (hi s))]
  apply integral_mono_ae ((he t ht).sub (he s hs))
    (((h1.sub h2).integrable_mul h3).sub ((hi t).sub (hi s)))
  filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
  exact levelEnergy_tangent hh hf hm hc (p := (x,s)) (r := (x,t)) ⟨hx,hs⟩ ⟨hx,ht⟩
variable {w' v D : Field N} {gv : Flow N} {B : ℝ → ℝ} {C : ℝ}
lemma scalarSlices_congr (hw : MemLp w 2 (cylinder Ω T))
    (hw' : MemLp w' 2 (cylinder Ω T)) (he : w =ᵐ[cylinder Ω T] w') :
    scalarSlice Ω w =ᵐ[timeMeasure T] scalarSlice Ω w' := by
  have ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume.restrict Ω, w (x,t) = w' (x,t) :=
    ae_slice_right he
  filter_upwards [ha, scalarSlice_ae hw, scalarSlice_ae hw'] with t ht h1 h2
  apply Lp.ext
  have ht' : (fun x => w (x,t)) =ᵐ[volume.restrict Ω] fun x => w' (x,t) := ht
  exact (asL2_repr h1).trans (ht'.trans (asL2_repr h2).symm)
lemma slab_fubini (hD : Integrable D (cylinder Ω T)) :
    Integrable (fun t => ∫ x in Ω, D (x,t)) (timeMeasure T) ∧
      (∫ t in Ioo 0 T, ∫ x in Ω, D (x,t)) = ∫ p, D p ∂cylinder Ω T := by
  rw [cylinder_prod] at hD ⊢
  exact ⟨hD.integral_prod_right, (integral_prod_symm D hD).symm⟩
lemma slab_pair (hJ : ∀ i, MemLp (fun p => J p i) 2 (cylinder Ω T))
    (hv : MemLp v 2 (cylinder Ω T)) (hgv : ∀ i, MemLp (fun p => gv p i) 2 (cylinder Ω T))
    (hD : Integrable D (cylinder Ω T)) :
    Integrable (fun p => (∑ i, J p i * gv p i) + D p) (cylinder Ω T) ∧
    (∫ p, ((∑ i, J p i * gv p i) + D p) ∂cylinder Ω T) =
      ∫ t in Ioo 0 T, (⟪graphSlice Ω 0 J t,graphSlice Ω v gv t⟫ + ∫ x in Ω, D (x,t)) := by
  have hI : Integrable (fun p => ∑ i, J p i * gv p i) (cylinder Ω T) :=
    integrable_finsetSum _ fun i _ => (hJ i).integrable_mul (hgv i)
  have hK := l2_inner_integrable (blockSlice_l2 (u := 0) MemLp.zero hJ) (blockSlice_l2 hv hgv)
  obtain ⟨hD',he⟩ := slab_fubini hD
  refine ⟨hI.add hD,?_⟩
  rw [integral_add hI hD,integral_add hK hD',he,← integral_vector_pair hJ hgv]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only []
  rw [graphSlice,graphSlice,WithLp.prod_inner_apply]
  have h₀ : scalarSlice Ω 0 t = 0 := asL2_zero _
  change _ = ⟪scalarSlice Ω 0 t, scalarSlice Ω v t⟫ + _
  rw [h₀,inner_zero_left,zero_add]
lemma moving_integral (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hw₀ : MemLp w₀ 2 (volume.restrict Ω)) (hw : InGraph Ω T w gw)
    (hJ : ∀ i, MemLp (fun p => J p i) 2 (cylinder Ω T))
    (hn : Neumann Ω T w₀ w J) (hw' : ContinuousOn w' (closure Ω ×ˢ Icc 0 T))
    (he : w =ᵐ[cylinder Ω T] w') (hv : InGraph Ω T v gv)
    (hB : ContinuousOn B (Icc 0 T)) (hD : Integrable D (cylinder Ω T)) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 T, ∃ I : ℝ → ℝ, HasDerivAt I (∫ x in Ω, D (x,t)) t ∧
      ∀ s ∈ Icc 0 T, |I t-I s| ≤ C * |t-s| ∧
        B t-B s ≤ ⟪scalarSlice Ω w' t - scalarSlice Ω w' s,scalarSlice Ω v t⟫ - (I t-I s))
    (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    Integrable (fun p => (∑ i, J p i * gv p i) + D p) (cylinder Ω L) ∧
      B L + (∫ p, ((∑ i, J p i * gv p i) + D p) ∂cylinder Ω L) = B 0 := by
  have hevol := hn.evolution hΩ ho hT hw₀ hw hJ
  have hrep : scalarSlice Ω w' =ᵐ[timeMeasure T] fun t =>
      (spatialGraph hΩ ho).j (liftedState hΩ w gw t) := by
    have h1 := scalarSlices_congr hw.1 (hw.1.ae_eq he) he
    filter_upwards [h1,liftedState_ae hΩ (hw.slices hΩ)] with t ht ht'
    exact ht.symm.trans ht'.1.symm
  have hr := cylinder_le hL Ω
  obtain ⟨hI,hpair⟩ := slab_pair (fun i => (hJ i).mono_measure hr)
    (hv.1.mono_measure hr) (fun i => (hv.2.1 i).mono_measure hr) (hD.mono_measure hr)
  refine ⟨hI,?_⟩
  rw [hpair]
  refine hevol.moving_chain (slab_scalarSlice_cont hΩ hw') hrep
    (blockSlice_l2 hv.1 hv.2.1) hB (slab_fubini hD).1 hC ?_ le_rfl hL₀ hL
  filter_upwards [(hv.slices hΩ).2.2,ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht ht'
  obtain ⟨z,hk,hj⟩ := spatial_witness hΩ ho ht
  obtain ⟨I,hi,hI'⟩ := h t (Ioo_subset_Icc_self ht')
  refine ⟨z,I,hk,hi,?_⟩
  rw [hj]
  exact hI'
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {q f : ℝ → ℝ}
theorem level_identity (hΩ : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hT : 0 < T)
    (hh : LevelProfile h) (hV : ∀ i, ContDiff ℝ 1 (fun r => V r i))
    (hs : ∃ K : Set (E (N+1)), IsCompact K ∧ K ⊆ Ω ∧ ∀ p k i, p.1 ∉ K → V (p,k) i = 0)
    (hw₀ : MemLp w₀ 2 (volume.restrict Ω)) (hw : InGraph Ω T w gw)
    (hJ : ∀ i, MemLp (fun p => J p i) 2 (cylinder Ω T))
    (hn : Neumann Ω T w₀ w J)
    {w' : Field N} (hw' : ContinuousOn w' (closure Ω ×ˢ Icc 0 T))
    (he : w =ᵐ[cylinder Ω T] w')
    (hz : InGraph Ω T z gz) (hz' : ContinuousOn z (closure Ω ×ˢ Icc 0 T))
    (hz0 : ∀ x ∈ Ω, z (x,0) = 0)
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hm : Monotone f)
    (hc : LevelContact Ω T f h w' z) (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    Integrable (levelDissipation (deriv f) h V J z gz) (cylinder Ω L) ∧
      spatialEnergy Ω f h z L +
        (∫ p, levelDissipation (deriv f) h V J z gz p ∂cylinder Ω L) = 0 := by
  obtain ⟨B,hB⟩ := slab_bound hΩ hz'
  have hv := hz.compOn hΩ (δ := -B) (L := B) (hB.mono fun _ hu => abs_le.mp hu)
    (η := f) (fun _ _ => hf.contDiffAt)
  have hE := slab_integral_cont hΩ (levelEnergy_cont hh hf hz')
  have hq := hf.continuous_deriv le_rfl
  have hD := slab_integrable hΩ (z := fun p => levelPrimitive (deriv f) (kTime h) (p,z p))
    ((levelPrimitive_continuous hq (kTime_cont hh.reg)).comp_continuousOn
      (continuousOn_id.prodMk hz'))
  obtain ⟨C,hC,hLip⟩ := fixedSlice_lipschitz hΩ hq hh.reg hz'
  have hR : Integrable (levelRaw (deriv f) h J z gz) (cylinder Ω L) ∧
      spatialEnergy Ω f h z L + (∫ p, levelRaw (deriv f) h J z gz p ∂cylinder Ω L) =
        spatialEnergy Ω f h z 0 := by
    refine moving_integral hΩ ho hT hw₀ hw hJ hn hw' he hv hE hD hC ?_ hL₀ hL
    intro t ht
    exact ⟨fixedSliceIntegral (deriv f) h Ω (fun x => z (x,t)),
      fixedSlice_hasDerivAt hΩ hq hh.reg (slab_slice_cont hz' ht) t,
      fun s hs' => ⟨hLip t ht s hs',slice_tangent hΩ ho hh hf hm hc hw' hz' ht hs'⟩⟩
  obtain ⟨hI,hcancel⟩ := level_cancellation hΩ ho hz hB hq hh.reg hV hs hL hR.1
  refine ⟨hI,?_⟩
  rw [hcancel,hR.2]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
  simp [levelEnergy,hz0 x hx,hf0,levelPrimitive_real]
theorem LevelSystem.identity (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hm : Monotone f)
    (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    Integrable (levelDissipation (deriv f) h V J z gz) (cylinder Ω L) ∧
      spatialEnergy Ω f h z L +
        (∫ p, levelDissipation (deriv f) h V J z gz p ∂cylinder Ω L) = 0 := by
  refine level_identity hs.bounded hs.isOpen hs.time hs.profile hs.flux_reg hs.support
    hs.initial hs.state hs.flux hs.equation
    (hs.profile.reg.continuous.comp_continuousOn (continuousOn_id.prodMk hs.cont))
    hs.value hs.levels hs.cont hs.zero hf hf0 hm ?_ hL₀ hL
  intro p _
  simp
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
lemma cylinder_jet_limit {F : ℕ → Field N} {G : ℕ → Flow N}
    (hF : ∀ n, MemLp (F n) 2 (cylinder Ω T))
    (hG : ∀ n i, MemLp (fun p => G n p i) 2 (cylinder Ω T))
    (hz : MemLp z 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => gz p i) 2 (cylinder Ω T))
    (hl : Tendsto (fun n => ∫ x in spaceTime Ω T, (F n x - z x)^2) atTop (𝓝 0))
    (hl' : ∀ i, Tendsto (fun n => ∫ x in spaceTime Ω T, (G n x i - gz x i)^2) atTop (𝓝 0)) :
    Tendsto (fun n => jet (cylinder Ω T) (cylinder Ω T) (F n) (G n)) atTop
      (𝓝 (jet (cylinder Ω T) (cylinder Ω T) z gz)) := by
  have h₁ := (asL2_tendsto_iff F hF hz).mpr hl
  have h₂ (i : Fin (N+1)) := (asL2_tendsto_iff (fun n x => G n x i)
    (fun n => hG n i) (hg i)).mpr (hl' i)
  have h₃ : Tendsto
      (fun n => WithLp.toLp 2 (fun i => asL2 (cylinder Ω T) (fun x => G n x i))) atTop
      (𝓝 (WithLp.toLp 2 (fun i => asL2 (cylinder Ω T) (fun x => gz x i)))) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h₂)
  exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₃)
lemma cylinder_graph_limit (hΩ : Bornology.IsBounded Ω)
    {F : ℕ → Field N} {G : ℕ → Flow N} (h : ∀ n, InGraph Ω T (F n) (G n))
    (hz : MemLp z 2 (cylinder Ω T))
    (hg : ∀ i, MemLp (fun p => gz p i) 2 (cylinder Ω T))
    (hl : Tendsto (fun n => ∫ x in spaceTime Ω T, (F n x - z x)^2) atTop (𝓝 0))
    (hl' : ∀ i, Tendsto (fun n => ∫ x in spaceTime Ω T, (G n x i - gz x i)^2) atTop (𝓝 0)) :
    InGraph Ω T z gz := by
  have he := cylinder_jet_limit (fun n => (h n).1) (fun n => (h n).2.1) hz hg hl hl'
  have hw : jet (cylinder Ω T) (cylinder Ω T) z gz ∈ (smoothGraph hΩ T).topologicalClosure := by
    apply (smoothGraph hΩ T).isClosed_topologicalClosure.mem_of_tendsto he
    refine Eventually.of_forall fun n => ?_
    obtain ⟨hf,hd,φ,hφ,hs,hs'⟩ := h n
    have hj := cylinder_jet_limit (F := φ) (G := fun j => partialX (φ j))
      (fun j => memL2_cyl hΩ (hφ j).continuous) (fun j => memL2_dx hΩ (hφ j))
      hf hd hs hs'
    exact mem_closure_of_tendsto hj (Eventually.of_forall fun j => ⟨φ j,hφ j,rfl⟩)
  exact (graph_of_closure hΩ hw).congr (asL2_repr hz) (fun i => asL2_repr (hg i))
lemma cylinder_positive (hΩ : Bornology.IsBounded Ω) (h : InGraph Ω T z gz) :
    InGraph Ω T (fun x => max (z x) 0) (fun x i => posSlope (z x) * gz x i) := by
  obtain ⟨C,hC,hder⟩ := posSmooth_bound
  have hp : AEStronglyMeasurable (fun x => posSlope (z x)) (cylinder Ω T) :=
    (posSlope_measurable.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable
  have hq (i) := Sobolev.mul_memLp_two hp (fun x => posSlope_bound (z x)) (h.2.1 i)
  have he (n) := h.comp hΩ (posSmooth_c1 n) (hder n)
  have hv : MemLp (fun x => max (z x) 0) 2 (cylinder Ω T) := h.1.sup MemLp.zero
  apply cylinder_graph_limit hΩ he hv hq
  · have hz : (∫ _ in spaceTime Ω T, (0:ℝ)) = 0 := by simp
    rw [← congrArg nhds hz]
    apply tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
      (F := fun n x => (posSmooth n (z x) - max (z x) 0)^2) (fun x => 4 * (z x)^2)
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
      simpa using (((posSmooth_limit (z x)).1.sub_const (max (z x) 0)).pow 2)
  intro i
  refine Sobolev.mul_sq_limit hp (fun n =>
    ((posSmooth_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable h.1.1)
    (fun x => (posSlope_bound (z x)).trans hC) (fun n x => hder n (z x))
    (Eventually.of_forall fun x => (posSmooth_limit (z x)).2) (h.2.1 i)
    (fun _ => h.2.1 i) ?_
  simp
lemma LevelBounds.restrict (hb : LevelBounds Ω T h V J z gz a R κ Λ g) (hL : L ≤ T) :
    LevelBounds Ω L h V J z gz a R κ Λ g := by
  have hr := cylinder_le hL Ω
  exact ⟨⟨hb.elliptic.measurable.mono_measure hr,hb.elliptic.positive,
    ae_mono hr hb.elliptic.bounds⟩,fun i => (hb.error i).mono_measure hr,
    ae_mono hr hb.split,ae_mono hr hb.source,hb.integrable.mono_measure hr⟩
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
lemma level_absorb {a κ b r : ℝ} (hκ : 0 < κ) (ha : κ ≤ a) :
    κ * b^2 ≤ 2 * ((a * b - r) * b) + κ⁻¹ * r^2 := by
  rw [inv_mul_eq_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ hκ]
  nlinarith [sq_nonneg (κ * b - r),
    mul_nonneg (mul_nonneg hκ.le (sub_nonneg.mpr ha)) (sq_nonneg b)]
lemma integral_level_estimate (hΩ : Bornology.IsBounded Ω) (hh : LevelProfile h)
    (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) (hg : InGraph Ω T z gz)
    {D P : Field N} (hD : Integrable D (cylinder Ω L)) (hP : Integrable P (cylinder Ω L))
    (hE : spatialEnergy Ω id h z L + (∫ p, D p ∂cylinder Ω L) = 0)
    (hineq : ∀ᵐ p ∂cylinder Ω L, κ * (∑ i, gz p i ^ 2) ≤ 2 * D p + P p)
    (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    (∫ x in Ω, z (x,L)^2) + 2 * κ * (∑ i, ∫ p in spaceTime Ω L, gz p i ^ 2) ≤
      2 * (∫ p, P p ∂cylinder Ω L) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have he := (slab_slice_l2 hΩ (levelEnergy_cont hh contDiff_id hz)
    (show L ∈ Icc 0 T from ⟨hL₀,hL⟩)).integrable one_le_two
  have hw := (slab_slice_l2 hΩ hz (show L ∈ Icc 0 T from ⟨hL₀,hL⟩)).integrable_sq
  have hsmall := integral_mono (hw.div_const 4) he (fun x => levelEnergy_lower hh z (x,L))
  rw [integral_div] at hsmall
  have hG (i) : Integrable (fun p => gz p i ^ 2) (cylinder Ω L) :=
    ((hg.2.1 i).mono_measure (cylinder_le hL Ω)).integrable_sq
  have hsum := integrable_finsetSum Finset.univ fun i _ => hG i
  have hbig := integral_mono_ae (hsum.const_mul κ) ((hD.const_mul 2).add hP) hineq
  simp only [Pi.add_apply] at hbig
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hG i),
    integral_add (hD.const_mul 2) hP,integral_const_mul] at hbig
  unfold spatialEnergy at hE
  change (∫ x in Ω, z (x,L)^2) +
    2 * κ * (∑ i, ∫ p, gz p i ^ 2 ∂cylinder Ω L) ≤ _
  linarith only [hsmall,hbig,hE]
lemma levelDissipation_id (h : ST N × ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ)
    (J : Flow N) (z : Field N) (gz : Flow N) (p : ST N) :
    levelDissipation (deriv id) h V J z gz p =
      (∑ i, (J p i - V (p,z p) i) * gz p i) +
        ∫ k in (0:ℝ)..z p, levelSource h V p k := by
  simp [levelDissipation,levelPrimitive_real,levelError]
lemma gradient_dissipation (hb : LevelBounds Ω L h V J z gz a R κ Λ g) :
    ∀ᵐ p ∂cylinder Ω L, κ * (∑ i, gz p i^2) ≤
      2 * levelDissipation (deriv id) h V J z gz p +
        (κ⁻¹ * (∑ i, R p i^2) + 2 * (|z p| * g p.2)) := by
  filter_upwards [hb.split,hb.elliptic.bounds,hb.source] with p hs ha hc
  have he : |∫ k in (0:ℝ)..z p, levelSource h V p k| ≤ |z p| * g p.2 := by
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := z p) (f := fun k => levelSource h V p k) (C := g p.2)
      (fun k hk => hc k (by
        have hdist := Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hk) left_mem_uIcc
        simpa [Real.dist_eq] using hdist))
    simpa [Real.norm_eq_abs,mul_comm] using ht
  have ht : κ * (∑ i, gz p i^2) ≤
      2 * (∑ i, (J p i - V (p,z p) i) * gz p i) + κ⁻¹ * (∑ i, R p i^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [hs i,sub_right_comm,add_sub_cancel_left]
    exact level_absorb hb.elliptic.positive ha.1
  rw [levelDissipation_id]
  linarith only [ht,(abs_le.mp he).1]
theorem LevelSystem.gradient_energy (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hb : LevelBounds Ω L h V J z gz a R κ Λ g) (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    κ * (∑ i, ∫ p in spaceTime Ω L, gz p i ^ 2) ≤
      (1/κ) * (∫ p in spaceTime Ω L, ∑ i, R p i ^ 2) +
      2 * (∫ p in spaceTime Ω L, |z p| * g p.2) := by
  obtain ⟨hD,hE⟩ := hs.identity contDiff_id rfl monotone_id hL₀ hL
  obtain ⟨B,hB⟩ := slab_bound hs.bounded hs.cont
  have hz := hs.levels.1.mono_measure (cylinder_le hL Ω)
  have hG : Integrable (fun p => |z p| * g p.2) (cylinder Ω L) :=
    hb.integrable.bdd_mul (f := fun p => |z p|) hz.1.norm (c := B)
      (ae_mono (cylinder_le hL Ω) (hB.mono fun _ hp => by simpa using hp))
  have hR : Integrable (fun p => ∑ i, R p i ^ 2) (cylinder Ω L) :=
    integrable_finsetSum _ fun i _ => (hb.error i).integrable_sq
  have hP : Integrable (fun p => κ⁻¹ * (∑ i, R p i ^ 2) + 2 * (|z p| * g p.2))
      (cylinder Ω L) := (hR.const_mul _).add (hG.const_mul _)
  have hh := integral_level_estimate hs.bounded hs.profile hs.cont hs.levels
    hD hP hE (gradient_dissipation hb) hL₀ hL
  rw [integral_add (hR.const_mul κ⁻¹) (hG.const_mul 2),
    integral_const_mul,integral_const_mul] at hh
  rw [one_div]
  have hw : 0 ≤ (∫ x in Ω, z (x,L)^2) := integral_nonneg fun _ => sq_nonneg _
  unfold cylinder at hh
  linarith only [hw,hh]
theorem LevelSystem.fixed_gradient (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hb : LevelBounds Ω L h V J z gz a R κ Λ 0) (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    κ * (∑ i, ∫ p in spaceTime Ω L, gz p i ^ 2) ≤
      κ⁻¹ * (∫ p in spaceTime Ω L, ∑ i, R p i ^ 2) := by
  simpa [one_div] using hs.gradient_energy hb hL₀ hL
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {σ H : ℝ}
def thresholdMap (σ H : ℝ) (m : ℝ → ℝ) (r : ST N × ℝ) : ST N × ℝ :=
  (r.1, σ * (r.2 + H + m r.1.2))
def thresholdProfile (σ H : ℝ) (m : ℝ → ℝ) (h : ST N × ℝ → ℝ) (r : ST N × ℝ) : ℝ :=
  σ * h (thresholdMap σ H m r)
def thresholdFlux (σ H : ℝ) (m : ℝ → ℝ) (V : ST N × ℝ → Fin (N+1) → ℝ)
    (r : ST N × ℝ) (i : Fin (N+1)) : ℝ :=
  thresholdProfile σ H m (fun y => V y i) r
def movingExcess (σ H : ℝ) (m : ℝ → ℝ) (z : Field N) (p : ST N) : ℝ :=
  max (σ * z p - H - m p.2) 0
def movingGradient (σ H : ℝ) (m : ℝ → ℝ) (z : Field N) (gz : Flow N)
    (p : ST N) (i : Fin (N+1)) : ℝ :=
  posSlope (σ * z p - H - m p.2) * (σ * gz p i)
lemma sign_sq (hσ : |σ| = 1) : σ * σ = 1 := by
  rw [← sq,← sq_abs,hσ,one_pow]
lemma threshold_reg (hm : ContDiff ℝ 1 m) (hh : ContDiff ℝ 1 h) (σ H : ℝ) :
    ContDiff ℝ 1 (thresholdProfile σ H m h) := by
  unfold thresholdProfile thresholdMap
  fun_prop
lemma partialT_variable {f : ST N × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w)
    (p : ST N) :
    partialT (fun q => f (q,w q)) p =
      kTime f (p,w p) + kSlope f (p,w p) * partialT w p := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hw.differentiable one_ne_zero p).hasFDerivAt
  rw [kTime_eq hf,kSlope_eq hf]
  unfold partialT
  rw [show (fun q => f (q,w q)) = f ∘ (fun q => (id q,w q)) from rfl,
    ((hf.differentiable one_ne_zero (p,w p)).hasFDerivAt.comp p hd).fderiv]
  let e : ST N := (0,1)
  let A := fderiv ℝ f (p,w p)
  change A (e,fderiv ℝ w p e) = A (e,0) + A (0,1)*fderiv ℝ w p e
  have he : (e,fderiv ℝ w p e) = (e,(0:ℝ)) + (fderiv ℝ w p e) • ((0:ST N), (1:ℝ)) := by
    ext <;> simp
  rw [he,map_add,map_smul,smul_eq_mul,mul_comm]
lemma partialX_time_only (hm : ContDiff ℝ 1 m) (p : ST N) (i : Fin (N+1)) :
    partialX (fun r : ST N => m r.2) p i = 0 := by
  have he := (ContinuousLinearMap.snd ℝ (E (N+1)) ℝ).hasFDerivAt (x := p)
  have hd := ((hm.differentiable one_ne_zero p.2).hasFDerivAt.comp p he).fderiv
  unfold partialX
  change fderiv ℝ (m ∘ Prod.snd) p _ = 0
  rw [hd]
  exact map_zero (fderiv ℝ m p.2)
lemma partialT_time_only (hm : ContDiff ℝ 1 m) (p : ST N) :
    partialT (fun r : ST N => m r.2) p = deriv m p.2 := by
  exact (time_derivative (φ := fun r => m r.2) (hm.comp contDiff_snd) p.1 p.2).unique
    (hm.differentiable one_ne_zero p.2).hasDerivAt
lemma threshold_slope (hh : LevelProfile h) (hσ : |σ| = 1) (H : ℝ)
    (m : ℝ → ℝ) (p : ST N) (k : ℝ) :
    deriv (fun y => thresholdProfile σ H m h (p,y)) k =
      deriv (fun y => h (p,y)) (σ * (k + H + m p.2)) := by
  have h1 := (((hasDerivAt_id' k).add_const H).add_const (m p.2)).const_mul σ
  have h2 := (((hh.reg_level p).differentiable one_ne_zero
    (σ * (k + H + m p.2))).hasDerivAt.comp k h1).const_mul σ
  refine h2.deriv.trans ?_
  simp only [mul_one]
  rw [mul_comm (deriv _ _),← mul_assoc,sign_sq hσ,one_mul]
lemma threshold_level (hh : LevelProfile h) (hm : ContDiff ℝ 1 m)
    (hσ : |σ| = 1) (H : ℝ) : LevelProfile (thresholdProfile σ H m h) := by
  refine ⟨threshold_reg hm hh.reg σ H,fun p k => ?_⟩
  rw [threshold_slope hh hσ]
  exact hh.bounds _ _
lemma threshold_grad (hh : ContDiff ℝ 1 h) (hm : ContDiff ℝ 1 m)
    (σ H : ℝ) (p : ST N) (k : ℝ) (i : Fin (N+1)) :
    partialX (fun q => thresholdProfile σ H m h (q,k)) p i =
      σ * partialX (fun q => h (q, σ * (k + H + m p.2))) p i := by
  let n := fun t => σ * (k + H + m t)
  have hn : ContDiff ℝ 1 n := by
    unfold n
    fun_prop
  change partialX (σ • (fun q : ST N => h (q,n q.2))) p i = _
  rw [partialX_smul,partialX_variable hh (w := fun q => n q.2) (hw := hn.comp contDiff_snd),
    partialX_time_only hn,mul_zero,add_zero]
  rfl
lemma threshold_time (hh : ContDiff ℝ 1 h) (hm : ContDiff ℝ 1 m)
    (hσ : |σ| = 1) (H : ℝ) (p : ST N) (k : ℝ) :
    partialT (fun q => thresholdProfile σ H m h (q,k)) p =
      σ * partialT (fun q => h (q, σ * (k + H + m p.2))) p +
      deriv m p.2 * deriv (fun y => h (p,y)) (σ * (k + H + m p.2)) := by
  let n := fun t => σ * (k + H + m t)
  have hn : ContDiff ℝ 1 n := by
    unfold n
    fun_prop
  have hd : deriv n p.2 = σ * deriv m p.2 :=
    (((hm.differentiable one_ne_zero p.2).hasDerivAt.const_add (k+H)).const_mul σ).deriv
  change partialT (σ • (fun q : ST N => h (q,n q.2))) p = _
  rw [partialT_smul,partialT_variable hh (w := fun q => n q.2) (hw := hn.comp contDiff_snd),
    partialT_time_only hn,hd,mul_add]
  congr 1
  change σ * (deriv (fun y => h (p,y)) (n p.2) * (σ * deriv m p.2)) =
    deriv m p.2 * deriv (fun y => h (p,y)) (n p.2)
  calc
    _ = σ * σ * (deriv m p.2 * deriv (fun y => h (p,y)) (n p.2)) := by ring
    _ = _ := by rw [sign_sq hσ,one_mul]
lemma threshold_source (hh : ContDiff ℝ 1 h) (hV : ∀ i, ContDiff ℝ 1 (fun r => V r i))
    (hm : ContDiff ℝ 1 m) (hσ : |σ| = 1) (H : ℝ) (p : ST N) (k : ℝ) :
    levelSource (thresholdProfile σ H m h) (thresholdFlux σ H m V) p k =
      σ * levelSource h V p (σ * (k + H + m p.2)) +
      deriv m p.2 * deriv (fun y => h (p,y)) (σ * (k + H + m p.2)) := by
  have he (i) : partialX (fun q => thresholdFlux σ H m V (q,k) i) p i =
      σ * partialX (fun q => V (q, σ * (k + H + m p.2)) i) p i :=
    threshold_grad (hV i) hm σ H p k i
  simp only [levelSource,threshold_time hh hm hσ,he,← Finset.mul_sum]
  ring
lemma threshold_support
    (hs : ∃ K : Set (E (N+1)), IsCompact K ∧ K ⊆ Ω ∧ ∀ p k i, p.1 ∉ K → V (p,k) i = 0)
    (σ H : ℝ) (m : ℝ → ℝ) :
    ∃ K : Set (E (N+1)), IsCompact K ∧ K ⊆ Ω ∧
      ∀ p k i, p.1 ∉ K → thresholdFlux σ H m V (p,k) i = 0 := by
  obtain ⟨K,hK,hKΩ,hv⟩ := hs
  refine ⟨K,hK,hKΩ,?_⟩
  intro p k i hp
  simp [thresholdFlux,thresholdProfile,thresholdMap,hv p _ i hp]
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {σ H : ℝ}
lemma threshold_inverse (hσ : |σ| = 1) (H : ℝ) (m : ℝ → ℝ) (z : Field N) (p : ST N) :
    σ * ((σ * z p - H - m p.2) + H + m p.2) = z p := by
  calc
    _ = σ * σ * z p := by ring
    _ = _ := by rw [sign_sq hσ,one_mul]
lemma threshold_contact (hh : LevelProfile h) (hm : ContDiff ℝ 1 m) (hσ : |σ| = 1)
    (H : ℝ) (z : Field N) :
    LevelContact Ω T id (thresholdProfile σ H m h)
      (fun p => σ * h (p,z p)) (movingExcess σ H m z) := by
  intro p _
  let u := σ * z p - H - m p.2
  have he : thresholdProfile σ H m h (p,u) = σ * h (p,z p) := by
    simp only [thresholdProfile,thresholdMap,u,threshold_inverse hσ]
  have hle : σ * h (p,z p) ≤ thresholdProfile σ H m h (p,movingExcess σ H m z p) :=
    he.symm.le.trans ((threshold_level hh hm hσ H).mono p (le_max_left u 0))
  refine ⟨?_,fun _ _ => mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr hle)⟩
  change max u 0 * (σ * h (p,z p) - thresholdProfile σ H m h (p,max u 0)) = 0
  rcases le_total u 0 with hu|hu
  · rw [max_eq_right hu,zero_mul]
  · rw [max_eq_left hu,he,sub_self,mul_zero]
lemma scale_neumann (hn : Neumann Ω T w₀ w J) (σ : ℝ) :
    Neumann Ω T (fun x => σ * w₀ x) (fun p => σ * w p) (fun p i => σ * J p i) := by
  intro φ hφ hφT
  simp only [mul_assoc,← Finset.mul_sum,integral_const_mul,hn φ hφ hφT,mul_sub]
lemma moving_cont (hz : ContinuousOn z (closure Ω ×ˢ Icc 0 T)) (σ H : ℝ)
    (hm : ContDiff ℝ 1 m) : ContinuousOn (movingExcess σ H m z) (closure Ω ×ˢ Icc 0 T) :=
  (((continuousOn_const (c := σ)).mul hz).sub (continuousOn_const (c := H)) |>.sub
    (hm.continuous.comp continuous_snd).continuousOn).sup (continuousOn_const (c := (0:ℝ)))
lemma moving_graph (hΩ : Bornology.IsBounded Ω)
    (hz : InGraph Ω T z gz) (hz' : ContinuousOn z (closure Ω ×ˢ Icc 0 T))
    (σ H : ℝ) (hm : ContDiff ℝ 1 m) :
    InGraph Ω T (movingExcess σ H m z) (movingGradient σ H m z gz) := by
  obtain ⟨B,hB⟩ := slab_bound hΩ hz'
  let f := fun r : ST N × ℝ => σ * r.2 - H - m r.1.2
  have hf : ContDiff ℝ 1 f := by
    unfold f
    fun_prop
  apply cylinder_positive hΩ (z := fun p => σ * z p - H - m p.2) (gz := fun p i => σ * gz p i)
  refine (compose_graph hΩ hz hB hf).congr EventuallyEq.rfl ?_
  intro i
  refine Eventually.of_forall fun p => ?_
  have hx : partialX (fun q => f (q,z p)) p i = 0 :=
    partialX_time_only (m := fun t => σ * z p - H - m t) (contDiff_const.sub hm) p i
  have hd : deriv (fun y => f (p,y)) (z p) = σ := by simp [f]
  simp only [hx,hd,zero_add]
def movingDissipation (σ H : ℝ) (m : ℝ → ℝ) (h : ST N × ℝ → ℝ)
    (V : ST N × ℝ → Fin (N+1) → ℝ) (J : Flow N) (z : Field N) (gz : Flow N) : Field N :=
  levelDissipation (deriv id) (thresholdProfile σ H m h) (thresholdFlux σ H m V)
    (fun p i => σ * J p i) (movingExcess σ H m z) (movingGradient σ H m z gz)
theorem LevelSystem.truncation_identity (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hm : ContDiff ℝ 1 m) (hm₀ : ∀ t ∈ Icc 0 T, 0 ≤ m t) (hσ : |σ| = 1)
    (hH : 0 ≤ H) (hL₀ : 0 ≤ L) (hL : L ≤ T) :
    Integrable (movingDissipation σ H m h V J z gz) (cylinder Ω L) ∧
      spatialEnergy Ω id (thresholdProfile σ H m h) (movingExcess σ H m z) L +
        (∫ p, movingDissipation σ H m h V J z gz p ∂cylinder Ω L) = 0 := by
  have hr : ∀ i, ContDiff ℝ 1 (fun r => thresholdFlux σ H m V r i) :=
    fun i => threshold_reg hm (hs.flux_reg i) σ H
  have hw' : ContinuousOn (fun p => σ * h (p,z p)) (closure Ω ×ˢ Icc 0 T) :=
    continuousOn_const.mul
      (hs.profile.reg.continuous.comp_continuousOn (continuousOn_id.prodMk hs.cont))
  have he : (fun p => σ * w p) =ᵐ[cylinder Ω T] fun p => σ * h (p,z p) :=
    hs.value.mono fun _ hp => congrArg (fun y => σ * y) hp
  refine level_identity hs.bounded hs.isOpen hs.time (threshold_level hs.profile hm hσ H)
    hr (threshold_support hs.support σ H m) (hs.initial.const_mul σ) (hs.state.scale σ)
    (J := fun p i => σ * J p i) (fun i => (hs.flux i).const_mul σ)
    (scale_neumann hs.equation σ) hw' he (moving_graph hs.bounded hs.levels hs.cont σ H hm)
    (moving_cont hs.cont σ H hm) ?_ contDiff_id rfl monotone_id
    (threshold_contact hs.profile hm hσ H z) hL₀ hL
  intro x hx
  rw [movingExcess,hs.zero x hx,mul_zero,max_eq_right]
  linarith only [hH,hm₀ 0 ⟨le_rfl,hs.time.le⟩]
lemma moving_source_nonneg (hh : LevelProfile h)
    (hV : ∀ i, ContDiff ℝ 1 (fun r => V r i)) (hm : ContDiff ℝ 1 m)
    (hσ : |σ| = 1) (hH : 0 ≤ H) (p : ST N) (hm₀ : 0 ≤ m p.2)
    (hd : 2 * g p.2 ≤ deriv m p.2)
    (hc : ∀ k, |k| ≤ |z p| → |levelSource h V p k| ≤ g p.2) :
    0 ≤ ∫ k in (0:ℝ)..movingExcess σ H m z p,
      levelSource (thresholdProfile σ H m h) (thresholdFlux σ H m V) p k := by
  by_cases he : 0 < σ * z p - H - m p.2
  · rw [movingExcess,max_eq_left he.le]
    apply intervalIntegral.integral_nonneg he.le
    intro k hk
    rw [threshold_source hh.reg hV hm hσ]
    let w := σ * (k + H + m p.2)
    have hw : |w| ≤ |z p| := by
      rw [show |w| = |σ| * |k + H + m p.2| from abs_mul _ _, hσ,one_mul,
        abs_of_nonneg (add_nonneg (add_nonneg hk.1 hH) hm₀)]
      have he' := le_abs_self (σ * z p)
      rw [abs_mul,hσ,one_mul] at he'
      linarith only [hk.2,he']
    have hsrc : |σ * levelSource h V p w| ≤ g p.2 := by
      rw [abs_mul,hσ,one_mul]
      exact hc w hw
    have hd' : 0 ≤ deriv m p.2 :=
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hsrc)).trans hd
    have ht := mul_le_mul_of_nonneg_left (hh.bounds p w).1 hd'
    change 0 ≤ σ * levelSource h V p w + deriv m p.2 * deriv (fun y => h (p,y)) w
    linarith only [(abs_le.mp hsrc).1,ht,hd]
  · rw [movingExcess,max_eq_right (le_of_not_gt he),intervalIntegral.integral_same]
end Compactness
end CrossDiffusion.Parabolic
end
open MeasureTheory Set Filter
open OMA.S_arxiv_2304_04329
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace CrossDiffusion.Parabolic
namespace Compactness
open Metric
variable {N : ℕ} {Ω : Set (E (N+1))} {T L κ Λ : ℝ}
    {h : ST N × ℝ → ℝ} {V : ST N × ℝ → Fin (N+1) → ℝ}
    {w₀ : E (N+1) → ℝ} {w z a : Field N} {gw J gz R : Flow N}
    {m g : ℝ → ℝ}
variable {σ H : ℝ}
lemma moving_flux_bound (hσ : |σ| = 1) (H : ℝ) (m : ℝ → ℝ) (p : ST N)
    (hκ : 0 < κ) (ha : κ ≤ a p) (hs : ∀ i, J p i = V (p,z p) i + a p * gz p i - R p i) :
    κ * (∑ i, movingGradient σ H m z gz p i ^ 2) ≤
      2 * (∑ i, (σ * J p i -
        thresholdFlux σ H m V (p,movingExcess σ H m z p) i) * movingGradient σ H m z gz p i) +
      κ⁻¹ * {q | 0 < movingExcess σ H m z q}.indicator (fun q => ∑ i, R q i ^ 2) p := by
  by_cases he : 0 < σ * z p - H - m p.2
  · have hmem : p ∈ {q | 0 < movingExcess σ H m z q} := lt_max_of_lt_left he
    rw [Set.indicator_of_mem hmem,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [movingGradient,movingExcess,max_eq_left he.le,posSlope,if_pos he,one_mul,
      thresholdFlux,thresholdProfile,thresholdMap,threshold_inverse hσ,hs i]
    have h1 : (σ * gz p i) ^ 2 = (gz p i)^2 := by rw [mul_pow,← sq_abs σ,hσ,one_pow,one_mul]
    have h2 : (σ * (V (p,z p) i + a p * gz p i - R p i) - σ * V (p,z p) i) * (σ * gz p i) =
        (a p * gz p i - R p i) * gz p i := by
      calc
        _ = σ * σ * ((a p * gz p i - R p i) * gz p i) := by ring
        _ = _ := by rw [sign_sq hσ,one_mul]
    rw [h1,h2]
    exact level_absorb hκ ha
  · have hmem : p ∉ {q | 0 < movingExcess σ H m z q} := by
      change ¬ 0 < movingExcess σ H m z p
      rw [movingExcess,max_eq_right (le_of_not_gt he)]
      exact lt_irrefl _
    rw [Set.indicator_of_notMem hmem]
    simp [movingGradient,posSlope,he]
lemma moving_dissipation (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hb : LevelBounds Ω L h V J z gz a R κ Λ g) (hL : L ≤ T)
    (hm : ContDiff ℝ 1 m) (hm₀ : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (hd : ∀ t ∈ Ioo 0 L, 2 * g t ≤ deriv m t)
    (hσ : |σ| = 1) (hH : 0 ≤ H) :
    ∀ᵐ p ∂cylinder Ω L, κ * (∑ i, movingGradient σ H m z gz p i ^ 2) ≤
      2 * movingDissipation σ H m h V J z gz p +
      κ⁻¹ * {q | 0 < movingExcess σ H m z q}.indicator (fun q => ∑ i, R q i ^ 2) p := by
  have hmem : MeasurableSet (spaceTime Ω L) := hs.isOpen.measurableSet.prod measurableSet_Ioo
  filter_upwards [hb.split,hb.elliptic.bounds,hb.source,ae_restrict_mem (μ := volume) hmem]
    with p hsplit ha hc hp
  have he := moving_source_nonneg hs.profile hs.flux_reg hm hσ hH p
    (hm₀ p.2 ⟨hp.2.1.le,hp.2.2.le.trans hL⟩) (hd p.2 hp.2) hc
  have hf := moving_flux_bound hσ H m p hb.elliptic.positive ha.1 hsplit
  rw [movingDissipation,levelDissipation_id]
  exact hf.trans (add_le_add (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right he) zero_le_two) le_rfl)
theorem LevelSystem.moving_energy (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hb : LevelBounds Ω L h V J z gz a R κ Λ g) (hL : L ≤ T)
    (hm : ContDiff ℝ 1 m) (hm₀ : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (hd : ∀ t ∈ Ioo 0 L, 2 * g t ≤ deriv m t) (σ : ℝ) (hσ : |σ| = 1)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ b, Sobolev.SliceGraph Ω (Ioo 0 L) (fun p => max (σ * z p - H - m p.2) 0) b ∧
      ∀ t ∈ Icc 0 L,
        (∫ x in Ω, (max (σ * z (x,t) - H - m t) 0)^2) +
          2 * κ * (∑ i, ∫ p in spaceTime Ω t, b p i ^ 2) ≤
          2 / κ * (∫ p in spaceTime Ω t,
            {q | 0 < max (σ * z q - H - m q.2) 0}.indicator (fun q => ∑ i, R q i ^ 2) p) := by
  have hy := moving_graph hs.bounded hs.levels hs.cont σ H hm
  have hys := hy.slices hs.bounded
  refine ⟨movingGradient σ H m z gz,?_,?_⟩
  · exact ⟨hy.1.mono_measure (cylinder_le hL Ω),
      fun i => (hy.2.1 i).mono_measure (cylinder_le hL Ω),
      ae_time_mono hL hys.2.2⟩
  intro t ht
  have htT := ht.2.trans hL
  have hr := cylinder_le ht.2 Ω
  have hR : Integrable (fun p => ∑ i, R p i ^ 2) (cylinder Ω t) :=
    integrable_finsetSum _ fun i _ => ((hb.error i).mono_measure hr).integrable_sq
  have hP := hR.indicator₀ (s := {q | 0 < movingExcess σ H m z q}) (nullMeasurableSet_lt aemeasurable_const
    (hy.1.mono_measure (cylinder_le htT Ω)).aemeasurable)
  obtain ⟨hD,hE⟩ := hs.truncation_identity hm hm₀ hσ hH ht.1 htT
  have hineq := moving_dissipation hs hb hL hm hm₀ hd hσ hH
  have hbound := integral_level_estimate hs.bounded (threshold_level hs.profile hm hσ H)
    (moving_cont hs.cont σ H hm) hy hD (hP.const_mul κ⁻¹) hE
    (ae_mono hr hineq) ht.1 htT
  rw [integral_const_mul,← mul_assoc,← div_eq_mul_inv] at hbound
  exact hbound
theorem LevelSystem.fixed_energy (hs : LevelSystem Ω T h V w₀ w gw J z gz)
    (hb : LevelBounds Ω L h V J z gz a R κ Λ 0) (hL : L ≤ T) :
    ∀ σ : ℝ, |σ| = 1 → ∀ H : ℝ, 0 ≤ H →
    ∃ b, Sobolev.SliceGraph Ω (Ioo 0 L) (Sobolev.excess z σ H) b ∧ ∀ t ∈ Icc 0 L,
      (∫ x in Ω, Sobolev.excess z σ H (x,t)^2) + 2*κ*(∑ i, ∫ p in spaceTime Ω t, b p i^2) ≤
      2/κ*(∫ p in spaceTime Ω t,
        {q | 0 < Sobolev.excess z σ H q}.indicator (fun q => ∑ i, R q i^2) p) := by
  intro σ hσ H hH
  simpa only [Pi.zero_apply,sub_zero,Sobolev.excess] using!
    hs.moving_energy hb hL (m := 0) contDiff_const (fun _ _ => le_rfl)
      (fun _ _ => by simp) σ hσ H hH
end Compactness
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ Λ τ F : ℝ}
    {u₀ : E (N+1) → ℝ} {u v A : E (N+1) × ℝ → ℝ}
    {g G : E (N+1) × ℝ → Fin (N+1) → ℝ} {z : E (N+1) × ℝ} {r R : ℝ}
theorem fluxSq_int {W : Set (E (N+1) × ℝ)}
    (hG : ∀ i, MemLp (fun p => G p i) 2 (volume.restrict W)) :
    IntegrableOn (fun p => ∑ i, G p i ^ 2) W volume :=
  integrable_finsetSum _ (fun i _ => (hG i).integrable_sq)
end CrossDiffusion.Parabolic
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ Λ τ F : ℝ}
    {u₀ : Sp N} {u v A d ψ : Field N}
    {g G h b : Flow N} {z : ST N} {r R α β K L M : ℝ}
    {K₀ K₁ : Set (E (N+1))}
def bumpGrad (ψ : Field N) (p : ST N) (i : Fin (N+1)) := partialX ψ p i
theorem smooth_bump (hb : Bornology.IsBounded Ω) (T : ℝ) (hψ : ContDiff ℝ 1 ψ) :
    InGraph Ω T ψ (bumpGrad ψ) := by
  have hΩ := cylinder_bounded hb T
  exact ⟨memL2_continuous hΩ hψ.continuous,
    fun i => memL2_continuous hΩ (continuous_partialX hψ i),
    fun _ => ψ,fun _ => hψ,by simp,by simp [bumpGrad]⟩
theorem bump_bound (hb : Bornology.IsBounded Ω) (T : ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ spaceTime Ω T, |ψ p| ≤ A ∧ ∀ i, |bumpGrad ψ p i| ≤ A := by
  let f (p : ST N) := |ψ p| + ∑ i, |bumpGrad ψ p i|
  have hf : Continuous f := hψ.continuous.abs.add
    (continuous_finsetSum _ (fun i _ => (continuous_partialX hψ i).abs))
  obtain ⟨C,hC⟩ := (cylinder_bounded hb T).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro p hp
  have hh : f p ≤ |C|+1 := by
    have h := hC p (subset_closure hp)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
  refine ⟨(le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans hh,?_⟩
  intro i
  exact (Finset.single_le_sum (f := fun j => |bumpGrad ψ p j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)
theorem pressure_add_bump (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hd : InGraph Ω T d h)
    (hL : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ L) (hψ : ContDiff ℝ 1 ψ) :
    InGraph Ω T (d+ψ) (h+bumpGrad ψ) ∧
      ∃ L' : ℝ, 0 < L' ∧ ∀ᵐ p ∂cylinder Ω T, |(d+ψ) p| ≤ L' := by
  refine ⟨hd.add (smooth_bump hb T hψ) hb,?_⟩
  obtain ⟨A,hA,h⟩ := bump_bound hb T hψ
  refine ⟨|L|+A,by positivity,?_⟩
  filter_upwards [hL,ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)] with p hp hp'
  exact (abs_add_le _ _).trans (add_le_add (hp.trans (le_abs_self L)) (h p hp').1)
end CrossDiffusion.Parabolic.Compactness
end
end
section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ Λ τ F : ℝ}
    {u₀ : Sp N} {u v A d ψ : Field N}
    {g G h b : Flow N} {z : ST N} {r R α β K L M : ℝ}
    {K₀ K₁ : Set (E (N+1))}
def FixedEnergy (Ω : Set (E (N+1))) (L : ℝ) (z : Field N) (R : Flow N) (κ : ℝ) : Prop :=
  ∀ σ : ℝ, |σ| = 1 → ∀ H : ℝ, 0 ≤ H →
    ∃ b, SliceGraph Ω (Ioo 0 L) (excess z σ H) b ∧ ∀ t ∈ Icc 0 L,
      (∫ x in Ω, excess z σ H (x,t)^2) + 2*κ*(∑ i, ∫ p in spaceTime Ω t, b p i^2) ≤
      2/κ*(∫ p in spaceTime Ω t,
        {q | 0 < excess z σ H q}.indicator (fun q => ∑ i, R q i^2) p)
def HighControl (Ω : Set (E (N+1))) (L : ℝ) (z : Field N) (R : Flow N) (a C : ℝ) : Prop :=
  (∀ i, MemLp (fun p => R p i) 2 (cylinder Ω L)) ∧
  ∃ (A : ℝ) (D : Set (ST N)), 1 ≤ A ∧ MeasurableSet D ∧
    A^(2*(N+3)) * (cylinder Ω L).real D ≤ 1 ∧
    ∀ᵐ p ∂cylinder Ω L, a < |z p| → ∀ i, |R p i| ≤ C*(1 + D.indicator (fun _ => A) p)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem high_power {m : ℕ} (hm : 0 < m) {A V W U : ℝ}
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hWV : W ≤ V) (hVU : V ≤ U)
    (hAW : A^(2*m) * W ≤ 1) :
    V + A^2*W ≤ (1 + U^(1/(m:ℝ))) * V^(1-1/(m:ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by positivity
  have hθ : 0 ≤ 1/(m:ℝ) := by positivity
  have hα : 0 ≤ 1-1/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hm₀).mpr (by simpa))
  have hx {x : ℝ} (h : 0 ≤ x) : x^(1/(m:ℝ))*x^(1-1/(m:ℝ)) = x := by
    rw [← Real.rpow_add_of_nonneg h hθ hα,add_sub_cancel,Real.rpow_one]
  have hu : V ≤ U^(1/(m:ℝ))*V^(1-1/(m:ℝ)) := by
    calc
      V = V^(1/(m:ℝ))*V^(1-1/(m:ℝ)) := (hx hV).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hV hVU hθ) (by positivity)
  have hA : A^2 * W ≤ V^(1-1/(m:ℝ)) := by
    calc
      _ = (A^(2*m) * W)^(1/(m:ℝ)) * W^(1-1/(m:ℝ)) := by
        rw [pow_mul,Real.mul_rpow (by positivity) hW,
          ← Real.rpow_natCast_mul (sq_nonneg _),show (m:ℝ)*(1/m)=1 by field_simp,
          Real.rpow_one,mul_assoc,hx hW]
      _ ≤ 1^(1/(m:ℝ)) * V^(1-1/(m:ℝ)) := by
        apply mul_le_mul _ (Real.rpow_le_rpow hW hWV hα) (by positivity) (by positivity)
        apply Real.rpow_le_rpow _ hAW hθ
        rw [pow_mul]
        positivity
      _ = _ := by simp
  rw [add_mul,one_mul,add_comm]
  exact add_le_add hA hu
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem high_mass {μ : Measure (ST N)} [IsFiniteMeasure μ]
    {S D : Set (ST N)} (hS : NullMeasurableSet S μ) (hD : MeasurableSet D)
    {A U : ℝ} (hU : μ.real S ≤ U)
    (hAD : A^(2*(N+3)) * μ.real D ≤ 1)
    (hR : ∀ᵐ p ∂μ, p ∈ S → ∀ i, |R p i| ≤ C * (1 + D.indicator (fun _ => A) p)) :
    (∫ p, S.indicator (fun q => ∑ i, R q i ^ 2) p ∂μ) ≤
      ((N+1:ℝ)*2*C^2) * (1 + U^(1/((N+3:ℕ):ℝ))) * μ.real S ^ (1 - 1/((N+3:ℕ):ℝ)) := by
  have hW : μ.real (S ∩ D) ≤ μ.real S := measureReal_mono inter_subset_left
  have hAD' : A^(2*(N+3)) * μ.real (S ∩ D) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) ?_) hAD
    rw [pow_mul]
    positivity
  have hpow := high_power (by omega : 0 < N+3) measureReal_nonneg measureReal_nonneg hW hU hAD'
  have hbase : Integrable (fun _ : ST N => (1:ℝ)) (μ.restrict S) := integrable_const _
  have hbig : Integrable (D.indicator (fun _ => A^2)) (μ.restrict S) :=
    (integrable_const _).indicator hD
  rw [integral_indicator₀ hS]
  calc
    _ ≤ ∫ p in S, ((N+1:ℝ)*2*C^2) * (1+D.indicator (fun _ => A^2) p) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) ((hbase.add hbig).const_mul _) ?_
      filter_upwards [ae_restrict_of_ae hR,ae_restrict_mem₀ hS] with p hp hps
      have hx (i : Fin (N+1)) : R p i ^ 2 ≤ 2*C^2 * (1+D.indicator (fun _ => A^2) p) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hp hps i) 2
        rw [sq_abs,mul_pow] at h
        by_cases hd : p ∈ D
        · simp only [Set.indicator_of_mem hd] at h ⊢
          nlinarith only [h,mul_nonneg (sq_nonneg C) (sq_nonneg (A-1))]
        simp only [Set.indicator_of_notMem hd] at h ⊢
        nlinarith only [h,sq_nonneg C]
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)) ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
    _ = ((N+1:ℝ)*2*C^2) * (μ.real S + A^2 * μ.real (S ∩ D)) := by
      rw [integral_const_mul,integral_add hbase hbig,setIntegral_indicator hD,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc ((N+1:ℝ)*2*C^2)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
def tubeBase (Ω : Set (E (N+1))) (T C : ℝ) :=
  ((N+1:ℝ)*2*C^2) * (1 + (volume.real (spaceTime Ω T))^(1/((N+3:ℕ):ℝ)))
def tubeFactor (Ω : Set (E (N+1))) (T C κ : ℝ) :=
  (1+(2*κ)⁻¹) * (2/κ * tubeBase Ω T C)
theorem tubeBase_pos (Ω : Set (E (N+1))) (T : ℝ) (hC : 0 < C) : 0 < tubeBase Ω T C := by
  unfold tubeBase
  positivity
theorem tubeFactor_pos (Ω : Set (E (N+1))) (T : ℝ) (hC : 0 < C) (hκ : 0 < κ) :
    0 < tubeFactor Ω T C κ := by
  have := tubeBase_pos Ω T hC
  unfold tubeFactor
  positivity
theorem high_integral_le (hb : Bornology.IsBounded Ω) (hL : L ≤ T)
    (hz : MemLp z 2 (cylinder Ω L)) (h : HighControl Ω L z R a C)
    {σ H t : ℝ} (hσ : |σ| = 1) (hH : a ≤ H) (ht : t ≤ L) :
    (∫ p in spaceTime Ω t, {q | 0 < excess z σ H q}.indicator (fun q => ∑ i, R q i^2) p) ≤
      tubeBase Ω T C * exceedance Ω (Ioo 0 L) z σ H ^ (1 - 1/((N+3:ℕ):ℝ)) := by
  let S := {p | H < σ * z p}
  have hS : NullMeasurableSet S (cylinder Ω L) :=
    (aemeasurable_const.mul hz.aemeasurable).nullMeasurableSet_preimage measurableSet_Ioi
  have he : {q | 0 < excess z σ H q} = S := by
    ext q
    simp [S,excess]
  rw [he]
  obtain ⟨hi,A,D,_,hD,hAD,hR⟩ := h
  have : IsFiniteMeasure (cylinder Ω L) :=
    isFiniteMeasure_restrict.mpr (cylinder_bounded hb L).measure_lt_top.ne
  have hU : (cylinder Ω L).real S ≤ volume.real (spaceTime Ω T) := by
    refine (measureReal_mono (subset_univ S)).trans ?_
    rw [cylinder,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact measureReal_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hL))
      (cylinder_bounded hb T).measure_lt_top.ne
  have hsub : spaceTime Ω t ⊆ spaceTime Ω L :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right ht)
  refine le_trans (setIntegral_mono_set ((fluxSq_int hi).indicator₀ hS) ?_
    (Eventually.of_forall (fun p => @hsub p))) ?_
  · exact Eventually.of_forall fun p => Set.indicator_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  apply high_mass hS hD hU hAD
  filter_upwards [hR] with p hp hps
  apply hp
  have hh : H < σ*z p := hps
  have hh' := hh.trans_le (le_abs_self _)
  rw [abs_mul,hσ,one_mul] at hh'
  exact hH.trans_lt hh'
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem level_energy_of_high (hb : Bornology.IsBounded Ω)
    (hL₀ : 0 < L) (hL : L ≤ T) (hκ : 0 < κ) (ha : 0 ≤ a)
    (hz : MemLp z 2 (cylinder Ω L)) (he : FixedEnergy Ω L z R κ)
    (h : HighControl Ω L z R a C) :
    LevelEnergy Ω (Ioo 0 L) z a η (tubeFactor Ω T C κ) (1-2/(2*((N+3:ℕ):ℝ))) := by
  rw [show (2:ℝ)/(2*((N+3:ℕ):ℝ)) = 1/((N+3:ℕ):ℝ) by field_simp]
  intro σ hσ H hH
  obtain ⟨b,hb',hbe⟩ := he σ hσ H (ha.trans hH.1)
  let V := exceedance Ω (Ioo 0 L) z σ H ^ (1 - 1/((N+3:ℕ):ℝ))
  let D := 2/κ * tubeBase Ω T C * V
  have hE (t : ℝ) (ht : t ∈ Icc 0 L) :
      (∫ x in Ω, excess z σ H (x,t)^2) + 2*κ*(∑ i, ∫ p in spaceTime Ω t, b p i^2) ≤ D := by
    refine (hbe t ht).trans ?_
    unfold D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (high_integral_le hb hL hz h hσ hH.1 ht.2) (by positivity)
  have hD : 0 ≤ D := by
    unfold D V exceedance tubeBase
    positivity
  refine ⟨b,hb',?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos : 0 ≤ ∑ i, ∫ p in spaceTime Ω t, b p i ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hle := (le_add_of_nonneg_right (mul_nonneg
      (show 0 ≤ 2*κ by positivity) hpos)).trans (hE t (Ioo_subset_Icc_self ht))
    refine hle.trans ?_
    rw [tubeFactor,mul_assoc]
    exact le_mul_of_one_le_left hD (le_add_of_nonneg_right (by positivity))
  have hpos : 0 ≤ ∫ x in Ω, excess z σ H (x,L)^2 := integral_nonneg fun _ => sq_nonneg _
  have hle := (le_add_of_nonneg_left hpos).trans (hE L ⟨hL₀.le,le_rfl⟩)
  rw [tubeFactor,mul_assoc]
  exact ((le_inv_mul_iff₀ (by positivity : 0 < 2*κ)).mpr hle).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem tube_close (hΩ : IsOpen Ω) (hL : 0 < L)
    (hz : ContinuousOn z (slab Ω 0 L))
    (he : ∀ᵐ p ∂cylinder Ω L, |z p| ≤ B) : ∀ p ∈ slab Ω 0 L, |z p| ≤ B := by
  have hm : spaceTime Ω L ⊆ slab Ω 0 L := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hf : ContinuousOn (fun p => B - |z p|) (spaceTime Ω L) :=
    continuousOn_const.sub (hz.abs.mono hm)
  have ha : (fun p => abs (B - |z p|)) =ᵐ[cylinder Ω L] (fun p => B - |z p|) :=
    he.mono (fun _ h => abs_of_nonneg (sub_nonneg.mpr h))
  have heq := Measure.eqOn_open_of_ae_eq ha (hΩ.prod isOpen_Ioo) hf.abs hf
  have hs : spaceTime Ω L ⊆ {p | p ∈ slab Ω 0 L ∧ |z p| ≤ B} := by
    intro p hp
    exact ⟨hm hp,sub_nonneg.mp ((abs_nonneg _).trans_eq (heq hp))⟩
  have hc : IsClosed (slab Ω 0 L) := isClosed_closure.prod isClosed_Icc
  have h := closure_minimal hs (hc.isClosed_le hz.abs continuousOn_const)
  rw [spaceTime,closure_prod_eq,closure_Ioo hL.ne] at h
  exact fun _ hp => (h hp).2
theorem tube_stop (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hB₀ : 0 < B) (hB : η < B) (hz : ContinuousOn z (slab Ω 0 T))
    (hzero : ∀ x ∈ Ω, z (x,0) = 0)
    (hstep : ∀ L ∈ Ioc 0 T, (∀ p ∈ slab Ω 0 L, |z p| ≤ B) →
      ∀ p ∈ slab Ω 0 L, |z p| ≤ η) :
    ∀ p ∈ slab Ω 0 T, |z p| ≤ η := by
  have hinit : ContinuousOn (fun x => z (x,0)) (closure Ω) :=
    hz.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,le_rfl,hT.le⟩)
  have hzero' : Ω ⊆ {x | x ∈ closure Ω ∧ z (x,0) = 0} :=
    fun x hx => ⟨subset_closure hx,hzero x hx⟩
  have hz₀ := closure_minimal hzero' (isClosed_closure.isClosed_eq hinit continuousOn_const)
  apply hstep T ⟨hT,le_rfl⟩
  intro p hp
  by_contra! hp'
  let D := {q | q ∈ slab Ω 0 T ∧ B ≤ |z q|}
  have hc : IsCompact (slab Ω 0 T) := hΩ.2.2.1.isCompact_closure.prod isCompact_Icc
  have hd : IsCompact D := hc.of_isClosed_subset
    (hc.isClosed.isClosed_le continuousOn_const hz.abs) (fun _ h => h.1)
  obtain ⟨q,hq,hmin⟩ := hd.exists_isMinOn ⟨p,hp,hp'.le⟩ continuousOn_snd
  have hq₀ : 0 < q.2 := by
    refine hq.1.2.1.lt_of_ne ?_
    intro he
    have hzq : z q = 0 := by simpa only [he,Prod.mk.eta] using (hz₀ hq.1.1).2
    exact hB₀.not_ge (by simpa only [hzq,abs_zero] using hq.2)
  have hs : slab Ω 0 q.2 ⊆ slab Ω 0 T :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc_right hq.1.2.2)
  have hb : ∀ p ∈ slab Ω 0 q.2, |z p| ≤ B := by
    apply tube_close hΩ.1 hq₀ (hz.mono hs)
    filter_upwards [ae_restrict_mem (hΩ.1.prod isOpen_Ioo).measurableSet] with w hw
    exact le_of_not_gt (fun h => hw.2.2.not_ge (hmin
      (show w ∈ D from ⟨hs ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩,h.le⟩)))
  exact hB.not_ge (hq.2.trans (hstep q.2 ⟨hq₀,hq.1.2.2⟩ hb q ⟨hq.1.1,hq₀.le,le_rfl⟩))
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem tube_bound (hΩ : IsBoundedLipschitzDomain Ω)
    (hT : 0 < T) (hκ : 0 < κ) (hC : 0 < C) (hη : 0 < η) (hB : η < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Field N) (R : Flow N),
    ContinuousOn z (slab Ω 0 T) → (∀ x ∈ Ω, z (x,0) = 0) →
    MemLp z 2 (cylinder Ω T) → (∫ p in spaceTime Ω T, z p ^ 2) ≤ δ →
    (∀ L ∈ Ioc 0 T, (∀ p ∈ slab Ω 0 L, |z p| ≤ B) →
      FixedEnergy Ω L z R κ ∧ HighControl Ω L z R (η/2) C) →
    ∀ p ∈ slab Ω 0 T, |z p| ≤ η := by
  have hp : (N+1:ℝ)+2 < 2*((N+3:ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨δ,hδ,hd⟩ := repair_bound hΩ hη (tubeFactor_pos Ω T hC hκ) hT hp
  refine ⟨δ,hδ,?_⟩
  intro z R hc hzero hz hsmall hstop
  apply tube_stop hΩ hT (hη.trans hB) hB hc hzero
  intro L hL hbound
  have hs : spaceTime Ω L ⊆ spaceTime Ω T := Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hL.2)
  have hm : slab Ω 0 L ⊆ slab Ω 0 T := Set.prod_mono Subset.rfl (Icc_subset_Icc_right hL.2)
  have hzL : MemLp z 2 (cylinder Ω L) := hz.mono_measure (Measure.restrict_mono hs le_rfl)
  have ht : volume.real (Ioo 0 L) ≤ T := by
    rw [Real.volume_real_Ioo,sub_zero,max_eq_left hL.1.le]
    exact hL.2
  obtain ⟨he,hr⟩ := hstop L hL hbound
  apply tube_close hΩ.1 hL.1 (hc.mono hm)
  exact hd _ z (isBounded_Ioo _ _) ht hzL ((mono_sq_set hs hz).trans hsmall)
    (level_energy_of_high hΩ.2.2.1 hL.1 hL.2 hκ (half_pos hη).le hzL he hr)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {T κ C η B L a : ℝ} {z : Field N} {R gz : Flow N}
theorem remainder_point {x y w δ P A C : ℝ} (hC : 0 < C) (hx : |x| ≤ δ)
    (hy : |y| ≤ C * (|x| * |w| + |P| + |A|)) :
    y^2 ≤ 3*C^2 * (δ^2*w^2 + P^2 + A^2) := by
  have hle := hy.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) _) _) hC.le)
  have h := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs,mul_pow] at h
  refine h.trans ?_
  rw [mul_comm (3:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hbig := add_nonneg (sq_nonneg (δ*|w| - |P|))
    (add_nonneg (sq_nonneg (δ*|w| - |A|)) (sq_nonneg (|P|-|A|)))
  nlinarith only [hbig,sq_abs P,sq_abs A,congrArg (fun u : ℝ => δ^2*u) (sq_abs w)]
theorem remainder_sq_estimate {μ : Measure (ST N)} [IsFiniteMeasure μ]
    {δ P A : ℝ} {D : Set (ST N)} {W : Field N}
    (hC : 0 < C) (hW : MemLp W 2 μ) (hD : MeasurableSet D) (hz : ∀ᵐ p ∂μ, |z p| ≤ δ)
    (hR : ∀ᵐ p ∂μ, ∀ i,
      |R p i| ≤ C*(|z p| * |W p| + |P| + D.indicator (fun _ => |A|) p)) :
    (∫ p, ∑ i, R p i^2 ∂μ) ≤
      ((N+1:ℝ)*3*C^2) * (δ^2 * (∫ p, W p^2 ∂μ) + P^2 * μ.real univ + A^2 * μ.real D) := by
  have ha : Integrable (D.indicator (fun _ => A^2)) μ := (integrable_const _).indicator hD
  have hw := hW.integrable_sq.const_mul (δ^2)
  have hp : Integrable (fun _ => P^2) μ := integrable_const _
  calc
    _ ≤ ∫ p, ((N+1:ℝ)*3*C^2) *
        (δ^2*W p^2 + P^2 + D.indicator (fun _ => A^2) p) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (((hw.add hp).add ha).const_mul _) ?_
      filter_upwards [hz,hR] with p hzp hRp
      have h (i : Fin (N+1)) : R p i^2 ≤ 3*C^2 *
          (δ^2*W p^2 + P^2 + D.indicator (fun _ => A^2) p) := by
        by_cases hd : p ∈ D
        · simp only [Set.indicator_of_mem hd] at hRp ⊢
          exact remainder_point hC hzp (hRp i)
        simp only [Set.indicator_of_notMem hd] at hRp ⊢
        have h := remainder_point (A := 0) (y := R p i) (w := W p) (P := P) hC hzp (by simpa using hRp i)
        simpa using h
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)) ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [integral_const_mul,integral_add (show Integrable (fun p => δ^2*W p^2 + P^2) μ from hw.add hp) ha,integral_add hw hp,
        integral_const_mul,integral_const,integral_indicator hD,setIntegral_const,
        smul_eq_mul,smul_eq_mul]
      ring
end CrossDiffusion.Parabolic.Compactness
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {K L W : Set (ST N)}
  {T τ C δ ε η A r : ℝ} {s d u S z : Field N} {g b v G a gz : Flow N} {f : ℝ → Flow N}

def qpDiv (a : Flow N) (p : ST N) := ∑ i, partialX (a · i) p i
def qpLayer (f : ℝ → Flow N) (x : ST N × ℝ) := x.2 + qpDiv (f x.2) x.1
def qpV (f : ℝ → Flow N) (x : ST N × ℝ) (i : Fin (N+1)) := partialT (f x.2 · i) x.1
def qpWeight (g : Flow N) (p : ST N) := 1 + ∑ i, |g p i|
def qpData (s : Field N) (x : E (N+1)) := s (x,0)

structure QBase (Ω : Set (E (N+1))) (K : Set (ST N)) (T C δ : ℝ)
    (s d : Field N) (g b : Flow N) : Prop where
  dom : IsBoundedLipschitzDomain Ω
  time : 0 < T
  width : 0 < δ
  reg : InGraph Ω T s g
  dif : InGraph Ω T d b
  cont : ContinuousOn s (slab Ω 0 T)
  grad : ContinuousOn g (spaceTime Ω T)
  ran : ∀ p ∈ spaceTime Ω T, |d p|+δ ≤ s p ∧ s p+δ ≤ C
  eqn : Neumann Ω T (qpData s) s (pressureFlux C s d g b)
  compact : IsCompact K
  subset : K ⊆ spaceTime Ω T

structure QTrial (K : Set (ST N)) (C δ : ℝ) (s d : Field N) (g b a : Flow N)
    (f : ℝ → Flow N) (A r : ℝ) (W : Set (ST N)) : Prop where
  cover : W ⊆ K
  meas : MeasurableSet W
  amp : 1 ≤ A
  size : A^(2*(N+3)) * volume.real W ≤ r
  ca : ContDiff ℝ ∞ a
  cf : ContDiff ℝ ∞ (Function.uncurry f)
  vanish : ∀ p ∉ K, a p = 0 ∧ ∀ k, f k p = 0
  derivative : ∀ p k, |deriv (fun t => qpLayer f (p,t)) k - 1| ≤ 1/2
  quiet : ∀ p ∈ K, p ∉ W → |qpLayer f (p,0)| + |qpDiv a p| ≤ r
  inside : ∀ p ∈ K, ∀ k : ℝ, |k| ≤ δ →
    |(d+qpDiv a) p|+δ ≤ layerValue s (qpLayer f) p k ∧
    layerValue s (qpLayer f) p k ≤ C ∧ ∀ i,
    |qpV f (p,k) i + pressureFlux C s d g b p i -
      layerFlux C (qpLayer f) s (d+qpDiv a) g (b+bumpGrad (qpDiv a)) p k i| ≤
      C*(|k|+r+W.indicator (fun _ => A) p)

variable (H : QBase Ω K T C δ s d g b) (J : QTrial K C δ s d g b a f A r W)
include H in
lemma QBase.positive : 0 < C := by
  obtain ⟨p,hp⟩ : (spaceTime Ω T).Nonempty := H.dom.2.1.prod (nonempty_Ioo.mpr H.time)
  have hr := H.ran p hp
  linarith only [hr.1,hr.2,H.width,abs_nonneg (d p)]

include H in
lemma QBase.orig {p} (hp : p ∈ spaceTime Ω T) : |d p| ≤ C ∧ s p ∈ Icc 0 C := by
  have h := H.ran p hp
  have hd := H.width
  exact ⟨by linarith [h.1,h.2],by constructor <;> linarith [h.1,h.2,abs_nonneg (d p)]⟩

include J in
lemma QTrial.smooth : ContDiff ℝ 1 (qpDiv a) := by
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ 2 (a · i) := (contDiff_apply ℝ ℝ i |>.comp J.ca).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

include H J in
lemma QTrial.move : MovingProfile Ω (qpLayer f) (qpV f) := by
  let Φ : LevelFlow N := fun x => f x.2 x.1
  have hc : ∀ i, ContDiff ℝ 2 (fun x => Φ x i) := by
    intro i
    have hf : ContDiff ℝ ∞ Φ := J.cf.comp (contDiff_snd.prodMk contDiff_fst)
    exact ((contDiff_apply ℝ ℝ i).comp hf).of_le (WithTop.coe_le_coe.mpr le_top)
  have he (k : ℝ) (p : ST N) (i : Fin (N+1)) (v : ST N) :
      fderiv ℝ (f k · i) p v = dbase (fun x => Φ x i) v (p,k) :=
    dbase_eq ((hc i).of_le (by norm_num)) v p k
  have hh : qpLayer f = shiftProfile Φ := by
    funext x
    unfold qpLayer shiftProfile qpDiv
    congr 1
    exact Finset.sum_congr rfl fun i _ => he _ _ i _
  have hv : qpV f = shiftVector Φ := by
    funext x i
    exact he _ _ i _
  rw [hh,hv]
  apply moving_of_divergence hc H.compact H.subset
  · intro p k hp i
    exact congrFun ((J.vanish p hp).2 k) i
  intro p k
  rw [← hh]
  have hd := abs_le.mp (J.derivative p k)
  constructor <;> linarith only [hd.1,hd.2]

include H J in
lemma QTrial.off {p : ST N} (hp : p ∉ K) (k : ℝ) :
    qpDiv a p = 0 ∧ qpLayer f (p,k) = k ∧ ∀ i, qpV f (p,k) i = 0 ∧
    kGrad (qpLayer f) i (p,k) = 0 ∧ bumpGrad (qpDiv a) p i = 0 := by
  have hn : Kᶜ ∈ 𝓝 p := H.compact.isClosed.isOpen_compl.mem_nhds hp
  have hd {u : Flow N} {p : ST N} (hp : p ∉ K) (hu : ∀ y ∉ K, u y = 0)
      (i : Fin (N+1)) : fderiv ℝ (u · i) p = 0 := by
    have he : (u · i) =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
      filter_upwards [H.compact.isClosed.isOpen_compl.mem_nhds hp] with y hy
      exact congrFun (hu y hy) i
    rw [he.fderiv_eq]
    simp
  have ha : ∀ y ∉ K, qpDiv a y = 0 := by
    intro y hy
    exact Finset.sum_eq_zero fun i _ => by
      rw [partialX,hd hy (fun x hx => (J.vanish x hx).1)]
      rfl
  have hf : ∀ y ∉ K, qpLayer f (y,k) = k := by
    intro y hy
    unfold qpLayer qpDiv
    rw [Finset.sum_eq_zero]
    · simp
    intro i _
    rw [partialX,hd hy (fun x hx => (J.vanish x hx).2 k)]
    rfl
  have hh : (fun y => qpLayer f (y,k)) =ᶠ[𝓝 p] fun _ => k :=
    Filter.mem_of_superset hn fun y hy => hf y hy
  have he : qpDiv a =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    Filter.mem_of_superset hn fun y hy => ha y hy
  refine ⟨ha p hp,hf p hp,fun i => ?_⟩
  change partialT (f k · i) p = 0 ∧
    partialX (fun y => qpLayer f (y,k)) p i = 0 ∧ partialX (qpDiv a) p i = 0
  simp only [partialT,partialX,hd hp (fun x hx => (J.vanish x hx).2 k),
    hh.fderiv_eq,he.fderiv_eq,fderiv_const_apply,zero_apply,and_self]
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {K L W : Set (ST N)}
  {T τ C δ ε η A r : ℝ} {s d u S z : Field N} {g b v G a gz : Flow N} {f : ℝ → Flow N}

def qpError (C : ℝ) (s d : Field N) (g b a : Flow N) (f : ℝ → Flow N) :=
  shiftedFlux C (qpLayer f) s d (d+qpDiv a) g b (b+bumpGrad (qpDiv a)) (qpV f)

def qpRes (C : ℝ) (s d : Field N) (g b a : Flow N) (f : ℝ → Flow N)
    (z : Field N) : Flow N := fun p => qpError C s d g b a f p (z p)

variable (H : QBase Ω K T C δ s d g b) (J : QTrial K C δ s d g b a f A r W)

lemma qpWeight_big (g : Flow N) (p : ST N) :
    1 ≤ |qpWeight g p| ∧ ∀ i, |g p i| ≤ |qpWeight g p| := by
  have h : 0 ≤ ∑ i, |g p i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  unfold qpWeight
  rw [abs_of_nonneg (by linarith)]
  refine ⟨by linarith, fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => |g p j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

include H in
lemma QBase.weight : MemLp (qpWeight g) 2 (cylinder Ω T) := by
  have := finite_cylinder H.dom.2.2.1 T
  exact (memLp_const (1:ℝ)).add (memLp_finsetSum Finset.univ (f := fun i p => |g p i|)
    (fun i _ => (H.reg.2.1 i).abs))

include H in
lemma QBase.wbound (hL : IsCompact L) (hLY : L ⊆ spaceTime Ω T) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ K ∪ L, |qpWeight g p| ≤ M := by
  have hc : ContinuousOn (qpWeight g) (K ∪ L) := by
    apply ContinuousOn.mono (s := spaceTime Ω T) _ (union_subset H.subset hLY)
    exact continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn H.grad).abs)
  obtain ⟨M,hM⟩ := (H.compact.union hL).exists_bound_of_continuousOn hc
  refine ⟨|M|+1,by positivity,fun p hp => ?_⟩
  have h := hM p hp
  rw [Real.norm_eq_abs] at h
  linarith only [h,le_abs_self M]

include H J in
lemma QTrial.bound {p : ST N} (hp : p ∈ spaceTime Ω T) :
    |(d+qpDiv a) p| ≤ C ∧ |qpLayer f (p,0)| ≤ C := by
  by_cases h : p ∈ K
  · obtain ⟨h₀,h₁,_⟩ := J.inside p h 0 (by simpa using H.width.le)
    have hs := (H.orig hp).2
    unfold layerValue at h₀ h₁
    have hn := abs_nonneg ((d+qpDiv a) p)
    have hd := H.width
    refine ⟨by linarith,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [hs.1,hs.2]
  have he := J.off H h 0
  rw [Pi.add_apply,he.1,add_zero,he.2.1,abs_zero]
  exact ⟨(H.orig hp).1,H.positive.le⟩

include H J in
lemma QTrial.error {p : ST N} (hp : p ∈ spaceTime Ω T) (hr : 0 ≤ r)
    (k : ℝ) (hk : |k| ≤ δ) (i : Fin (N+1)) :
    |qpError C s d g b a f p k i| ≤
      (C+1)*(|k| * |qpWeight g p| + |r| + W.indicator (fun _ => |A|) p) := by
  obtain ⟨hw,hw'⟩ := qpWeight_big g p
  have hc := H.positive
  have ha := zero_le_one.trans J.amp
  rw [abs_of_nonneg hr,abs_of_nonneg ha]
  by_cases h : p ∈ K
  · have he := (J.inside p h k hk).2.2 i
    have heq : pressureFlux C s d g b p i = actualFlux s d g b p i := by
      rw [pressureFlux,actualFlux,diff_exact (H.orig hp).2]
    rw [heq] at he
    unfold qpError shiftedFlux
    rw [show ∀ x y z : ℝ, x-(y-z)=x+z-y by intros; ring]
    refine he.trans (mul_le_mul (by linarith) ?_ ?_ (by positivity))
    · exact add_le_add_left (add_le_add_left (le_mul_of_one_le_right (abs_nonneg k) hw) _) _
    exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => ha) p)
  obtain ⟨ha',h0,hb⟩ := J.off H h k
  obtain ⟨hv,hg,hb'⟩ := hb i
  have hs : s p + k ∈ Icc 0 C := by
    obtain ⟨h1,h2⟩ := H.ran p hp
    obtain ⟨h3,h4⟩ := abs_le.mp hk
    constructor <;> linarith only [h1,h2,h3,h4,abs_nonneg (d p)]
  have he : qpError C s d g b a f p k i = -k * g p i / 2 := by
    unfold qpError shiftedFlux layerFlux layerValue actualFlux
    rw [hv,h0,hg,Pi.add_apply,Pi.add_apply,Pi.add_apply,hb',ha',diff_exact hs]
    ring
  rw [he,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hbig := mul_le_mul_of_nonneg_left (hw' i) (abs_nonneg k)
  have hi := Set.indicator_nonneg (s := W) (f := fun _ : ST N => A) (fun _ _ => ha) p
  refine le_trans ?_ (le_mul_of_one_le_left (add_nonneg (by positivity) hi) (by linarith))
  linarith only [hbig,hi,hr,mul_nonneg (abs_nonneg k) (abs_nonneg (g p i))]

include J in
lemma QTrial.mass (hY : W ⊆ spaceTime Ω T) :
    (cylinder Ω T).real W = volume.real W ∧
    A^2 * (cylinder Ω T).real W ≤ r ∧ (cylinder Ω T).real W ≤ r := by
  have hμ : (cylinder Ω T).real W = volume.real W := by
    rw [cylinder,measureReal_restrict_apply J.meas,inter_eq_left.mpr hY]
  rw [hμ]
  have ha := J.amp
  have h1 : A ^ 2 * volume.real W ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) J.size
    exact pow_le_pow_right₀ ha (by omega)
  exact ⟨rfl,h1,(le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ ha)).trans h1⟩

lemma qp_small_integral {μ : Measure (ST N)} [IsFiniteMeasure μ] {M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hW : MeasurableSet W) (hWr : μ.real W ≤ r)
    (h : ∀ᵐ p ∂μ, |u p| ≤ M ∧ (p ∉ W → |u p| ≤ M*r)) :
    (∫ p, u p^2 ∂μ) ≤ M^2*(r^2*μ.real univ+r) := by
  have hi : Integrable (W.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hW
  have hr' : Integrable (fun _ => r^2) μ := integrable_const _
  calc
    _ ≤ ∫ p, M^2 * (r^2 + W.indicator (fun _ => (1:ℝ)) p) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hr'.add hi).const_mul _)
      filter_upwards [h] with p hp
      rw [Pi.add_apply]
      by_cases hx : p ∈ W
      · rw [Set.indicator_of_mem hx]
        refine (sq_le_sq.mpr (hp.1.trans (le_abs_self _))).trans ?_
        exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))
      rw [Set.indicator_of_notMem hx,add_zero,← mul_pow]
      exact sq_le_sq.mpr ((hp.2 hx).trans (le_abs_self _))
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hr' hi,integral_const,integral_indicator hW,
        setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm (μ.real univ)]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hWr _) (sq_nonneg _)

def qpBudget (C r V : ℝ) := (2*(C+1)^2)^2*(r^2*V+r)

include H J in
lemma QTrial.tiny (hr : 0 ≤ r) :
    (∫ p, shiftSq (d+qpDiv a) d p ^ 2 ∂cylinder Ω T) ≤ qpBudget C r ((cylinder Ω T).real univ) ∧
    (∫ p, qpLayer f (p,0) ^ 2 ∂cylinder Ω T) ≤ qpBudget C r ((cylinder Ω T).real univ) := by
  have := finite_cylinder H.dom.2.2.1 T
  have hW := (J.mass (J.cover.trans H.subset)).2.2
  have hc := H.positive
  have hh : ∀ p, p ∉ W → |qpLayer f (p,0)| + |qpDiv a p| ≤ r := by
    intro p hp
    by_cases hx : p ∈ K
    · exact J.quiet p hx hp
    rw [(J.off H hx 0).1,(J.off H hx 0).2.1,abs_zero,zero_add]
    exact hr
  constructor
  · apply qp_small_integral hr (by positivity) J.meas hW
    filter_upwards [ae_restrict_mem (H.dom.1.prod isOpen_Ioo).measurableSet] with p hp
    have hd := (H.orig hp).1
    have hD := (J.bound H hp).1
    have he : shiftSq (d+qpDiv a) d p = qpDiv a p * ((d+qpDiv a) p+d p)/4 := by
      unfold shiftSq
      simp only [Pi.add_apply]
      ring
    rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h1 : |(d+qpDiv a) p + d p| ≤ 2*C :=
      (abs_add_le _ _).trans (by linarith)
    have h2 : |qpDiv a p| ≤ 2*C := by
      have h3 := abs_sub ((d+qpDiv a) p) (d p)
      rw [Pi.add_apply,add_sub_cancel_left] at h3
      simp only [Pi.add_apply] at hD
      linarith
    constructor
    · nlinarith only [mul_le_mul h2 h1 (abs_nonneg _) (by positivity),hc,sq_nonneg C]
    intro hp'
    have h3 : |qpDiv a p| ≤ r := (le_add_of_nonneg_left (abs_nonneg _)).trans (hh p hp')
    have he' := mul_le_mul h3 h1 (abs_nonneg _) hr
    have hx : 2*C ≤ 4*(2*(C+1)^2) := by nlinarith
    linarith only [he',mul_le_mul_of_nonneg_left hx hr]
  · apply qp_small_integral hr (by positivity) J.meas hW
    filter_upwards [ae_restrict_mem (H.dom.1.prod isOpen_Ioo).measurableSet] with p hp
    refine ⟨(J.bound H hp).2.trans (by nlinarith),fun h => ?_⟩
    refine le_trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hh p h)) ?_
    exact le_mul_of_one_le_left hr (by nlinarith)
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {K L W : Set (ST N)}
  {T τ C δ ε η A r : ℝ} {s d u S z : Field N} {g b v G a gz : Flow N} {f : ℝ → Flow N}

def qpP (Ω : Set (E (N+1))) (T C : ℝ) (s u d : Field N) (g b : Flow N) :=
  Neumann Ω T (qpData s) u (pressureFlux C u d g b)

def qpOutside (Ω : Set (E (N+1))) (K L : Set (ST N)) (T C τ η r : ℝ)
    (s d : Field N) (b : Flow N) : Prop :=
  ∀ (u : Field N) (v a : Flow N), InGraph Ω T u v → ContDiff ℝ ∞ a →
    (∀ y ∉ K, a y = 0) → qpP Ω T C s u (d+qpDiv a) v (b+bumpGrad (qpDiv a)) →
    (∀ᵐ y ∂cylinder Ω τ, u y = s y) →
    ∃ w, ContinuousOn w (slab Ω 0 T) ∧ u =ᵐ[cylinder Ω T] w ∧
      ((∫ y in spaceTime Ω T, (u y-s y)^2) ≤ r → ∀ y ∈ slab Ω 0 T \ L, |w y-s y| ≤ η)

lemma qpP.transport (h : qpP Ω T C s u d v b)
    (he : u =ᵐ[cylinder Ω T] S) (hg : v =ᵐ[cylinder Ω T] G) : qpP Ω T C s S d G b := by
  intro φ hφ ht
  calc
    _ = ∫ p in spaceTime Ω T, u p * partialT φ p := by
      apply integral_congr_ae
      filter_upwards [he] with p hp
      rw [hp]
    _ = _ := by
      rw [h φ hφ ht]
      congr 1
      apply integral_congr_ae
      filter_upwards [he,hg] with p hp hp'
      simp only [pressureFlux,hp,hp']

structure QCandidate (Ω : Set (E (N+1))) (L : Set (ST N)) (T τ C η : ℝ)
    (s d : Field N) (g b a : Flow N) (f : ℝ → Flow N) (S : Field N) (G : Flow N)
    (z : Field N) (gz : Flow N) : Prop where
  state : InGraph Ω T S G
  eqn : qpP Ω T C s S (d+qpDiv a) G (b+bumpGrad (qpDiv a))
  early : EqOn S s (slab Ω 0 τ)
  same : G =ᵐ[cylinder Ω τ] g
  exterior : ∀ y ∈ slab Ω 0 T \ L, |S y-s y| ≤ η/2
  system : LevelSystem Ω T (qpLayer f) (qpV f) 0 (S-s) (G-g)
    (newFlux C S s d (d+qpDiv a) G g b (b+bumpGrad (qpDiv a))) z gz
  bounds : LevelBounds Ω T (qpLayer f) (qpV f) (newFlux C S s d (d+qpDiv a) G g b
    (b+bumpGrad (qpDiv a))) z gz (paramCoeff C (qpLayer f) S z)
    (qpRes C s d g b a f z) (1/2) ((1+C/2)*(3/2)) 0
  value : ∀ p, S p = s p + qpLayer f (p,z p)
  gradient : ∀ᵐ p ∂cylinder Ω T, ∀ i, G p i =
    g p i + kGrad (qpLayer f) i (p,z p) + kSlope (qpLayer f) (p,z p)*gz p i

variable (H : QBase Ω K T C δ s d g b) (J : QTrial K C δ s d g b a f A r W)
include H J in
theorem QBase.obtain_solution {β : ℝ} (hτ : τ ∈ Ioo 0 T)
    (hk : ∀ y ∈ K, τ ≤ y.2) (ho : qpOutside Ω K L T C τ (η/2) β s d b)
    (hr : 0 ≤ r) (hβ : qpBudget C r ((cylinder Ω T).real univ) ≤ β) :
    ∃ S G z gz, QCandidate Ω L T τ C η s d g b a f S G z gz ∧
      (∫ p in spaceTime Ω T, z p ^ 2) ≤ 16 * qpBudget C r ((cylinder Ω T).real univ) := by
  have hdom := H.dom
  have h0 := hdom.1
  have hb := hdom.2.2.1
  have hT := H.time
  have hc := H.positive.le
  have hs : ∀ᵐ p ∂cylinder Ω T, |d p| ≤ C ∧ s p ∈ Icc 0 C := by
    filter_upwards [ae_restrict_mem (h0.prod isOpen_Ioo).measurableSet] with p hp
    exact H.orig hp
  have hD : ∀ᵐ p ∂cylinder Ω T, |(d+qpDiv a) p| ≤ C := by
    filter_upwards [ae_restrict_mem (h0.prod isOpen_Ioo).measurableSet] with p hp
    exact (J.bound H hp).1
  have hd := hs.mono (fun _ h => h.1)
  have hrange := hs.mono (fun _ h => h.2)
  have hbefore := actual_law H.eqn hrange
  have hi : MemLp (qpData s) 2 (volume.restrict Ω) :=
    slab_slice_l2 hb H.cont (t := 0) ⟨le_rfl,hT.le⟩
  have hdiff := (pressure_add_bump hb h0 H.dif hd J.smooth).1
  obtain ⟨u,G,hu,he,hctrl,hearly⟩ := repair_exists hdom hT hc hi H.reg H.dif hdiff hd
    hD hbefore hrange
  have hsame : d+qpDiv a =ᵐ[cylinder Ω τ] d := by
    filter_upwards [ae_restrict_mem (h0.prod isOpen_Ioo).measurableSet] with p hp
    have hx : p ∉ K := fun hx => hp.2.2.not_ge (hk p hx)
    rw [Pi.add_apply,(J.off H hx 0).1,add_zero]
  obtain ⟨hue,hG⟩ := hearly τ ⟨hτ.1.le,hτ.2.le⟩ hsame
  obtain ⟨S,hcS,hrep,hout⟩ := ho u G a hu J.ca (fun p hp => (J.vanish p hp).1) he hue
  have hS : InGraph Ω T S G := hu.congr hrep (fun _ => EventuallyEq.rfl)
  have he' : qpP Ω T C s S (d+qpDiv a) G (b+bumpGrad (qpDiv a)) :=
    qpP.transport he hrep EventuallyEq.rfl
  have hearly' : EqOn S s (slab Ω 0 τ) := by
    have hm : slab Ω 0 τ ⊆ slab Ω 0 T :=
      Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτ.2.le)
    have hae : S =ᵐ[cylinder Ω τ] s := by
      filter_upwards [ae_mono (cylinder_le hτ.2.le Ω) hrep,hue] with p hp hp'
      exact hp.symm.trans hp'
    have hx := tube_close (z := S-s) (B := 0) h0 hτ.1 ((hcS.sub H.cont).mono hm)
      (hae.mono fun p hp => by simp only [Pi.sub_apply,hp,sub_self,abs_zero,le_refl])
    intro p hp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hx p hp))
  have hpair : PressurePair Ω T C s d S (d+qpDiv a) g b G (b+bumpGrad (qpDiv a)) := by
    refine ⟨hdom,hT,hc,hS,H.reg,H.dif,hdiff,⟨C,?_⟩,hcS.sub H.cont,
      fun x hx => hearly' (show (x,(0:ℝ)) ∈ slab Ω 0 τ from ⟨subset_closure hx,le_rfl,hτ.1.le⟩),
      qpData s,hbefore,he'⟩
    filter_upwards [hs,hD] with p h h'
    exact ⟨h.1,h',h.2⟩
  have hsmall := J.tiny H hr
  have hctrl' : (∫ p, (S p-s p)^2 ∂cylinder Ω T) ≤ qpBudget C r ((cylinder Ω T).real univ) := by
    refine le_trans (le_of_eq ?_) (hctrl.trans hsmall.1)
    apply integral_congr_ae
    filter_upwards [hrep] with p hp
    rw [hp]
  have hmov := J.move H
  let z := hmov.toLevelProfile.level (S-s)
  obtain ⟨gz,hsys,hbounds,hgrad⟩ := level_system_exists hmov hpair
  have hlevel := level_control hmov.toLevelProfile hdom hS H.reg hpair.cont hctrl'
  refine ⟨S,G,z,gz,⟨hS,he',hearly',hG,hout ((hctrl.trans hsmall.1).trans hβ),
    hsys,hbounds,?_,hgrad⟩,?_⟩
  · intro p
    unfold z
    rw [hmov.compose,Pi.sub_apply]
    ring
  refine hlevel.trans ?_
  linarith only [hsmall.2]
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {K L W : Set (ST N)}
  {T τ C δ ε η A r : ℝ} {s d u S z : Field N} {g b v G a gz : Flow N} {f : ℝ → Flow N}

variable (H : QBase Ω K T C δ s d g b) (J : QTrial K C δ s d g b a f A r W)
    (Q : QCandidate Ω L T τ C η s d g b a f S G z gz)
include H J Q in
lemma QCandidate.high {M t : ℝ} (hr : r ∈ Icc 0 1) (hM : 0 < M)
    (hw : ∀ p ∈ K ∪ L, |qpWeight g p| ≤ M)
    (ht : t ≤ T) (hz : ∀ p ∈ slab Ω 0 t, |z p| ≤ δ) :
    HighControl Ω t z (qpRes C s d g b a f z) (η/2) ((C+1)*(δ*M+1)) := by
  have hle := cylinder_le ht Ω
  have := finite_cylinder H.dom.2.2.1 T
  have hmeas : (cylinder Ω t).real W ≤ (cylinder Ω T).real W :=
    ENNReal.toReal_mono (measure_lt_top _ _).ne (hle W)
  have hA := J.amp
  have hA₀ := zero_le_one.trans hA
  have had := (J.mass (J.cover.trans H.subset)).1
  refine ⟨fun i => (Q.bounds.error i).mono_measure hle,A,W,hA,J.meas,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (hmeas.trans_eq had) (by positivity)).trans (J.size.trans hr.2)
  filter_upwards [ae_restrict_mem (H.dom.1.prod isOpen_Ioo).measurableSet] with p hp ha i
  have hpt : p ∈ slab Ω 0 t := ⟨subset_closure hp.1,hp.2.1.le,hp.2.2.le⟩
  have hpT : p ∈ spaceTime Ω T := ⟨hp.1,hp.2.1,hp.2.2.trans_le ht⟩
  have hx : p ∈ K ∪ L := by
    by_contra hn
    have hK : p ∉ K := fun h => hn (Or.inl h)
    have hL : p ∉ L := fun h => hn (Or.inr h)
    have ho := Q.exterior p ⟨⟨hpt.1,hpt.2.1,hpt.2.2.trans ht⟩,hL⟩
    rw [Q.value p,add_sub_cancel_left,(J.off H hK (z p)).2.1] at ho
    exact ha.not_ge ho
  refine (J.error H hpT hr.1 (z p) (hz p hpt) i).trans ?_
  rw [mul_assoc (C+1)]
  apply mul_le_mul_of_nonneg_left _ (by have := H.positive; positivity)
  have hw' := mul_le_mul (hz p hpt) (hw p hx) (abs_nonneg _) H.width.le
  rw [abs_of_nonneg hA₀,abs_of_nonneg hr.1]
  have hn : 0 ≤ W.indicator (fun _ => A) p :=
    Set.indicator_nonneg (fun _ _ => hA₀) p
  nlinarith only [hw',hr.2,mul_nonneg (mul_nonneg H.width.le hM.le) hn]

def qpPrice (N : ℕ) (C : ℝ) := (N+1:ℝ)*3*(C+1)^2
def qpDue (N : ℕ) (C η r V U : ℝ) :=
  V * (16 * (qpPrice N C * (η^2*U + r^2*V + r)))
def qpRem (f : ℝ → Flow N) (z : Field N) (gz : Flow N) (p : ST N) (i : Fin (N+1)) :=
  kSlope (qpLayer f) (p,z p)*gz p i

include H J Q in
lemma QCandidate.paid (hr : 0 ≤ r) (hη : η ≤ δ) (hε : 0 < ε)
    (hz : ∀ p ∈ slab Ω 0 T, |z p| ≤ η)
    (hpay : qpDue N C η r ((cylinder Ω T).real univ)
      (∫ p, qpWeight g p^2 ∂cylinder Ω T) ≤ ε^2) (i : Fin (N+1)) :
    MemLp (qpRem f z gz · i) 2 (cylinder Ω T) ∧
        (∫ p in spaceTime Ω T, |qpRem f z gz p i|) ≤ ε := by
  let μ := cylinder Ω T
  let Y := spaceTime Ω T
  let R := qpRes C s d g b a f z
  have hc := H.positive
  have := finite_cylinder H.dom.2.2.1 T
  have hY : Y ⊆ slab Ω 0 T := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have he : ∀ᵐ p ∂μ, p ∈ Y := ae_restrict_mem (H.dom.1.prod isOpen_Ioo).measurableSet
  have hR : ∀ᵐ p ∂μ, ∀ j, |R p j| ≤
      (C+1)*(|z p| * |qpWeight g p| + |r| + W.indicator (fun _ => |A|) p) := by
    filter_upwards [he] with p hp j
    exact J.error H hp hr (z p) ((hz p (hY hp)).trans hη) j
  have hres := remainder_sq_estimate (R := R) (by positivity : 0 < C+1)
    H.weight J.meas (he.mono fun p hp => hz p (hY hp)) hR
  let M := qpPrice N C * (η^2*(∫ p, qpWeight g p^2 ∂μ) + r^2*μ.real univ + r)
  have hres' : (∫ p, ∑ j, R p j^2 ∂μ) ≤ M := by
    refine hres.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
    exact (J.mass (J.cover.trans H.subset)).2.1
  have hgrad := Q.system.fixed_gradient Q.bounds H.time.le le_rfl
  have hsingle := Finset.single_le_sum (f := fun j => ∫ p, gz p j^2 ∂μ)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
  have hgi : (∫ p, gz p i^2 ∂μ) ≤ 4*M := by
    change (1/2:ℝ) * (∑ j, ∫ p, gz p j^2 ∂μ) ≤ (1/2:ℝ)⁻¹ * (∫ p, ∑ j, R p j^2 ∂μ) at hgrad
    linarith only [hgrad,hres',hsingle]
  have hmov := J.move H
  have hsl (p) : |kSlope (qpLayer f) (p,z p)| ≤ 2 := by
    have hh : (1/2:ℝ) ≤ kSlope (qpLayer f) (p,z p) ∧
        kSlope (qpLayer f) (p,z p) ≤ 3/2 := hmov.bounds p (z p)
    exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hg := Q.system.levels.2.1 i
  have hw : MemLp (qpRem f z gz · i) 2 μ :=
    memL2_mul ((kSlope_cont hmov.reg).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk Q.system.levels.1.1)) (Eventually.of_forall hsl) hg
  refine ⟨hw,?_⟩
  have hi : (∫ p, |qpRem f z gz p i|^2 ∂μ) ≤ 16*M := by
    refine le_trans (b := ∫ p, 4 * gz p i^2 ∂μ) ?_ ?_
    · apply integral_mono hw.abs.integrable_sq (hg.integrable_sq.const_mul 4)
      intro p
      change |qpRem f z gz p i| ^ 2 ≤ 4 * gz p i^2
      rw [sq_abs,qpRem,mul_pow]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hsl p) 2
      rw [sq_abs] at hh
      exact mul_le_mul_of_nonneg_right (by linarith : kSlope (qpLayer f) (p,z p)^2 ≤ 4)
        (sq_nonneg _)
    rw [integral_const_mul]
    linarith only [hgi]
  have hV : volume Y < (⊤ : ℝ≥0∞) := (cylinder_bounded H.dom.2.2.1 T).measure_lt_top
  have hp : 0 < volume.real Y := ENNReal.toReal_pos
    ((H.dom.1.prod isOpen_Ioo).measure_pos volume (H.dom.2.1.prod (nonempty_Ioo.mpr H.time))).ne'
    hV.ne
  have hv : volume.real Y = μ.real univ := by simp [μ,cylinder,Y,Measure.real]
  have hs := sq_integral_le hV hp (hw.abs.integrable (by norm_num)) hw.abs.integrable_sq
  have hs' : (∫ p in Y, |qpRem f z gz p i|)^2 ≤ ε^2 := by
    rw [hv] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left hi measureReal_nonneg).trans hpay)
  exact (le_abs_self _).trans ((sq_le_sq.mp hs').trans_eq (abs_of_pos hε))
end CrossDiffusion.Parabolic.Compactness
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329 OMA.S_arxiv_2304_04329.Sobolev
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CrossDiffusion.Parabolic.Compactness
variable {N : ℕ} {Ω : Set (E (N+1))} {K L W : Set (ST N)}
  {T τ C δ ε η A r : ℝ} {s d u S z : Field N} {g b v G a gz : Flow N} {f : ℝ → Flow N}

def qpFinal (Ω : Set (E (N+1))) (T C ε : ℝ)
    (s d : Field N) (g b a : Flow N) (f : ℝ → Flow N) : Prop :=
  ∃ (z : Field N) (w : Flow N), ContinuousOn z (slab Ω 0 T) ∧
  (∀ y ∈ spaceTime Ω T, |z y| ≤ ε) ∧
  (∀ i, MemLp (w · i) 2 (cylinder Ω T) ∧ (∫ y in spaceTime Ω T, |w y i|) ≤ ε) ∧
  let u := fun y => s y + qpLayer f (y,z y)
  let v := fun y i => g y i + kGrad (qpLayer f) i (y,z y) + w y i
  InGraph Ω T u v ∧ qpP Ω T C s u (d+qpDiv a) v (b+bumpGrad (qpDiv a)) ∧
  ∃ τ : ℝ, 0 < τ ∧ (∀ y ∈ slab Ω 0 T, y.2 ≤ τ → u y = s y) ∧
  (∀ᵐ y ∂cylinder Ω τ, v y = g y)

variable (H : QBase Ω K T C δ s d g b) (J : QTrial K C δ s d g b a f A r W)
    (Q : QCandidate Ω L T τ C η s d g b a f S G z gz)
include H J Q in
lemma QCandidate.finish (ht : τ ∈ Ioo 0 T) (hr : 0 ≤ r)
    (hη : η < δ) (he : η < ε) (hε : 0 < ε)
    (hz : ∀ p ∈ slab Ω 0 T, |z p| ≤ η)
    (hpay : qpDue N C η r ((cylinder Ω T).real univ)
      (∫ p, qpWeight g p^2 ∂cylinder Ω T) ≤ ε^2) :
    qpFinal Ω T C ε s d g b a f := by
  let w := qpRem f z gz
  let v := fun y i => g y i + kGrad (qpLayer f) i (y,z y) + w y i
  have hG : G =ᵐ[cylinder Ω T] v := Q.gradient.mono (fun p hp => funext hp)
  refine ⟨z,w,Q.system.cont,fun y hy =>
    (hz y ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩).trans he.le,
    Q.paid H J hr hη.le hε hz hpay,?_⟩
  change InGraph Ω T (fun y => s y + qpLayer f (y,z y)) v ∧ _
  have hE : (fun y => s y + qpLayer f (y,z y)) = S := (funext Q.value).symm
  dsimp only
  rw [hE]
  refine ⟨Q.state.congr EventuallyEq.rfl (fun i => hG.mono fun p hp => congrFun hp i),
    Q.eqn.transport EventuallyEq.rfl hG,τ,ht.1,?_,?_⟩
  · intro y hy hyt
    exact (Q.value y).symm.trans (Q.early (show y ∈ slab Ω 0 τ from ⟨hy.1,hy.2.1,hyt⟩))
  filter_upwards [ae_mono (cylinder_le ht.2.le Ω) hG,Q.same] with p hp hp'
  exact hp.symm.trans hp'

lemma qp_pick_height (N : ℕ) (C V U : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧ η < ε ∧ qpDue N C η 0 V U < ε^2 := by
  have hc : Continuous (fun x : ℝ => qpDue N C x 0 V U) := by
    unfold qpDue
    fun_prop
  have hh : qpDue N C 0 0 V U < ε^2 := by
    simpa [qpDue] using (sq_pos_of_pos hε)
  have ht : Tendsto (fun x : ℝ => qpDue N C x 0 V U) (𝓝[>] 0) (𝓝 (qpDue N C 0 0 V U)) :=
    hc.continuousWithinAt
  have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hδ' : ∀ᶠ x : ℝ in 𝓝[>] 0, x < δ := Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hδ)
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, x < ε := Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hε)
  exact (h0.and (hδ'.and (he'.and (ht.eventually (gt_mem_nhds hh))))).exists

lemma qp_pick_threshold (N : ℕ) (C V U : ℝ) {β α : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hα : 0 < α)
    (hη : qpDue N C η 0 V U < ε^2) :
    ∃ r ∈ Ioc (0:ℝ) ε, r ≤ 1 ∧ qpBudget C r V ≤ β ∧
    16*qpBudget C r V ≤ α ∧ qpDue N C η r V U ≤ ε^2 := by
  have hc : Continuous (fun x : ℝ => qpDue N C η x V U) := by
    unfold qpDue
    fun_prop
  have hb : Continuous (fun x : ℝ => qpBudget C x V) := by
    unfold qpBudget
    fun_prop
  have ht : Tendsto (fun x : ℝ => qpDue N C η x V U) (𝓝[>] 0) (𝓝 (qpDue N C η 0 V U)) :=
    hc.continuousWithinAt
  have hx : Tendsto (fun x : ℝ => qpBudget C x V) (𝓝[>] 0) (𝓝 0) := by
    have h := (hb.continuousWithinAt : ContinuousWithinAt _ (Ioi (0:ℝ)) 0)
    simpa [ContinuousWithinAt,qpBudget] using h
  have hy := hx.const_mul 16
  rw [mul_zero] at hy
  have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, x < ε := Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hε)
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨r,hr,hr',h1',hi,hj,hk⟩ := (h0.and (he'.and (h1.and ((hx.eventually
    (gt_mem_nhds hβ)).and ((hy.eventually (gt_mem_nhds hα)).and (ht.eventually (gt_mem_nhds hη))))))).exists
  exact ⟨r,⟨hr,hr'.le⟩,h1'.le,hi.le,hj.le,hk.le⟩

include H in
theorem QBase.correct (hL : IsCompact L) (hsub : L ⊆ spaceTime Ω T)
    (ht : τ ∈ Ioo 0 T) (hk : ∀ y ∈ K, τ ≤ y.2)
    (hout : ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧ qpOutside Ω K L T C τ t r s d b)
    (hε : 0 < ε) : ∃ r ∈ Ioc (0:ℝ) ε, ∀ (a : Flow N) (f : ℝ → Flow N) A W,
      QTrial K C δ s d g b a f A r W → qpFinal Ω T C ε s d g b a f := by
  let V := (cylinder Ω T).real univ
  let U := ∫ p, qpWeight g p^2 ∂cylinder Ω T
  obtain ⟨M,hM,hW⟩ := H.wbound hL hsub
  obtain ⟨η,hη,hηδ,hηε,hη'⟩ := qp_pick_height N C V U H.width hε
  obtain ⟨β,hβ,hout'⟩ := hout (η/2) (half_pos hη)
  have hc := H.positive
  have hd := H.width
  have hκ : 0 < (1/2:ℝ) := by norm_num
  obtain ⟨α,hα,htube⟩ := tube_bound H.dom H.time hκ
    (by positivity : 0 < (C+1)*(δ*M+1)) hη hηδ
  obtain ⟨r,hr,hr1,h1,h2,h3⟩ := qp_pick_threshold N C V U hε hβ hα hη'
  refine ⟨r,hr,?_⟩
  intro a f A W J
  obtain ⟨S,G,z,gz,Q,hsmall⟩ := H.obtain_solution J ht hk hout' hr.1.le h1
  have hz : ∀ p ∈ slab Ω 0 T, |z p| ≤ η := by
    apply htube z (qpRes C s d g b a f z) Q.system.cont Q.system.zero Q.system.levels.1
      (hsmall.trans h2)
    intro t htime hb
    exact ⟨Q.system.fixed_energy (Q.bounds.restrict htime.2) htime.2,
      Q.high H J ⟨hr.1.le,hr1⟩ hM hW htime.2 hb⟩
  exact Q.finish H J ht hr.1.le hηδ hηε hε hz h3
end CrossDiffusion.Parabolic.Compactness
end


open CrossDiffusion.Parabolic.Compactness
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_arxiv_2304_04329_R1_H2_R1.H2 := by
  intro N Ω T C δ hΩ hT hδ X Y B F μ M D G s d g b hs hd hcs hcd hcg hr P he K hK hsK hExt ε hε
  have H : QBase Ω K T C δ s d g b := ⟨hΩ,hT,hδ,hs,hd,hcs,hcg,hr,he,hK,hsK⟩
  obtain ⟨L,hL,hsub,τ,ht,hk,hout⟩ := hExt
  obtain ⟨r,hr',hsol⟩ := H.correct hL hsub ht hk hout hε
  refine ⟨r,hr',?_⟩
  intro a f A W hw hm ha hs' ca cf hv h e c hder hq hinside
  exact hsol a f A W ⟨hw,hm,ha,hs',ca,cf,hv,hder,hq,hinside⟩
