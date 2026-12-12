import OMAReductions.R_arxiv_2304_04329_R1_H2_R1

/-
Positive-time estimates for scalar parabolic equations on Lipschitz domains.
The weak gradient is represented by approximation in the spatial graph.
Boundary estimates furnish continuous representatives and local integral
bounds. The interior estimates give the regularity of the gradient.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
namespace Parabolic
section Representation
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem represent_relation (R:H→ℝ→ Prop)
   (hz:R 0 0)
   (ha:∀ {x y:H} {a b:ℝ},R x a→ R y b→ R (x+y) (a+b))
   (hs:∀ (c:ℝ) {x:H} {a:ℝ},R x a→ R (c•x) (c*a))
   {C:ℝ} (hc:0≤ C)
   (hb:∀ {x:H} {a:ℝ},R x a → |a| ≤ C*‖x‖) :
   ∃ u:H,‖u‖ ≤ C∧∀ {x:H} {a:ℝ},R x a→⟪u,x⟫ = a:=by
 let S:Submodule ℝ H:={
   carrier:={x | ∃ a,R x a}
   zero_mem':=⟨0,hz⟩
   add_mem':=by
     rintro x y ⟨a,h⟩ ⟨b,h'⟩
     exact ⟨a+b,ha h h'⟩
   smul_mem':=by
     rintro c x ⟨a,h⟩
     exact ⟨c*a,hs c h⟩ }
 have unique {x:H} {a b:ℝ} (h:R x a) (h':R x b):a=b:=by
   have h₀:=hb (ha h (hs (-1) h'))
   apply sub_eq_zero.mp
   simpa [← sub_eq_add_neg] using h₀
 choose f hf using (show ∀ x:S,∃ a,R x a from fun x=>x.property)
 let l:S →ₗ[ℝ] ℝ:={
   toFun:=f
   map_add':=fun x y=>unique (hf (x+y)) (ha (hf x) (hf y))
   map_smul':=fun c x=>unique (hf (c•x)) (hs c (hf x)) }
 have bound (x:S):‖l x‖ ≤ C*‖x‖ := by
   rw [Real.norm_eq_abs]
   exact hb (hf x)
 let L:=l.mkContinuous C bound
 obtain ⟨g,hg,hn⟩:=exists_extension_norm_eq S L
 let u:=(InnerProductSpace.toDual ℝ H).symm g
 have hu:InnerProductSpace.toDual ℝ H u=g :=
   (InnerProductSpace.toDual ℝ H).apply_symm_apply g
 refine ⟨u, ?_, ?_⟩
 · rw [← (InnerProductSpace.toDual ℝ H).norm_map u,hu,hn]
   exact L.opNorm_le_bound hc bound
 · intro x a h
   let y:S:=⟨x,a,h⟩
   change InnerProductSpace.toDual ℝ H u y=a
   rw [hu,hg]
   exact unique (hf y) h
omit [CompleteSpace H] in
theorem estimate_data {δ W D e:ℝ} (hδ:0<δ) (hw:0≤ W)
   (hd:0≤ D) (he:0≤ e) {x y:H} {a:ℝ}
   (hx:‖x‖ ^ 2≤ W^2*e)
   (hxy:δ*e≤⟪x,y⟫) (ha:a^2≤ D*e) :
   |a| ≤ (W/δ*Real.sqrt D)*‖y‖ := by
 have hx':‖x‖ ≤ W*Real.sqrt e:=by
   apply le_of_sq_le_sq _ (by positivity)
   rwa [mul_pow,Real.sq_sqrt he]
 have ha' : |a| ≤ Real.sqrt D*Real.sqrt e:=by
   apply le_of_sq_le_sq _ (by positivity)
   rwa [sq_abs,mul_pow,Real.sq_sqrt he,Real.sq_sqrt hd]
 have he':Real.sqrt e≤ W/δ*‖y‖ := by
   rcases he.eq_or_lt with h | h
   · rw [← h,Real.sqrt_zero]
     positivity
   apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 h)
   apply le_of_mul_le_mul_left _ hδ
   calc
     _=δ*e:=by rw [Real.mul_self_sqrt he]
     _≤‖x‖ * ‖y‖ := hxy.trans (real_inner_le_norm x y)
     _≤ W*Real.sqrt e*‖y‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
     _=_:=by field_simp
 exact ha'.trans ((mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg D)).trans_eq (by ring))
theorem transposition {ι:Type*} (K:Submodule ℝ H) (Y:ι→ H) (l:ι→ℝ)
   (hz:∃ v,Y v=0∧l v=0)
   (ha:∀ v w,∃ t,Y t=Y v+Y w∧l t=l v+l w)
   (hs:∀ (c:ℝ) v,∃ t,Y t=c•Y v∧l t=c*l v)
   {δ W D:ℝ} (hδ:0<δ) (hw:0≤ W) (hd:0≤ D)
   (coercive:∀ t,∃ x∈ K,∃ e:ℝ,0≤ e∧‖x‖ ^ 2≤ W^2*e ∧
     δ*e≤⟪x,Y t⟫ ∧ l t^2≤ D*e) :
   ∃ u∈ K.topologicalClosure,‖u‖ ≤ W/δ*Real.sqrt D∧∀ t, ⟪u,Y t⟫ = l t:=by
 let R (y:H) (a:ℝ):=∃ t,∃ z∈ Kᗮ,y=Y t+z∧a=l t
 obtain ⟨v,hv,hv'⟩:=hz
 have hR (z:H) (h:z∈ Kᗮ):R z 0 :=
   ⟨v,z,h,by rw [hv,zero_add],hv'.symm⟩
 have hadd:∀ {x y:H} {a b:ℝ},R x a→ R y b→ R (x+y) (a+b):=by
   rintro _ _ _ _ ⟨s,z,hz,rfl,rfl⟩ ⟨t,w,hw,rfl,rfl⟩
   obtain ⟨p,hp,hp'⟩:=ha s t
   exact ⟨p,z+w,Kᗮ.add_mem hz hw,by rw [hp]; abel,hp'.symm⟩
 have hsmul:∀ (c:ℝ) {x:H} {a:ℝ},R x a→ R (c•x) (c*a):=by
   rintro c _ _ ⟨s,z,hz,rfl,rfl⟩
   obtain ⟨p,hp,hp'⟩:=hs c s
   exact ⟨p,c•z,Kᗮ.smul_mem c hz,by rw [hp,smul_add],hp'.symm⟩
 have bound:∀ {x:H} {a:ℝ},R x a → |a| ≤ W/δ*Real.sqrt D*‖x‖ := by
   rintro _ _ ⟨t,z,hz,rfl,rfl⟩
   obtain ⟨x,hx,e,he,he',hxy,hl⟩:=coercive t
   apply estimate_data hδ hw hd he he' _ hl
   rwa [inner_add_right,(K.mem_orthogonal z).mp hz x hx,add_zero]
 obtain ⟨u,hu,hh⟩:=represent_relation R (hR 0 Kᗮ.zero_mem)
   hadd hsmul (by positivity) bound
 refine ⟨u, ?_,hu,fun t=>hh ⟨t,0,Kᗮ.zero_mem,(add_zero _).symm,rfl⟩⟩
 rw [← K.orthogonal_orthogonal_eq_closure,Kᗮ.mem_orthogonal']
 exact fun z hz=>hh (hR z hz)
end Representation
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
def InGraph (Ω:Set (E (N+1))) (T:ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 MemLp u 2 (volume.restrict (spaceTime Ω T)) ∧
 (∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (spaceTime Ω T))) ∧
 ∃ φ:ℕ→ E (N+1)×ℝ→ℝ,(∀ j,ContDiff ℝ 1 (φ j)) ∧
   Tendsto (fun j=>∫ p in spaceTime Ω T,(φ j p-u p)^2) atTop (𝓝 0) ∧
   ∀ i,Tendsto (fun j=>∫ p in spaceTime Ω T,(partialX (φ j) p i-g p i)^2) atTop (𝓝 0)
def Neumann (Ω:Set (E (N+1))) (T:ℝ) (u₀:E (N+1)→ℝ)
   (u:E (N+1)×ℝ→ℝ) (F:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 ∀ φ:E (N+1)×ℝ→ℝ,ContDiff ℝ 1 φ→(∀ x∈Ω,φ (x,T)=0) →
   (∫ p in spaceTime Ω T,u p*partialT φ p) =
     (∫ p in spaceTime Ω T,∑ i,F p i*partialX φ p i)-(∫ x in Ω,u₀ x*φ (x,0))
section L2Calculus
variable {α:Type*} [MeasurableSpace α] {μ:Measure α} {f h:α→ℝ}
def asL2 (μ:Measure α) (f:α→ℝ):Lp ℝ 2 μ:=by
 classical
 exact if h:MemLp f 2 μ then h.toLp f else 0
lemma asL2_eq (hf:MemLp f 2 μ):asL2 μ f=hf.toLp f:=by
 simp [asL2,hf]
lemma asL2_coe (x:Lp ℝ 2 μ):asL2 μ x=x:=by
 rw [asL2_eq (Lp.memLp x),Lp.toLp_coeFn]
@[simp] lemma asL2_zero (μ:Measure α):asL2 μ 0=0:=by
 rw [asL2_eq (MemLp.zero:MemLp (0:α→ℝ) 2 μ),MemLp.toLp_zero]
lemma asL2_add (hf:MemLp f 2 μ) (hh:MemLp h 2 μ) :
   asL2 μ (f+h)=asL2 μ f+asL2 μ h:=by
 rw [asL2_eq (hf.add hh),asL2_eq hf,asL2_eq hh,MemLp.toLp_add]
lemma asL2_sub (hf:MemLp f 2 μ) (hh:MemLp h 2 μ) :
   asL2 μ (f-h)=asL2 μ f-asL2 μ h:=by
 rw [asL2_eq (hf.sub hh),asL2_eq hf,asL2_eq hh,MemLp.toLp_sub]
lemma asL2_smul (c:ℝ) (hf:MemLp f 2 μ):asL2 μ (c•f)=c•asL2 μ f:=by
 rw [asL2_eq (hf.const_smul c),asL2_eq hf,MemLp.toLp_const_smul]
lemma asL2_inner (hf:MemLp f 2 μ) (hh:MemLp h 2 μ) :
   ⟪asL2 μ f,asL2 μ h⟫ = ∫ x,f x*h x ∂μ:=by
 rw [asL2_eq hf,asL2_eq hh,L2.inner_def]
 apply integral_congr_ae
 filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with x hx hy
 rw [hx,hy,Real.inner_apply]
lemma asL2_norm_sq (hf:MemLp f 2 μ) :
   ‖asL2 μ f‖ ^ 2=∫ x,f x^2 ∂μ:=by
 rw [← real_inner_self_eq_norm_sq,asL2_inner hf hf]
 simp only [sq]
lemma asL2_tendsto_iff (F:ℕ→α→ℝ) (hF:∀ n,MemLp (F n) 2 μ)
   (hf:MemLp f 2 μ) :
   Tendsto (fun n=>asL2 μ (F n)) atTop (𝓝 (asL2 μ f)) ↔
     Tendsto (fun n=>∫ x,(F n x-f x)^2 ∂μ) atTop (𝓝 0):=by
 have eq (n:ℕ):(∫ x,(F n x-f x)^2 ∂μ) =
     ‖asL2 μ (F n)-asL2 μ f‖ ^ 2:=by
   rw [← asL2_sub (hF n) hf,asL2_norm_sq ((hF n).sub hf)]
   rfl
 simp_rw [eq]
 rw [tendsto_iff_norm_sub_tendsto_zero]
 constructor
 · intro h
   simpa using h.pow 2
 · intro h
   simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
lemma asL2_pair_limit {F:ℕ→α→ℝ} (hF:∀ n,MemLp (F n) 2 μ)
   (hf:MemLp f 2 μ) (hh:MemLp h 2 μ)
   (ht:Tendsto (fun n=>∫ x,(F n x-f x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun n=>∫ x,F n x*h x ∂μ) atTop (𝓝 (∫ x,f x*h x ∂μ)):=by
 have hl:=((asL2_tendsto_iff F hF hf).mpr ht).inner (𝕜:=ℝ)
   (tendsto_const_nhds (x:=asL2 μ h))
 simpa only [asL2_inner (hF _) hh,asL2_inner hf hh] using hl
lemma memL2_mul {b:α→ℝ} {C:ℝ} (hb:AEStronglyMeasurable b μ)
   (hb':∀ᵐ x ∂μ, |b x| ≤ C) (hf:MemLp f 2 μ) :
   MemLp (fun x=>b x*f x) 2 μ:=by
 refine hf.of_le_mul (hb.mul hf.aestronglyMeasurable) (c:=C) ?_
 filter_upwards [hb'] with x hx
 rw [norm_mul,Real.norm_eq_abs (b x)]
 exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
lemma contL2 [MetricSpace α] [ProperSpace α] [OpensMeasurableSpace α]
   [IsFiniteMeasureOnCompacts μ] {s:Set α} (hs:Bornology.IsBounded s) (hf:Continuous f) :
   MemLp f 2 (μ.restrict s):=by
 apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
 exact ((hf.pow 2).continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
   subset_closure
end L2Calculus
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
abbrev cylinder (Ω:Set (E (N+1))) (T:ℝ):Measure (E (N+1)×ℝ) :=
 volume.restrict (spaceTime Ω T)
lemma cylinder_bounded (hΩ:Bornology.IsBounded Ω) (T:ℝ) :
   Bornology.IsBounded (spaceTime Ω T):=hΩ.prod (Metric.isBounded_Ioo 0 T)
lemma memL2_cyl (hΩ:Bornology.IsBounded Ω) (hφ:Continuous φ) :
   MemLp φ 2 (cylinder Ω T):=contL2 (cylinder_bounded hΩ T) hφ
lemma continuous_partialT (hφ:ContDiff ℝ 1 φ):Continuous (partialT φ) :=
 (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma continuous_partialX (hφ:ContDiff ℝ 1 φ) (i:Fin (N+1)) :
   Continuous (fun p=>partialX φ p i) :=
 (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma memL2_dx (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ) (i:Fin (N+1)) :
   MemLp (fun p=>partialX φ p i) 2 (cylinder Ω T) :=
 memL2_cyl hΩ (continuous_partialX hφ i)
lemma memL2_trace (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ) (t:ℝ) :
   MemLp (fun x=>φ (x,t)) 2 (volume.restrict Ω) :=
 contL2 hΩ (hφ.continuous.comp (continuous_id.prodMk continuous_const))
lemma partialT_add (hφ:ContDiff ℝ 1 φ) (hψ:ContDiff ℝ 1 ψ)
   (p:E (N+1)×ℝ) :
   partialT (φ+ψ) p=partialT φ p+partialT ψ p:=by
 rw [partialT,fderiv_add (hφ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p)]
 rfl
lemma partialX_add (hφ:ContDiff ℝ 1 φ) (hψ:ContDiff ℝ 1 ψ)
   (p:E (N+1)×ℝ) (i:Fin (N+1)) :
   partialX (φ+ψ) p i=partialX φ p i+partialX ψ p i:=by
 rw [partialX,fderiv_add (hφ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p)]
 rfl
lemma partialX_smul (c:ℝ) (φ:E (N+1)×ℝ→ℝ)
   (p:E (N+1)×ℝ) (i:Fin (N+1)) :
   partialX (c•φ) p i=c*partialX φ p i:=by
 rw [partialX,fderiv_const_smul_field c]
 rfl
lemma partialT_smul (c:ℝ) (φ:E (N+1)×ℝ→ℝ) (p:E (N+1)×ℝ) :
   partialT (c•φ) p=c*partialT φ p:=by
 rw [partialT,fderiv_const_smul_field c]
 rfl
lemma smooth_spatial_ibp (hφ:ContDiff ℝ 1 φ)
   (hψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ)
   (hs:tsupport ψ⊆ spaceTime Ω T) (i:Fin (N+1)) :
   (∫ p in spaceTime Ω T,φ p*partialX ψ p i) =
     - ∫ p in spaceTime Ω T,partialX φ p i*ψ p:=by
 have hψ':HasCompactSupport (fun p=>partialX ψ p i) :=
   (hc.fderiv ℝ).comp_left (g:=fun f:E (N+1)×ℝ →L[ℝ] ℝ =>
     f (EuclideanSpace.single i 1,0)) rfl
 have hz (p) (hp:p∉ spaceTime Ω T):ψ p=0 :=
   not_ne_iff.mp (fun hn=>hp (hs (subset_tsupport ψ hn)))
 have hz' (p) (hp:p∉ spaceTime Ω T):partialX ψ p i=0:=by
   have h:fderiv ℝ ψ p=0:=not_ne_iff.mp
     (fun hn=>hp (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
   rw [partialX,h]
   rfl
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero
       (f:=fun p=>φ p*partialX ψ p i) (fun p hp=>by rw [hz' p hp,mul_zero]),
     setIntegral_eq_integral_of_forall_compl_eq_zero
       (f:=fun p=>partialX φ p i*ψ p) (fun p hp=>by rw [hz p hp,mul_zero])]
 have hH:(volume:Measure (E (N+1)×ℝ)).IsAddHaarMeasure:=by
   change ((volume:Measure (E (N+1))).prod (volume:Measure ℝ)).IsAddHaarMeasure
   infer_instance
 exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
   (v:=(EuclideanSpace.single i 1,0)) (f:=φ) (g:=ψ)
   (((continuous_partialX hφ i).mul hψ.continuous).integrable_of_hasCompactSupport
     (hc.mul_left (f:=fun p=>partialX φ p i)))
   ((hφ.continuous.mul (continuous_partialX hψ i)).integrable_of_hasCompactSupport
     (hψ'.mul_left (f:=φ)))
   ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f:=φ)))
   (fun p _=>hφ.differentiable one_ne_zero p) (fun p _=>hψ.differentiable one_ne_zero p)
theorem InGraph.weak (h:InGraph Ω T u g) (hΩ:Bornology.IsBounded Ω) :
   HasWeakSpatialGrad Ω T u g:=by
 obtain ⟨hu,hg,f,hf,hf',hdf⟩:=h
 have:IsFiniteMeasure (volume.restrict (spaceTime Ω T)) :=
   isFiniteMeasure_restrict.mpr (cylinder_bounded hΩ T).measure_lt_top.ne
 refine ⟨hu.integrable (by norm_num),fun i=>(hg i).integrable (by norm_num), ?_⟩
 intro i ψ hψ hc hs
 have hl:=asL2_pair_limit (F:=f)
   (fun n=>memL2_cyl hΩ (hf n).continuous) hu (memL2_dx hΩ hψ i) hf'
 have hr:=asL2_pair_limit (F:=fun n p=>partialX (f n) p i)
   (fun n=>memL2_dx hΩ (hf n) i) (hg i) (memL2_cyl hΩ hψ.continuous) (hdf i)
 exact tendsto_nhds_unique hl
   (hr.neg.congr ( fun n=>(smooth_spatial_ibp (hf n) hψ hc hs i).symm))
section Jets
variable {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
   {μ:Measure α} {ν:Measure β} {n:ℕ}
   {f f':α→ℝ} {v v':β→ Fin n→ℝ}
abbrev JetSpace (μ:Measure α) (ν:Measure β) (n:ℕ) :=
 WithLp 2 (Lp ℝ 2 μ×PiLp 2 (fun _:Fin n=>Lp ℝ 2 ν))
def jet (μ:Measure α) (ν:Measure β) (f:α→ℝ) (v:β→ Fin n→ℝ) :
   JetSpace μ ν n :=
 WithLp.toLp 2 (asL2 μ f,WithLp.toLp 2 (fun i=>asL2 ν (fun x=>v x i)))
lemma jet_ext {X Y:JetSpace μ ν n} (h:X.fst=Y.fst) (h':∀ i,X.snd i=Y.snd i) :
   X=Y:=(WithLp.ofLp_injective 2) (Prod.ext h (PiLp.ext h'))
lemma jet_rep (X:JetSpace μ ν n) :
   jet μ ν X.fst (fun x i=>X.snd i x)=X :=
 jet_ext (asL2_coe _) (fun _=>asL2_coe _)
lemma jet_zero (μ:Measure α) (ν:Measure β) :
   jet (n:=n) μ ν 0 0=0:=jet_ext (asL2_zero μ) (fun _=>asL2_zero ν)
lemma jet_add (hf:MemLp f 2 μ) (hf':MemLp f' 2 μ)
   (hv:∀ i,MemLp (fun x=>v x i) 2 ν) (hv':∀ i,MemLp (fun x=>v' x i) 2 ν) :
   jet μ ν (f+f') (v+v')=jet μ ν f v+jet μ ν f' v' :=
 jet_ext (asL2_add hf hf') (fun i=>asL2_add (hv i) (hv' i))
lemma jet_smul (c:ℝ) (hf:MemLp f 2 μ) (hv:∀ i,MemLp (fun x=>v x i) 2 ν) :
   jet μ ν (c•f) (c•v)=c•jet μ ν f v :=
 jet_ext (asL2_smul c hf) (fun i=>asL2_smul c (hv i))
lemma jet_inner (hf:MemLp f 2 μ) (hf':MemLp f' 2 μ)
   (hv:∀ i,MemLp (fun x=>v x i) 2 ν) (hv':∀ i,MemLp (fun x=>v' x i) 2 ν) :
   ⟪jet μ ν f v,jet μ ν f' v'⟫ =
     (∫ x,f x*f' x ∂μ) + ∑ i,∫ x,v x i*v' x i ∂ν:=by
 rw [WithLp.prod_inner_apply,PiLp.inner_apply]
 exact congrArg₂ (· + ·) (asL2_inner hf hf')
   (Finset.sum_congr rfl fun i _=>asL2_inner (hv i) (hv' i))
lemma jet_norm_sq (hf:MemLp f 2 μ) (hv:∀ i,MemLp (fun x=>v x i) 2 ν) :
   ‖jet μ ν f v‖ ^ 2=(∫ x,f x^2 ∂μ) + ∑ i,∫ x,v x i^2 ∂ν:=by
 rw [← real_inner_self_eq_norm_sq,jet_inner hf hf hv hv]
 simp only [sq]
lemma jet_limit {F:ℕ→α→ℝ} {V:ℕ→β→ Fin n→ℝ}
   (hF:∀ j,MemLp (F j) 2 μ) (hV:∀ j i,MemLp (fun x=>V j x i) 2 ν)
   (hf:MemLp f 2 μ) (hv:∀ i,MemLp (fun x=>v x i) 2 ν)
   (hl:Tendsto (fun j=>jet μ ν (F j) (V j)) atTop (𝓝 (jet μ ν f v))) :
   Tendsto (fun j=>∫ x,(F j x-f x)^2 ∂μ) atTop (𝓝 0) ∧
   ∀ i,Tendsto (fun j=>∫ x,(V j x i-v x i)^2 ∂ν) atTop (𝓝 0):=by
 constructor
 · apply (asL2_tendsto_iff F hF hf).mp
   exact ((WithLp.continuous_fst 2 _ _).tendsto _).comp hl
 intro i
 apply (asL2_tendsto_iff _ (fun j=>hV j i) (hv i)).mp
 exact (((PiLp.continuous_apply 2 _ i).comp
   (WithLp.continuous_snd 2 _ _)).tendsto _).comp hl
end Jets
abbrev TrialSpace (Ω:Set (E (N+1))) (T:ℝ) :=
 JetSpace (cylinder Ω T) (cylinder Ω T) (N+1)
def smoothJet (Ω:Set (E (N+1))) (T:ℝ) (φ:E (N+1)×ℝ→ℝ) :
   TrialSpace Ω T:=jet (cylinder Ω T) (cylinder Ω T) φ (partialX φ)
lemma partialX_zero:partialX (N:=N) 0=0:=by
 funext p i
 simp [partialX]
lemma partialT_zero:partialT (N:=N) 0=0:=by
 funext p
 simp [partialT]
def smoothGraph (hΩ:Bornology.IsBounded Ω) (T:ℝ):Submodule ℝ (TrialSpace Ω T) where
 carrier:={X | ∃ φ,ContDiff ℝ 1 φ∧smoothJet Ω T φ=X}
 zero_mem':=by
   refine ⟨0,contDiff_const, ?_⟩
   rw [smoothJet,partialX_zero,jet_zero]
 add_mem':=by
   rintro _ _ ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
   refine ⟨φ+ψ,hφ.add hψ, ?_⟩
   have he:partialX (φ+ψ)=partialX φ+partialX ψ :=
     funext fun p=>funext fun i=>partialX_add hφ hψ p i
   unfold smoothJet
   rw [he]
   exact jet_add (memL2_cyl hΩ hφ.continuous) (memL2_cyl hΩ hψ.continuous)
     (memL2_dx hΩ hφ) (memL2_dx hΩ hψ)
 smul_mem':=by
   rintro c _ ⟨φ,hφ,rfl⟩
   refine ⟨c•φ,contDiff_const.smul hφ, ?_⟩
   have he:partialX (c•φ)=c•partialX φ :=
     funext fun p=>funext fun i=>partialX_smul c φ p i
   unfold smoothJet
   rw [he]
   exact jet_smul c (memL2_cyl hΩ hφ.continuous) (memL2_dx hΩ hφ)
theorem graph_of_closure (hΩ:Bornology.IsBounded Ω) {X:TrialSpace Ω T}
   (h:X∈(smoothGraph hΩ T).topologicalClosure) :
   InGraph Ω T X.fst (fun p i=>X.snd i p):=by
 obtain ⟨F,hF,hl⟩:=mem_closure_iff_seq_limit.mp
   (show X∈ closure (smoothGraph hΩ T:Set (TrialSpace Ω T)) from h)
 choose φ hφ he using (show ∀ j,∃ φ,ContDiff ℝ 1 φ∧smoothJet Ω T φ=F j from hF)
 refine ⟨Lp.memLp _,fun i=>Lp.memLp _,φ,hφ, ?_⟩
 apply jet_limit (F:=φ) (V:=fun j=>partialX (φ j))
   (fun j=>memL2_cyl hΩ (hφ j).continuous) (fun j=>memL2_dx hΩ (hφ j))
   (Lp.memLp X.fst) (fun i=>Lp.memLp (X.snd i))
 rw [jet_rep X]
 exact hl.congr (fun j=>(he j).symm)
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
structure Elliptic {α:Type*} [MeasurableSpace α] (μ:Measure α) (A:α→ℝ)
   (κ Λ:ℝ):Prop where
 measurable:AEStronglyMeasurable A μ
 positive:0<κ
 bounds:∀ᵐ p ∂μ,κ≤ A p∧A p≤Λ
variable {κ Λ:ℝ}
lemma Elliptic.mul {α:Type*} [MeasurableSpace α] {μ:Measure α} {a f:α→ℝ}
   (ha:Elliptic μ a κ Λ) (hf:MemLp f 2 μ) :
   MemLp (fun x=>a x*f x) 2 μ:=by
 apply memL2_mul ha.measurable (C:=Λ) _ hf
 filter_upwards [ha.bounds] with p h
 rw [abs_of_nonneg (ha.positive.le.trans h.1)]
 exact h.2
lemma time_derivative (hφ:ContDiff ℝ 1 φ) (x:E (N+1)) (t:ℝ) :
   HasDerivAt (fun s=>φ (x,s)) (partialT φ (x,t)) t :=
 (hφ.differentiable one_ne_zero (x,t)).hasFDerivAt.comp_hasDerivAt t
   ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
def weight (p:E (N+1)×ℝ):ℝ:=1+p.2
lemma weight_smooth:ContDiff ℝ 1 (weight (N:=N)):=contDiff_const.add contDiff_snd
lemma weight_bounds (hm:MeasurableSet Ω) :
   ∀ᵐ p ∂cylinder Ω T,1≤ weight p∧weight p≤1+T:=by
 filter_upwards [ae_restrict_mem (hm.prod measurableSet_Ioo)] with p hp
 exact ⟨le_add_of_nonneg_right hp.2.1.le,add_le_add_right hp.2.2.le _⟩
lemma partialX_weight (hφ:ContDiff ℝ 1 φ) (p:E (N+1)×ℝ) (i:Fin (N+1)) :
   partialX (fun z=>weight z*φ z) p i=weight p*partialX φ p i:=by
 have hw:fderiv ℝ weight p=ContinuousLinearMap.snd ℝ (E (N+1)) ℝ :=
   (hasFDerivAt_snd.const_add (1:ℝ)).fderiv
 rw [partialX,fderiv_fun_mul (weight_smooth.differentiable one_ne_zero p)
   (hφ.differentiable one_ne_zero p),hw]
 simp [partialX]
lemma temporal_ftc (hΩ:Bornology.IsBounded Ω) (hT:0< T)
   {f:E (N+1)×ℝ→ℝ} (hf:Continuous f)
   (hd:∀ (x:E (N+1)) (t:ℝ),HasDerivAt (fun s=>φ (x,s)) (f (x,t)) t) :
   (∫ p in spaceTime Ω T,f p)=∫ x in Ω,φ (x,T)-φ (x,0):=by
 have hi:IntegrableOn f (spaceTime Ω T) volume :=
   ((hf.continuousOn.integrableOn_compact
     (cylinder_bounded hΩ T).isCompact_closure).mono_set subset_closure)
 refine (setIntegral_prod f (μ:=volume) (ν:=volume) (s:=Ω) (t:=Ioo 0 T) hi).trans ?_
 apply integral_congr_ae
 filter_upwards with x
 have ht:Continuous (fun t=>f (x,t)) :=
   hf.comp (continuous_const.prodMk continuous_id)
 rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
 exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd x t)
   (ht.intervalIntegrable 0 T)
lemma weighted_time (hΩ:Bornology.IsBounded Ω) (hm:MeasurableSet Ω)
   (hT:0< T) (hφ:ContDiff ℝ 1 φ) (hf:∀ x∈Ω,φ (x,T)=0) :
   (∫ p in spaceTime Ω T,weight p*φ p*(-partialT φ p)) =
     ((∫ p in spaceTime Ω T,φ p^2)+(∫ x in Ω,φ (x,0)^2))/2:=by
 let f (p:E (N+1)×ℝ):=φ p^2-2*(weight p*φ p*(-partialT φ p))
 have hc:Continuous f:=(hφ.continuous.pow 2).sub
   (continuous_const.mul ((weight_smooth.continuous.mul hφ.continuous).mul
     (continuous_partialT hφ).neg))
 have hd (x:E (N+1)) (t:ℝ):HasDerivAt
     (fun s=>weight (x,s)*φ (x,s)^2) (f (x,t)) t:=by
   convert (((hasDerivAt_id' t).const_add (1:ℝ)).fun_mul ((time_derivative hφ x t).fun_pow 2))
     using 1 <;> first | rfl | (simp [f,weight]; ring)
 have he:=temporal_ftc (φ:=fun p=>weight p*φ p^2) hΩ hT hc hd
 have hr:(∫ x in Ω,weight (x,T)*φ (x,T)^2-weight (x,0)*φ (x,0)^2) =
     -(∫ x in Ω,φ (x,0)^2):=by
   rw [← integral_neg]
   exact setIntegral_congr_fun hm (fun x hx=>by simp [hf x hx,weight])
 have hi:Integrable (fun p=>φ p^2) (cylinder Ω T) :=
   (memL2_cyl hΩ hφ.continuous).integrable_sq
 have hj:Integrable (fun p=>weight p*φ p*(-partialT φ p)) (cylinder Ω T) :=
   (memL2_cyl hΩ (weight_smooth.continuous.mul hφ.continuous)).integrable_mul
     (memL2_cyl hΩ (continuous_partialT hφ).neg)
 unfold f at he
 rw [hr,integral_sub hi (hj.const_mul 2),integral_const_mul] at he
 linarith
lemma weight_mul_l2 (hm:MeasurableSet Ω) (hf:MemLp φ 2 (cylinder Ω T)) :
   MemLp (fun p=>weight p*φ p) 2 (cylinder Ω T) :=
 Elliptic.mul (κ:=1) (Λ:=1+T)
   ⟨weight_smooth.continuous.aestronglyMeasurable,one_pos,weight_bounds hm⟩ hf
lemma weight_upper (hm:MeasurableSet Ω) (hf:MemLp φ 2 (cylinder Ω T)) :
   (∫ p in spaceTime Ω T,(weight p*φ p)^2) ≤
     (1+T)^2*(∫ p in spaceTime Ω T,φ p^2):=by
 rw [← integral_const_mul]
 apply integral_mono_ae (weight_mul_l2 hm hf).integrable_sq (hf.integrable_sq.const_mul _)
 filter_upwards [weight_bounds (T:=T) hm] with p hp
 rw [mul_pow]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hp.1) hp.2 2)
   (sq_nonneg _)
lemma weight_lower (hm:MeasurableSet Ω) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hf:MemLp φ 2 (cylinder Ω T)) :
   κ*(∫ p in spaceTime Ω T,φ p^2) ≤
     ∫ p in spaceTime Ω T,weight p*φ p*(A p*φ p):=by
 rw [← integral_const_mul]
 apply integral_mono_ae (hf.integrable_sq.const_mul _)
   ((weight_mul_l2 hm hf).integrable_mul (ha.mul hf))
 filter_upwards [weight_bounds (T:=T) hm,ha.bounds] with p hp hA
 change κ*φ p^2≤ weight p*φ p*(A p*φ p)
 calc
   _≤ weight p*A p*φ p^2:=mul_le_mul_of_nonneg_right
     (hA.1.trans (le_mul_of_one_le_left (ha.positive.le.trans hA.1) hp.1)) (sq_nonneg _)
   _=_:=by ring
abbrev DataSpace (Ω:Set (E (N+1))) (T:ℝ) :=
 JetSpace (volume.restrict Ω) (cylinder Ω T) (N+1)
def adjointJet (Ω:Set (E (N+1))) (T:ℝ) (A φ:E (N+1)×ℝ→ℝ) :
   TrialSpace Ω T :=
 jet (cylinder Ω T) (cylinder Ω T) (fun p => -partialT φ p)
   (fun p i=>A p*partialX φ p i)
def traceJet (Ω:Set (E (N+1))) (T:ℝ) (φ:E (N+1)×ℝ→ℝ) :
   DataSpace Ω T :=
 jet (volume.restrict Ω) (cylinder Ω T) (fun x=>φ (x,0)) (partialX φ)
def weightedJet (Ω:Set (E (N+1))) (T:ℝ) (φ:E (N+1)×ℝ→ℝ) :
   TrialSpace Ω T :=
 jet (cylinder Ω T) (cylinder Ω T) (fun p=>weight p*φ p)
   (fun p i=>weight p*partialX φ p i)
def testEnergy (Ω:Set (E (N+1))) (T:ℝ) (φ:E (N+1)×ℝ→ℝ):ℝ :=
 (∫ p in spaceTime Ω T,φ p^2)+‖traceJet Ω T φ‖ ^ 2
lemma traceJet_sq (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ) (T:ℝ) :
   ‖traceJet Ω T φ‖ ^ 2 =
     (∫ x in Ω,φ (x,0)^2) + ∑ i,∫ p in spaceTime Ω T,partialX φ p i^2 :=
 jet_norm_sq (memL2_trace hΩ hφ 0) (memL2_dx hΩ hφ)
lemma weightedJet_mem (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ) (T:ℝ) :
   weightedJet Ω T φ∈ smoothGraph hΩ T:=by
 refine ⟨fun p=>weight p*φ p,weight_smooth.mul hφ, ?_⟩
 have he:partialX (fun p=>weight p*φ p) =
     (fun p i=>weight p*partialX φ p i) :=
   funext fun p=>funext fun i=>partialX_weight hφ p i
 rw [smoothJet,he]
 rfl
lemma weightedJet_norm (hΩ:Bornology.IsBounded Ω) (hm:MeasurableSet Ω)
   (hφ:ContDiff ℝ 1 φ) (T:ℝ) :
   ‖weightedJet Ω T φ‖ ^ 2≤(1+T)^2*testEnergy Ω T φ:=by
 have h0:=memL2_cyl (T:=T) hΩ hφ.continuous
 have hx:=memL2_dx (T:=T) hΩ hφ
 rw [weightedJet,jet_norm_sq (weight_mul_l2 hm h0) (fun i=>weight_mul_l2 hm (hx i)),
   testEnergy,traceJet_sq hΩ hφ,mul_add,mul_add,Finset.mul_sum]
 apply add_le_add (weight_upper hm h0)
 apply le_add_of_nonneg_of_le
 · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
 exact Finset.sum_le_sum fun i _=>weight_upper hm (hx i)
lemma weightedJet_coercive (hΩ:Bornology.IsBounded Ω) (hm:MeasurableSet Ω)
   (hT:0< T) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hφ:ContDiff ℝ 1 φ) (hf:∀ x∈Ω,φ (x,T)=0) :
   min (1/2) κ*testEnergy Ω T φ≤⟪weightedJet Ω T φ,adjointJet Ω T A φ⟫ := by
 have h0:=memL2_cyl (T:=T) hΩ hφ.continuous
 have ht:MemLp (fun p => -partialT φ p) 2 (cylinder Ω T) :=
   memL2_cyl hΩ (continuous_partialT hφ).neg
 have hx:=memL2_dx (T:=T) hΩ hφ
 rw [weightedJet,adjointJet,jet_inner (weight_mul_l2 hm h0) ht
   (fun i=>weight_mul_l2 hm (hx i)) (fun i=>ha.mul (hx i)),
   testEnergy,traceJet_sq hΩ hφ, ← add_assoc,mul_add,Finset.mul_sum]
 apply add_le_add
 · rw [weighted_time hΩ hm hT hφ hf]
   exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
     (add_nonneg (integral_nonneg fun _=>sq_nonneg _)
       (integral_nonneg fun _=>sq_nonneg _))).trans_eq (by ring)
 exact Finset.sum_le_sum fun i _=>(mul_le_mul_of_nonneg_right (min_le_right _ _)
   (integral_nonneg fun _=>sq_nonneg _)).trans (weight_lower hm ha (hx i))
lemma traceJet_zero (Ω:Set (E (N+1))) (T:ℝ):traceJet Ω T 0=0:=by
 rw [traceJet,partialX_zero]
 exact jet_zero _ _
lemma adjointJet_zero (Ω:Set (E (N+1))) (T:ℝ) (A:E (N+1)×ℝ→ℝ) :
   adjointJet Ω T A 0=0:=by
 simp only [adjointJet,partialT_zero,partialX_zero,Pi.zero_apply,neg_zero,mul_zero]
 exact jet_zero _ _
lemma traceJet_add (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ)
   (hψ:ContDiff ℝ 1 ψ) (T:ℝ) :
   traceJet Ω T (φ+ψ)=traceJet Ω T φ+traceJet Ω T ψ:=by
 have he:partialX (φ+ψ)=partialX φ+partialX ψ :=
   funext fun p=>funext fun i=>partialX_add hφ hψ p i
 unfold traceJet
 rw [he]
 exact jet_add (memL2_trace hΩ hφ 0) (memL2_trace hΩ hψ 0)
   (memL2_dx hΩ hφ) (memL2_dx hΩ hψ)
lemma traceJet_smul (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ) (c T:ℝ) :
   traceJet Ω T (c•φ)=c•traceJet Ω T φ:=by
 have he:partialX (c•φ)=c•partialX φ :=
   funext fun p=>funext fun i=>partialX_smul c φ p i
 unfold traceJet
 rw [he]
 exact jet_smul c (memL2_trace hΩ hφ 0) (memL2_dx hΩ hφ)
lemma adjointJet_add (hΩ:Bornology.IsBounded Ω) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hφ:ContDiff ℝ 1 φ) (hψ:ContDiff ℝ 1 ψ) :
   adjointJet Ω T A (φ+ψ)=adjointJet Ω T A φ+adjointJet Ω T A ψ:=by
 have ht:(fun p => -partialT (φ+ψ) p)=(-partialT φ)+(-partialT ψ):=by
   funext p
   simp [partialT_add hφ hψ,add_comm]
 have hx:(fun p i=>A p*partialX (φ+ψ) p i) =
     (fun p i=>A p*partialX φ p i)+(fun p i=>A p*partialX ψ p i):=by
   funext p i
   simp [partialX_add hφ hψ,mul_add]
 unfold adjointJet
 rw [ht,hx]
 exact jet_add (memL2_cyl hΩ (continuous_partialT hφ).neg)
   (memL2_cyl hΩ (continuous_partialT hψ).neg)
   (fun i=>ha.mul (memL2_dx hΩ hφ i)) (fun i=>ha.mul (memL2_dx hΩ hψ i))
lemma adjointJet_smul (hΩ:Bornology.IsBounded Ω) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hφ:ContDiff ℝ 1 φ) (c:ℝ) :
   adjointJet Ω T A (c•φ)=c•adjointJet Ω T A φ:=by
 have ht:(fun p => -partialT (c•φ) p)=c•(-partialT φ):=by
   funext p
   simp [partialT_smul]
 have hx:(fun p i=>A p*partialX (c•φ) p i) =
     c•(fun p i=>A p*partialX φ p i):=by
   funext p i
   simp [partialX_smul,mul_left_comm]
 unfold adjointJet
 rw [ht,hx]
 exact jet_smul c (memL2_cyl hΩ (continuous_partialT hφ).neg)
   (fun i=>ha.mul (memL2_dx hΩ hφ i))
lemma data_bound (D:DataSpace Ω T) (φ:E (N+1)×ℝ→ℝ) :
   ⟪D,traceJet Ω T φ⟫ ^ 2≤‖D‖ ^ 2*testEnergy Ω T φ:=by
 calc
   _≤(‖D‖ * ‖traceJet Ω T φ‖)^2:=by
     rw [← sq_abs]
     exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
   _≤_:=by
     rw [mul_pow,testEnergy]
     exact mul_le_mul_of_nonneg_left
       (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)) (sq_nonneg _)
theorem exists_jet (hΩ:Bornology.IsBounded Ω) (hm:MeasurableSet Ω)
   (hT:0< T) (ha:Elliptic (cylinder Ω T) A κ Λ) (D:DataSpace Ω T) :
   ∃ X∈(smoothGraph hΩ T).topologicalClosure,‖X‖ ≤ (1+T)/min (1/2) κ*‖D‖ ∧
     ∀ φ,ContDiff ℝ 1 φ→(∀ x∈Ω,φ (x,T)=0) →
       ⟪X,adjointJet Ω T A φ⟫ = ⟪D,traceJet Ω T φ⟫ := by
 let Test:={φ:E (N+1)×ℝ→ℝ // ContDiff ℝ 1 φ∧∀ x∈Ω,φ (x,T)=0}
 let Y (t:Test):=adjointJet Ω T A t.val
 let l (t:Test):=⟪D,traceJet Ω T t.val⟫
 have hz:∃ t,Y t=0∧l t=0:=by
   refine ⟨⟨0,contDiff_const,fun x _=>rfl⟩,adjointJet_zero _ _ _, ?_⟩
   exact (congrArg (inner ℝ D) (traceJet_zero Ω T)).trans (inner_zero_right _)
 have hadd:∀ s t,∃ r,Y r=Y s+Y t∧l r=l s+l t:=by
   rintro ⟨φ,hφ,hφf⟩ ⟨ψ,hψ,hψf⟩
   refine ⟨⟨φ+ψ,hφ.add hψ,fun x hx=>by simp [hφf x hx,hψf x hx]⟩,
     adjointJet_add hΩ ha hφ hψ, ?_⟩
   exact (congrArg (inner ℝ D) (traceJet_add hΩ hφ hψ T)).trans (inner_add_right _ _ _)
 have hsmul:∀ (c:ℝ) s,∃ r,Y r=c•Y s∧l r=c*l s:=by
   rintro c ⟨φ,hφ,hφf⟩
   refine ⟨⟨c•φ,contDiff_const.smul hφ,fun x hx=>by simp [hφf x hx]⟩,
     adjointJet_smul hΩ ha hφ c, ?_⟩
   exact (congrArg (inner ℝ D) (traceJet_smul hΩ hφ c T)).trans (inner_smul_right _ _ _)
 have hk:0< min (1/2) κ:=lt_min (by norm_num) ha.positive
 obtain ⟨X,hX,hb,hh⟩:=transposition (smoothGraph hΩ T) Y l hz hadd hsmul
   hk (show 0≤1+T by positivity) (sq_nonneg ‖D‖) (by
     rintro ⟨φ,hφ,hφf⟩
     exact ⟨weightedJet Ω T φ,weightedJet_mem hΩ hφ T,testEnergy Ω T φ,
       add_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _),
       weightedJet_norm hΩ hm hφ T,weightedJet_coercive hΩ hm hT ha hφ hφf,
       data_bound D φ⟩)
 rw [Real.sqrt_sq (norm_nonneg D)] at hb
 exact ⟨X,hX,hb,fun φ hφ hφf=>hh ⟨φ,hφ,hφf⟩⟩
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {κ Λ:ℝ}
def flux (A:E (N+1)×ℝ→ℝ) (g G:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (p:E (N+1)×ℝ) (i:Fin (N+1)):=A p*g p i+G p i
lemma flux_l2 (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T)) (i:Fin (N+1)) :
   MemLp (fun p=>flux A g G p i) 2 (cylinder Ω T) :=
 (ha.mul (hg i)).add (hG i)
lemma flux_pair (hΩ:Bornology.IsBounded Ω) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T)) (hφ:ContDiff ℝ 1 φ) :
   (∫ p in spaceTime Ω T,∑ i,flux A g G p i*partialX φ p i) =
     (∑ i,∫ p in spaceTime Ω T,g p i*(A p*partialX φ p i)) +
     (∑ i,∫ p in spaceTime Ω T,G p i*partialX φ p i):=by
 have hi (i:Fin (N+1)):Integrable
     (fun p=>flux A g G p i*partialX φ p i) (cylinder Ω T) :=
   (flux_l2 ha hg hG i).integrable_mul (memL2_dx hΩ hφ i)
 rw [integral_finsetSum _ (fun i _=>hi i), ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 have hd:=memL2_dx (T:=T) hΩ hφ i
 have h1:Integrable (fun p=>g p i*(A p*partialX φ p i)) (cylinder Ω T) :=
   (hg i).integrable_mul (ha.mul hd)
 have h2:Integrable (fun p=>G p i*partialX φ p i) (cylinder Ω T) :=
   (hG i).integrable_mul hd
 rw [← integral_add h1 h2]
 apply integral_congr_ae
 filter_upwards with p
 unfold flux
 ring
lemma neumann_of_jet (hΩ:Bornology.IsBounded Ω) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hu₀:MemLp u₀ 2 (volume.restrict Ω))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T))
   (hu:MemLp u 2 (cylinder Ω T)) (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T))
   (h:∀ φ,ContDiff ℝ 1 φ→(∀ x∈Ω,φ (x,T)=0) →
     ⟪jet (cylinder Ω T) (cylinder Ω T) u g,adjointJet Ω T A φ⟫ =
     ⟪jet (volume.restrict Ω) (cylinder Ω T) u₀ (-G),traceJet Ω T φ⟫) :
   Neumann Ω T u₀ u (flux A g G):=by
 intro φ hφ hf
 have ht:MemLp (fun p => -partialT φ p) 2 (cylinder Ω T) :=
   memL2_cyl hΩ (continuous_partialT hφ).neg
 have hneg:∀ i,MemLp (fun p=>(-G) p i) 2 (cylinder Ω T):=fun i=>(hG i).neg
 have he:=h φ hφ hf
 rw [adjointJet,traceJet,jet_inner hu ht hg (fun i=>ha.mul (memL2_dx hΩ hφ i)),
   jet_inner hu₀ (memL2_trace hΩ hφ 0) hneg (memL2_dx hΩ hφ)] at he
 simp only [Pi.neg_apply,neg_mul,mul_neg,integral_neg,Finset.sum_neg_distrib] at he
 rw [flux_pair hΩ ha hg hG hφ]
 unfold cylinder at he
 linarith
theorem exists_neumann (hΩ:Bornology.IsBounded Ω) (hm:MeasurableSet Ω)
   (hT:0< T) (ha:Elliptic (cylinder Ω T) A κ Λ)
   (hu₀:MemLp u₀ 2 (volume.restrict Ω))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T)) :
   ∃ u g,InGraph Ω T u g∧HasWeakSpatialGrad Ω T u g ∧
     (∀ i,MemLp (fun p=>flux A g G p i) 2 (cylinder Ω T)) ∧
     Neumann Ω T u₀ u (flux A g G) ∧
     (∫ p in spaceTime Ω T,u p^2)+(∑ i,∫ p in spaceTime Ω T,g p i^2) ≤
       ((1+T)/min (1/2) κ)^2 *
         ((∫ x in Ω,u₀ x^2)+(∑ i,∫ p in spaceTime Ω T,G p i^2)):=by
 let D:=jet (volume.restrict Ω) (cylinder Ω T) u₀ (-G)
 obtain ⟨X,hX,hb,hh⟩:=exists_jet hΩ hm hT ha D
 have h:=graph_of_closure hΩ hX
 refine ⟨X.fst,fun p i=>X.snd i p,h,h.weak hΩ,flux_l2 ha h.2.1 hG, ?_, ?_⟩
 · apply neumann_of_jet hΩ ha hu₀ hG h.1 h.2.1
   rw [jet_rep X]
   exact hh
 have hneg:∀ i,MemLp (fun p=>(-G) p i) 2 (cylinder Ω T):=fun i=>(hG i).neg
 have he:=pow_le_pow_left₀ (norm_nonneg X) hb 2
 rw [mul_pow,show ‖D‖ ^ 2=_ from jet_norm_sq hu₀ hneg] at he
 simp only [Pi.neg_apply,neg_sq] at he
 rw [← jet_norm_sq h.1 h.2.1,jet_rep X]
 exact he
end Parabolic
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem norm_sq_split (x:E (N+1)) :
   ‖x‖ ^ 2=‖initCoord x‖ ^ 2+lastCoord x^2:=by
 rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc]
 rfl
theorem norm_init_le (x:E (N+1)):‖initCoord x‖ ≤ ‖x‖ := by
 nlinarith [norm_sq_split x,sq_nonneg (lastCoord x),norm_nonneg x]
theorem neg_norm_le_last (x:E (N+1)) : -‖x‖ ≤ lastCoord x:=by
 nlinarith [norm_sq_split x,sq_nonneg ‖initCoord x‖,norm_nonneg x]
theorem init_add (x y:E (N+1)) :
   initCoord (x+y)=initCoord x+initCoord y:=by
 ext i
 rfl
theorem init_smul (t:ℝ) (x:E (N+1)) :
   initCoord (t•x)=t•initCoord x:=by
 ext i
 rfl
theorem last_add (x y:E (N+1)) :
   lastCoord (x+y)=lastCoord x+lastCoord y:=by rfl
theorem last_smul (t:ℝ) (x:E (N+1)) :
   lastCoord (t•x)=t*lastCoord x:=by rfl
theorem vertical_increment {K:ℝ} (hK:0≤ K) {w:E (N+1)} {r:ℝ}
   (hw:‖w-r•(EuclideanSpace.single (Fin.last N) (K+1):E (N+1))‖ ≤ r) :
   K*‖initCoord w‖ ≤ lastCoord w:=by
 let v:E (N+1):=EuclideanSpace.single (Fin.last N) (K+1)
 have hi:initCoord (w-r•v)=initCoord w:=by
   ext i
   change w i.castSucc-r*v i.castSucc=w i.castSucc
   simp [v]
 have hl:lastCoord (w-r•v)=lastCoord w-r*(K+1):=by
   change w (Fin.last N)-r*v (Fin.last N)=w (Fin.last N)-r*(K+1)
   simp [v]
 have a:=norm_init_le (w-r•v)
 rw [hi] at a
 have b:=neg_norm_le_last (w-r•v)
 rw [hl] at b
 change ‖w-r•v‖ ≤ r at hw
 nlinarith [mul_le_mul_of_nonneg_left (a.trans hw) hK]
theorem epigraph_add {K:NNReal} {γ:E N→ℝ} (hγ:LipschitzWith K γ)
   {z w:E (N+1)} (hz:γ (initCoord z)< lastCoord z)
   (hw:(K:ℝ)*‖initCoord w‖ ≤ lastCoord w) {t:ℝ} (ht:0≤ t) :
   γ (initCoord (z+t•w))< lastCoord (z+t•w):=by
 rw [init_add,init_smul,last_add,last_smul]
 have h:=hγ.dist_le_mul (initCoord z+t•initCoord w) (initCoord z)
 rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,
   Real.norm_eq_abs,abs_of_nonneg ht] at h
 linarith [le_trans (le_abs_self _) h,mul_le_mul_of_nonneg_left hw ht]
theorem move_length {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
   {v w:V} {r:ℝ} (hr:0< r) (hw:w∈ closedBall (r•v) r) :
   ‖w‖ ≤ r*(‖v‖ + 1):=by
 rw [mem_closedBall,dist_eq_norm] at hw
 have h:=norm_add_le (w-r•v) (r•v)
 rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
 linarith
theorem move_ball {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
   {x y v w:V} {a r t:ℝ} (hy:y∈ ball x (a/2)) (hr:0< r)
   (hr':r≤ a/2/(‖v‖ + 1)) (hw:w∈ closedBall (r•v) r) (ht:t∈ Icc (0:ℝ) 1) :
   y+t•w∈ ball x a:=by
 rw [mem_ball] at hy ⊢
 have hd:dist (y+t•w) y≤ a/2:=by
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans <|
     (move_length hr hw).trans ((le_div_iff₀ (by positivity)).mp hr')
 linarith [dist_triangle (y+t•w) y x]
def AdmitsMoves (Ω U:Set (E (N+1))) (v:E (N+1)) (R:ℝ):Prop :=
 ∀ r:ℝ,0< r→ r≤ R→∀ x∈ U,∀ w∈ closedBall (r•v) r,∀ t∈ Icc (0:ℝ) 1,
   x+t•w∈Ω
theorem local_moves (hΩ:IsBoundedLipschitzDomain Ω) (x:E (N+1)) (hx:x∈ closure Ω) :
   ∃ (a R:ℝ) (v:E (N+1)),0< a∧0< R∧AdmitsMoves Ω (Ω∩ball x a) v R:=by
 by_cases h:x∈Ω
 · obtain ⟨a,ha,hs⟩:=Metric.isOpen_iff.mp hΩ.1 x h
   let v:E (N+1):=0
   refine ⟨a/2,a/2/(‖v‖+1),v,by positivity,by positivity, ?_⟩
   intro r hr hr' y hy w hw t ht
   exact hs (move_ball hy.2 hr hr' hw ht)
 · have hfr:x∈ frontier Ω:=by
     rw [frontier,hΩ.1.interior_eq]
     exact ⟨hx,h⟩
   obtain ⟨a,Q,γ,K,ha,hγ,hc⟩:=hΩ.2.2.2.2 x hfr
   let v:E (N+1):=Q.symm (EuclideanSpace.single (Fin.last N) ((K:ℝ)+1))
   refine ⟨a/2,a/2/(‖v‖+1),v,by positivity,by positivity, ?_⟩
   intro r hr hr' y hy w hw t ht
   apply (hc _ (move_ball hy.2 hr hr' hw ht)).mpr
   have hz:=(hc y (ball_subset_ball (by linarith:a/2≤ a) hy.2)).mp hy.1
   rw [add_sub_right_comm,map_add,map_smul]
   apply epigraph_add hγ hz _ ht.1
   apply vertical_increment K.coe_nonneg
   have hm:‖Q (w-r•v)‖ ≤ r:=by
     rwa [Q.norm_map, ← dist_eq_norm, ← mem_closedBall]
   simpa only [v,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply] using hm
structure ConeCover (Ω:Set (E (N+1))) where
 charts:Finset (closure Ω)
 U:closure Ω→ Set (E (N+1))
 v:closure Ω→ E (N+1)
 R:ℝ
 pos:0< R
 isOpen:∀ i,IsOpen (U i)
 sub:∀ i,U i⊆Ω
 covers:∀ x∈Ω,∃ i∈ charts,x∈ U i
 moves:∀ i∈ charts,AdmitsMoves Ω (U i) (v i) R
theorem exists_cover (hΩ:IsBoundedLipschitzDomain Ω):Nonempty (ConeCover Ω):=by
 classical
 choose a R v ha hR hm using fun i:closure Ω=>local_moves hΩ i.1 i.2
 let V (i:closure Ω):=ball i.1 (a i)
 have hcv:closure Ω ⊆ ⋃ i,V i:=by
   intro x hx
   exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (ha _)⟩
 obtain ⟨s,hs⟩:=hΩ.2.2.1.isCompact_closure.elim_finite_subcover V
   (fun _=>isOpen_ball) hcv
 have hs' (x) (hx:x∈Ω):∃ i∈ s,x∈Ω∩V i:=by
   obtain ⟨i,hi,hi'⟩:=mem_iUnion₂.mp (hs (subset_closure hx))
   exact ⟨i,hi,hx,hi'⟩
 have sne:s.Nonempty:=by
   obtain ⟨x,hx⟩:=hΩ.2.1
   obtain ⟨i,hi,_⟩:=hs' x hx
   exact ⟨i,hi⟩
 obtain ⟨j,_,hj⟩:=Finset.exists_min_image s R sne
 refine ⟨⟨s,fun i=>Ω∩V i,v,R j,hR j,fun i=>hΩ.1.inter isOpen_ball,
   fun i=>inter_subset_left,hs', ?_⟩⟩
 intro i hi r hr hr'
 exact hm i r hr (hr'.trans (hj i hi))
theorem continuous_int {X:Type*} [MeasurableSpace X] [MetricSpace X]
   [ProperSpace X] [OpensMeasurableSpace X] {μ:Measure X} [IsFiniteMeasureOnCompacts μ]
   {s:Set X} (hs:Bornology.IsBounded s) {f:X→ℝ}
   (hf:Continuous f):IntegrableOn f s μ :=
 (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
theorem continuous_prod_int {X Y:Type*} [MeasurableSpace X] [MetricSpace X]
   [ProperSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [MetricSpace Y]
   [ProperSpace Y] [OpensMeasurableSpace Y] {μ:Measure X} {ν:Measure Y}
   [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
   [SecondCountableTopology X] [SecondCountableTopology Y]
   {s:Set X} {t:Set Y} (hs:Bornology.IsBounded s) (ht:Bornology.IsBounded t)
   {f:X×Y→ℝ} (hf:Continuous f) :
   Integrable f ((μ.restrict s).prod (ν.restrict t)):=by
 rw [Measure.prod_restrict]
 exact continuous_int (hs.prod ht) hf
theorem tangent_integral {X:Type*} [MeasurableSpace X] {μ:Measure X} {s:Set X}
   (hs:μ s < ∞) {f:X→ℝ} (hf:IntegrableOn f s μ)
   (hf2:IntegrableOn (fun x=>f x^2) s μ) (a:ℝ) :
   2*a*(∫ x in s,f x ∂μ)-μ.real s*a^2≤∫ x in s,f x^2 ∂μ:=by
 have ha:IntegrableOn (fun _=>a^2) s μ:=integrableOn_const hs.ne
 have h:(∫ x in s,2*a*f x-a^2 ∂μ)≤∫ x in s,f x^2 ∂μ:=by
   apply integral_mono ((hf.const_mul (2*a)).sub ha) hf2
   intro x
   dsimp
   nlinarith [sq_nonneg (f x-a)]
 rwa [integral_sub (hf.const_mul (2*a)) ha,integral_const_mul,
   setIntegral_const,smul_eq_mul] at h
theorem sq_integral_le {X:Type*} [MeasurableSpace X] {μ:Measure X} {s:Set X}
   (hs:μ s < ∞) (hp:0<μ.real s) {f:X→ℝ} (hf:IntegrableOn f s μ)
   (hf2:IntegrableOn (fun x=>f x^2) s μ) :
   (∫ x in s,f x ∂μ)^2≤μ.real s * ∫ x in s,f x^2 ∂μ:=by
 have h:=tangent_integral hs hf hf2 ((∫ x in s,f x ∂μ)/μ.real s)
 field_simp at h
 linarith
theorem integral_translate (s:Set (E (N+1))) (y:E (N+1)) (f:E (N+1)→ℝ) :
   (∫ x in s,f (x+y))=∫ x in (fun z=>z+y) '' s,f x :=
 ((measurePreserving_add_right volume y).setIntegral_image_emb
   (MeasurableEquiv.addRight y).measurableEmbedding f s).symm
theorem integral_translate_left (s:Set (E (N+1))) (x:E (N+1)) (f:E (N+1)→ℝ) :
   (∫ y in s,f (x+y))=∫ y in (fun z=>x+z) '' s,f y :=
 ((measurePreserving_add_left volume x).setIntegral_image_emb
   (MeasurableEquiv.addLeft x).measurableEmbedding f s).symm
def grad (f:E (N+1)→ℝ) (x:E (N+1)) (i:Fin (N+1)):ℝ :=
 fderiv ℝ f x (EuclideanSpace.single i 1)
def energy (g:E (N+1)→ Fin (N+1)→ℝ) (x:E (N+1)):ℝ :=
 ∑ i,g x i^2
def dirichlet (Ω:Set (E (N+1))) (g:E (N+1)→ Fin (N+1)→ℝ):ℝ :=
 ∫ x in Ω,energy g x
theorem energy_nonneg (g:E (N+1)→ Fin (N+1)→ℝ) (x:E (N+1)) :
   0≤ energy g x :=
 Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem dirichlet_nonneg (Ω:Set (E (N+1))) (g:E (N+1)→ Fin (N+1)→ℝ) :
   0≤ dirichlet Ω g :=
 integral_nonneg (fun x=>energy_nonneg g x)
theorem continuous_grad {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) (i:Fin (N+1)) :
   Continuous (fun x=>grad f x i) :=
 (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
theorem continuous_energy {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   Continuous (energy (grad f)) :=
 continuous_finsetSum _ (fun i _=>(continuous_grad hf i).pow 2)
theorem directional_le {f:E (N+1)→ℝ} (x w:E (N+1)) :
   fderiv ℝ f x w^2≤‖w‖ ^ 2*energy (grad f) x:=by
 have h:(∑ i,w i*grad f x i)=fderiv ℝ f x w:=by
   have h':=congrArg (fderiv ℝ f x) ((EuclideanSpace.basisFun (Fin (N+1)) ℝ).sum_repr w)
   simpa only [map_sum,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
     map_smul,smul_eq_mul,grad] using h'
 rw [← h,EuclideanSpace.real_norm_sq_eq]
 exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i=>w i) (grad f x)
theorem segment_sq {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) (x w:E (N+1)) :
   (f x-f (x+w))^2≤‖w‖ ^ 2 * ∫ t in Icc (0:ℝ) 1,energy (grad f) (x+t•w):=by
 let D (t:ℝ):=fderiv ℝ f (x+t•w) w
 have ht:Continuous (fun t:ℝ=>x+t•w):=by fun_prop
 have hc:Continuous D:=((hf.continuous_fderiv one_ne_zero).comp ht).clm_apply continuous_const
 have hd (t:ℝ):HasDerivAt (fun u:ℝ=>f (x+u•w)) (D t) t:=by
   have h:HasDerivAt (fun u:ℝ=>x+u•w) w t:=by
     simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
   exact ((hf.differentiable one_ne_zero) (x+t•w)).hasFDerivAt.comp_hasDerivAt t h
 have hid:(∫ t in Icc (0:ℝ) 1,D t)=f (x+w)-f x:=by
   rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
   simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun t _=>hd t) (hc.intervalIntegrable (μ:=volume) 0 1)
 have hvol:volume.real (Icc (0:ℝ) 1)=1:=by simp
 have hb:=isBounded_Icc (0:ℝ) 1
 have hj:=sq_integral_le hb.measure_lt_top (hvol.symm ▸ zero_lt_one)
   (continuous_int hb hc) (continuous_int hb (hc.pow 2))
 rw [hvol,one_mul,hid,sub_sq_comm] at hj
 refine hj.trans ?_
 rw [← integral_const_mul]
 apply integral_mono (continuous_int hb (hc.pow 2))
   (continuous_int hb (continuous_const.mul ((continuous_energy hf).comp ht)))
 exact fun t=>directional_le (x+t•w) w
theorem translation_sq {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f)
   (hΩ:Bornology.IsBounded Ω) {U:Set (E (N+1))} (hU:U⊆Ω) {w:E (N+1)}
   (h:∀ x∈ U,∀ t∈ Icc (0:ℝ) 1,x+t•w∈Ω) :
   (∫ x in U,(f x-f (x+w))^2)≤‖w‖ ^ 2*dirichlet Ω (grad f):=by
 let J:=Icc (0:ℝ) 1
 let F (x:E (N+1)) (t:ℝ):=energy (grad f) (x+t•w)
 have hb:=hΩ.subset hU
 have hJ:Bornology.IsBounded J:=isBounded_Icc _ _
 have hF:Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict J)) :=
   continuous_prod_int hb hJ ((continuous_energy hf).comp
     (continuous_fst.add (continuous_snd.smul continuous_const)))
 have hi:(∫ x in U,(f x-f (x+w))^2) ≤
     ∫ x in U,‖w‖ ^ 2 * ∫ t in J,F x t :=
   integral_mono (continuous_int hb ((hf.continuous.sub
     (hf.continuous.comp (continuous_id.add continuous_const))).pow 2))
     (hF.integral_prod_left.const_mul _) (fun x=>segment_sq hf x w)
 rw [integral_const_mul,integral_integral_swap hF] at hi
 refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
 have hvol:volume.real J=1:=by simp [J]
 calc
   (∫ t in J,∫ x in U,F x t)≤∫ _t in J,dirichlet Ω (grad f):=by
     apply setIntegral_mono_on hF.integral_prod_right
       (integrableOn_const hJ.measure_lt_top.ne) measurableSet_Icc
     intro t ht
     dsimp only [Function.uncurry,F,dirichlet]
     rw [integral_translate]
     apply setIntegral_mono_set (continuous_int hΩ (continuous_energy hf))
       (Eventually.of_forall (energy_nonneg _))
     exact Eventually.of_forall fun _ ⟨x,hx,heq⟩=>heq ▸ h x hx t ht
   _=dirichlet Ω (grad f):=by rw [setIntegral_const,hvol,one_smul]
def ballVol (N:ℕ) (r:ℝ):ℝ :=
 r^(N+1)*volume.real (ball (0:E (N+1)) 1)
theorem ballVol_eq (x:E (N+1)) {r:ℝ} (hr:0< r) :
   volume.real (closedBall x r)=ballVol N r:=by
 rw [measureReal_def,Measure.addHaar_closedBall _ _ hr.le,ENNReal.toReal_mul,
   finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (by positivity)]
 rfl
theorem unitVol_pos (N:ℕ):0< volume.real (ball (0:E (N+1)) 1) :=
 ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' isBounded_ball.measure_lt_top.ne
theorem ballVol_pos (N:ℕ) {r:ℝ} (hr:0< r):0< ballVol N r :=
 mul_pos (pow_pos hr _) (unitVol_pos N)
def probe (v:E (N+1)) (r:ℝ) (f:E (N+1)→ℝ) (x:E (N+1)):ℝ :=
 ∫ w in closedBall (r•v) r,f (x+w)
theorem continuous_probe (v:E (N+1)) (r:ℝ) {f:E (N+1)→ℝ}
   (hf:Continuous f):Continuous (probe v r f) :=
 continuous_parametric_integral_of_continuous
   (f:=fun x w=>f (x+w)) (hf.comp (continuous_fst.add continuous_snd))
   (isCompact_closedBall _ _)
theorem move_image {U:Set (E (N+1))} {v:E (N+1)} {R r:ℝ}
   (hm:AdmitsMoves Ω U v R) (hr:0< r) (hr':r≤ R) {x:E (N+1)} (hx:x∈ U) :
   (fun z=>x+z) '' closedBall (r•v) r⊆Ω:=by
 rintro _ ⟨z,hz,rfl⟩
 simpa using hm r hr hr' x hx z hz 1 (right_mem_Icc.mpr zero_le_one)
theorem abs_probe_le {U:Set (E (N+1))} {v:E (N+1)} {R r:ℝ}
   (hΩ:Bornology.IsBounded Ω) (hm:AdmitsMoves Ω U v R) (hr:0< r) (hr':r≤ R)
   {f:E (N+1)→ℝ} (hf:Continuous f) {x:E (N+1)} (hx:x∈ U) :
   |probe v r f x| ≤ ∫ y in Ω, |f y| := by
 rw [probe,integral_translate_left]
 refine abs_integral_le_integral_abs.trans ?_
 exact setIntegral_mono_set (continuous_int hΩ hf.abs)
   (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall
     (fun _ h=>move_image hm hr hr' hx h))
theorem chart_estimate {U:Set (E (N+1))} {v:E (N+1)} {R r:ℝ}
   (hΩ:Bornology.IsBounded Ω) (hU:U⊆Ω)
   (hm:AdmitsMoves Ω U v R) (hr:0< r) (hr':r≤ R)
   {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   ballVol N r*(∫ x in U,f x^2) ≤
     ballVol N r*(r*(‖v‖ + 1))^2*dirichlet Ω (grad f) +
     2 * ∫ x in U,f x*probe v r f x:=by
 let B:=closedBall (r•v) r
 let F (x w:E (N+1)):=(f x-f (x+w))^2
 have hb:=hΩ.subset hU
 have hB:Bornology.IsBounded B:=isBounded_closedBall
 have hvol:volume.real B=ballVol N r:=ballVol_eq _ hr
 have hF:Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict B)) :=
   continuous_prod_int hb hB (((hf.continuous.comp continuous_fst).sub
     (hf.continuous.comp (continuous_fst.add continuous_snd))).pow 2)
 have hpt (x:E (N+1)) :
     ballVol N r*f x^2-2*(f x*probe v r f x)≤∫ w in B,F x w:=by
   have h1:IntegrableOn (fun _=>(f x)^2) B volume:=integrableOn_const hB.measure_lt_top.ne
   have h2:IntegrableOn (fun w=>f (x+w)) B volume :=
     continuous_int hB (hf.continuous.comp (continuous_const.add continuous_id))
   have h3:IntegrableOn (F x) B volume:=continuous_int hB
     ((continuous_const.sub (hf.continuous.comp (continuous_const.add continuous_id))).pow 2)
   have h:(∫ w in B,f x^2-2*f x*f (x+w))≤∫ w in B,F x w:=by
     apply integral_mono (h1.sub (h2.const_mul _)) h3
     intro w
     dsimp [F]
     nlinarith [sq_nonneg (f (x+w))]
   rw [integral_sub h1 (h2.const_mul _),setIntegral_const,smul_eq_mul,hvol,
     integral_const_mul,mul_assoc] at h
   exact h
 have h1:IntegrableOn (fun x=>f x^2) U volume:=continuous_int hb (hf.continuous.pow 2)
 have h2:IntegrableOn (fun x=>f x*probe v r f x) U volume :=
   continuous_int hb (hf.continuous.mul (continuous_probe v r hf.continuous))
 have hmain:ballVol N r*(∫ x in U,f x^2)-2*(∫ x in U,f x*probe v r f x) ≤
     ∫ w in B,∫ x in U,F x w:=by
   rw [← integral_integral_swap hF, ← integral_const_mul, ← integral_const_mul,
     ← integral_sub (h1.const_mul _) (h2.const_mul _)]
   exact integral_mono ((h1.const_mul _).sub (h2.const_mul _)) hF.integral_prod_left hpt
 apply sub_le_iff_le_add.mp
 refine hmain.trans ?_
 calc
   (∫ w in B,∫ x in U,F x w)≤∫ _w in B,(r*(‖v‖ + 1))^2*dirichlet Ω (grad f):=by
     apply setIntegral_mono_on hF.integral_prod_right
       (integrableOn_const hB.measure_lt_top.ne) measurableSet_closedBall
     intro w hw
     refine (translation_sq hf hΩ hU (w:=w) (fun x hx=>hm r hr hr' x hx w hw)).trans ?_
     exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (move_length hr hw) _)
       (dirichlet_nonneg _ _)
   _=_:=by rw [setIntegral_const,smul_eq_mul,hvol,mul_assoc]
theorem ConeCover.integral_le (C:ConeCover Ω) (hΩ:IsBoundedLipschitzDomain Ω)
   {f:E (N+1)→ℝ} (hf:Continuous f) (h:∀ x,0≤ f x) :
   (∫ x in Ω,f x)≤∑ i∈ C.charts,∫ x in C.U i,f x:=by
 have hI (i) (_:i∈ C.charts):Integrable ((C.U i).indicator f) volume :=
   (continuous_int (hΩ.2.2.1.subset (C.sub i)) hf).integrable_indicator (C.isOpen i).measurableSet
 have hI':=(continuous_int (μ:=volume) hΩ.2.2.1 hf).integrable_indicator hΩ.1.measurableSet
 rw [← integral_indicator hΩ.1.measurableSet]
 have hid i:(∫ x,(C.U i).indicator f x)=∫ x in C.U i,f x :=
   integral_indicator (C.isOpen i).measurableSet
 simp_rw [← hid]
 rw [← integral_finsetSum _ hI]
 apply integral_mono hI' (integrable_finsetSum _ hI)
 intro x
 have hnn (i) (_:i∈ C.charts):0≤(C.U i).indicator f x:=indicator_nonneg (fun y _=>h y) x
 by_cases hx:x∈Ω
 · obtain ⟨i,hi,hxi⟩:=C.covers x hx
   rw [indicator_of_mem hx, ← indicator_of_mem hxi f]
   exact Finset.single_le_sum hnn hi
 · rw [indicator_of_notMem hx]
   exact Finset.sum_nonneg hnn
def ConeCover.cost (C:ConeCover Ω):ℝ :=
 ∑ i∈ C.charts,(‖C.v i‖ + 1)^2
theorem ConeCover.cost_nonneg (C:ConeCover Ω):0≤ C.cost :=
 Finset.sum_nonneg fun _ _=>sq_nonneg _
section WeakSets
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
theorem norm_sq_toLp {f:X→ℝ} (hf:MemLp f 2 μ) :
   ‖hf.toLp f‖ ^ 2=∫ x,f x^2 ∂μ:=by
 rw [← real_inner_self_eq_norm_sq,L2.inner_def]
 apply integral_congr_ae
 filter_upwards [hf.coeFn_toLp] with x hx
 simp only [Real.inner_apply,hx,sq]
end WeakSets
theorem integral_sq_sub_bound {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {f g:X→ℝ} (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
   (∫ x,(f x-g x)^2 ∂μ)≤2*(∫ x,f x^2 ∂μ)+2 * ∫ x,g x^2 ∂μ:=by
 have h1:=(memLp_two_iff_integrable_sq hf.1).mp hf
 have h2:=(memLp_two_iff_integrable_sq hg.1).mp hg
 have h3:=(memLp_two_iff_integrable_sq (hf.sub hg).1).mp (hf.sub hg)
 rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]
 apply integral_mono h3 ((h1.const_mul _).add (h2.const_mul _))
 intro x
 dsimp
 nlinarith [sq_nonneg (f x+g x)]
theorem memLp_two (hΩ:Bornology.IsBounded Ω) {f:E (N+1)→ℝ} (hf:Continuous f) :
   MemLp f 2 (volume.restrict Ω) :=
 (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (continuous_int hΩ (hf.pow 2))
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem chart_mass {U:Set (E (N+1))} {v:E (N+1)} {R r:ℝ}
   (hΩ:Bornology.IsBounded Ω) (hU:U⊆Ω) (ho:IsOpen U)
   (hm:AdmitsMoves Ω U v R) (hr:0< r) (hr':r≤ R)
   {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   ballVol N r*(∫ x in U,f x^2) ≤
     ballVol N r*r^2*dirichlet Ω (grad f)*(‖v‖ + 1)^2 +
     2*(∫ y in Ω, |f y|)^2:=by
 have hb:=hΩ.subset hU
 let m:=∫ y in Ω, |f y|
 have hpc:=continuous_probe v r hf.continuous
 have hsub:(∫ x in U, |f x|)≤ m :=
   setIntegral_mono_set (continuous_int hΩ hf.continuous.abs)
     (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>@hU _)
 have ha:(∫ x in U,f x*probe v r f x)≤ m^2:=by
   calc
     _≤∫ x in U, |f x| * m:=by
       apply setIntegral_mono_on (continuous_int hb (hf.continuous.mul hpc))
         (continuous_int hb (hf.continuous.abs.mul continuous_const)) ho.measurableSet
       intro x hx
       apply (le_abs_self _).trans
       dsimp only [Pi.mul_apply]
       rw [abs_mul]
       exact mul_le_mul_of_nonneg_left (abs_probe_le hΩ hm hr hr' hf.continuous hx) (abs_nonneg _)
     _≤ m^2:=by
       rw [integral_mul_const,sq]
       exact mul_le_mul_of_nonneg_right hsub (integral_nonneg (fun _=>abs_nonneg _))
 refine (chart_estimate hΩ hU hm hr hr' hf).trans (add_le_add ?_
   (mul_le_mul_of_nonneg_left ha (by norm_num:(0:ℝ)≤2)))
 exact le_of_eq (by ring)
theorem ConeCover.mass (C:ConeCover Ω) (hΩ:IsBoundedLipschitzDomain Ω)
   {r:ℝ} (hr:0< r) (hr':r≤ C.R) {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   ballVol N r*(∫ x in Ω,f x^2) ≤
     ballVol N r*r^2*dirichlet Ω (grad f)*C.cost +
     (C.charts.card:ℝ)*(2*(∫ y in Ω, |f y|)^2):=by
 refine (mul_le_mul_of_nonneg_left (C.integral_le hΩ (hf.continuous.pow 2)
   (fun _=>sq_nonneg _)) (ballVol_pos N hr).le).trans ?_
 unfold ConeCover.cost
 rw [Finset.mul_sum,Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum (fun i hi =>
   chart_mass hΩ.2.2.1 (C.sub i) (C.isOpen i) (C.moves i hi) hr hr' hf)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem scale_estimate (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ R A B:ℝ,0< R∧0≤ A∧0< B ∧
     ∀ (f:E (N+1)→ℝ),ContDiff ℝ 1 f→∀ r:ℝ,0< r→ r≤ R →
       r^(N+1)*(∫ x in Ω,f x^2) ≤
         r^(N+1)*r^2*dirichlet Ω (grad f)*A+B*(∫ x in Ω, |f x|)^2:=by
 obtain ⟨C⟩:=exists_cover hΩ
 let V:=volume.real (ball (0:E (N+1)) 1)
 have hV:0< V:=unitVol_pos N
 refine ⟨C.R,C.cost,(2*C.charts.card+1)/V,C.pos,C.cost_nonneg,by positivity, ?_⟩
 intro f hf r hr hr'
 apply le_of_mul_le_mul_left _ hV
 have h:=C.mass hΩ hr hr' hf
 unfold ballVol at h
 change r^(N+1)*V*_≤ r^(N+1)*V*_*_*_+_ at h
 field_simp
 linarith only [h,sq_nonneg (∫ x in Ω, |f x|)]
theorem nash_algebra {n:ℕ} (hn:0< n) {R A B:ℝ}
   (hR:0< R) (hA:0≤ A) (hB:0< B) :
   ∃ K:ℝ,0< K∧∀ Y D m:ℝ,0≤ Y→0≤ D→0≤ m →
     (∀ r:ℝ,0< r→ r≤ R→ r^n*Y≤ r^n*r^2*D*A+B*m^2) →
     Y^(1+2/(n:ℝ))≤ K*(D+Y)*m^(4/(n:ℝ)):=by
 have hc:Continuous (fun s:ℝ=>s^2*A):=by fun_prop
 have ht:Tendsto (fun s:ℝ=>s^2*A) (𝓝[>] 0) (𝓝 0):=by
   simpa using hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
 obtain ⟨a,⟨ha,ha'⟩,has⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈ Ioo 0 R from
   Ioo_mem_nhdsGT hR).and (ht.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2)))).exists
 have hn':(0:ℝ)< n:=by positivity
 refine ⟨(2*B)^(2/(n:ℝ))/a^2,by positivity, ?_⟩
 intro Y D m hY hD hm h
 by_cases hY':Y=0
 · rw [hY',Real.zero_rpow (by positivity:(1+2/(n:ℝ))≠0)]
   positivity
 have hYp:=lt_of_le_of_ne hY (Ne.symm hY')
 let r:=a*Real.sqrt (Y/(D+Y))
 have hr:0< r:=by unfold r; positivity
 have hr':r≤ R:=by
   apply le_trans _ ha'.le
   apply mul_le_of_le_one_right ha.le
   exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
 have hr2:r^2*(D+Y)=a^2*Y:=by
   unfold r
   rw [mul_pow,Real.sq_sqrt (by positivity)]
   field_simp
 have hsmall:r^2*D*A≤ Y/2:=by
   calc
     _≤ r^2*(D+Y)*A :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hA
     _≤ Y/2:=by
       rw [hr2]
       linarith only [mul_le_mul_of_nonneg_right has.le hY]
 have hpow:r^n*Y≤2*B*m^2:=by
   linarith only [h r hr hr',mul_le_mul_of_nonneg_left hsmall (pow_pos hr n).le]
 have hp:=Real.rpow_le_rpow (by positivity) hpow (by positivity:0≤2/(n:ℝ))
 have h1:(r^n)^(2/(n:ℝ))=r^2:=by
   rw [← Real.rpow_natCast_mul hr.le,mul_div_cancel₀ _ hn'.ne',Real.rpow_two]
 have h2:(m^2)^(2/(n:ℝ))=m^(4/(n:ℝ)):=by
   rw [← Real.rpow_natCast_mul hm,show (↑(2:ℕ):ℝ)*(2/(n:ℝ))=4/(n:ℝ) by push_cast; ring]
 rw [Real.mul_rpow (by positivity) hY,Real.mul_rpow (by positivity) (sq_nonneg m),
   h1,h2] at hp
 rw [Real.rpow_add hYp,Real.rpow_one]
 calc
   _=r^2*Y^(2/(n:ℝ))*((D+Y)/a^2):=by
     field_simp
     linarith only [hr2]
   _≤((2*B)^(2/(n:ℝ))*m^(4/(n:ℝ)))*((D+Y)/a^2) :=
     mul_le_mul_of_nonneg_right hp (by positivity)
   _=_:=by ring
theorem nash_smooth (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ K:ℝ,0< K∧∀ f:E (N+1)→ℝ,ContDiff ℝ 1 f →
     (∫ x in Ω,f x^2)^(1+2/(N+1:ℝ)) ≤
       K*(dirichlet Ω (grad f)+(∫ x in Ω,f x^2))*(∫ x in Ω, |f x|)^(4/(N+1:ℝ)):=by
 obtain ⟨R,A,B,hR,hA,hB,h⟩:=scale_estimate hΩ
 obtain ⟨K,hK,h'⟩:=nash_algebra (Nat.succ_pos N) hR hA hB
 refine ⟨K,hK, ?_⟩
 intro f hf
 simpa only [Nat.cast_succ] using
   h' _ _ _ (integral_nonneg (fun _=>sq_nonneg _))
     (dirichlet_nonneg _ _) (integral_nonneg (fun _=>abs_nonneg _)) (h f hf)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def InGraph (Ω:Set (E (N+1))) (f:E (N+1)→ℝ)
   (g:E (N+1)→ Fin (N+1)→ℝ):Prop :=
 MemLp f 2 (volume.restrict Ω) ∧
 (∀ i,MemLp (fun x=>g x i) 2 (volume.restrict Ω)) ∧
 ∃ φ:ℕ→ E (N+1)→ℝ,(∀ j,ContDiff ℝ 1 (φ j)) ∧
   Tendsto (fun j=>∫ x in Ω,(φ j x-f x)^2) atTop (𝓝 0) ∧
   ∀ i,Tendsto (fun j=>∫ x in Ω,(grad (φ j) x i-g x i)^2) atTop (𝓝 0)
section L2
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {f:ℕ→ X→ℝ} {g:X→ℝ}
theorem tendsto_toLp (hf:∀ j,MemLp (f j) 2 μ) (hg:MemLp g 2 μ)
   (h:Tendsto (fun j=>∫ x,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>(hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)):=by
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have hs:=h.sqrt
 rw [Real.sqrt_zero] at hs
 refine hs.congr' (Eventually.of_forall ?_)
 intro j
 change Real.sqrt (∫ x,((f j-g) x)^2 ∂μ)=‖(hf j).toLp (f j)-hg.toLp g‖
 rw [← norm_sq_toLp ((hf j).sub hg),MemLp.toLp_sub,Real.sqrt_sq (norm_nonneg _)]
theorem tendsto_sq_int (hf:∀ j,MemLp (f j) 2 μ) (hg:MemLp g 2 μ)
   (h:Tendsto (fun j=>∫ x,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x,f j x ^2 ∂μ) atTop (𝓝 (∫ x,g x^2 ∂μ)):=by
 simpa only [norm_sq_toLp] using (tendsto_toLp hf hg h).norm.pow 2
theorem exists_ae_subseq (hf:∀ j,MemLp (f j) 2 μ) (hg:MemLp g 2 μ)
   (h:Tendsto (fun j=>∫ x,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ x ∂μ,Tendsto (fun j=>f (σ j) x) atTop (𝓝 (g x)):=by
 obtain ⟨σ,hσ,hs⟩:=(tendstoInMeasure_of_tendsto_Lp (tendsto_toLp hf hg h)).exists_seq_tendsto_ae
 refine ⟨σ,hσ, ?_⟩
 filter_upwards [hg.coeFn_toLp,ae_all_iff.mpr (fun j=>(hf j).coeFn_toLp),hs] with x hx hy hz
 simpa only [hx,hy] using hz
theorem tendsto_abs_int {s:Set X} (hs:μ s < ∞)
   (hf:∀ j,MemLp (f j) 2 (μ.restrict s)) (hg:MemLp g 2 (μ.restrict s))
   (h:Tendsto (fun j=>∫ x in s,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x in s, |f j x| ∂μ) atTop (𝓝 (∫ x in s, |g x| ∂μ)):=by
 have:IsFiniteMeasure (μ.restrict s):=isFiniteMeasure_restrict.mpr hs.ne
 by_cases hz:μ s=0
 · simp [Measure.restrict_eq_zero.mpr hz]
 have hp:0<μ.real s:=ENNReal.toReal_pos hz hs.ne
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have hlim:=(h.const_mul (μ.real s)).sqrt
 rw [mul_zero,Real.sqrt_zero] at hlim
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
   (fun _=>norm_nonneg _) ?_
 intro j
 have hi:=(hf j).integrable (by norm_num)
 have hi':=hg.integrable (by norm_num)
 dsimp only
 rw [Real.norm_eq_abs, ← integral_sub hi.abs hi'.abs]
 apply abs_integral_le_integral_abs.trans
 apply le_trans (integral_mono (hi.abs.sub hi'.abs).abs (hi.sub hi').abs
   (fun x=>abs_abs_sub_abs_le (f j x) (g x)))
 apply Real.le_sqrt_of_sq_le
 have ht:=sq_integral_le hs hp (hi.sub hi').abs (((hf j).sub hg).abs.integrable_sq)
 simpa only [Pi.sub_apply,Pi.abs_apply,sq_abs] using ht
end L2
theorem dirichlet_eq {g:E (N+1)→ Fin (N+1)→ℝ}
   (hg:∀ i,MemLp (fun x=>g x i) 2 (volume.restrict Ω)) :
   dirichlet Ω g=∑ i,∫ x in Ω,g x i^2 :=
 integral_finsetSum Finset.univ (fun i _=>(hg i).integrable_sq)
theorem tendsto_dirichlet (hΩ:Bornology.IsBounded Ω)
   {f:ℕ→ E (N+1)→ℝ} {g:E (N+1)→ Fin (N+1)→ℝ}
   (hf:∀ j,ContDiff ℝ 1 (f j)) (hg:∀ i,MemLp (fun x=>g x i) 2 (volume.restrict Ω))
   (h:∀ i,Tendsto (fun j=>∫ x in Ω,(grad (f j) x i-g x i)^2) atTop (𝓝 0)) :
   Tendsto (fun j=>dirichlet Ω (grad (f j))) atTop (𝓝 (dirichlet Ω g)):=by
 have h1 j i:=memLp_two hΩ (continuous_grad (hf j) i)
 simp_rw [dirichlet_eq hg,fun j=>dirichlet_eq (h1 j)]
 exact tendsto_finsetSum Finset.univ
   (fun i _=>tendsto_sq_int (fun j=>h1 j i) (hg i) (h i))
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Slice
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
   {μ:Measure X} {ν:Measure Y}
theorem exists_ae_zero_of_nonneg {f:ℕ→ X→ℝ}
   (hf:∀ j,Integrable (f j) μ) (hp:∀ j x,0≤ f j x)
   (h:Tendsto (fun j=>∫ x,f j x ∂μ) atTop (𝓝 0)) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ x ∂μ,Tendsto (fun j=>f (σ j) x) atTop (𝓝 0):=by
 let F (j:ℕ) (x:X):=Real.sqrt (f j x)
 have hm (j):MemLp (F j) 2 μ:=by
   apply (memLp_two_iff_integrable_sq
     (Real.continuous_sqrt.comp_aestronglyMeasurable (hf j).1)).mpr
   simpa only [Real.sq_sqrt (hp _ _)] using hf j
 have ht:Tendsto (fun j=>∫ x,(F j x-(0:X→ℝ) x)^2 ∂μ) atTop (𝓝 0):=by
   simpa only [F,Pi.zero_apply,sub_zero,Real.sq_sqrt (hp _ _)] using h
 obtain ⟨σ,hσ,hs⟩:=exists_ae_subseq hm MemLp.zero ht
 refine ⟨σ,hσ,?_⟩
 filter_upwards [hs] with x hx
 simpa only [F,Pi.zero_apply,Real.sq_sqrt (hp _ _),zero_pow (by decide:2≠0)] using hx.pow 2
theorem exists_ae_zero_family {ι:Type*} [Fintype ι] (f:ι→ℕ→ X→ℝ)
   (hf:∀ i j,Integrable (f i j) μ) (hp:∀ i j x,0≤ f i j x)
   (h:∀ i,Tendsto (fun j=>∫ x,f i j x ∂μ) atTop (𝓝 0)) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ x ∂μ,∀ i,Tendsto (fun j=>f i (σ j) x) atTop (𝓝 0):=by
 let F (j:ℕ) (x:X):=∑ i,f i j x
 have hi (j):Integrable (F j) μ:=integrable_finsetSum _ (fun i _=>hf i j)
 have hn (j x):0≤ F j x:=Finset.sum_nonneg fun i _=>hp i j x
 have ht:Tendsto (fun j=>∫ x,F j x ∂μ) atTop (𝓝 0):=by
   have heq (j):(∫ x,F j x ∂μ)=∑ i,∫ x,f i j x ∂μ :=
     integral_finsetSum _ (fun i _=>hf i j)
   simp_rw [heq]
   simpa using (tendsto_finsetSum (a:=fun _=>(0:ℝ)) Finset.univ (fun i _=>h i))
 obtain ⟨σ,hσ,hs⟩:=exists_ae_zero_of_nonneg hi hn ht
 refine ⟨σ,hσ,?_⟩
 filter_upwards [hs] with x hx
 intro i
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
   (fun j=>hp i (σ j) x)
   (fun j=>Finset.single_le_sum (fun k _=>hp k (σ j) x) (Finset.mem_univ i))
variable [SFinite μ] [SFinite ν]
theorem memLp_two_slice {f:X×Y→ℝ} (hf:MemLp f 2 (μ.prod ν)) :
   ∀ᵐ t ∂ν,MemLp (fun x=>f (x,t)) 2 μ:=by
 filter_upwards [hf.1.prodMk_right,hf.integrable_sq.prod_left_ae] with t ht ht'
 exact (memLp_two_iff_integrable_sq ht).mpr ht'
theorem slice_subseq {ι:Type*} [Fintype ι] (f:ι→ℕ→ X×Y→ℝ) (g:ι→ X×Y→ℝ)
   (hf:∀ i j,MemLp (f i j) 2 (μ.prod ν)) (hg:∀ i,MemLp (g i) 2 (μ.prod ν))
   (h:∀ i,Tendsto (fun j=>∫ p,(f i j p-g i p)^2 ∂μ.prod ν) atTop (𝓝 0)) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ t ∂ν,∀ i,Tendsto
     (fun j=>∫ x,(f i (σ j) (x,t)-g i (x,t))^2 ∂μ) atTop (𝓝 0):=by
 let F (i:ι) (j:ℕ) (t:Y):=∫ x,(f i j (x,t)-g i (x,t))^2 ∂μ
 have hi (i j):Integrable (fun p=>(f i j p-g i p)^2) (μ.prod ν) :=
   ((hf i j).sub (hg i)).integrable_sq
 apply exists_ae_zero_family F (fun i j=>(hi i j).integral_prod_right)
   (fun _ _ _=>integral_nonneg (fun _=>sq_nonneg _))
 intro i
 refine (h i).congr' (Eventually.of_forall ?_)
 intro j
 exact integral_prod_symm _ (hi i j)
end Slice
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem nash_support (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ K:ℝ,0< K∧∀ (f:E (N+1)→ℝ) (S:Set (E (N+1))),
     ContDiff ℝ 1 f→ MeasurableSet S→ S⊆Ω→(∀ x∈Ω,x∉ S→ f x=0) →
     (∫ x in Ω,f x^2) ≤
       K*(dirichlet Ω (grad f)+(∫ x in Ω,f x^2))*(volume.real S)^(2/(N+1:ℝ)):=by
 obtain ⟨K,hK,h⟩:=nash_smooth hΩ
 refine ⟨K,hK,?_⟩
 intro f S hf hS hs hz
 let Y:=∫ x in Ω,f x^2
 let m:=∫ x in Ω, |f x|
 let D:=dirichlet Ω (grad f)
 have hY:0≤ Y:=integral_nonneg (fun _=>sq_nonneg _)
 have hm:0≤ m:=integral_nonneg (fun _=>abs_nonneg _)
 have hD:0≤ D:=dirichlet_nonneg _ _
 have hV:0≤ volume.real S:=measureReal_nonneg
 have heq:m=∫ x in S, |f x| := by
   change (∫ x in Ω, |f x|)=_
   have hs':(∫ x in Ω,S.indicator (fun x => |f x|) x)=∫ x in S, |f x| := by
     rw [setIntegral_indicator hS,inter_eq_self_of_subset_right hs]
   refine Eq.trans (setIntegral_congr_fun hΩ.1.measurableSet ?_) hs'
   intro x hx
   by_cases hxs:x∈ S
   · simp [hxs]
   · simp [hxs,hz x hx hxs]
 have hsB:=hΩ.2.2.1.subset hs
 have hm2:m^2≤ volume.real S*Y:=by
   rw [heq]
   by_cases hv:volume S=0
   · simp [Measure.restrict_eq_zero.mpr hv,measureReal_def,hv]
   have hp:0< volume.real S:=ENNReal.toReal_pos hv hsB.measure_lt_top.ne
   have hi:=sq_integral_le hsB.measure_lt_top hp
     (continuous_int hsB hf.continuous.abs) (continuous_int hsB (hf.continuous.abs.pow 2))
   simp only [sq_abs] at hi
   exact hi.trans (mul_le_mul_of_nonneg_left
     (setIntegral_mono_set (continuous_int hΩ.2.2.1 (hf.continuous.pow 2))
       (Eventually.of_forall (fun x=>sq_nonneg (f x)))
       (Eventually.of_forall (fun _=>@hs _))) hV)
 change Y≤ K*(D+Y)*(volume.real S)^(2/(N+1:ℝ))
 by_cases hy:Y=0
 · rw [hy]; positivity
 have hYp:0< Y:=lt_of_le_of_ne hY (Ne.symm hy)
 let α:=2/(N+1:ℝ)
 have hα:0<α:=by unfold α; positivity
 have he:m^(4/(N+1:ℝ))=(m^2)^α:=by
   rw [← Real.rpow_natCast_mul hm,show (↑(2:ℕ):ℝ)*α=4/(N+1:ℝ) by
     unfold α; push_cast; ring]
 have ha:Y^(1+α)≤ K*(D+Y)*m^(4/(N+1:ℝ)):=h f hf
 rw [Real.rpow_add hYp,Real.rpow_one,he] at ha
 have hb:=Real.rpow_le_rpow (sq_nonneg m) hm2 hα.le
 rw [Real.mul_rpow hV hY] at hb
 apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hYp α)
 rw [mul_assoc]
 exact ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
def moment (Ω:Set (E (N+1))) (f:E (N+1)→ℝ) (p:ℝ):ℝ :=
 ∫ x in Ω, |f x| ^ p
theorem moment_nonneg (Ω:Set (E (N+1))) (f:E (N+1)→ℝ) (p:ℝ):0≤ moment Ω f p :=
 integral_nonneg fun x=>Real.rpow_nonneg (abs_nonneg (f x)) _
theorem moment_two (Ω:Set (E (N+1))) (f:E (N+1)→ℝ) :
   moment Ω f 2=∫ x in Ω,f x^2:=by simp [moment]
theorem continuous_moment {f:E (N+1)→ℝ} (hf:Continuous f) {p:ℝ} (hp:0< p) :
   Continuous (fun x => |f x| ^ p) :=
 hf.abs.rpow_const (fun _=>Or.inr hp.le)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def cutoff (t:ℝ):ℝ :=
 Real.smoothTransition ((t^2-1)/3)*Real.smoothTransition ((64-t^2)/48)
theorem cutoff_smooth:ContDiff ℝ 1 cutoff:=by
 have h:ContDiff ℝ 1 Real.smoothTransition:=Real.smoothTransition.contDiff (n:=1)
 exact (h.comp (g:=Real.smoothTransition) (f:=fun t:ℝ=>(t^2-1)/3) (by fun_prop)).mul
   (h.comp (f:=fun t:ℝ=>(64-t^2)/48) (by fun_prop))
theorem cutoff_nonneg (t:ℝ):0≤ cutoff t :=
 mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem cutoff_le (t:ℝ):cutoff t≤1 :=
 (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
   (Real.smoothTransition.le_one _)
theorem cutoff_zero_low {t:ℝ} (ht : |t| ≤ 1):cutoff t=0:=by
 unfold cutoff
 rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t,abs_nonneg t]),zero_mul]
theorem cutoff_zero_high {t:ℝ} (ht:8 ≤ |t|):cutoff t=0:=by
 unfold cutoff
 rw [Real.smoothTransition.zero_of_nonpos (x:=(64-t^2)/48)
   (by nlinarith [sq_abs t]),mul_zero]
theorem cutoff_plateau {t:ℝ} (h₁:2 ≤ |t|) (h₂ : |t| ≤ 4):cutoff t=1:=by
 unfold cutoff
 rw [Real.smoothTransition.one_of_one_le (x:=(t^2-1)/3)
   (by nlinarith [sq_abs t]),Real.smoothTransition.one_of_one_le (x:=(64-t^2)/48)
   (by nlinarith [sq_abs t]),one_mul]
def trunc (b t:ℝ):ℝ:=b*cutoff (t/b)
theorem trunc_smooth (b:ℝ):ContDiff ℝ 1 (trunc b) :=
 contDiff_const.mul (cutoff_smooth.comp (f:=fun t=>t/b) (by fun_prop))
theorem trunc_deriv {b:ℝ} (hb:0< b) (t:ℝ) :
   deriv (trunc b) t=deriv cutoff (t/b):=by
 have h1:=(hasDerivAt_id' t).div_const b
 have h2:=((cutoff_smooth.differentiable one_ne_zero) (t/b)).hasDerivAt.comp t h1
 have h3:=(h2.const_mul b).deriv
 change deriv (trunc b) t=b*(deriv cutoff (t/b)*(1/b)) at h3
 rw [h3]
 field_simp
theorem trunc_zero_low {b t:ℝ} (hb:0< b) (ht : |t| ≤ b):trunc b t=0:=by
 have h : |t/b| ≤ 1:=by rw [abs_div,abs_of_pos hb,div_le_one hb]; exact ht
 rw [trunc,cutoff_zero_low h,mul_zero]
theorem trunc_zero_high {b t:ℝ} (hb:0< b) (ht:8*b ≤ |t|):trunc b t=0:=by
 have h:8 ≤ |t/b| := by rw [abs_div,abs_of_pos hb,le_div_iff₀ hb]; exact ht
 rw [trunc,cutoff_zero_high h,mul_zero]
theorem trunc_plateau {b t:ℝ} (hb:0< b) (h₁:2*b ≤ |t|) (h₂ : |t| ≤ 4*b) :
   trunc b t=b:=by
 have ha:2 ≤ |t/b| := by rw [abs_div,abs_of_pos hb,le_div_iff₀ hb]; exact h₁
 have hc : |t/b| ≤ 4:=by rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]; exact h₂
 rw [trunc,cutoff_plateau ha hc,mul_one]
theorem trunc_le {b:ℝ} (hb:0< b) (t:ℝ) : |trunc b t| ≤ |t| := by
 by_cases ht : |t| ≤ b
 · rw [trunc_zero_low hb ht,abs_zero]; exact abs_nonneg _
 rw [trunc,abs_mul,abs_of_pos hb,abs_of_nonneg (cutoff_nonneg _)]
 exact (mul_le_of_le_one_right hb.le (cutoff_le _)).trans (le_of_not_ge ht)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def level (b t:ℝ):ℝ:=if b ≤ |t| then 1 else 0
def band (b t:ℝ):ℝ:=level b t-level (16*b) t
theorem band_one {b t:ℝ} (h₁:b ≤ |t|) (h₂ : |t| < 16*b) :
   band b t=1:=by simp [band,level,h₁,not_le.mpr h₂]
theorem band_zero_low {b t:ℝ} (hb:0< b) (ht : |t| < b) :
   band b t=0:=by
 simp [band,level,not_le.mpr ht,show ¬ 16*b ≤ |t| by linarith]
theorem band_zero_high {b t:ℝ} (hb:0< b) (ht:16*b ≤ |t|) :
   band b t=0:=by
 simp [band,level,ht,show b ≤ |t| by linarith]
theorem deriv_trunc_zero_low {b t:ℝ} (hb:0< b) (ht : |t| < b) :
   deriv (trunc b) t=0:=by
 have h:trunc b =ᶠ[𝓝 t] (fun _=>0):=by
   filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
   exact trunc_zero_low hb (le_of_lt hx)
 rw [h.deriv_eq,deriv_const]
theorem deriv_trunc_zero_high {b t:ℝ} (hb:0< b) (ht:16*b ≤ |t|) :
   deriv (trunc b) t=0:=by
 have h:trunc b =ᶠ[𝓝 t] (fun _=>0):=by
   have h':8*b < |t| := by linarith
   filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h')] with x hx
   exact trunc_zero_high hb (le_of_lt hx)
 rw [h.deriv_eq,deriv_const]
theorem grad_comp {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f)
   {h:ℝ→ℝ} (hh:ContDiff ℝ 1 h) (x:E (N+1)) (i:Fin (N+1)) :
   grad (h∘f) x i=deriv h (f x)*grad f x i:=by
 have h':=((hh.differentiable one_ne_zero) (f x)).hasDerivAt.comp_hasFDerivAt x
   ((hf.differentiable one_ne_zero) x).hasFDerivAt
 unfold grad
 rw [h'.fderiv]
 rfl
theorem energy_comp {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f)
   {h:ℝ→ℝ} (hh:ContDiff ℝ 1 h) (x:E (N+1)) :
   energy (grad (h∘f)) x=deriv h (f x)^2*energy (grad f) x:=by
 simp only [energy,grad_comp hf hh,mul_pow,Finset.mul_sum]
theorem band_estimate :
   ∃ L:ℝ,1≤ L∧∀ b:ℝ,0< b→∀ t Y:ℝ,0≤ Y →
     deriv (trunc b) t^2*Y+trunc b t^2 ≤
     L*(Y+t^2)*band b t:=by
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(-16:ℝ)) (b:=16)).exists_bound_of_continuousOn
   (cutoff_smooth.continuous_deriv le_rfl).continuousOn
 refine ⟨C^2+1,by nlinarith [sq_nonneg C], ?_⟩
 intro b hb t Y hY
 by_cases h1:b ≤ |t|
 · by_cases h2 : |t| < 16*b
   · rw [band_one h1 h2,mul_one,trunc_deriv hb]
     have hm:t/b∈ Icc (-16:ℝ) 16:=by
       apply abs_le.mp
       rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
       exact h2.le
     have hd:deriv cutoff (t/b)^2≤ C^2:=by
       have ha:=hC _ hm
       rw [Real.norm_eq_abs] at ha
       exact sq_le_sq.mpr (ha.trans (le_abs_self _))
     have hT:=sq_le_sq.mpr (trunc_le hb t)
     nlinarith [mul_le_mul_of_nonneg_right hd hY,mul_nonneg (sq_nonneg C) (sq_nonneg t)]
   · have h':=le_of_not_gt h2
     rw [band_zero_high hb h',deriv_trunc_zero_high hb h',trunc_zero_high hb (by linarith)]
     simp
 · have h':=lt_of_not_ge h1
   rw [band_zero_low hb h',deriv_trunc_zero_low hb h',trunc_zero_low hb h'.le]
   simp
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def scale (a:ℝ) (j:ℕ):ℝ:=2^j*a
theorem scale_pos {a:ℝ} (ha:0< a) (j:ℕ):0< scale a j:=by
 unfold scale
 positivity
theorem scale_succ (a:ℝ) (j:ℕ):scale a (j+1)=2*scale a j:=by
 unfold scale
 rw [pow_succ]
 ring
theorem band_sum (a t:ℝ) (J:ℕ) :
   (∑ j∈ Finset.range J,band (scale a j) t)≤4:=by
 let L (j):=level (scale a j) t
 let W (j):=L j+L (j+1)+L (j+2)+L (j+3)
 have hlevel (j):0≤ L j∧L j≤1:=by
   dsimp [L,level]
   split <;> norm_num
 have hstep (j:ℕ):band (scale a j) t=W j-W (j+1):=by
   have heq:scale a (j+4)=16*scale a j:=by
     simp only [scale,pow_add]; ring
   change level (scale a j) t-level (16*scale a j) t=_
   rw [← heq]
   change L j-L (j+4)=(L j+L (j+1)+L (j+2)+L (j+3)) -
     (L (j+1)+L (j+2)+L (j+3)+L (j+4))
   ring
 simp_rw [hstep]
 rw [Finset.sum_range_sub']
 unfold W
 linarith only [(hlevel 0).2,(hlevel 1).2,(hlevel 2).2,(hlevel 3).2,
   (hlevel J).1,(hlevel (J+1)).1,(hlevel (J+2)).1,(hlevel (J+3)).1]
theorem scale_cover (a t:ℝ) (J:ℕ) (hl:2*a ≤ |t|) (hu : |t| ≤ 4*scale a J) :
   ∃ j∈ Finset.range (J+1),2*scale a j ≤ |t| ∧ |t| ≤ 4*scale a j:=by
 induction J with
 | zero =>
   exact ⟨0,by simp,by simpa [scale] using hl,hu⟩
 | succ J ih =>
   by_cases h : |t| ≤ 4*scale a J
   · obtain ⟨j,hj,hj'⟩:=ih h
     exact ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)),hj'⟩
   · exact ⟨J+1,Finset.mem_range.mpr (Nat.lt_succ_self _),
       by rw [scale_succ]; linarith,hu⟩
theorem dyadic_lower {a α:ℝ} (ha:0< a) (hα:0<α) (t:ℝ) (J:ℕ)
   (hu : |t| ≤ 4*scale a J) :
   |t| ^ (2+α)≤(2*a)^α*t^2 +
     (4:ℝ)^(2+α) * ∑ j∈ Finset.range (J+1),
       scale a j^α*trunc (scale a j) t^2:=by
 have hsum (j:ℕ) (_:j∈ Finset.range (J+1)) :
     0≤ scale a j^α*trunc (scale a j) t^2 :=
   mul_nonneg (Real.rpow_nonneg (scale_pos ha j).le _) (sq_nonneg _)
 by_cases hlow:2*a ≤ |t|
 · obtain ⟨j,hj,h1,h2⟩:=scale_cover a t J hlow hu
   have hb:=scale_pos ha j
   apply le_add_of_nonneg_of_le (by positivity)
   refine le_trans (Real.rpow_le_rpow (abs_nonneg _) h2 (by positivity)) ?_
   rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) hb.le,Real.rpow_add hb,Real.rpow_two]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   refine le_trans ?_ (Finset.single_le_sum hsum hj)
   rw [trunc_plateau hb h1 h2,mul_comm]
 · have h':=le_of_not_ge hlow
   rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num:(0:ℝ)≤2) hα.le,
     Real.rpow_two,sq_abs,mul_comm (t^2)]
   exact le_add_of_le_of_nonneg
     (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h' hα.le) (sq_nonneg _))
     (mul_nonneg (by positivity) (Finset.sum_nonneg hsum))
theorem scale_large (hΩ:Bornology.IsBounded Ω) {f:E (N+1)→ℝ}
   (hf:Continuous f) {a:ℝ} (ha:0< a) :
   ∃ J:ℕ,∀ x∈Ω, |f x| ≤ 4*scale a J:=by
 obtain ⟨M,hM⟩:=hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
 obtain ⟨J,hJ⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually
   (eventually_ge_atTop (M/(4*a)))).exists
 refine ⟨J, ?_⟩
 intro x hx
 have h:=hM x (subset_closure hx)
 rw [Real.norm_eq_abs] at h
 have h':=(div_le_iff₀ (by positivity:0<4*a)).mp hJ
 unfold scale
 linarith
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def Hsq (Ω:Set (E (N+1))) (f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ):ℝ :=
 dirichlet Ω g + ∫ x in Ω,f x^2
theorem Hsq_nonneg (Ω:Set (E (N+1))) (f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ) :
   0≤ Hsq Ω f g:=add_nonneg (dirichlet_nonneg _ _) (integral_nonneg fun _=>sq_nonneg _)
def e (f:E (N+1)→ℝ) (x:E (N+1)):ℝ :=
 energy (grad f) x+f x^2
theorem continuous_e {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f):Continuous (e f) :=
 (continuous_energy hf).add (hf.continuous.pow 2)
theorem integral_e (hΩ:Bornology.IsBounded Ω) {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   (∫ x in Ω,e f x)=Hsq Ω f (grad f) :=
 integral_add (continuous_int hΩ (continuous_energy hf)) (continuous_int hΩ (hf.continuous.pow 2))
theorem truncation_energy (hΩ:Bornology.IsBounded Ω) :
   ∃ C:ℝ,0< C∧∀ (a:ℝ),0< a→∀ (J:ℕ) (f:E (N+1)→ℝ),ContDiff ℝ 1 f →
     (∑ j∈ Finset.range J,Hsq Ω (trunc (scale a j)∘f) (grad (trunc (scale a j)∘f))) ≤
       C*Hsq Ω f (grad f):=by
 obtain ⟨L,hL,h⟩:=band_estimate
 have hL':0< L:=lt_of_lt_of_le zero_lt_one hL
 refine ⟨4*L,by positivity, ?_⟩
 intro a ha J f hf
 let F (j):=trunc (scale a j)∘f
 have hF (j):ContDiff ℝ 1 (F j):=(trunc_smooth _).comp hf
 have hint (j) (_:j∈ Finset.range J):IntegrableOn (e (F j)) Ω volume :=
   continuous_int hΩ (continuous_e (hF j))
 change (∑ j∈ Finset.range J,Hsq Ω (F j) (grad (F j)))≤_
 simp_rw [← fun j=>integral_e hΩ (hF j), ← integral_e hΩ hf]
 rw [← integral_finsetSum _ hint, ← integral_const_mul]
 apply integral_mono (integrable_finsetSum _ hint) ((continuous_int hΩ (continuous_e hf)).const_mul _)
 intro x
 have he:0≤ e f x:=add_nonneg (energy_nonneg _ _) (sq_nonneg _)
 calc
   (∑ j∈ Finset.range J,e (F j) x) ≤
       ∑ j∈ Finset.range J,L*e f x*band (scale a j) (f x):=by
     apply Finset.sum_le_sum
     intro j _
     unfold F e
     rw [energy_comp hf (trunc_smooth _)]
     exact h _ (scale_pos ha j) (f x) _ (energy_nonneg _ _)
   _≤4*L*e f x:=by
     rw [← Finset.mul_sum]
     linarith only [mul_le_mul_of_nonneg_left (band_sum a (f x) J) (mul_nonneg hL'.le he)]
theorem truncation_mass (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ K:ℝ,0< K∧∀ (b p:ℝ),0< b→0< p →
     ∀ (f:E (N+1)→ℝ),ContDiff ℝ 1 f →
     b^(p*(2/(N+1:ℝ)))*(∫ x in Ω,trunc b (f x)^2) ≤
       K*(moment Ω f p)^(2/(N+1:ℝ))*Hsq Ω (trunc b∘f) (grad (trunc b∘f)):=by
 obtain ⟨K,hK,h⟩:=nash_support hΩ
 refine ⟨K,hK,?_⟩
 intro b p hb hp f hf
 let S:=Ω ∩ {x | b ≤ |f x|}
 have hsub:S⊆Ω:=inter_subset_left
 have hs:MeasurableSet S:=hΩ.1.measurableSet.inter
   (isClosed_le continuous_const hf.continuous.abs).measurableSet
 have hz (x) (hx:x∈Ω) (hx':x∉ S):(trunc b∘f) x=0:=by
   have hlow : |f x| ≤ b:=le_of_not_ge (fun hle=>hx' ⟨hx,hle⟩)
   exact trunc_zero_low hb hlow
 have hB:=hΩ.2.2.1.subset hsub
 have hmeasure:b^p*volume.real S≤ moment Ω f p:=by
   have hi:=continuous_moment hf.continuous hp
   calc
     b^p*volume.real S=∫ _x in S,b^p:=by
       rw [setIntegral_const,smul_eq_mul,mul_comm]
     _≤∫ x in S, |f x| ^ p:=by
       apply setIntegral_mono_on (integrableOn_const hB.measure_lt_top.ne) (continuous_int hB hi) hs
       intro x hx
       exact Real.rpow_le_rpow hb.le hx.2 hp.le
     _≤_:=setIntegral_mono_set (continuous_int hΩ.2.2.1 hi)
       (Eventually.of_forall (fun _=>Real.rpow_nonneg (abs_nonneg _) p))
       (Eventually.of_forall (fun _=>@hsub _))
 let β:=2/(N+1:ℝ)
 have hβ:0≤β:=by unfold β; positivity
 have hpow:=Real.rpow_le_rpow
   (mul_nonneg (Real.rpow_nonneg hb.le p) measureReal_nonneg) hmeasure hβ
 rw [Real.mul_rpow (Real.rpow_nonneg hb.le p) measureReal_nonneg, ← Real.rpow_mul hb.le] at hpow
 let F:=trunc b∘f
 have hN:(∫ x in Ω,F x^2)≤ K*Hsq Ω F (grad F)*(volume.real S)^β :=
   h F S ((trunc_smooth b).comp hf) hs hsub hz
 refine (mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hb.le (p*β))).trans ?_
 calc
   _=K*(b^(p*β)*volume.real S^β)*Hsq Ω F (grad F):=by ring
   _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Hsq_nonneg _ _ _)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem dyadic_integral (hΩ:IsBoundedLipschitzDomain Ω) {f:E (N+1)→ℝ}
   (hf:Continuous f) {a α:ℝ} (ha:0< a) (hα:0<α) :
   ∃ J:ℕ,moment Ω f (2+α)≤(2*a)^α*(∫ x in Ω,f x^2) +
     (4:ℝ)^(2+α) * ∑ j∈ Finset.range J,
       scale a j^α*(∫ x in Ω,trunc (scale a j) (f x)^2):=by
 obtain ⟨J,hJ⟩:=scale_large hΩ.2.2.1 hf ha
 refine ⟨J+1,?_⟩
 let F (j:ℕ) (x:E (N+1)):=scale a j^α*trunc (scale a j) (f x)^2
 have hF (j) (_:j∈ Finset.range (J+1)):IntegrableOn (F j) Ω volume :=
   (continuous_int hΩ.2.2.1 (((trunc_smooth _).continuous.comp hf).pow 2)).const_mul _
 have h1:IntegrableOn (fun x=>(2*a)^α*f x^2) Ω volume :=
   (continuous_int hΩ.2.2.1 (hf.pow 2)).const_mul _
 have h2:IntegrableOn (fun x=>(4:ℝ)^(2+α) * ∑ j∈ Finset.range (J+1),F j x) Ω volume :=
   (integrable_finsetSum _ hF).const_mul _
 calc
   _≤∫ x in Ω,(2*a)^α*f x^2 +
       (4:ℝ)^(2+α) * ∑ j∈ Finset.range (J+1),F j x:=by
     apply setIntegral_mono_on
       (continuous_int hΩ.2.2.1 (continuous_moment hf (by positivity:0<2+α)))
       (h1.add h2) hΩ.1.measurableSet
     exact fun x hx=>dyadic_lower ha hα (f x) J (hJ x hx)
   _=_:=by
     rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_finsetSum _ hF]
     simp only [F,integral_const_mul]
theorem gn_smooth (hΩ:IsBoundedLipschitzDomain Ω) (p:ℝ) (hp:0< p) :
   ∃ C:ℝ,0< C∧∀ f:E (N+1)→ℝ,ContDiff ℝ 1 f →
     moment Ω f (2+p*(2/(N+1:ℝ)))≤ C*moment Ω f p^(2/(N+1:ℝ))*Hsq Ω f (grad f):=by
 obtain ⟨K,hK,hM⟩:=truncation_mass hΩ
 obtain ⟨L,hL,hE⟩:=truncation_energy hΩ.2.2.1
 let β:=2/(N+1:ℝ)
 let α:=p*β
 have hα:0<α:=by unfold α β; positivity
 let C:=(4:ℝ)^(2+α)*K*L
 refine ⟨C,by unfold C; positivity, ?_⟩
 intro f hf
 let B:=C*moment Ω f p^β*Hsq Ω f (grad f)
 let Y:=∫ x in Ω,f x^2
 have hbound (a:ℝ) (ha:0< a):moment Ω f (2+α)≤(2*a)^α*Y+B:=by
   obtain ⟨J,hJ⟩:=dyadic_integral hΩ hf.continuous ha hα
   refine hJ.trans (add_le_add le_rfl ?_)
   have hM':=Finset.sum_le_sum (s:=Finset.range J) (fun j _ =>
     hM _ p (scale_pos ha j) hp f hf)
   rw [← Finset.mul_sum] at hM'
   have hpow:=Real.rpow_nonneg (moment_nonneg Ω f p) β
   have ht:=hM'.trans (mul_le_mul_of_nonneg_left (hE a ha J f hf) (mul_nonneg hK.le hpow))
   refine (mul_le_mul_of_nonneg_left ht (by positivity:0≤(4:ℝ)^(2+α))).trans ?_
   unfold B C
   dsimp only [α,β]
   exact le_of_eq (by ring)
 have hc:Continuous (fun a:ℝ=>(2*a)^α*Y+B) :=
   (((continuous_const.mul continuous_id).rpow_const (fun _=>Or.inr hα.le)).mul
     continuous_const).add continuous_const
 have ht:Tendsto (fun a:ℝ=>(2*a)^α*Y+B) (𝓝[>] 0) (𝓝 B):=by
   simpa only [mul_zero,Real.zero_rpow hα.ne',zero_mul,zero_add] using
     hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
 exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin hbound)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem moment_limit (hΩ:Bornology.IsBounded Ω)
   {f:ℕ→ E (N+1)→ℝ} {g:E (N+1)→ℝ} (hf:∀ j,Continuous (f j))
   (hg:MemLp g 2 (volume.restrict Ω))
   (h:Tendsto (fun j=>∫ x in Ω,(f j x-g x)^2) atTop (𝓝 0))
   {p:ℝ} (hp:0< p) {B:ℕ→ℝ} {b:ℝ} (hB:Tendsto B atTop (𝓝 b))
   (hb:∀ j,moment Ω (f j) p≤ B j) :
   IntegrableOn (fun x => |g x| ^ p) Ω volume∧moment Ω g p≤ b:=by
 obtain ⟨σ,hσ,hs⟩:=exists_ae_subseq (fun j=>memLp_two hΩ (hf j)) hg h
 let μ:=volume.restrict Ω
 let F (j:ℕ) (x:E (N+1)):=ENNReal.ofReal (|f (σ j) x| ^ p)
 have hF (j):Measurable (F j) :=
   (continuous_moment (hf (σ j)) hp).measurable.ennreal_ofReal
 have lim:(∫⁻ x,ENNReal.ofReal (|g x| ^ p) ∂μ)≤ ENNReal.ofReal b:=by
   calc
     _=∫⁻ x,liminf (fun j=>F j x) atTop ∂μ:=by
       apply lintegral_congr_ae
       filter_upwards [hs] with x hx
       exact (ENNReal.tendsto_ofReal (hx.abs.rpow_const (Or.inr hp.le))).liminf_eq.symm
     _≤ liminf (fun j=>∫⁻ x,F j x ∂μ) atTop:=lintegral_liminf_le hF
     _≤ liminf (fun j=>ENNReal.ofReal (B (σ j))) atTop:=by
       refine liminf_le_liminf ?_
       apply Eventually.of_forall
       intro j
       have hI:Integrable (fun x => |f (σ j) x| ^ p) μ :=
         continuous_int hΩ (continuous_moment (hf (σ j)) hp)
       have hnn:0 ≤ᵐ[μ] (fun x => |f (σ j) x| ^ p) :=
         Eventually.of_forall fun x=>Real.rpow_nonneg (abs_nonneg _) _
       exact (ofReal_integral_eq_lintegral_ofReal hI hnn).symm.le.trans
         (ENNReal.ofReal_le_ofReal (hb (σ j)))
     _=_:=(ENNReal.tendsto_ofReal (hB.comp hσ.tendsto_atTop)).liminf_eq
 have hnn:0 ≤ᵐ[μ] (fun x => |g x| ^ p) :=
   Eventually.of_forall fun x=>Real.rpow_nonneg (abs_nonneg _) _
 have hm:AEStronglyMeasurable (fun x => |g x| ^ p) μ :=
   (continuous_abs.rpow_const (fun _=>Or.inr hp.le)).comp_aestronglyMeasurable hg.1
 have hb0:=ge_of_tendsto hB (Eventually.of_forall fun j =>
   (moment_nonneg Ω _ _).trans (hb j))
 refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hnn).mpr (lim.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
 unfold moment
 rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
 exact ENNReal.toReal_le_of_le_ofReal hb0 lim
theorem gn_of_moment_convergence (hΩ:IsBoundedLipschitzDomain Ω) (p:ℝ) (hp:0< p)
   (hconv:∀ (φ:ℕ→ E (N+1)→ℝ) (f:E (N+1)→ℝ),(∀ j,Continuous (φ j)) →
     MemLp f 2 (volume.restrict Ω)→ Tendsto (fun j=>∫ x in Ω,(φ j x-f x)^2) atTop (𝓝 0) →
     Tendsto (fun j=>moment Ω (φ j) p) atTop (𝓝 (moment Ω f p))) :
   ∃ C:ℝ,0< C∧∀ (f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ),InGraph Ω f g →
     IntegrableOn (fun x => |f x| ^ (2+p*(2/(N+1:ℝ)))) Ω volume ∧
     moment Ω f (2+p*(2/(N+1:ℝ)))≤ C*moment Ω f p^(2/(N+1:ℝ))*Hsq Ω f g:=by
 obtain ⟨C,hC,h⟩:=gn_smooth hΩ p hp
 refine ⟨C,hC,?_⟩
 rintro f g ⟨hf,hg,φ,hφ,hφf,hφg⟩
 have hb:=hΩ.2.2.1
 have hφc (j):=(hφ j).continuous
 have hE:=(tendsto_dirichlet hb hφ hg hφg).add
   (tendsto_sq_int (fun j=>memLp_two hb (hφc j)) hf hφf)
 have hL:=(hconv φ f hφc hf hφf).rpow_const (p:=2/(N+1:ℝ)) (Or.inr (by positivity))
 exact moment_limit hb hφc hf hφf (by positivity) ((hL.const_mul C).mul hE)
   (fun j=>h _ (hφ j))
theorem gn_two (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ C:ℝ,0< C∧∀ (f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ),InGraph Ω f g →
     IntegrableOn (fun x => |f x| ^ (2+4/(N+1:ℝ))) Ω volume ∧
     (∫ x in Ω, |f x| ^ (2+4/(N+1:ℝ))) ≤
       C*(∫ x in Ω,f x^2)^(2/(N+1:ℝ))*Hsq Ω f g:=by
 have h:=gn_of_moment_convergence hΩ 2 (by norm_num) (by
   intro φ f hφ hf hφf
   simp_rw [moment_two]
   exact tendsto_sq_int (fun j=>memLp_two hΩ.2.2.1 (hφ j)) hf hφf)
 simpa only [show 2*(2/(N+1:ℝ))=4/(N+1:ℝ) by ring,moment_two] using! h
end Sobolev
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
section TimeSlices
variable {S X H:Type*} [MeasurableSpace S] [MeasurableSpace X]
   {μ:Measure X} {ν:Measure S} {f:X×S→ℝ}
theorem strong_measurable_of_inner [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   [CompleteSpace H] [SecondCountableTopology H] {F:S→ H}
   (h:∀ w,AEStronglyMeasurable (fun t=>⟪F t,w⟫) ν) :
   AEStronglyMeasurable F ν:=by
 let:MeasurableSpace H:=borel H
 have:BorelSpace H:=⟨rfl⟩
 obtain ⟨e,he⟩:=TopologicalSpace.exists_dense_seq H
 let m (v:H) (n:ℕ):=⟪v,e n⟫
 have hc:Continuous m:=continuous_pi (fun n=>continuous_id.inner continuous_const)
 have hi:Function.Injective m:=by
   intro x y hxy
   have eq:(fun w:H=>⟪x,w⟫)=(fun w:H=>⟪y,w⟫) :=
     he.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
       (funext fun n=>congrFun hxy n)
   have hz:⟪x-y,x-y⟫ = 0:=by
     rw [inner_sub_left,show ⟪x,x-y⟫ = ⟪y,x-y⟫ from congrFun eq (x-y),sub_self]
   exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
 apply AEMeasurable.aestronglyMeasurable
 apply (hc.measurableEmbedding hi).aemeasurable_comp_iff.mp
 exact aemeasurable_pi_iff.mpr (fun n=>(h (e n)).aemeasurable)
def asSlice (μ:Measure X) (f:X×S→ℝ) (t:S):Lp ℝ 2 μ :=
 asL2 μ (fun x=>f (x,t))
variable [SFinite μ] [IsFiniteMeasure ν]
lemma ae_memL2_slice (hf:MemLp f 2 (μ.prod ν)) :
   ∀ᵐ t ∂ν,MemLp (fun x=>f (x,t)) 2 μ:=by
 filter_upwards [hf.aestronglyMeasurable.prodMk_right,hf.integrable_sq.prod_left_ae]
   with t ht ht'
 exact (memLp_two_iff_integrable_sq ht).mpr ht'
lemma slice_inner_ae (hf:MemLp f 2 (μ.prod ν)) (w:Lp ℝ 2 μ) :
   (fun t=>⟪asSlice μ f t,w⟫) =ᵐ[ν] (fun t=>∫ x,f (x,t)*w x ∂μ):=by
 filter_upwards [ae_memL2_slice hf] with t ht
 exact (congrArg (inner ℝ (asSlice μ f t)) (asL2_coe w).symm).trans
   (asL2_inner ht (Lp.memLp w))
lemma slice_norm_ae (hf:MemLp f 2 (μ.prod ν)) :
   (fun t=>‖asSlice μ f t‖ ^ 2) =ᵐ[ν] (fun t=>∫ x,f (x,t)^2 ∂μ):=by
 filter_upwards [ae_memL2_slice hf] with t ht
 exact asL2_norm_sq ht
variable [MeasureTheory.IsSeparable μ]
lemma asSlice_memL2 (hf:MemLp f 2 (μ.prod ν)):MemLp (asSlice μ f) 2 ν:=by
 have:Fact ((2:ℝ≥0∞) ≠ ∞):=⟨by simp⟩
 have hm:AEStronglyMeasurable (asSlice μ f) ν:=by
   apply strong_measurable_of_inner
   intro w
   have hi:Integrable (fun p=>f p*w p.1) (μ.prod ν) :=
     hf.integrable_mul ((Lp.memLp w).comp_fst ν)
   exact hi.integral_prod_right.aestronglyMeasurable.congr (slice_inner_ae hf w).symm
 exact (memLp_two_iff_integrable_sq_norm hm).mpr
   (hf.integrable_sq.integral_prod_right.congr (slice_norm_ae hf).symm)
end TimeSlices
section HilbertTime
variable {S H K:Type*} [MeasurableSpace S] {ν:Measure S}
   [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   [NormedAddCommGroup K] [InnerProductSpace ℝ K]
lemma l2_inner_integrable {F G:S→ H} (hf:MemLp F 2 ν) (hg:MemLp G 2 ν) :
   Integrable (fun t=>⟪F t,G t⟫) ν:=by
 exact (hf.norm.integrable_mul hg.norm).mono'
   (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
   (Eventually.of_forall fun _=>norm_inner_le_norm _ _)
omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
lemma l2_prod {F:S→ H} {G:S→ K} (hf:MemLp F 2 ν) (hg:MemLp G 2 ν) :
   MemLp (fun t=>WithLp.toLp 2 (F t,G t)) 2 ν:=by
 have hm:=(WithLp.prod_continuous_toLp 2 H K).comp_aestronglyMeasurable
   (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
 apply (memLp_two_iff_integrable_sq_norm hm).mpr
 simp_rw [WithLp.prod_norm_sq_eq_of_L2]
 exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).add
   ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
lemma l2_pi [CompleteSpace H] [SecondCountableTopology H] {n:ℕ}
   {F:S→ Fin n→ H} (hf:∀ i,MemLp (fun t=>F t i) 2 ν) :
   MemLp (fun t=>WithLp.toLp 2 (F t)) 2 ν:=by
 have hm:AEStronglyMeasurable (fun t=>WithLp.toLp 2 (F t)) ν:=by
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
abbrev timeμ (T:ℝ):=(volume:Measure ℝ).restrict (Ioo 0 T)
abbrev ScalarSpace (Ω:Set (E (N+1))):=Lp ℝ 2 (volume.restrict Ω)
abbrev VectorSpace (Ω:Set (E (N+1))):=PiLp 2 (fun _:Fin (N+1)=>ScalarSpace Ω)
abbrev SpatialSpace (Ω:Set (E (N+1))):=WithLp 2 (ScalarSpace Ω×VectorSpace Ω)
lemma cylinder_prod (Ω:Set (E (N+1))) (T:ℝ) :
   cylinder Ω T=(volume.restrict Ω).prod (timeμ T) :=
 (Measure.prod_restrict Ω (Ioo 0 T)).symm
abbrev scalarSlice (Ω:Set (E (N+1))) (u:E (N+1)×ℝ→ℝ) (t:ℝ) :
   ScalarSpace Ω:=asSlice (volume.restrict Ω) u t
def vectorSlice (Ω:Set (E (N+1))) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (t:ℝ) :
   VectorSpace Ω:=WithLp.toLp 2 (fun i=>scalarSlice Ω (fun p=>g p i) t)
def graphSlice (Ω:Set (E (N+1))) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (t:ℝ):SpatialSpace Ω :=
 WithLp.toLp 2 (scalarSlice Ω u t,vectorSlice Ω g t)
lemma scalarSlice_memL2 (hu:MemLp u 2 (cylinder Ω T)) :
   MemLp (scalarSlice Ω u) 2 (timeμ T):=by
 rw [cylinder_prod] at hu
 exact asSlice_memL2 hu
lemma scalarSlice_ae (hu:MemLp u 2 (cylinder Ω T)) :
   ∀ᵐ t ∂timeμ T,MemLp (fun x=>u (x,t)) 2 (volume.restrict Ω):=by
 rw [cylinder_prod] at hu
 exact ae_memL2_slice hu
lemma vectorSlice_memL2 (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T)) :
   MemLp (vectorSlice Ω g) 2 (timeμ T):=by
 have:Fact ((2:ℝ≥0∞) ≠ ∞):=⟨by simp⟩
 exact l2_pi (F:=fun t i=>scalarSlice Ω (fun p=>g p i) t)
   (fun i=>scalarSlice_memL2 (hg i))
lemma vectorSlice_ae (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T)) :
   ∀ᵐ t ∂timeμ T,∀ i,MemLp (fun x=>g (x,t) i) 2 (volume.restrict Ω) :=
 ae_all_iff.mpr (fun i=>scalarSlice_ae (hg i))
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
omit [CompleteSpace V] in
lemma dense_of_orthogonal (B:V →L[ℝ] H)
   (h:∀ x:H,(∀ v, ⟪B v,x⟫ = 0)→ x=0):DenseRange B:=by
 let S:=LinearMap.range B.toLinearMap
 have hs:Sᗮ = ⊥ := by
   apply eq_bot_iff.mpr
   intro x hx
   exact (Submodule.mem_bot ℝ).mpr (h x (fun v =>
     (S.mem_orthogonal x).mp hx (B v) ⟨v,rfl⟩))
 change Dense (S:Set H)
 rw [Submodule.dense_iff_topologicalClosure_eq_top,
   ← S.orthogonal_orthogonal_eq_closure,hs,Submodule.bot_orthogonal_eq_top]
lemma adjoint_contract (B:V →L[ℝ] H) (h:∀ v,‖B v‖ ≤ ‖v‖) (x:H) :
   ‖(B†) x‖ ≤ ‖x‖ := by
 have hb:‖B‖ ≤ 1:=B.opNorm_le_bound zero_le_one
   (fun v=>(h v).trans_eq (one_mul _).symm)
 calc
   _≤‖B†‖ * ‖x‖ := (B†).le_opNorm x
   _≤1*‖x‖ := mul_le_mul_of_nonneg_right
     ((ContinuousLinearMap.adjoint.norm_map B).le.trans hb) (norm_nonneg _)
   _=_:=one_mul _
omit [CompleteSpace V] in
lemma powers_contract (P:V →L[ℝ] V) (h:∀ v,‖P v‖ ≤ ‖v‖) (n:ℕ) (x:V) :
   ‖(P^n) x‖ ≤ ‖x‖ := by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [pow_succ' P,mul_apply_eq_comp]
   exact (h _).trans ih
omit [CompleteSpace V] in
lemma dissipative_contract (P:V →L[ℝ] V)
   (h:∀ v,‖P v‖ ^ 2+‖v-P v‖ ^ 2≤‖v‖ ^ 2) (v:V) :
   ‖P v‖ ≤ ‖v‖ :=
 le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h v)) (norm_nonneg _)
omit [CompleteSpace V] in
lemma dissipative_power (P:V →L[ℝ] V)
   (h:∀ v,‖P v‖ ^ 2+‖v-P v‖ ^ 2≤‖v‖ ^ 2)
   (hd:DenseRange (1-P:V →L[ℝ] V)) (x:V) :
   Tendsto (fun n:ℕ=>(P^n) x) atTop (𝓝 0):=by
 have hc:=dissipative_contract P h
 have hs (y:V):Tendsto (fun n:ℕ=>(P^n) ((1-P:V →L[ℝ] V) y)) atTop (𝓝 0):=by
   let a (n:ℕ):=‖(P^n) y‖ ^ 2
   have ha:Antitone a:=antitone_nat_of_succ_le (by
     intro n
     unfold a
     rw [pow_succ' P,mul_apply_eq_comp]
     exact pow_le_pow_left₀ (norm_nonneg _) (hc _) _)
   have hl:=tendsto_atTop_ciInf ha (show BddBelow (range a) from
     ⟨0,by rintro _ ⟨n,rfl⟩; exact sq_nonneg _⟩)
   have ht:Tendsto (fun n=>a n-a (n+1)) atTop (𝓝 0):=by
     simpa [Function.comp_def] using hl.sub (hl.comp (tendsto_add_atTop_nat 1))
   have hb (n:ℕ):‖(P^n) ((1-P:V →L[ℝ] V) y)‖ ^ 2≤ a n-a (n+1):=by
     unfold a
     rw [sub_apply,one_apply_eq_self,map_sub,
       ← mul_apply_eq_comp, ← pow_succ,pow_succ' P,mul_apply_eq_comp]
     exact le_sub_iff_add_le'.mpr (h _)
   have hsq:=squeeze_zero (fun n=>sq_nonneg _) hb ht
   rw [tendsto_zero_iff_norm_tendsto_zero]
   simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 obtain ⟨y,hy⟩:=hd.exists_dist_lt x (half_pos hε)
 filter_upwards [Metric.tendsto_nhds.mp (hs y) (ε/2) (half_pos hε)] with n hn
 apply lt_of_le_of_lt (dist_triangle _ ((P^n) ((1-P:V →L[ℝ] V) y)) _)
 have hdist:dist ((P^n) x) ((P^n) ((1-P:V →L[ℝ] V) y))<ε/2:=by
   rw [dist_eq_norm, ← map_sub]
   rw [dist_eq_norm] at hy
   exact (powers_contract P hc n _).trans_lt hy
 exact (add_lt_add hdist hn).trans_eq (add_halves ε)
lemma residual_power (B:V →L[ℝ] H) (hB:∀ v,‖B v‖ ≤ ‖v‖)
   (hinj:Function.Injective B) (P:V →L[ℝ] V)
   (heq:∀ v,P v=v-(B†) (B v)) :
   (∀ v,‖P v‖ ≤ ‖v‖)∧∀ v,Tendsto (fun n:ℕ=>(P^n) v) atTop (𝓝 0):=by
 have hd:DenseRange (1-P:V →L[ℝ] V):=by
   apply dense_of_orthogonal
   intro x hx
   specialize hx x
   rw [sub_apply,one_apply_eq_self,heq,
     sub_sub_cancel,adjoint_inner_left,inner_self_eq_zero] at hx
   exact hinj (hx.trans (map_zero B).symm)
 have h (v:V):‖P v‖ ^ 2+‖v-P v‖ ^ 2≤‖v‖ ^ 2:=by
   rw [heq,sub_sub_cancel,norm_sub_sq_real,adjoint_inner_right,
     real_inner_self_eq_norm_sq]
   linarith [pow_le_pow_left₀ (norm_nonneg _) (adjoint_contract B hB (B v)) 2]
 exact ⟨dissipative_contract P h,dissipative_power P h hd⟩
structure EnergyGraph (V H Y:Type*)
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] where
 j:V →L[ℝ] H
 k:V →L[ℝ] Y
 split:∀ v w, ⟪j v,j w⟫ + ⟪k v,k w⟫ = ⟪v,w⟫
 inj:Function.Injective j
 dense:DenseRange j
namespace EnergyGraph
variable (G:EnergyGraph V H Y)
def P:V →L[ℝ] V:=(G.k†) ∘L G.k
def Q:Y →L[ℝ] Y:=G.k ∘L (G.k†)
def R:H →L[ℝ] H:=1-G.j ∘L (G.j†)
lemma P_eq (v:V):G.P v=v-(G.j†) (G.j v):=by
 apply ext_inner_right ℝ
 intro w
 rw [P,ContinuousLinearMap.comp_apply,adjoint_inner_left,inner_sub_left,adjoint_inner_left]
 exact eq_sub_of_add_eq' (G.split v w)
lemma R_eq (x:H):G.R x=x-G.j ((G.j†) x):=rfl
lemma mass_complement (v:V):(G.j†) (G.j v)=v-G.P v:=by
 rw [G.P_eq,sub_sub_cancel]
lemma split_sq (v:V):‖G.j v‖ ^ 2+‖G.k v‖ ^ 2=‖v‖ ^ 2:=by
 simpa only [real_inner_self_eq_norm_sq] using G.split v v
lemma j_contract (v:V):‖G.j v‖ ≤ ‖v‖ := by
 apply le_of_sq_le_sq _ (norm_nonneg _)
 exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (G.split_sq v)
lemma k_contract (v:V):‖G.k v‖ ≤ ‖v‖ := by
 apply le_of_sq_le_sq _ (norm_nonneg _)
 exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (G.split_sq v)
lemma j_adjoint_inj:Function.Injective (G.j†):=by
 intro x y he
 apply ext_inner_right ℝ
 have eq:(fun w:H=>⟪x,w⟫)=(fun w:H=>⟪y,w⟫):=by
   apply G.dense.equalizer (continuous_const.inner continuous_id)
     (continuous_const.inner continuous_id)
   funext v
   exact (adjoint_inner_left G.j v x).symm.trans
     ((congrArg (fun a:V=>⟪a,v⟫) he).trans (adjoint_inner_left G.j v y))
 exact fun w=>congrFun eq w
lemma P_limit (v:V):Tendsto (fun n:ℕ=>(G.P^n) v) atTop (𝓝 0) :=
 (residual_power G.j G.j_contract G.inj G.P G.P_eq).2 v
lemma R_limit (x:H):Tendsto (fun n:ℕ=>(G.R^n) x) atTop (𝓝 0):=by
 apply (residual_power (G.j†) (adjoint_contract G.j G.j_contract) G.j_adjoint_inj G.R ?_).2
 intro w
 rw [ContinuousLinearMap.adjoint_adjoint,G.R_eq]
lemma Q_power (n:ℕ) (y:Y):‖(G.Q^n) y‖ ≤ ‖y‖ :=
 powers_contract G.Q (fun w =>
   (G.k_contract ((G.k†) w)).trans (adjoint_contract G.k G.k_contract w)) n y
lemma k_P (v:V):G.k (G.P v)=G.Q (G.k v):=rfl
lemma P_k (y:Y):G.P ((G.k†) y)=(G.k†) (G.Q y):=rfl
lemma j_P (v:V):G.j (G.P v)=G.R (G.j v):=by
 rw [G.P_eq,map_sub,G.R_eq]
lemma k_P_pow (n:ℕ) (v:V):G.k ((G.P^n) v)=(G.Q^n) (G.k v):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [pow_succ' G.P,pow_succ' G.Q,mul_apply_eq_comp,mul_apply_eq_comp,
     G.k_P,ih]
lemma P_pow_k (n:ℕ) (y:Y):(G.P^n) ((G.k†) y)=(G.k†) ((G.Q^n) y):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [pow_succ' G.P,pow_succ' G.Q,mul_apply_eq_comp,mul_apply_eq_comp,
     ih,G.P_k]
lemma Q_limit (y:Y):Tendsto (fun n:ℕ=>(G.Q^n) y) atTop (𝓝 0):=by
 apply (tendsto_add_atTop_iff_nat 1).mp
 have ht:=(G.k.continuous.tendsto 0).comp (G.P_limit ((G.k†) y))
 rw [map_zero] at ht
 apply ht.congr
 intro n
 rw [Function.comp_apply,G.k_P_pow,pow_succ G.Q,mul_apply_eq_comp]
 rfl
def reg:ℕ→ V →L[ℝ] V
 | 0=>0
 | n+1=>1+G.P*reg n
lemma reg_succ (n:ℕ) (v:V):G.reg (n+1) v=v+G.P (G.reg n v):=by
 rw [reg,add_apply,one_apply_eq_self,mul_apply_eq_comp]
lemma reg_mass (n:ℕ) (v:V) :
   G.reg n ((G.j†) (G.j v))=v-(G.P^n) v:=by
 induction n with
 | zero=>simp [reg]
 | succ n ih =>
   rw [G.reg_succ,ih,G.mass_complement,map_sub,pow_succ' G.P,mul_apply_eq_comp]
   abel
lemma mass_reg (n:ℕ) (v:V) :
   (G.j†) (G.j (G.reg n v))=v-(G.P^n) v:=by
 rw [G.mass_complement]
 induction n with
 | zero=>simp [reg]
 | succ n ih =>
   have h:=congrArg G.P ih
   rw [map_sub] at h
   rw [map_sub] at h
   rw [G.reg_succ,map_add,pow_succ' G.P,mul_apply_eq_comp]
   exact (show v+G.P (G.reg n v)-(G.P v+G.P (G.P (G.reg n v))) =
       v+(G.P (G.reg n v)-G.P (G.P (G.reg n v)))-G.P v by abel).trans
     (by rw [h]; abel)
lemma reg_initial (n:ℕ) (x:H) :
   G.j (G.reg n ((G.j†) x))=x-(G.R^n) x:=by
 induction n with
 | zero=>simp [reg]
 | succ n ih =>
   rw [G.reg_succ,map_add,G.j_P,ih,map_sub,pow_succ' G.R,mul_apply_eq_comp]
   nth_rw 1 [G.R_eq]
   abel
lemma reg_flux (n:ℕ) (y:Y) (v:V) :
   ⟪G.j (G.reg n ((G.k†) y)),G.j v⟫ = ⟪y-(G.Q^n) y,G.k v⟫ := by
 rw [← adjoint_inner_left G.j,G.mass_reg,G.P_pow_k, ← map_sub,adjoint_inner_left]
end EnergyGraph
end Parabolic
end
section
namespace Parabolic
section AbsoluteContinuity
variable {a b T t:ℝ}
lemma ac_by_majorant {A B:Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
   {f:ℝ→ A} {g:ℝ→ B} {K:ℝ}
   (hg:AbsolutelyContinuousOnInterval g a b)
   (h:∀ x∈ uIcc a b,∀ y∈ uIcc a b,dist (f x) (f y)≤ K*dist (g x) (g y)) :
   AbsolutelyContinuousOnInterval f a b:=by
 unfold AbsolutelyContinuousOnInterval at hg ⊢
 apply squeeze_zero' (Eventually.of_forall fun E=>Finset.sum_nonneg fun _ _=>dist_nonneg)
   _ (by simpa only [mul_zero] using hg.const_mul K)
 rw [eventually_inf_principal]
 filter_upwards with E hE
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun i hi=>h _ (hE.1 i hi).1 _ (hE.1 i hi).2
lemma ac_comp {A B:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   [NormedAddCommGroup B] [NormedSpace ℝ B] {f:ℝ→ A} {g:A→ B}
   (hf:AbsolutelyContinuousOnInterval f a b) (hg:ContDiff ℝ 1 g) :
   AbsolutelyContinuousOnInterval (fun t=>g (f t)) a b:=by
 have hc:IsCompact (f '' uIcc a b):=isCompact_Icc.image_of_continuousOn hf.continuousOn
 obtain ⟨K,hK⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
   hg.locallyLipschitz.locallyLipschitzOn
 exact ac_by_majorant (K:=K) hf (fun x hx y hy =>
   hK.dist_le_mul _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy))
lemma ac_primitive {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f:ℝ→ A}
   (hf:IntervalIntegrable f volume a b) :
   AbsolutelyContinuousOnInterval (fun t=>∫ s in a..t,f s) a b:=by
 apply ac_by_majorant (K:=1)
   (hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
 intro x hx y hy
 have h₁:=hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
 have h₂:=hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
 rw [one_mul,dist_eq_norm,Real.dist_eq,
   intervalIntegral.integral_interval_sub_left h₁ h₂,
   intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
 exact intervalIntegral.norm_integral_le_abs_integral_norm
lemma time_integrable {A:Type*} [NormedAddCommGroup A] {F:ℝ→ A}
   (hT:0< T) (hF:MemLp F 2 (timeμ T)):IntervalIntegrable F volume 0 T :=
 (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hF.integrable (by norm_num))
lemma ae_time_primitive {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   [CompleteSpace A] {f:ℝ→ A} (hf:IntervalIntegrable f volume 0 T) :
   ∀ᵐ t ∂timeμ T,HasDerivAt (fun t=>∫ s in (0:ℝ)..t,f s) (f t) t:=by
 apply (ae_restrict_iff' measurableSet_Ioo).mpr
 filter_upwards [hf.ae_hasDerivAt_integral] with x hx
 intro h
 exact hx (Icc_subset_uIcc (Ioo_subset_Icc_self h)) _ left_mem_uIcc
lemma ae_time_mono {P:ℝ→ Prop} (ht:t≤ T) (h:∀ᵐ s ∂timeμ T,P s) :
   ∀ᵐ s ∂timeμ t,P s :=
 h.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl))
lemma ac_time_ftc {f d:ℝ→ℝ} (h:AbsolutelyContinuousOnInterval f 0 T)
   (hd:∀ᵐ s ∂timeμ T,HasDerivAt f (d s) s) (ht:t∈ Icc 0 T) :
   (∫ s in Ioo 0 t,d s)=f t-f 0:=by
 have ht':=h.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
 have hid:=ht'.integral_deriv_eq_sub
 rw [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo] at hid
 exact (integral_congr_ae ((ae_time_mono ht.2 hd).mono fun _ h'=>h'.deriv.symm)).trans hid
end AbsoluteContinuity
lemma uniform_limit_of_error {X A:Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
   {s:Set X} {F:ℕ→ X→ A} {e:ℕ→ℝ}
   (he:Tendsto e atTop (𝓝 0))
   (h:∀ m n,∀ x∈ s,dist (F m x) (F n x)^2≤2*(e m+e n)) :
   ∃ f,TendstoUniformlyOn F f atTop s:=by
 have hc:UniformCauchySeqOn F atTop s:=by
   apply Metric.uniformCauchySeqOn_iff.mpr
   intro ε hε
   obtain ⟨N,hN⟩:=eventually_atTop.1 (he.eventually
     (gt_mem_nhds (show 0<ε^2/4 by positivity)))
   refine ⟨N,fun m hm n hn x hx => ?_⟩
   apply lt_of_pow_lt_pow_left₀ 2 hε.le
   exact (h m n x hx).trans_lt (by linarith [hN m hm,hN n hn])
 let f:=fun x=>limUnder atTop (fun n=>F n x)
 exact ⟨f,hc.tendstoUniformlyOn_of_tendsto (fun x hx =>
   (hc.cauchySeq hx).tendsto_limUnder)⟩
section TimeBounds
variable {A:Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
   {T t:ℝ} {a b:ℝ→ A}
lemma sq_sub_norm (x y:A):‖x-y‖ ^ 2≤2*(‖x‖ ^ 2+‖y‖ ^ 2):=by
 rw [norm_sub_sq_real]
 have h:=sq_nonneg ‖x+y‖
 rw [norm_add_sq_real] at h
 linarith
lemma pair_error (x y z w:A) :
   -(2 * ⟪x-y,z-w⟫)≤2*((‖x‖ ^ 2+‖z‖ ^ 2)+(‖y‖ ^ 2+‖w‖ ^ 2)):=by
 have h:=sq_nonneg ‖(x-y)+(z-w)‖
 rw [norm_add_sq_real] at h
 linarith [sq_sub_norm x y,sq_sub_norm z w]
omit [InnerProductSpace ℝ A] in
lemma time_norm_sq_integrable (ha:MemLp a 2 (timeμ T)) :
   Integrable (fun s=>‖a s‖ ^ 2) (timeμ T) :=
 (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
lemma timeMeasure_le (ht:t≤ T):timeμ t≤ timeμ T :=
 Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl
lemma dominated_time_bound {s d:ℝ→ℝ} (ht:t≤ T) (hd:Integrable d (timeμ T))
   (hn:∀ x,0≤ d x) (hs:∀ᵐ x ∂timeμ T,s x≤ d x) :
   (∫ x in Ioo 0 t,s x)≤∫ x in Ioo 0 T,d x:=by
 by_cases hi:Integrable s (timeμ t)
 · exact (integral_mono_ae hi (hd.mono_measure (timeMeasure_le ht))
     (ae_time_mono ht hs)).trans
     (integral_mono_measure (timeMeasure_le ht) (Eventually.of_forall hn) hd)
 rw [integral_undef hi]
 exact integral_nonneg hn
lemma decay_norm_integral (P:A →L[ℝ] A) (hp:∀ n x,‖(P^n) x‖ ≤ ‖x‖)
   (hl:∀ x,Tendsto (fun n:ℕ=>(P^n) x) atTop (𝓝 0))
   (ha:MemLp a 2 (timeμ T)) :
   Tendsto (fun n:ℕ=>∫ s in Ioo 0 T,‖(P^n) (a s)‖ ^ 2) atTop (𝓝 0):=by
 have he:=tendsto_integral_of_dominated_convergence
   (F:=fun n s=>‖(P^n) (a s)‖ ^ 2) (f:=fun _=>(0:ℝ))
   (fun s=>‖a s‖ ^ 2)
   (fun n=>(((P^n).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable).norm.pow
     (2:ℕ)))
   (time_norm_sq_integrable ha)
   (fun n=>Eventually.of_forall fun s=>by
     rw [Real.norm_of_nonneg (sq_nonneg _)]
     exact pow_le_pow_left₀ (norm_nonneg _) (hp n _) 2)
   (Eventually.of_forall fun s=>by simpa using (hl (a s)).norm.pow 2)
 simpa only [integral_zero] using he
end TimeBounds
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma ac_linear {A B:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   [NormedAddCommGroup B] [NormedSpace ℝ B] {f:ℝ→ A} {a b:ℝ}
   (L:A →L[ℝ] B) (hf:AbsolutelyContinuousOnInterval f a b) :
   AbsolutelyContinuousOnInterval (fun t=>L (f t)) a b :=
 ac_by_majorant (K:=‖L‖) hf (fun x _ y _=>L.lipschitz.dist_le_mul (f x) (f y))
lemma ac_constant {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   (x:A) (a b:ℝ):AbsolutelyContinuousOnInterval (fun _:ℝ=>x) a b :=
 contDiff_const.contDiffOn.absolutelyContinuousOnInterval
namespace EnergyGraph
structure Evolution (G:EnergyGraph V H Y) (T:ℝ) (x:H)
   (v:ℝ→ V) (F:ℝ→ Y):Prop where
 pos:0< T
 state:MemLp v 2 (timeμ T)
 flux:MemLp F 2 (timeμ T)
 weak:∀ᵐ t ∂timeμ T,(G.j†) x-(G.k†) (∫ s in (0:ℝ)..t,F s)=(G.j†) (G.j (v t))
variable (G:EnergyGraph V H Y)
def regular (x:H) (F:ℝ→ Y) (n:ℕ) (t:ℝ):V :=
 G.reg n ((G.j†) x-(G.k†) (∫ s in (0:ℝ)..t,F s))
def velocity (F:ℝ→ Y) (n:ℕ) (t:ℝ):V :=
 -(G.reg n ((G.k†) (F t)))
def value (x:H) (F:ℝ→ Y) (n:ℕ) (t:ℝ):H :=
 G.j (G.regular x F n t)
def filtered (n:ℕ) (y:Y):Y:=y-(G.Q^n) y
lemma value_zero (x:H) (F:ℝ→ Y) (n:ℕ) :
   G.value x F n 0=x-(G.R^n) x:=by
 simp only [value,regular,intervalIntegral.integral_same,map_zero,sub_zero,G.reg_initial]
lemma velocity_pair (F:ℝ→ Y) (n:ℕ) (s:ℝ) (w:V) :
   ⟪G.j (G.velocity F n s),G.j w⟫ = -⟪G.filtered n (F s),G.k w⟫ := by
 rw [velocity,map_neg,inner_neg_left,G.reg_flux,filtered]
lemma filtered_norm (n:ℕ) (y:Y):‖G.filtered n y‖ ≤ 2*‖y‖ := by
 rw [filtered,two_mul]
 exact (norm_sub_le _ _).trans (add_le_add le_rfl (G.Q_power n y))
lemma filtered_limit (y:Y):Tendsto (fun n=>G.filtered n y) atTop (𝓝 y):=by
 simpa only [filtered,sub_zero] using (tendsto_const_nhds (x:=y)).sub (G.Q_limit y)
variable {G} {T:ℝ} {x:H} {v:ℝ→ V} {F:ℝ→ Y}
namespace Evolution
variable (h:G.Evolution T x v F)
include h
lemma regular_ac (n:ℕ) :
   AbsolutelyContinuousOnInterval (G.regular x F n) 0 T:=by
 unfold regular
 exact ac_linear (G.reg n) ((ac_constant ((G.j†) x) 0 T).fun_sub
   (ac_linear (G.k†) (ac_primitive (time_integrable h.pos h.flux))))
lemma value_ac (n:ℕ) :
   AbsolutelyContinuousOnInterval (G.value x F n) 0 T:=by
 unfold value
 exact ac_linear G.j (h.regular_ac n)
lemma regular_derivative (n:ℕ) :
   ∀ᵐ t ∂timeμ T,HasDerivAt (G.regular x F n) (G.velocity F n t) t:=by
 filter_upwards [ae_time_primitive (time_integrable h.pos h.flux)] with t ht
 have hh:=((G.k†).hasFDerivAt.comp_hasDerivAt t ht).const_sub ((G.j†) x)
 have h':=(G.reg n).hasFDerivAt.comp_hasDerivAt t hh
 rw [map_neg] at h'
 exact h'
lemma value_derivative (n:ℕ) :
   ∀ᵐ t ∂timeμ T,HasDerivAt (G.value x F n) (G.j (G.velocity F n t)) t:=by
 filter_upwards [h.regular_derivative n] with t ht
 exact G.j.hasFDerivAt.comp_hasDerivAt t ht
lemma regular_ae :
   ∀ᵐ t ∂timeμ T,∀ n,G.regular x F n t=v t-(G.P^n) (v t):=by
 filter_upwards [h.weak] with t ht
 intro n
 rw [regular,ht,G.reg_mass]
lemma grad_ae :
   ∀ᵐ t ∂timeμ T,∀ n,G.k (G.regular x F n t)=G.filtered n (G.k (v t)):=by
 filter_upwards [h.regular_ae] with t ht
 intro n
 rw [ht,map_sub,G.k_P_pow,filtered]
lemma regular_limit :
   ∀ᵐ t ∂timeμ T,Tendsto (fun n=>G.regular x F n t) atTop (𝓝 (v t)):=by
 filter_upwards [h.regular_ae] with t ht
 simp_rw [ht]
 simpa only [sub_zero] using (tendsto_const_nhds (x:=v t)).sub (G.P_limit (v t))
lemma difference_energy (m n:ℕ) {t:ℝ} (ht:t∈ Icc 0 T) :
   (∫ s in Ioo 0 t, -(2 * ⟪(G.Q^m) (F s)-(G.Q^n) (F s),
     (G.Q^m) (G.k (v s))-(G.Q^n) (G.k (v s))⟫)) =
     ‖G.value x F m t-G.value x F n t‖ ^ 2 -
     ‖G.value x F m 0-G.value x F n 0‖ ^ 2:=by
 apply ac_time_ftc (ac_comp ((h.value_ac m).fun_sub (h.value_ac n)) (contDiff_norm_sq ℝ))
   _ ht
 filter_upwards [h.value_derivative m,h.value_derivative n,h.grad_ae] with s hm hn hg
 convert (hm.fun_sub hn).norm_sq using 1
 conv_rhs =>
   rw [real_inner_comm,value,value, ← map_sub G.j (G.regular x F m s) (G.regular x F n s),
     inner_sub_left,G.velocity_pair,
     G.velocity_pair,map_sub,hg,hg]
 simp only [filtered,inner_sub_left,inner_sub_right]
 ring
end Evolution
end EnergyGraph
namespace EnergyGraph
def errorRate (G:EnergyGraph V H Y) (v:ℝ→ V) (F:ℝ→ Y) (n:ℕ) (s:ℝ) :=
 ‖(G.Q^n) (F s)‖ ^ 2+‖(G.Q^n) (G.k (v s))‖ ^ 2
def errorTotal (G:EnergyGraph V H Y) (T:ℝ) (x:H) (v:ℝ→ V) (F:ℝ→ Y) (n:ℕ) :=
 ‖(G.R^n) x‖ ^ 2 + ∫ s in Ioo 0 T,G.errorRate v F n s
variable {G:EnergyGraph V H Y} {T:ℝ} {x:H} {v:ℝ→ V} {F:ℝ→ Y}
namespace Evolution
variable (h:G.Evolution T x v F)
include h
lemma rate_integrable (n:ℕ):Integrable (G.errorRate v F n) (timeμ T) :=
 (time_norm_sq_integrable (h.flux.continuousLinearMap_comp (G.Q^n))).add
   (time_norm_sq_integrable ((h.state.continuousLinearMap_comp G.k).continuousLinearMap_comp
     (G.Q^n)))
lemma error_limit:Tendsto (G.errorTotal T x v F) atTop (𝓝 0):=by
 have h₁:=decay_norm_integral G.Q G.Q_power G.Q_limit h.flux
 have h₂:=decay_norm_integral G.Q G.Q_power G.Q_limit
   (h.state.continuousLinearMap_comp G.k)
 have ht:=((G.R_limit x).norm.pow 2).add (h₁.add h₂)
 simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
   zero_add] at ht
 apply ht.congr
 intro n
 exact congrArg (_ + ·) (integral_add
   (time_norm_sq_integrable (h.flux.continuousLinearMap_comp (G.Q^n)))
   (time_norm_sq_integrable ((h.state.continuousLinearMap_comp G.k).continuousLinearMap_comp
     (G.Q^n)))).symm
lemma difference_bound (m n:ℕ) {t:ℝ} (ht:t∈ Icc 0 T) :
   dist (G.value x F m t) (G.value x F n t)^2 ≤
     2*(G.errorTotal T x v F m+G.errorTotal T x v F n):=by
 have he:=h.difference_energy m n ht
 have hd:Integrable (fun s=>2*(G.errorRate v F m s+G.errorRate v F n s))
     (timeμ T):=((h.rate_integrable m).add (h.rate_integrable n)).const_mul 2
 have hl:=dominated_time_bound (s:=fun s => -(2 *
     ⟪(G.Q^m) (F s)-(G.Q^n) (F s),
       (G.Q^m) (G.k (v s))-(G.Q^n) (G.k (v s))⟫))
   ht.2 hd (by intro s; unfold errorRate; positivity)
   (Eventually.of_forall fun s=>pair_error _ _ _ _)
 rw [he,integral_const_mul,integral_add (h.rate_integrable m) (h.rate_integrable n),
   G.value_zero,G.value_zero,sub_sub_sub_cancel_left] at hl
 rw [dist_eq_norm]
 unfold errorTotal
 linarith [sq_sub_norm ((G.R^n) x) ((G.R^m) x)]
lemma uniform_value_limit :
   ∃ u:ℝ→ H,TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T) :=
 uniform_limit_of_error h.error_limit (fun m n _ ht=>h.difference_bound m n ht)
theorem continuous_representative :
   ∃ u:ℝ→ H,ContinuousOn u (Icc 0 T)∧u 0=x ∧
     u =ᵐ[timeμ T] (fun t=>G.j (v t)) ∧
     TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T):=by
 obtain ⟨u,hu⟩:=h.uniform_value_limit
 refine ⟨u,hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
   (h.value_ac n).continuousOn.mono Icc_subset_uIcc)), ?_, ?_,hu⟩
 · apply tendsto_nhds_unique (hu.tendsto_at (left_mem_Icc.mpr h.pos.le))
   simp_rw [G.value_zero]
   simpa only [sub_zero] using (tendsto_const_nhds (x:=x)).sub (G.R_limit x)
 filter_upwards [h.regular_limit,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=(0:ℝ)) (b:=T))] with t hl ht
 exact tendsto_nhds_unique (hu.tendsto_at (Ioo_subset_Icc_self ht))
   ((G.j.continuous.tendsto _).comp hl)
end Evolution
end EnergyGraph
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
section Moments
variable {m n:ℝ→ℝ} {a b c:ℝ}
lemma primitive_by_parts (hab:a< b) (hn:IntegrableOn n (Ioo a b))
   (c:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ 1 η) (hz:η b=0) :
   (∫ t in Ioo a b,(c - ∫ s in a..t,n s)*deriv η t) =
     (∫ t in Ioo a b,n t*η t)-c*η a:=by
 let f:=fun t=>c - ∫ s in a..t,n s
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
 have hf:AbsolutelyContinuousOnInterval f a b:=(ac_constant c a b).fun_sub (ac_primitive hi)
 have h:=hf.integral_mul_deriv_eq_deriv_mul hη.contDiffOn.absolutelyContinuousOnInterval
 rw [hz,mul_zero,show f a=c by simp [f],intervalIntegral.integral_of_le hab.le,
   intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo,
   integral_Ioc_eq_integral_Ioo] at h
 have he:(∫ t in Ioo a b,deriv f t*η t) = -(∫ t in Ioo a b,n t*η t):=by
   rw [← integral_neg]
   apply integral_congr_ae
   apply (ae_restrict_iff' measurableSet_Ioo).mpr
   filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
   have hd:HasDerivAt f (-n t) t :=
     (ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) a left_mem_uIcc).const_sub c
   rw [hd.deriv,neg_mul]
 rw [he] at h
 exact h.trans (by ring)
lemma continuous_primitive {f:ℝ→ℝ} (hf:Continuous f) (a:ℝ) :
   ContDiff ℝ 1 (fun t=>∫ s in a..t,f s)∧deriv (fun t=>∫ s in a..t,f s)=f:=by
 have hd (t:ℝ):HasDerivAt (fun t=>∫ s in a..t,f s) (f t) t :=
   intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
     hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
 have he:=funext (fun t=>(hd t).deriv)
 exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t=>(hd t).differentiableAt,by rw [he]; exact hf⟩,
   he⟩
lemma scalar_moment (hab:a< b) (hm:IntegrableOn m (Ioo a b))
   (hn:IntegrableOn n (Ioo a b))
   (h:∀ η,ContDiff ℝ 1 η→η b=0 →
     (∫ t in Ioo a b,m t*deriv η t)=(∫ t in Ioo a b,n t*η t)-c*η a) :
   ∀ᵐ t ∂volume.restrict (Ioo a b),m t=c - ∫ s in a..t,n s:=by
 let f:=fun t=>c - ∫ s in a..t,n s
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
 have hf:AbsolutelyContinuousOnInterval f a b:=(ac_constant c a b).fun_sub (ac_primitive hi)
 have hf':IntegrableOn f (Ioo a b) :=
   (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hf.continuousOn.intervalIntegrable
 have hz:∀ᵐ t ∂volume.restrict (Ioo a b),(m-f) t=0:=by
   have hi':=(hm.sub hf').integrableOn (s:=Ioo a b)
   have hz:=isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
     hi'.locallyIntegrableOn (by
       intro g hg _ _
       obtain ⟨hη,hη'⟩:=continuous_primitive hg.continuous b
       have he:=(h _ hη (by simp)).trans
         (primitive_by_parts hab hn c hη (by simp)).symm
       rw [hη'] at he
       have hmul (w:ℝ→ℝ) (hw:IntegrableOn w (Ioo a b)) :
           IntegrableOn (fun t=>w t*g t) (Ioo a b) :=
         hw.mul_continuousOn_of_subset hg.continuous.continuousOn measurableSet_Ioo
           isCompact_Icc Ioo_subset_Icc_self
       change (∫ t in Ioo a b,m t*g t)=∫ t in Ioo a b,f t*g t at he
       simp only [Pi.sub_apply,smul_eq_mul,mul_comm (g _),sub_mul]
       rw [integral_sub (hmul m hm) (hmul f hf'),he,sub_self])
   filter_upwards [hz,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=b))]
     with t ht ht'
   exact ht ht'
 exact hz.mono fun _ h'=>sub_eq_zero.mp h'
end Moments
lemma grad_continuous (hφ:ContDiff ℝ 1 φ₀) (i:Fin (N+1)) :
   Continuous (fun x=>Sobolev.grad φ₀ x i) :=
 (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma grad_memL2 (hΩ:Bornology.IsBounded Ω) (hφ:ContDiff ℝ 1 φ₀) (i:Fin (N+1)) :
   MemLp (fun x=>Sobolev.grad φ₀ x i) 2 (volume.restrict Ω) :=
 contL2 hΩ (grad_continuous hφ i)
lemma slice_grad (hφ:ContDiff ℝ 1 φ) (x:E (N+1)) (t:ℝ) (i:Fin (N+1)) :
   Sobolev.grad (fun y=>φ (y,t)) x i=partialX φ (x,t) i:=by
 have h:=(hφ.differentiable one_ne_zero (x,t)).hasFDerivAt.comp x
   ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x))
 unfold Sobolev.grad
 change fderiv ℝ (φ∘fun y=>(id y,t)) x (EuclideanSpace.single i 1)=_
 rw [h.fderiv]
 rfl
def tensor (φ₀:E (N+1)→ℝ) (η:ℝ→ℝ) (p:E (N+1)×ℝ):ℝ :=
 φ₀ p.1*η p.2
lemma tensor_smooth (hφ:ContDiff ℝ 1 φ₀) (hη:ContDiff ℝ 1 η) :
   ContDiff ℝ 1 (tensor φ₀ η):=(hφ.comp contDiff_fst).mul (hη.comp contDiff_snd)
lemma tensor_partialT (hφ:ContDiff ℝ 1 φ₀) (hη:ContDiff ℝ 1 η) (p:E (N+1)×ℝ) :
   partialT (tensor φ₀ η) p=φ₀ p.1*deriv η p.2 :=
 (time_derivative (tensor_smooth hφ hη) p.1 p.2).unique
   ((hη.differentiable one_ne_zero p.2).hasDerivAt.const_mul (φ₀ p.1))
lemma tensor_partialX (hφ:ContDiff ℝ 1 φ₀) (hη:ContDiff ℝ 1 η)
   (p:E (N+1)×ℝ) (i:Fin (N+1)) :
   partialX (tensor φ₀ η) p i=Sobolev.grad φ₀ p.1 i*η p.2:=by
 rw [← slice_grad (tensor_smooth hφ hη) p.1 p.2 i]
 change fderiv ℝ (fun y=>φ₀ y*η p.2) p.1 (EuclideanSpace.single i 1)=_
 rw [((hφ.differentiable one_ne_zero p.1).hasFDerivAt.mul_const (η p.2)).fderiv,
   smul_apply,smul_eq_mul,mul_comm]
 rfl
lemma spatial_prod_eq (Ω:Set (E (N+1))) (I:Set ℝ) :
   (volume.restrict (Ω ×ˢ I))=(volume.restrict Ω).prod (volume.restrict I) :=
 (Measure.prod_restrict Ω I).symm
lemma time_integral_of_product {I:Set ℝ} (hu:IntegrableOn u (Ω ×ˢ I)) :
   IntegrableOn (fun t=>∫ x in Ω,u (x,t)) I:=by
 unfold IntegrableOn at hu
 rw [spatial_prod_eq] at hu
 exact hu.integral_prod_right
lemma time_separate {I:Set ℝ} {f:E (N+1)×ℝ→ℝ} {z:ℝ→ℝ}
   (hu:IntegrableOn u (Ω ×ˢ I)) (h:∀ p,u p=f p*z p.2) :
   (∫ p in Ω ×ˢ I,u p)=∫ t in I,(∫ x in Ω,f (x,t))*z t:=by
 unfold IntegrableOn at hu
 rw [spatial_prod_eq] at hu ⊢
 rw [integral_prod_symm _ hu]
 apply integral_congr_ae
 filter_upwards with t
 simp_rw [h,integral_mul_const]
lemma tensor_terms (hΩ:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hφ:ContDiff ℝ 1 φ₀) (hη:ContDiff ℝ 1 η) :
   (∫ p in Ω ×ˢ Ioo a b,u p*partialT (tensor φ₀ η) p) =
     (∫ t in Ioo a b,(∫ x in Ω,u (x,t)*φ₀ x)*deriv η t) ∧
   (∫ p in Ω ×ˢ Ioo a b,∑ i,F p i*partialX (tensor φ₀ η) p i) =
     (∫ t in Ioo a b,(∫ x in Ω,∑ i,F (x,t) i*Sobolev.grad φ₀ x i)*η t):=by
 have hb:=hΩ.prod (Metric.isBounded_Ioo a b)
 have hs:=tensor_smooth hφ hη
 constructor
 · refine time_separate (f:=fun p=>u p*φ₀ p.1) (z:=deriv η)
     (hu.integrable_mul (contL2 hb (continuous_partialT hs))) ?_
   intro p
   rw [tensor_partialT hφ hη,mul_assoc]
 · refine time_separate (f:=fun p=>∑ i,F p i*Sobolev.grad φ₀ p.1 i) (z:=η)
     (integrable_finsetSum _ fun i _=>(hF i).integrable_mul
       (contL2 hb (continuous_partialX hs i))) ?_
   intro p
   simp_rw [Finset.sum_mul,tensor_partialX hφ hη,mul_assoc]
lemma tensor_moments_integrable (hΩ:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hφ:ContDiff ℝ 1 φ₀) :
   IntegrableOn (fun t=>∫ x in Ω,u (x,t)*φ₀ x) (Ioo a b) ∧
   IntegrableOn (fun t=>∫ x in Ω,∑ i,F (x,t) i*Sobolev.grad φ₀ x i) (Ioo a b):=by
 have hb:=hΩ.prod (Metric.isBounded_Ioo a b)
 constructor
 · apply time_integral_of_product (u:=fun p=>u p*φ₀ p.1)
   exact hu.integrable_mul (contL2 hb (hφ.continuous.comp continuous_fst))
 · apply time_integral_of_product (u:=fun p=>∑ i,F p i*Sobolev.grad φ₀ p.1 i)
   exact integrable_finsetSum _ fun i _=>(hF i).integrable_mul
     (contL2 hb ((grad_continuous hφ i).comp continuous_fst))
theorem Neumann.moment (h:Neumann Ω T u₀ u F) (hΩ:Bornology.IsBounded Ω)
   (hT:0< T) (_hu₀:MemLp u₀ 2 (volume.restrict Ω))
   (hu:MemLp u 2 (cylinder Ω T))
   (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   {φ:E (N+1)→ℝ} (hφ:ContDiff ℝ 1 φ) :
   ∀ᵐ t ∂timeμ T,(∫ x in Ω,u (x,t)*φ x)=(∫ x in Ω,u₀ x*φ x) -
     ∫ s in (0:ℝ)..t,∫ x in Ω,∑ i,F (x,s) i*Sobolev.grad φ x i:=by
 obtain ⟨hm,hn⟩:=tensor_moments_integrable (a:=0) (b:=T) hΩ hu hF hφ
 apply scalar_moment hT hm hn
 intro η hη hz
 obtain ⟨hl,hr⟩:=tensor_terms (a:=0) (b:=T) hΩ hu hF hφ hη
 have he:=h (tensor φ η) (tensor_smooth hφ hη) (by intro x _; simp [tensor,hz])
 have h₀:(∫ x in Ω,u₀ x*tensor φ η (x,0))=(∫ x in Ω,u₀ x*φ x)*η 0:=by
   simp_rw [tensor, ← mul_assoc,integral_mul_const]
 rw [spaceTime,hl,hr,h₀] at he
 exact he
end Parabolic
end
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def SliceGraph (Ω:Set (E (N+1))) (I:Set ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 MemLp u 2 (volume.restrict (Ω ×ˢ I)) ∧
 (∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ I))) ∧
 ∀ᵐ t ∂volume.restrict I,InGraph Ω (fun x=>u (x,t)) (fun x=>g (x,t))
end Sobolev
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
abbrev StateData (Ω:Set (E (N+1))):=WithLp 2 (ScalarSpace Ω×SpatialSpace Ω)
variable {f:E (N+1)→ℝ} {d:E (N+1)→ Fin (N+1)→ℝ}
def stateData (Ω:Set (E (N+1))) (f:E (N+1)→ℝ)
   (d:E (N+1)→ Fin (N+1)→ℝ):StateData Ω :=
 WithLp.toLp 2 (asL2 (volume.restrict Ω) f,jet (volume.restrict Ω) (volume.restrict Ω) f d)
def smoothStates (hΩ:Bornology.IsBounded Ω):Submodule ℝ (StateData Ω) where
 carrier:={z | ∃ f,ContDiff ℝ 1 f∧stateData Ω f (Sobolev.grad f)=z}
 zero_mem':=by
   refine ⟨0,contDiff_const,?_⟩
   have he:Sobolev.grad (N:=N) 0=0:=by
     funext x i
     simp [Sobolev.grad]
   rw [stateData,he,asL2_zero,jet_zero]
   rfl
 add_mem':=by
   rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
   refine ⟨f+g,hf.add hg,?_⟩
   have he:Sobolev.grad (f+g)=Sobolev.grad f+Sobolev.grad g:=by
     funext x i
     rw [Sobolev.grad,fderiv_add (hf.differentiable one_ne_zero x)
       (hg.differentiable one_ne_zero x)]
     rfl
   rw [he]
   have h₁:=contL2 (μ:=volume) hΩ hf.continuous
   have h₂:=contL2 (μ:=volume) hΩ hg.continuous
   exact WithLp.ofLp_injective 2 (Prod.ext (asL2_add h₁ h₂)
     (jet_add h₁ h₂ (grad_memL2 hΩ hf) (grad_memL2 hΩ hg)))
 smul_mem':=by
   rintro c _ ⟨f,hf,rfl⟩
   refine ⟨c•f,contDiff_const.smul hf,?_⟩
   have he:Sobolev.grad (c•f)=c•Sobolev.grad f:=by
     funext x i
     rw [Sobolev.grad,fderiv_const_smul_field c]
     rfl
   rw [he]
   have h₁:=contL2 (μ:=volume) hΩ hf.continuous
   exact WithLp.ofLp_injective 2 (Prod.ext (asL2_smul c h₁)
     (jet_smul c h₁ (grad_memL2 hΩ hf)))
def stateGraph (hΩ:Bornology.IsBounded Ω):Submodule ℝ (StateData Ω) :=
 (smoothStates hΩ).topologicalClosure
abbrev State (hΩ:Bornology.IsBounded Ω) := ↥(stateGraph hΩ)
instance stateComplete (hΩ:Bornology.IsBounded Ω):CompleteSpace (State hΩ) :=
 (smoothStates hΩ).isClosed_topologicalClosure.completeSpace_coe
def stateValue (hΩ:Bornology.IsBounded Ω):State hΩ →L[ℝ] ScalarSpace Ω :=
 (WithLp.fstL 2 ℝ _ _).comp (stateGraph hΩ).subtypeL
def stateBlock (hΩ:Bornology.IsBounded Ω):State hΩ →L[ℝ] SpatialSpace Ω :=
 (WithLp.sndL 2 ℝ _ _).comp (stateGraph hΩ).subtypeL
lemma state_equal_coord {hΩ:Bornology.IsBounded Ω} (z:State hΩ) :
   (stateBlock hΩ z).fst=stateValue hΩ z:=by
 let s:={x:StateData Ω | x.snd.fst=x.fst}
 have hc:IsClosed s:=isClosed_eq
   ((WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _))
   (WithLp.continuous_fst 2 _ _)
 have hs:(smoothStates hΩ:Set (StateData Ω))⊆ s:=by
   rintro _ ⟨f,hf,rfl⟩
   rfl
 exact closure_minimal hs hc z.property
def smoothState (hΩ:Bornology.IsBounded Ω) (hf:ContDiff ℝ 1 f):State hΩ :=
 ⟨stateData Ω f (Sobolev.grad f),(smoothStates hΩ).le_topologicalClosure ⟨f,hf,rfl⟩⟩
lemma state_approx {hΩ:Bornology.IsBounded Ω} (z:State hΩ) :
   ∃ f:ℕ→ E (N+1)→ℝ,(∀ n,ContDiff ℝ 1 (f n)) ∧
     Tendsto (fun n=>stateData Ω (f n) (Sobolev.grad (f n))) atTop (𝓝 z.val):=by
 obtain ⟨F,hF,hl⟩:=mem_closure_iff_seq_limit.mp
   (show z.val∈ closure (smoothStates hΩ:Set (StateData Ω)) from z.property)
 choose f hf he using (show ∀ j,∃ f,ContDiff ℝ 1 f ∧
   stateData Ω f (Sobolev.grad f)=F j from hF)
 exact ⟨f,hf,hl.congr fun n=>(he n).symm⟩
lemma state_inGraph {hΩ:Bornology.IsBounded Ω} (z:State hΩ) :
   Sobolev.InGraph Ω (stateValue hΩ z) (fun x i=>(stateBlock hΩ z).snd i x):=by
 obtain ⟨f,hf,hl⟩:=state_approx z
 refine ⟨Lp.memLp _,fun i=>Lp.memLp _,f,hf, ?_⟩
 apply jet_limit (F:=f) (V:=fun n=>Sobolev.grad (f n))
   (fun n=>contL2 hΩ (hf n).continuous) (fun n=>grad_memL2 hΩ (hf n))
   (Lp.memLp (stateValue hΩ z)) (fun i=>Lp.memLp ((stateBlock hΩ z).snd i))
 rw [← state_equal_coord,jet_rep]
 exact ((WithLp.continuous_snd 2 _ _).tendsto _).comp hl
lemma state_of_inGraph (hΩ:Bornology.IsBounded Ω) (h:Sobolev.InGraph Ω f d) :
   stateData Ω f d∈ stateGraph hΩ:=by
 obtain ⟨hf,hd,φ,hφ,hl,hl'⟩:=h
 have h₁:=(asL2_tendsto_iff φ
   (fun n=>contL2 hΩ (hφ n).continuous) hf).mpr hl
 have h₂ (i:Fin (N+1)):=(asL2_tendsto_iff
   (fun n x=>Sobolev.grad (φ n) x i) (fun n=>grad_memL2 hΩ (hφ n) i) (hd i)).mpr (hl' i)
 have h₃:Tendsto
     (fun n=>WithLp.toLp 2 (fun i=>asL2 (volume.restrict Ω)
       (fun x=>Sobolev.grad (φ n) x i))) atTop
     (𝓝 (WithLp.toLp 2 (fun i=>asL2 (volume.restrict Ω) (fun x=>d x i)))) :=
   ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h₂)
 have h₄:=((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₃)
 change stateData Ω f d∈ closure (smoothStates hΩ:Set (StateData Ω))
 apply mem_closure_of_tendsto
   (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₄))
 exact Eventually.of_forall fun n=>⟨φ n,hφ n,rfl⟩
lemma smooth_spatial_slice_ibp {φ ψ:E (N+1)→ℝ} (hφ:ContDiff ℝ 1 φ)
   (hψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ)
   (hs:tsupport ψ⊆Ω) (i:Fin (N+1)) :
   (∫ p in Ω,φ p*Sobolev.grad ψ p i) =
     - ∫ p in Ω,Sobolev.grad φ p i*ψ p:=by
 have hψ':HasCompactSupport (fun p=>Sobolev.grad ψ p i) :=
   (hc.fderiv ℝ).comp_left (g:=fun f:E (N+1) →L[ℝ] ℝ =>
     f (EuclideanSpace.single i 1)) rfl
 have hz (p) (hp:p∉Ω):ψ p=0 :=
   not_ne_iff.mp (fun hn=>hp (hs (subset_tsupport ψ hn)))
 have hz' (p) (hp:p∉Ω):Sobolev.grad ψ p i=0:=by
   have h:fderiv ℝ ψ p=0:=not_ne_iff.mp
     (fun hn=>hp (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
   rw [Sobolev.grad,h]
   rfl
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero
       (f:=fun p=>φ p*Sobolev.grad ψ p i) (fun p hp=>by rw [hz' p hp,mul_zero]),
     setIntegral_eq_integral_of_forall_compl_eq_zero
       (f:=fun p=>Sobolev.grad φ p i*ψ p) (fun p hp=>by rw [hz p hp,mul_zero])]
 exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
   (v:=(EuclideanSpace.single i 1)) (f:=φ) (g:=ψ)
   (((grad_continuous hφ i).mul hψ.continuous).integrable_of_hasCompactSupport
     (hc.mul_left (f:=fun p=>Sobolev.grad φ p i)))
   ((hφ.continuous.mul (grad_continuous hψ i)).integrable_of_hasCompactSupport
     (hψ'.mul_left (f:=φ)))
   ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f:=φ)))
   (fun p _=>hφ.differentiable one_ne_zero p) (fun p _=>hψ.differentiable one_ne_zero p)
lemma sobolev_ibp (hΩ:Bornology.IsBounded Ω) (h:Sobolev.InGraph Ω f d)
   {ψ:E (N+1)→ℝ} (hψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ)
   (hs:tsupport ψ⊆Ω) (i:Fin (N+1)) :
   (∫ x in Ω,f x*Sobolev.grad ψ x i) = - ∫ x in Ω,d x i*ψ x:=by
 obtain ⟨hf,hd,φ,hφ,hl,hl'⟩:=h
 have hl₁:=asL2_pair_limit (F:=φ)
   (fun n=>contL2 hΩ (hφ n).continuous) hf (grad_memL2 hΩ hψ i) hl
 have hl₂:=asL2_pair_limit (F:=fun n x=>Sobolev.grad (φ n) x i)
   (fun n=>grad_memL2 hΩ (hφ n) i) (hd i) (contL2 hΩ hψ.continuous) (hl' i)
 exact tendsto_nhds_unique hl₁ (hl₂.neg.congr fun n =>
   (smooth_spatial_slice_ibp (hφ n) hψ hc hs i).symm)
lemma scalar_zero_of_test (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (w:ScalarSpace Ω)
   (h:∀ f:E (N+1)→ℝ,ContDiff ℝ 1 f→ HasCompactSupport f→ tsupport f⊆Ω →
     (∫ x in Ω,w x*f x)=0):w=0:=by
 have:IsFiniteMeasure (volume.restrict Ω):=isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
 have hi:=((Lp.memLp w).integrable (by norm_num)).integrableOn (s:=Ω)
 have hz:=ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
   (fun f hf hc hs=>by
     simp only [smul_eq_mul,mul_comm (f _)]
     exact h f (hf.of_le (by simp)) hc hs)
 apply Lp.ext
 filter_upwards [hz,ae_restrict_mem (μ:=volume) ho.measurableSet,
   Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hx' he
 exact (hx hx').trans he.symm
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
lemma stateValue_dense (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω) :
   DenseRange (stateValue hΩ):=by
 let S:=LinearMap.range (stateValue hΩ).toLinearMap
 have hs:Sᗮ = ⊥ := by
   apply eq_bot_iff.mpr
   intro x hx
   apply (Submodule.mem_bot ℝ).mpr
   apply scalar_zero_of_test hΩ ho
   intro f hf _ _
   have hp:asL2 (volume.restrict Ω) f∈ S:=⟨smoothState hΩ hf,rfl⟩
   have h:=(S.mem_orthogonal' x).mp hx _ hp
   have he:=asL2_inner (Lp.memLp x) (contL2 hΩ hf.continuous)
   rw [asL2_coe] at he
   exact he.symm.trans h
 change Dense (S:Set (ScalarSpace Ω))
 rw [Submodule.dense_iff_topologicalClosure_eq_top,
   ← S.orthogonal_orthogonal_eq_closure,hs,Submodule.bot_orthogonal_eq_top]
lemma stateValue_injective (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω) :
   Function.Injective (stateValue hΩ):=by
 apply (injective_iff_map_eq_zero _).mpr
 intro z hz
 have hz':(stateBlock hΩ z).fst=0:=(state_equal_coord z).trans hz
 have hg (i:Fin (N+1)):(stateBlock hΩ z).snd i=0:=by
   apply scalar_zero_of_test hΩ ho
   intro f hf hc hs
   have he:=sobolev_ibp hΩ (state_inGraph z) hf hc hs i
   rw [hz] at he
   have h₀:(∫ x in Ω,(0:ScalarSpace Ω) x*Sobolev.grad f x i)=0:=by
     apply integral_eq_zero_of_ae
     filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
     rw [hx]
     exact zero_mul _
   exact neg_eq_zero.mp (he.symm.trans h₀)
 apply Subtype.ext
 apply WithLp.ofLp_injective 2
 exact Prod.ext hz (WithLp.ofLp_injective 2 (Prod.ext hz' (PiLp.ext hg)))
def spatialGraph (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω) :
   EnergyGraph (State hΩ) (ScalarSpace Ω) (SpatialSpace Ω) where
 j:=stateValue hΩ
 k:=stateBlock hΩ
 split:=fun _ _=>rfl
 inj:=stateValue_injective hΩ ho
 dense:=stateValue_dense hΩ ho
def stateProjection (hΩ:Bornology.IsBounded Ω):StateData Ω →L[ℝ] State hΩ :=
 (stateGraph hΩ).orthogonalProjectionOnto
lemma stateProjection_val (hΩ:Bornology.IsBounded Ω) {x:StateData Ω}
   (hx:x∈ stateGraph hΩ):(stateProjection hΩ x).val=x :=
 (stateGraph hΩ).starProjection_eq_self_iff.mpr hx
lemma ae_eq_of_inner {X Y:Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
   [InnerProductSpace ℝ Y] [SecondCountableTopology Y] {μ:Measure X} {p q:X→ Y}
   (h:∀ y,∀ᵐ x ∂μ, ⟪p x,y⟫ = ⟪q x,y⟫):p =ᵐ[μ] q:=by
 obtain ⟨e,he⟩:=TopologicalSpace.exists_dense_seq Y
 filter_upwards [ae_all_iff.mpr (fun n=>h (e n))] with x hx
 have eq:(fun w=>⟪p x,w⟫)=(fun w=>⟪q x,w⟫) :=
   he.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
     (funext hx)
 exact ext_inner_right ℝ (fun w=>congrFun eq w)
lemma state_ae_eq {hΩ:Bornology.IsBounded Ω} {p q:ℝ→ State hΩ} {ν:Measure ℝ}
   (h:∀ (φ:E (N+1)→ℝ) (hφ:ContDiff ℝ 1 φ),
     ∀ᵐ t ∂ν, ⟪p t,smoothState hΩ hφ⟫ = ⟪q t,smoothState hΩ hφ⟫) :
   p =ᵐ[ν] q:=by
 have:Fact ((2:ℝ≥0∞) ≠ ∞):=⟨by simp⟩
 have:SecondCountableTopology (ScalarSpace Ω):=inferInstance
 have:SecondCountableTopology (VectorSpace Ω):=inferInstance
 have:SecondCountableTopology (SpatialSpace Ω):=inferInstance
 have:SecondCountableTopology (StateData Ω):=inferInstance
 have:SecondCountableTopology (State hΩ):=inferInstance
 apply ae_eq_of_inner
 intro y
 obtain ⟨f,hf,hl⟩:=state_approx y
 have ht:Tendsto (fun n=>smoothState hΩ (hf n)) atTop (𝓝 y) :=
   tendsto_subtype_rng.mpr hl
 filter_upwards [ae_all_iff.mpr (fun n=>h (f n) (hf n))] with s hs
 exact tendsto_nhds_unique ((tendsto_const_nhds (x:=p s)).inner ht)
   (((tendsto_const_nhds (x:=q s)).inner ht).congr fun n=>(hs n).symm)
def liftedState (hΩ:Bornology.IsBounded Ω) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (t:ℝ):State hΩ :=
 stateProjection hΩ (stateData Ω (fun x=>u (x,t)) (fun x=>g (x,t)))
lemma liftedState_l2 (hΩ:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T)) :
   MemLp (liftedState hΩ u g) 2 (timeμ T):=by
 have hs:=scalarSlice_memL2 hu
 exact (l2_prod hs (l2_prod hs (vectorSlice_memL2 hg))).continuousLinearMap_comp
   (stateProjection hΩ)
lemma liftedState_ae (hΩ:Bornology.IsBounded Ω) {I:Set ℝ}
   (h:Sobolev.SliceGraph Ω I u g) :
   ∀ᵐ t ∂volume.restrict I,stateValue hΩ (liftedState hΩ u g t)=scalarSlice Ω u t ∧
     stateBlock hΩ (liftedState hΩ u g t)=graphSlice Ω u g t:=by
 filter_upwards [h.2.2] with t ht
 have he:=stateProjection_val hΩ (state_of_inGraph hΩ ht)
 exact ⟨congrArg WithLp.fst he,congrArg WithLp.snd he⟩
lemma spatial_graph_k (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω) :
   (spatialGraph hΩ ho).k=stateBlock hΩ:=rfl
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ}
def LocalGraph (D:Set (E (N+1))) (I:Set ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 MemLp u 2 (volume.restrict (D ×ˢ I)) ∧
 (∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (D ×ˢ I))) ∧
 ∃ φ:ℕ→ E (N+1)×ℝ→ℝ,(∀ j,ContDiff ℝ 1 (φ j)) ∧
   Tendsto (fun j=>∫ p in D ×ˢ I,(φ j p-u p)^2) atTop (𝓝 0) ∧
   ∀ i,Tendsto (fun j=>∫ p in D ×ˢ I,(partialX (φ j) p i-g p i)^2) atTop (𝓝 0)
def LocalEq (Ω U:Set (E (N+1))) (I:Set ℝ)
   (u:E (N+1)×ℝ→ℝ) (F:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 ∀ φ:E (N+1)×ℝ→ℝ,ContDiff ℝ 1 φ→ HasCompactSupport φ→ tsupport φ⊆ U ×ˢ I →
   (∫ p in (Ω∩U) ×ˢ I,u p*partialT φ p) =
     ∫ p in (Ω∩U) ×ˢ I,∑ i,F p i*partialX φ p i
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
namespace EnergyGraph
variable {G:EnergyGraph V H Y} {T:ℝ} {x y:H} {v w:ℝ→ V} {F B:ℝ→ Y}
namespace Evolution
variable (h:G.Evolution T x v F)
include h
lemma regular_energy (n:ℕ) {t:ℝ} (ht:t∈ Icc 0 T) :
   (∫ s in Ioo 0 t, -(2 * ⟪G.filtered n (F s),G.filtered n (G.k (v s))⟫)) =
     ‖G.value x F n t‖ ^ 2-‖G.value x F n 0‖ ^ 2:=by
 apply ac_time_ftc (ac_comp (h.value_ac n) (contDiff_norm_sq ℝ)) _ ht
 filter_upwards [h.value_derivative n,h.grad_ae] with s hs hg
 convert hs.norm_sq using 1
 conv_rhs =>
   rw [real_inner_comm,value,G.velocity_pair,hg,mul_neg]
lemma pairing_limit {t:ℝ} (ht:t≤ T) :
   Tendsto (fun n=>∫ s in Ioo 0 t, -(2 * ⟪G.filtered n (F s),G.filtered n (G.k (v s))⟫))
     atTop (𝓝 (∫ s in Ioo 0 t, -(2 * ⟪F s,G.k (v s)⟫))):=by
 have h₁:=h.flux.mono_measure (timeMeasure_le ht)
 have h₂:=(h.state.continuousLinearMap_comp G.k).mono_measure (timeMeasure_le ht)
 apply tendsto_integral_of_dominated_convergence (fun s=>8*(‖F s‖ * ‖G.k (v s)‖))
 · intro n
   have hm (w:ℝ→ Y) (hw:MemLp w 2 (timeμ t)) :
       AEStronglyMeasurable (fun s=>G.filtered n (w s)) (timeμ t) :=
     (hw.sub (hw.continuousLinearMap_comp (G.Q^n))).aestronglyMeasurable
   exact (aestronglyMeasurable_const.mul ((hm _ h₁).inner (hm _ h₂))).neg
 · exact (h₁.norm.integrable_mul h₂.norm).const_mul 8
 · intro n
   filter_upwards with s
   rw [norm_neg,norm_mul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤2)]
   calc
     _≤2*(‖G.filtered n (F s)‖ * ‖G.filtered n (G.k (v s))‖) :=
       mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
     _≤2*(2*‖F s‖ * (2*‖G.k (v s)‖)):=by
       gcongr <;> apply G.filtered_norm
     _=_:=by ring
 · filter_upwards with s
   exact (tendsto_const_nhds.mul ((G.filtered_limit _).inner (G.filtered_limit _))).neg
theorem energy {u:ℝ→ H} (hu:TendstoUniformlyOn (G.value x F) u atTop (Icc 0 T))
   {t:ℝ} (ht:t∈ Icc 0 T) :
   ‖u t‖ ^ 2+2*(∫ s in Ioo 0 t, ⟪F s,G.k (v s)⟫)=‖x‖ ^ 2:=by
 have h₀:Tendsto (fun n=>G.value x F n 0) atTop (𝓝 x):=by
   simp_rw [G.value_zero]
   simpa only [sub_zero] using (tendsto_const_nhds (x:=x)).sub (G.R_limit x)
 have he:=tendsto_nhds_unique (h.pairing_limit ht.2)
   ((((hu.tendsto_at ht).norm.pow 2).sub (h₀.norm.pow 2)).congr
     (fun n=>(h.regular_energy n ht).symm))
 rw [integral_neg,integral_const_mul] at he
 linarith
end Evolution
end EnergyGraph
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
lemma LocalGraph.sliceGraph {I:Set ℝ} (h:LocalGraph Ω I u g)
   (hΩ:Bornology.IsBounded Ω) (hI:Bornology.IsBounded I) :
   Sobolev.SliceGraph Ω I u g:=by
 refine ⟨h.1,h.2.1,?_⟩
 obtain ⟨hu,hg,φ,hφ,hu',hg'⟩:=h
 rw [spatial_prod_eq] at hu
 simp_rw [spatial_prod_eq] at hg hu' hg'
 let f:Option (Fin (N+1))→ℕ→ E (N+1)×ℝ→ℝ
   | none=>φ
   | some i=>fun j p=>partialX (φ j) p i
 let y:Option (Fin (N+1))→ E (N+1)×ℝ→ℝ
   | none=>u
   | some i=>fun p=>g p i
 let μ:=volume.restrict Ω
 let ν:=volume.restrict I
 have hf (i j):MemLp (f i j) 2 (μ.prod ν):=by
   have hc:Continuous (f i j):=by
     cases i with
     | none=>exact (hφ j).continuous
     | some i=>exact continuous_partialX (hφ j) i
   change MemLp _ _ ((volume.restrict Ω).prod (volume.restrict I))
   rw [← spatial_prod_eq]
   exact contL2 (hΩ.prod hI) hc
 have hy i:MemLp (y i) 2 (μ.prod ν):=by
   cases i with
   | none=>exact hu
   | some i=>exact hg i
 have hl i:Tendsto (fun j=>∫ p,(f i j p-y i p)^2 ∂μ.prod ν) atTop (𝓝 0):=by
   cases i with
   | none=>exact hu'
   | some i=>exact hg' i
 obtain ⟨σ,_,ht⟩:=Sobolev.slice_subseq f y hf hy hl
 filter_upwards [ht,Sobolev.memLp_two_slice hu,
   ae_all_iff.mpr (fun i=>Sobolev.memLp_two_slice (hg i))] with t ht' hut hgt
 refine ⟨hut,hgt,fun j x=>φ (σ j) (x,t),fun j =>
   (hφ (σ j)).comp (contDiff_id.prodMk contDiff_const),ht' none, ?_⟩
 intro i
 simp_rw [fun j x=>slice_grad (hφ (σ j)) x t i]
 exact ht' (some i)
lemma InGraph.slices (h:InGraph Ω T u g) (hΩ:Bornology.IsBounded Ω) :
   Sobolev.SliceGraph Ω (Ioo 0 T) u g :=
 LocalGraph.sliceGraph h hΩ (Metric.isBounded_Ioo 0 T)
lemma vector_pair {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {n:ℕ} {f h:X→ Fin n→ℝ} (hf:∀ i,MemLp (fun x=>f x i) 2 μ)
   (hh:∀ i,MemLp (fun x=>h x i) 2 μ) :
   ⟪WithLp.toLp 2 (fun i=>asL2 μ (fun x=>f x i)),
     WithLp.toLp 2 (fun i=>asL2 μ (fun x=>h x i))⟫ =
     ∫ x,∑ i,f x i*h x i ∂μ:=by
 have hi (i):Integrable (fun x=>f x i*h x i) μ:=(hf i).integrable_mul (hh i)
 rw [PiLp.inner_apply,integral_finsetSum _ (fun i _=>hi i)]
 exact Finset.sum_congr rfl fun i _=>asL2_inner (hf i) (hh i)
lemma block_pair {f f':E (N+1)→ℝ} {d d':E (N+1)→ Fin (N+1)→ℝ}
   (hf:MemLp f 2 (volume.restrict Ω)) (hf':MemLp f' 2 (volume.restrict Ω))
   (hd:∀ i,MemLp (fun x=>d x i) 2 (volume.restrict Ω))
   (hd':∀ i,MemLp (fun x=>d' x i) 2 (volume.restrict Ω)) :
   ⟪jet (volume.restrict Ω) (volume.restrict Ω) f d,
     jet (volume.restrict Ω) (volume.restrict Ω) f' d'⟫ =
     (∫ x in Ω,f x*f' x) + ∫ x in Ω,∑ i,d x i*d' x i:=by
 rw [WithLp.prod_inner_apply]
 exact congrArg₂ (· + ·) (asL2_inner hf hf') (vector_pair hd hd')
lemma block_zero_pair {f:E (N+1)→ℝ} {d d':E (N+1)→ Fin (N+1)→ℝ}
   (hf:MemLp f 2 (volume.restrict Ω))
   (hd:∀ i,MemLp (fun x=>d x i) 2 (volume.restrict Ω))
   (hd':∀ i,MemLp (fun x=>d' x i) 2 (volume.restrict Ω)) :
   ⟪jet (volume.restrict Ω) (volume.restrict Ω) 0 d,
     jet (volume.restrict Ω) (volume.restrict Ω) f d'⟫ =
     ∫ x in Ω,∑ i,d x i*d' x i:=by
 simpa only [Pi.zero_apply,zero_mul,integral_zero,zero_add] using
   block_pair MemLp.zero hf hd hd'
lemma blockSlice_l2 (hu:MemLp u 2 (cylinder Ω T))
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T)) :
   MemLp (graphSlice Ω u g) 2 (timeμ T) :=
 l2_prod (scalarSlice_memL2 hu) (vectorSlice_memL2 hg)
lemma interval_inner_left {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
   [CompleteSpace Y] {f:ℝ→ Y} (hf:IntervalIntegrable f volume a b) (y:Y) :
   ⟪∫ s in a..b,f s,y⟫ = ∫ s in a..b, ⟪f s,y⟫ := by
 simp_rw [real_inner_comm y _]
 exact ((InnerProductSpace.toDual ℝ Y y).intervalIntegral_comp_comm hf).symm
lemma smooth_block_test (hΩ:Bornology.IsBounded Ω)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hφ:ContDiff ℝ 1 φ₀) {t:ℝ} (ht:t∈ Icc 0 T) :
   ⟪(∫ s in (0:ℝ)..t,graphSlice Ω 0 F s),stateBlock hΩ (smoothState hΩ hφ)⟫ =
     ∫ s in (0:ℝ)..t,∫ x in Ω,∑ i,F (x,s) i*Sobolev.grad φ₀ x i:=by
 have hi:=blockSlice_l2 (u:=0) MemLp.zero hF
 have hin:IntervalIntegrable (graphSlice Ω 0 F) volume 0 t :=
   (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
     ((hi.integrable (by norm_num)).mono_measure (timeMeasure_le ht.2))
 rw [interval_inner_left hin,intervalIntegral.integral_of_le ht.1,
   intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo,
   integral_Ioc_eq_integral_Ioo]
 apply integral_congr_ae
 filter_upwards [ae_time_mono ht.2 (vectorSlice_ae hF)] with s hs
 exact block_zero_pair (contL2 hΩ hφ.continuous)
   (d:=fun x=>F (x,s)) hs (grad_memL2 hΩ hφ)
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma EnergyGraph.of_inner {ι:Type*} {T:ℝ} (G:EnergyGraph V H Y)
   (f:ι→ V) (dense:∀ p q:ℝ→ V,
     (∀ i,∀ᵐ t ∂timeμ T, ⟪p t,f i⟫ = ⟪q t,f i⟫)→ p =ᵐ[timeμ T] q)
   {x:H} {v:ℝ→ V} {B:ℝ→ Y}
   (hT:0< T) (hv:MemLp v 2 (timeμ T)) (hB:MemLp B 2 (timeμ T))
   (h:∀ i,∀ᵐ t ∂timeμ T,
     ⟪G.j (v t),G.j (f i)⟫ = ⟪x,G.j (f i)⟫ -
       ⟪(∫ s in (0:ℝ)..t,B s),G.k (f i)⟫) :
   G.Evolution T x v B:=by
 refine ⟨hT,hv,hB,?_⟩
 apply dense
 intro i
 filter_upwards [h i] with t ht
 rw [inner_sub_left,adjoint_inner_left,adjoint_inner_left,adjoint_inner_left]
 exact ht.symm
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left)
lemma smooth_scalar_test (hΩ:Bornology.IsBounded Ω)
   (h₀:MemLp u₀ 2 (volume.restrict Ω)) (hφ:ContDiff ℝ 1 φ₀) :
   ⟪asL2 (volume.restrict Ω) u₀,stateValue hΩ (smoothState hΩ hφ)⟫ =
     ∫ x in Ω,u₀ x*φ₀ x :=
 asL2_inner h₀ (contL2 hΩ hφ.continuous)
lemma evolution_of_pairings (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   {x:ScalarSpace Ω} {v:ℝ→ State hΩ} {B:ℝ→ SpatialSpace Ω}
   (hT:0< T) (hv:MemLp v 2 (timeμ T)) (hB:MemLp B 2 (timeμ T))
   (h:∀ (φ:E (N+1)→ℝ) (hφ:ContDiff ℝ 1 φ),∀ᵐ t ∂timeμ T,
     ⟪stateValue hΩ (v t),stateValue hΩ (smoothState hΩ hφ)⟫ =
       ⟪x,stateValue hΩ (smoothState hΩ hφ)⟫ -
         ⟪(∫ s in (0:ℝ)..t,B s),stateBlock hΩ (smoothState hΩ hφ)⟫) :
   (spatialGraph hΩ ho).Evolution T x v B:=by
 let f:{φ:E (N+1)→ℝ // ContDiff ℝ 1 φ} → State hΩ:=fun φ =>
   smoothState hΩ φ.property
 exact (spatialGraph hΩ ho).of_inner f
   (fun _ _ hd=>state_ae_eq (fun φ hφ=>hd ⟨φ,hφ⟩)) hT hv hB
   (fun φ=>h φ.val φ.property)
theorem Neumann.evolution (h:Neumann Ω T u₀ u F) (hΩ:Bornology.IsBounded Ω)
   (ho:IsOpen Ω) (hT:0< T) (hu₀:MemLp u₀ 2 (volume.restrict Ω))
   (hu:InGraph Ω T u g) (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T)) :
   (spatialGraph hΩ ho).Evolution T (asL2 (volume.restrict Ω) u₀)
     (liftedState hΩ u g) (graphSlice Ω 0 F):=by
 apply evolution_of_pairings hΩ ho hT (liftedState_l2 hΩ hu.1 hu.2.1)
   (blockSlice_l2 MemLp.zero hF)
 intro φ hφ
 filter_upwards [h.moment hΩ hT hu₀ hu.1 hF hφ,scalarSlice_ae hu.1,
   liftedState_ae hΩ (hu.slices hΩ),ae_restrict_mem (μ:=volume)
     (measurableSet_Ioo (a:=(0:ℝ)) (b:=T))] with t hm hu' hl ht
 rw [hl.1,smooth_scalar_test hΩ hu₀ hφ,smooth_block_test hΩ hF hφ (Ioo_subset_Icc_self ht)]
 exact (smooth_scalar_test hΩ hu' hφ).trans hm
lemma integral_vector_pair (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T)) :
   (∫ s in Ioo 0 T, ⟪vectorSlice Ω F s,vectorSlice Ω g s⟫) =
     ∫ p in spaceTime Ω T,∑ i,F p i*g p i:=by
 have hi:Integrable (fun p=>∑ i,F p i*g p i) (cylinder Ω T) :=
   integrable_finsetSum _ fun i _=>(hF i).integrable_mul (hg i)
 change _=∫ p,∑ i,F p i*g p i ∂cylinder Ω T
 rw [cylinder_prod] at hi ⊢
 rw [integral_prod_symm _ hi]
 apply integral_congr_ae
 filter_upwards [vectorSlice_ae hF,vectorSlice_ae hg] with s hs hgs
 exact vector_pair (f:=fun x=>F (x,s)) (h:=fun x=>g (x,s)) hs hgs
lemma cylinder_le {a T:ℝ} (ha:a≤ T) (Ω:Set (E (N+1))) :
   cylinder Ω a≤ cylinder Ω T :=
 Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right ha)) le_rfl
lemma integral_flux_pair (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:InGraph Ω T u g)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T)) (ht:a≤ T) :
   (∫ s in Ioo 0 a, ⟪graphSlice Ω 0 F s,(spatialGraph hΩ ho).k (liftedState hΩ u g s)⟫) =
     ∫ p in spaceTime Ω a,∑ i,F p i*g p i:=by
 refine Eq.trans ?_ (integral_vector_pair
   (fun i=>(hF i).mono_measure (cylinder_le ht Ω))
   (fun i=>(hu.2.1 i).mono_measure (cylinder_le ht Ω)))
 apply integral_congr_ae
 filter_upwards [ae_time_mono ht (liftedState_ae hΩ (hu.slices hΩ))] with s hs
 rw [spatial_graph_k,hs.2,graphSlice,graphSlice,WithLp.prod_inner_apply]
 have h₀:scalarSlice Ω 0 s=0:=asL2_zero _
 change ⟪scalarSlice Ω 0 s,scalarSlice Ω u s⟫ + _=_
 rw [h₀,inner_zero_left,zero_add]
theorem Neumann.trace_energy (h:Neumann Ω T u₀ u F) (hΩ:Bornology.IsBounded Ω)
   (ho:IsOpen Ω) (hT:0< T) (hu₀:MemLp u₀ 2 (volume.restrict Ω))
   (hu:InGraph Ω T u g) (hF:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T)) :
   ∃ U:ℝ→ ScalarSpace Ω,ContinuousOn U (Icc 0 T) ∧
     U 0=asL2 (volume.restrict Ω) u₀∧U =ᵐ[timeμ T] scalarSlice Ω u ∧
     ∀ t∈ Icc 0 T,‖U t‖ ^ 2+2*(∫ p in spaceTime Ω t,∑ i,F p i*g p i) =
       ∫ x in Ω,u₀ x^2:=by
 have he:=h.evolution hΩ ho hT hu₀ hu hF
 obtain ⟨U,hU,h₀,ha,hl⟩:=he.continuous_representative
 refine ⟨U,hU,h₀,?_,?_⟩
 · filter_upwards [ha,liftedState_ae hΩ (hu.slices hΩ)] with t ht ht'
   exact ht.trans ht'.1
 intro t ht
 have hh:=he.energy hl ht
 rw [integral_flux_pair hΩ ho hu hF ht.2,asL2_norm_sq hu₀] at hh
 exact hh
end Parabolic
end
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Multipliers
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {S W:Set X}
theorem mul_extend {η f:X→ℝ} {A:ℝ}
   (ho:MeasurableSet S) (hw:MeasurableSet W)
   (hη:Measurable η) (hb:∀ x, |η x| ≤ A)
   (hz:∀ x∈ W,x∉ S→η x=0) (hf:MemLp f 2 (μ.restrict S)) :
   MemLp (fun x=>η x*f x) 2 (μ.restrict W):=by
 have h1:MemLp η ∞ μ:=memLp_top_of_bound hη.aestronglyMeasurable A
   (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs]; exact hb x))
 have h2:=(memLp_indicator_iff_restrict ho).mpr hf
 have h3:MemLp (fun x=>η x*S.indicator f x) 2 μ:=h2.mul' h1
 apply (h3.mono_measure Measure.restrict_le_self).ae_eq
 filter_upwards [ae_restrict_mem hw] with x hx
 by_cases hs:x∈ S
 · simp [hs]
 · simp [hz x hx hs]
theorem mul_extend_bound {η f:X→ℝ} {A:ℝ}
   (ho:MeasurableSet S) (hw:MeasurableSet W) (hs:S⊆ W)
   (hη:Measurable η) (hb:∀ x, |η x| ≤ A)
   (hz:∀ x∈ W,x∉ S→η x=0) (hf:MemLp f 2 (μ.restrict S)) :
   (∫ x in W,(η x*f x)^2 ∂μ)≤ A^2 * ∫ x in S,f x^2 ∂μ:=by
 have hi:=(mul_extend ho hw hη hb hz hf).integrable_sq
 have hi':=IntegrableOn.integrable_indicator (hf.integrable_sq.const_mul (A^2)) ho
 have heq:(∫ x in W,S.indicator (fun x=>A^2*f x^2) x ∂μ)=A^2 * ∫ x in S,f x^2 ∂μ:=by
   rw [setIntegral_indicator ho,inter_eq_self_of_subset_right hs,integral_const_mul]
 rw [← heq]
 refine integral_mono_ae hi (hi'.mono_measure Measure.restrict_le_self) ?_
 · filter_upwards [ae_restrict_mem hw] with x hx
   by_cases h:x∈ S
   · rw [indicator_of_mem h,mul_pow]
     have ha:=(hb x).trans (le_abs_self _)
     exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ha) (sq_nonneg _)
   · simp [hz x hx h,h]
theorem mul_extend_limit {η f:X→ℝ} {A:ℝ} {φ:ℕ→ X→ℝ}
   (ho:MeasurableSet S) (hw:MeasurableSet W) (hs:S⊆ W)
   (hη:Measurable η) (hb:∀ x, |η x| ≤ A)
   (hz:∀ x∈ W,x∉ S→η x=0) (hf:MemLp f 2 (μ.restrict S))
   (hφ:∀ j,MemLp (φ j) 2 (μ.restrict S))
   (hlim:Tendsto (fun j=>∫ x in S,(φ j x-f x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x in W,(η x*φ j x-η x*f x)^2 ∂μ) atTop (𝓝 0):=by
 have h:=hlim.const_mul (A^2)
 rw [mul_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun _=>integral_nonneg (fun _=>sq_nonneg _)) ?_
 intro j
 simp only [← mul_sub]
 exact mul_extend_bound ho hw hs hη hb hz ((hφ j).sub hf)
theorem integral_sq_add_bound {f g:X→ℝ} (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
   (∫ x,(f x+g x)^2 ∂μ)≤2*(∫ x,f x^2 ∂μ)+2*∫ x,g x^2 ∂μ:=by
 simpa only [Pi.neg_apply,sub_neg_eq_add,neg_sq] using integral_sq_sub_bound hf hg.neg
theorem add_sq_limit {f g:X→ℝ} {φ ψ:ℕ→ X→ℝ}
   (hf:MemLp f 2 μ) (hg:MemLp g 2 μ)
   (hφ:∀ j,MemLp (φ j) 2 μ) (hψ:∀ j,MemLp (ψ j) 2 μ)
   (hφlim:Tendsto (fun j=>∫ x,(φ j x-f x)^2 ∂μ) atTop (𝓝 0))
   (hψlim:Tendsto (fun j=>∫ x,(ψ j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x,((φ j x+ψ j x)-(f x+g x))^2 ∂μ) atTop (𝓝 0):=by
 have h:=(hφlim.const_mul 2).add (hψlim.const_mul 2)
 simp only [mul_zero,add_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun _=>integral_nonneg (fun _=>sq_nonneg _)) ?_
 intro j
 simpa only [Pi.sub_apply,add_sub_add_comm] using
   integral_sq_add_bound ((hφ j).sub hf) ((hψ j).sub hg)
end Multipliers
def productGrad (η f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ)
   (x:E (N+1)) (i:Fin (N+1)):=η x*g x i+grad η x i*f x
theorem grad_mul {η f:E (N+1)→ℝ} (hη:ContDiff ℝ 1 η) (hf:ContDiff ℝ 1 f)
   (x:E (N+1)) (i:Fin (N+1)) :
   grad (fun y=>η y*f y) x i=productGrad η f (grad f) x i:=by
 unfold productGrad grad
 rw [fderiv_fun_mul (hη.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
 simp only [add_apply,smul_apply,smul_eq_mul]
 rw [mul_comm (f x)]
theorem cutoff_zero {η:E (N+1)→ℝ} {x:E (N+1)} (h:x∉ tsupport η) :
   η x=0:=(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
theorem cutoff_grad_zero {η:E (N+1)→ℝ} {x:E (N+1)} (h:x∉ tsupport η)
   (i:Fin (N+1)):grad η x i=0:=by
 rw [grad,fderiv_of_notMem_tsupport ℝ h,zero_apply]
theorem InGraph.cut (hΩ:IsOpen Ω) {S:Set (E (N+1))} (ho:MeasurableSet S)
   (hb:Bornology.IsBounded S) (hs:S⊆Ω) {f:E (N+1)→ℝ}
   {g:E (N+1)→ Fin (N+1)→ℝ} (h:InGraph S f g)
   {η:E (N+1)→ℝ} (hη:ContDiff ℝ 1 η)
   {A B:ℝ} (hA:∀ x, |η x| ≤ A) (hB:∀ x i, |grad η x i| ≤ B)
   (hz:∀ x∈Ω,x∉ S→ x∉ tsupport η) :
   InGraph Ω (fun x=>η x*f x) (productGrad η f g):=by
 have hw:=hΩ.measurableSet
 have hz₁ x hx hx':=cutoff_zero (hz x hx hx')
 have hz₂ i x hx hx':=cutoff_grad_zero (hz x hx hx') i
 have hmc:=hη.continuous.measurable
 have hmd i:=(continuous_grad hη i).measurable
 obtain ⟨hf,hg,φ,hφ,hf',hg'⟩:=h
 have hφ' j:=memLp_two hb (hφ j).continuous
 have hφ'' j i:=memLp_two hb (continuous_grad (hφ j) i)
 refine ⟨mul_extend ho hw hmc hA hz₁ hf,?_,fun j x=>η x*φ j x,
   fun j=>hη.mul (hφ j),mul_extend_limit ho hw hs hmc hA hz₁ hf hφ' hf',?_⟩
 · intro i
   exact (mul_extend ho hw hmc hA hz₁ (hg i)).add
     (mul_extend ho hw (hmd i) (fun x=>hB x i) (hz₂ i) hf)
 intro i
 simp_rw [fun j x=>grad_mul hη (hφ j) x i]
 exact add_sq_limit (mul_extend ho hw hmc hA hz₁ (hg i))
   (mul_extend ho hw (hmd i) (fun x=>hB x i) (hz₂ i) hf)
   (fun j=>mul_extend ho hw hmc hA hz₁ (hφ'' j i))
   (fun j=>mul_extend ho hw (hmd i) (fun x=>hB x i) (hz₂ i) (hφ' j))
   (mul_extend_limit ho hw hs hmc hA hz₁ (hg i) (fun j=>hφ'' j i) (hg' i))
   (mul_extend_limit ho hw hs (hmd i) (fun x=>hB x i) (hz₂ i) hf hφ' hf')
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Composition
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ}
 {φ ψ:ℕ→ X→ℝ} {A:ℝ} {η:ℝ→ℝ}
theorem bound_from_deriv (hη:ContDiff ℝ 1 η) (hA:∀ t, |deriv η t| ≤ A) (x y:ℝ) :
   |η x-η y| ≤ A*|x-y| := by
 simpa only [Real.norm_eq_abs] using
   (convex_univ:Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
     (fun t _=>hη.differentiable one_ne_zero t)
     (fun t _=>by rw [Real.norm_eq_abs]; exact hA t) (mem_univ y) (mem_univ x)
theorem comp_memLp_two [IsFiniteMeasure μ] (hf:MemLp f 2 μ)
   (hη:ContDiff ℝ 1 η) (hA:∀ t, |deriv η t| ≤ A):MemLp (fun x=>η (f x)) 2 μ:=by
 refine ((hf.abs.const_mul A).add (memLp_const |η 0|)).mono'
   (hη.continuous.comp_aestronglyMeasurable hf.1) ?_
 refine Eventually.of_forall fun x => ?_
 change ‖η (f x)‖ ≤ A*|f x| + |η 0|
 rw [Real.norm_eq_abs]
 have h:=bound_from_deriv hη hA (f x) 0
 rw [sub_zero] at h
 exact sub_le_iff_le_add.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans h))
theorem comp_sq_limit [IsFiniteMeasure μ] (hf:MemLp f 2 μ) (hφ:∀ j,MemLp (φ j) 2 μ)
   (hlim:Tendsto (fun j=>∫ x,(φ j x-f x)^2 ∂μ) atTop (𝓝 0))
   (hη:ContDiff ℝ 1 η) (hA:∀ t, |deriv η t| ≤ A) :
   Tendsto (fun j=>∫ x,(η (φ j x)-η (f x))^2 ∂μ) atTop (𝓝 0):=by
 have h:=hlim.const_mul (A^2)
 rw [mul_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun _=>integral_nonneg (fun _=>sq_nonneg _)) ?_
 intro j
 dsimp only
 rw [← integral_const_mul]
 refine integral_mono (((comp_memLp_two (hφ j) hη hA).sub (comp_memLp_two hf hη hA)).integrable_sq)
   (((hφ j).sub hf).integrable_sq.const_mul (A^2)) ?_
 intro x
 have hh:=pow_le_pow_left₀ (abs_nonneg _) (bound_from_deriv hη hA (φ j x) (f x)) 2
 rw [sq_abs,mul_pow,sq_abs] at hh
 exact hh
theorem mul_memLp_two (hf:AEStronglyMeasurable f μ) (hA:∀ x, |f x| ≤ A)
   (hg:MemLp g 2 μ):MemLp (fun x=>f x*g x) 2 μ:=by
 have h:MemLp f ∞ μ:=memLp_top_of_bound hf A
   (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact hA x)
 exact hg.mul' h
theorem mul_sq_limit (hf:AEStronglyMeasurable f μ) (hφ:∀ j,AEStronglyMeasurable (φ j) μ)
   (hA:∀ x, |f x| ≤ A) (hA':∀ j x, |φ j x| ≤ A)
   (ht:∀ᵐ x ∂μ,Tendsto (fun j=>φ j x) atTop (𝓝 (f x)))
   (hg:MemLp g 2 μ) (hψ:∀ j,MemLp (ψ j) 2 μ)
   (hlim:Tendsto (fun j=>∫ x,(ψ j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x,(φ j x*ψ j x-f x*g x)^2 ∂μ) atTop (𝓝 0):=by
 let U j x:=φ j x*ψ j x-φ j x*g x
 let V j x:=φ j x*g x-f x*g x
 have hu (j):MemLp (U j) 2 μ :=
   (mul_memLp_two (hφ j) (hA' j) (hψ j)).sub (mul_memLp_two (hφ j) (hA' j) hg)
 have hv (j):MemLp (V j) 2 μ :=
   (mul_memLp_two (hφ j) (hA' j) hg).sub (mul_memLp_two hf hA hg)
 have hl:Tendsto (fun j=>∫ x,(V j x)^2 ∂μ) atTop (𝓝 0):=by
   have h0:(∫ _:X,(0:ℝ) ∂μ)=0:=by simp
   rw [← h0]
   refine tendsto_integral_of_dominated_convergence (fun x=>(2*A)^2*(g x)^2)
     (fun j=>(hv j).integrable_sq.1) (hg.integrable_sq.const_mul _) ?_ ?_
   · intro j
     refine Eventually.of_forall fun x => ?_
     rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
     unfold V
     rw [← sub_mul,mul_pow]
     refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
     refine (abs_sub _ _).trans ?_
     exact (add_le_add (hA' j x) (hA x)).trans ((two_mul A).symm.le.trans (le_abs_self _))
   · filter_upwards [ht] with x hx
     simpa only [sub_self,zero_pow (by decide:2≠0)] using
       (((hx.mul_const (g x)).sub_const (f x*g x)).pow 2)
 have h:=(hlim.const_mul (2*A^2)).add (hl.const_mul 2)
 simp only [mul_zero,add_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun _=>integral_nonneg (fun _=>sq_nonneg _)) ?_
 intro j
 have hU:(∫ x,(U j x)^2 ∂μ)≤ A^2 * ∫ x,(ψ j x-g x)^2 ∂μ:=by
   rw [← integral_const_mul]
   refine integral_mono (hu j).integrable_sq (((hψ j).sub hg).integrable_sq.const_mul _) ?_
   intro x
   dsimp only [U]
   rw [← mul_sub,mul_pow]
   exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hA' j x).trans (le_abs_self _))) (sq_nonneg _)
 have hadd:=integral_sq_add_bound (hu j) (hv j)
 simp only [U,V,sub_add_sub_cancel] at hadd
 exact hadd.trans (add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU (by norm_num)) le_rfl)
end Composition
theorem InGraph.comp (hΩ:Bornology.IsBounded Ω) {f:E (N+1)→ℝ}
   {g:E (N+1)→ Fin (N+1)→ℝ} (h:InGraph Ω f g) {η:ℝ→ℝ}
   (hη:ContDiff ℝ 1 η) {A:ℝ} (hA:∀ t, |deriv η t| ≤ A) :
   InGraph Ω (fun x=>η (f x)) (fun x i=>deriv η (f x)*g x i):=by
 have:IsFiniteMeasure (volume.restrict Ω):=isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
 obtain ⟨hf,hg,φ,hφ,hf',hg'⟩:=h
 have hi j:=memLp_two hΩ (hφ j).continuous
 obtain ⟨σ,hσ,ht⟩:=exists_ae_subseq hi hf hf'
 have hd:=hη.continuous_deriv le_rfl
 have hm:AEStronglyMeasurable (fun x=>deriv η (f x)) (volume.restrict Ω) :=
   hd.comp_aestronglyMeasurable hf.1
 refine ⟨comp_memLp_two hf hη hA,fun i=>mul_memLp_two hm (fun x=>hA (f x)) (hg i),
   fun j=>η∘φ (σ j),fun j=>hη.comp (hφ _),
   (comp_sq_limit hf hi hf' hη hA).comp hσ.tendsto_atTop,?_⟩
 intro i
 simp_rw [fun j x=>grad_comp (hφ (σ j)) hη x i]
 refine mul_sq_limit hm (fun j=>hd.comp_aestronglyMeasurable (hi (σ j)).1)
   (fun x=>hA (f x)) (fun j x=>hA (φ (σ j) x)) ?_
   (hg i) (fun j=>memLp_two hΩ (continuous_grad (hφ (σ j)) i))
   ((hg' i).comp hσ.tendsto_atTop)
 exact ht.mono fun x hx=>(hd.tendsto (f x)).comp hx
end Sobolev
end
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {I:Set ℝ} {u:E (N+1)×ℝ→ℝ} {g:E (N+1)×ℝ→ Fin (N+1)→ℝ}
theorem SliceGraph.mono {J:Set ℝ} (h:SliceGraph Ω I u g) (hJ:J⊆ I) :
   SliceGraph Ω J u g:=by
 have hm:volume.restrict (Ω ×ˢ J)≤ volume.restrict (Ω ×ˢ I) :=
   Measure.restrict_mono (Set.prod_mono (Subset.refl _) hJ) le_rfl
 exact ⟨h.1.mono_measure hm,fun i=>(h.2.1 i).mono_measure hm,
   ae_mono (Measure.restrict_mono hJ le_rfl) h.2.2⟩
theorem volume_cylinder (Ω:Set (E (N+1))) (I:Set ℝ) :
   volume.restrict (Ω ×ˢ I)=(volume.restrict Ω).prod (volume.restrict I):=by
 rw [Measure.prod_restrict]
 rfl
def cylinderHsq (Ω:Set (E (N+1))) (I:Set ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):ℝ :=
 (∑ i,∫ p in Ω ×ˢ I,g p i^2)+(∫ p in Ω ×ˢ I,u p^2)
theorem slice_energy (h:SliceGraph Ω I u g) :
   IntegrableOn (fun t=>Hsq Ω (fun x=>u (x,t)) (fun x=>g (x,t))) I volume ∧
   (∫ t in I,Hsq Ω (fun x=>u (x,t)) (fun x=>g (x,t)))=cylinderHsq Ω I u g:=by
 let μ:=volume.restrict Ω
 let ν:=volume.restrict I
 have hu:Integrable (fun p=>u p^2) (μ.prod ν):=by
   rw [← volume_cylinder]
   exact h.1.integrable_sq
 have hg (i):Integrable (fun p=>g p i^2) (μ.prod ν):=by
   rw [← volume_cylinder]
   exact (h.2.1 i).integrable_sq
 let D (i:Fin (N+1)) (t:ℝ):=∫ x in Ω,g (x,t) i^2
 let F (t:ℝ):=∫ x in Ω,u (x,t)^2
 have hD (i) (_:i∈ Finset.univ):Integrable (D i) ν:=(hg i).integral_prod_right
 have hF:Integrable F ν:=hu.integral_prod_right
 have he:(fun t=>Hsq Ω (fun x=>u (x,t)) (fun x=>g (x,t))) =ᵐ[ν]
     (fun t=>(∑ i,D i t)+F t):=by
   filter_upwards [h.2.2] with t ht
   exact congrArg (fun y=>y+F t) (dirichlet_eq (g:=fun x=>g (x,t)) ht.2.1)
 refine ⟨((integrable_finsetSum _ hD).add hF).congr he.symm, ?_⟩
 rw [integral_congr_ae he,integral_add (integrable_finsetSum _ hD) hF,
   integral_finsetSum _ hD,cylinderHsq,volume_cylinder]
 have heq (i:Fin (N+1)):(∫ t,D i t ∂ν)=∫ p,g p i^2 ∂μ.prod ν :=
   (integral_prod_symm _ (hg i)).symm
 exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _=>heq i)
   (integral_prod_symm _ hu).symm
theorem cylinder_moment {q:ℝ} (hq:0< q) {B:ℝ→ℝ} (hB:IntegrableOn B I volume)
   (hu:AEStronglyMeasurable u (volume.restrict (Ω ×ˢ I)))
   (h:∀ᵐ t ∂volume.restrict I,IntegrableOn (fun x => |u (x,t)| ^ q) Ω volume ∧
     moment Ω (fun x=>u (x,t)) q≤ B t) :
   IntegrableOn (fun p => |u p| ^ q) (Ω ×ˢ I) volume ∧
   (∫ p in Ω ×ˢ I, |u p| ^ q)≤∫ t in I,B t:=by
 let μ:=volume.restrict Ω
 let ν:=volume.restrict I
 let F (p) := |u p| ^ q
 have hm:AEStronglyMeasurable F (μ.prod ν):=by
   rw [← volume_cylinder]
   exact (continuous_abs.rpow_const (fun _=>Or.inr hq.le)).comp_aestronglyMeasurable hu
 have hn (p):0≤ F p:=Real.rpow_nonneg (abs_nonneg _) _
 have hnorm (p):‖F p‖ = F p:=by rw [Real.norm_eq_abs,abs_of_nonneg (hn p)]
 have hM:Integrable (fun t=>∫ x,F (x,t) ∂μ) ν:=by
   apply Integrable.mono' hB hm.prod_swap.integral_prod_right'
   filter_upwards [h] with t ht
   change ‖∫ x,F (x,t) ∂μ‖ ≤ _
   rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>hn _))]
   exact ht.2
 have hint:Integrable F (μ.prod ν):=by
   apply (integrable_prod_iff' hm).mpr
   refine ⟨h.mono (fun _ ht=>ht.1), ?_⟩
   simp_rw [hnorm]
   exact hM
 unfold IntegrableOn
 rw [volume_cylinder]
 refine ⟨hint,?_⟩
 change (∫ p,F p ∂μ.prod ν)≤_
 rw [integral_prod_symm _ hint]
 exact integral_mono_ae hM hB (h.mono fun _ ht=>ht.2)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem gn_time_transfer (Ω:Set (E (N+1))) {p q C:ℝ} (hq:0< q) (hC:0< C)
   (h:∀ (f:E (N+1)→ℝ) (d:E (N+1)→ Fin (N+1)→ℝ),InGraph Ω f d →
     IntegrableOn (fun x => |f x| ^ q) Ω volume ∧
     moment Ω f q≤ C*moment Ω f p^(2/(N+1:ℝ))*Hsq Ω f d)
   (G:SliceGraph Ω I u g) {M:ℝ}
   (hM:∀ᵐ t ∂volume.restrict I,moment Ω (fun x=>u (x,t)) p≤ M) :
   IntegrableOn (fun z => |u z| ^ q) (Ω ×ˢ I) volume ∧
   (∫ z in Ω ×ˢ I, |u z| ^ q)≤ C*M^(2/(N+1:ℝ))*cylinderHsq Ω I u g:=by
 obtain ⟨hi,he⟩:=slice_energy G
 rw [← he, ← integral_const_mul]
 apply cylinder_moment hq (hi.const_mul _) G.1.1
 filter_upwards [G.2.2,hM] with t ht hm
 obtain ⟨hint,hineq⟩:=h _ _ ht
 refine ⟨hint,hineq.trans ?_⟩
 exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (moment_nonneg _ _ _) hm (by positivity)) hC.le)
   (Hsq_nonneg _ _ _)
theorem gn_time_two (hΩ:IsBoundedLipschitzDomain Ω) :
   ∃ C:ℝ,0< C∧∀ (I:Set ℝ) (u:E (N+1)×ℝ→ℝ)
     (g:E (N+1)×ℝ→ Fin (N+1)→ℝ),SliceGraph Ω I u g→∀ M:ℝ,
     (∀ᵐ t ∂volume.restrict I,(∫ x in Ω,u (x,t)^2)≤ M) →
     IntegrableOn (fun z => |u z| ^ (2+4/(N+1:ℝ))) (Ω ×ˢ I) volume ∧
     (∫ z in Ω ×ˢ I, |u z| ^ (2+4/(N+1:ℝ))) ≤
       C*M^(2/(N+1:ℝ))*cylinderHsq Ω I u g:=by
 obtain ⟨C,hC,h⟩:=gn_two hΩ
 refine ⟨C,hC,?_⟩
 intro I u g G M hM
 apply gn_time_transfer Ω (p:=2) (by positivity) hC _ G
 · simpa only [moment_two] using hM
 · intro f d hfd
   rw [moment_two]
   exact h f d hfd
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def cyl (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ):Set (E (N+1)×ℝ) :=
 (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
def pdist (z w:E (N+1)×ℝ):ℝ :=
 dist z.1 w.1+Real.sqrt |z.2-w.2|
def ParHold (S:Set (E (N+1)×ℝ)) (u:E (N+1)×ℝ→ℝ) (β K:ℝ):Prop :=
 ∀ z∈ S,∀ w∈ S, |u z-u w| ≤ K*pdist z w^β
def MorreyOn (Ω:Set (E (N+1))) (S:Set (E (N+1)×ℝ))
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (α K R:ℝ):Prop :=
 ∀ z∈ S,∀ r:ℝ,0< r→ r≤ R →
   (∫ p in cyl Ω z r,∑ i,(g p i)^2)≤ K*r^((N+1:ℝ)+2*α)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
structure UniformCone (Ω:Set (E (N+1))) where
 R:ℝ
 L:ℝ
 Rpos:0< R
 Lone:1≤ L
 inwardMoves:∀ z∈ closure Ω,∃ v:E (N+1),‖v‖+1≤ L ∧
   AdmitsMoves Ω (Ω∩ball z R) v R
theorem uniform_cone (hΩ:IsBoundedLipschitzDomain Ω):Nonempty (UniformCone Ω):=by
 classical
 choose a R v ha hR hm using fun i:closure Ω=>local_moves hΩ i.1 i.2
 let V (i:closure Ω):=ball i.1 (a i/2)
 have hcv:closure Ω ⊆ ⋃ i,V i:=by
   intro x hx
   exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (ha _))⟩
 obtain ⟨s,hs⟩:=hΩ.2.2.1.isCompact_closure.elim_finite_subcover V
   (fun _=>isOpen_ball) hcv
 have sne:s.Nonempty:=by
   obtain ⟨x,hx⟩:=hΩ.2.1
   obtain ⟨i,hi,_⟩:=mem_iUnion₂.mp (hs (subset_closure hx))
   exact ⟨i,hi⟩
 let m (i):=min (a i/2) (R i)
 obtain ⟨j,_,hj⟩:=Finset.exists_min_image s m sne
 obtain ⟨k,_,hk⟩:=Finset.exists_max_image s (fun i=>‖v i‖ + 1) sne
 refine ⟨⟨m j,‖v k‖+1,lt_min (half_pos (ha j)) (hR j),
   by linarith [norm_nonneg (v k)], ?_⟩⟩
 intro z hz
 obtain ⟨i,hi,hiz⟩:=mem_iUnion₂.mp (hs hz)
 refine ⟨v i,hk i hi, ?_⟩
 intro r hr hr' x hx
 have hid:=le_min_iff.mp (hj i hi)
 have hx':x∈ ball i.1 (a i):=by
   have h1:dist x z< m j:=hx.2
   have h2:dist z i.1< a i/2:=hiz
   rw [mem_ball]
   linarith [dist_triangle x z i.1,hid.1]
 exact hm i r hr (hr'.trans hid.2) x ⟨hx.1,hx'⟩
def patch (Ω:Set (E (N+1))) (z:E (N+1)) (r:ℝ):Set (E (N+1)) :=
 Ω∩ball z r
def innerBall (z v:E (N+1)) (r:ℝ):Set (E (N+1)) :=
 closedBall (z+(2*r)•v) r
theorem innerBall_image {z x:E (N+1)} {r:ℝ} (hx:x∈ ball z r) (v:E (N+1)) :
   innerBall z v r⊆(fun w=>x+w) '' closedBall ((2*r)•v) (2*r):=by
 intro y hy
 refine ⟨y-x, ?_,add_sub_cancel _ _⟩
 have ha:dist y (z+(2*r)•v)≤ r:=hy
 have hb:dist (z+(2*r)•v) (x+(2*r)•v)< r:=by
   rw [dist_add_right,dist_comm]
   exact hx
 rw [mem_closedBall, ← dist_add_left x,add_sub_cancel]
 linarith [dist_triangle y (z+(2*r)•v) (x+(2*r)•v)]
theorem patch_moves {z v:E (N+1)} {r R L:ℝ} (hr:0< r)
   (hr':2*r≤ R) (hL:‖v‖+1≤ L) (hm:AdmitsMoves Ω (Ω∩ball z R) v R)
   {w:E (N+1)} (hw:w∈ closedBall ((2*r)•v) (2*r)) :
   ∀ x∈ patch Ω z r,∀ t∈ Icc (0:ℝ) 1,
     x+t•w∈ patch Ω z ((2*L+1)*r):=by
 intro x hx t ht
 refine ⟨hm _ (by positivity) hr' x
   ⟨hx.1,ball_subset_ball (by linarith:r≤ R) hx.2⟩ w hw t ht, ?_⟩
 have ha:dist x z< r:=hx.2
 have hd:dist (x+t•w) x≤2*r*L:=by
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans <|
     (move_length (by positivity) hw).trans (mul_le_mul_of_nonneg_left hL (by positivity))
 rw [mem_ball]
 linarith [dist_triangle (x+t•w) x z]
theorem innerBall_patch {z v:E (N+1)} {r R L:ℝ} (hz:z∈ closure Ω) (hr:0< r)
   (hr':2*r≤ R) (hL:‖v‖+1≤ L) (hm:AdmitsMoves Ω (Ω∩ball z R) v R) :
   innerBall z v r⊆ patch Ω z ((2*L+1)*r):=by
 obtain ⟨x,hx,hxz⟩:=Metric.mem_closure_iff.mp hz r hr
 have hx':x∈ ball z r:=by rw [mem_ball,dist_comm]; exact hxz
 intro y hy
 obtain ⟨w,hw,rfl⟩:=innerBall_image hx' v hy
 simpa using patch_moves hr hr' hL hm hw x ⟨hx,hx'⟩ 1 (right_mem_Icc.mpr zero_le_one)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def spatialMean (S:Set (E (N+1))) (f:E (N+1)→ℝ):ℝ :=
 (∫ x in S,f x)/volume.real S
theorem translate_to_ball {U V B:Set (E (N+1))} (hU:Bornology.IsBounded U)
   (ho:MeasurableSet U) (hV:Bornology.IsBounded V)
   (hB:Bornology.IsBounded B) (hB':MeasurableSet B)
   (hs:∀ x∈ U,V⊆(fun w=>x+w) '' B)
   {F:E (N+1)→ E (N+1)→ℝ} (hF:Continuous (Function.uncurry F))
   (hn:∀ x y,0≤ F x y) {M:ℝ}
   (h:∀ w∈ B,(∫ x in U,F x (x+w))≤ M) :
   (∫ x in U,∫ y in V,F x y)≤ volume.real B*M:=by
 let G (x w):=F x (x+w)
 have hI:Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict V)) :=
   continuous_prod_int hU hV hF
 have hJ:Integrable (Function.uncurry G) ((volume.restrict U).prod (volume.restrict B)) :=
   continuous_prod_int hU hB
     (hF.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
 calc
   _≤∫ x in U,∫ w in B,G x w:=by
     apply setIntegral_mono_on hI.integral_prod_left hJ.integral_prod_left ho
     intro x hx
     change (∫ y in V,F x y)≤∫ w in B,F x (x+w)
     rw [integral_translate_left]
     have hb:Bornology.IsBounded ((fun w=>x+w) '' B) :=
       ((hB.isCompact_closure.image (continuous_const.add continuous_id)).isBounded).subset
         (image_mono subset_closure)
     have hc:Continuous (F x):=hF.comp (continuous_const.prodMk continuous_id)
     exact setIntegral_mono_set (continuous_int hb hc) (Eventually.of_forall (hn x))
       (Eventually.of_forall (fun _ hy=>hs x hx hy))
   _=∫ w in B,∫ x in U,G x w:=integral_integral_swap hJ
   _≤∫ _w in B,M:=setIntegral_mono_on hJ.integral_prod_right
     (integrableOn_const hB.measure_lt_top.ne) hB' h
   _=_:=by rw [setIntegral_const,smul_eq_mul]
theorem mean_difference {V:Set (E (N+1))} (hV:Bornology.IsBounded V)
   {f:E (N+1)→ℝ} (hf:Continuous f) (c:ℝ) (hp:0< volume.real V) :
   (∫ y in V,c-f y)=volume.real V*(c-spatialMean V f):=by
 have hc:IntegrableOn (fun _=>c) V volume:=integrableOn_const hV.measure_lt_top.ne
 rw [integral_sub hc (continuous_int hV hf),
   setIntegral_const,smul_eq_mul,spatialMean,mul_sub,mul_div_cancel₀ _ hp.ne']
theorem sq_mean_difference {V:Set (E (N+1))} (hV:Bornology.IsBounded V)
   {f:E (N+1)→ℝ} (hf:Continuous f) (c:ℝ) (hp:0< volume.real V) :
   volume.real V*(c-spatialMean V f)^2≤∫ y in V,(c-f y)^2:=by
 have hi:Continuous (fun y=>c-f y):=continuous_const.sub hf
 have h:=sq_integral_le hV.measure_lt_top hp (continuous_int hV hi)
   (continuous_int hV (hi.pow 2))
 rw [mean_difference hV hf c hp,mul_pow] at h
 apply le_of_mul_le_mul_left _ hp
 rw [← mul_assoc, ← sq]
 exact h
theorem abs_mean_difference {V:Set (E (N+1))} (hV:Bornology.IsBounded V)
   {f:E (N+1)→ℝ} (hf:Continuous f) (c:ℝ) (hp:0< volume.real V) :
   volume.real V * |c-spatialMean V f| ≤ ∫ y in V, |c-f y| := by
 have h:=abs_integral_le_integral_abs (μ:=volume.restrict V) (f:=fun y=>c-f y)
 rwa [mean_difference hV hf c hp,abs_mul,abs_of_pos hp] at h
theorem patch_estimate {z v:E (N+1)} {r:ℝ} (hr:0< r) (hΩ:IsOpen Ω)
   {f:E (N+1)→ℝ} (hf:Continuous f) {P:ℝ→ℝ} (hP:Continuous P)
   (hn:∀ t,0≤ P t)
   (hmean:∀ x,volume.real (innerBall z v r)*P (f x-spatialMean (innerBall z v r) f) ≤
     ∫ y in innerBall z v r,P (f x-f y)) {M:ℝ}
   (hM:∀ w∈ closedBall ((2*r)•v) (2*r),(∫ x in patch Ω z r,P (f x-f (x+w)))≤ M) :
   (∫ x in patch Ω z r,P (f x-spatialMean (innerBall z v r) f))≤(2:ℝ)^(N+1)*M:=by
 let U:=patch Ω z r
 let V:=innerBall z v r
 let B:=closedBall ((2*r)•v) (2*r)
 let F (x y:E (N+1)):=P (f x-f y)
 have hU:Bornology.IsBounded U:=isBounded_ball.subset inter_subset_right
 have ho:MeasurableSet U:=(hΩ.inter isOpen_ball).measurableSet
 have hV:Bornology.IsBounded V:=isBounded_closedBall
 have hB:Bornology.IsBounded B:=isBounded_closedBall
 have hF:Continuous (Function.uncurry F) :=
   hP.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
 have hI:Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict V)) :=
   continuous_prod_int hU hV hF
 have hp:0< volume.real V:=by
   unfold V innerBall
   rw [ballVol_eq _ hr]
   exact ballVol_pos _ hr
 apply le_of_mul_le_mul_left _ hp
 rw [← integral_const_mul]
 calc
   _≤∫ x in U,∫ y in V,F x y :=
     integral_mono ((continuous_int hU (hP.comp (hf.sub continuous_const))).const_mul _)
       hI.integral_prod_left hmean
   _≤ volume.real B*M:=translate_to_ball hU ho hV hB measurableSet_closedBall
     (fun _ hx=>innerBall_image hx.2 v) hF (fun x y=>hn _) hM
   _=_:=by
     unfold V B innerBall
     rw [ballVol_eq _ (by positivity:0<2*r),ballVol_eq _ hr]
     unfold ballVol
     rw [mul_pow]
     ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def gradNorm (g:E (N+1)→ Fin (N+1)→ℝ) (x:E (N+1)):=Real.sqrt (energy g x)
theorem continuous_gradNorm {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) :
   Continuous (gradNorm (grad f)):=(continuous_energy hf).sqrt
theorem segment_abs {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f) (x w:E (N+1)) :
   |f x-f (x+w)| ≤ ‖w‖ * ∫ t in Icc (0:ℝ) 1,gradNorm (grad f) (x+t•w):=by
 let D (t:ℝ):=fderiv ℝ f (x+t•w) w
 have ht:Continuous (fun t:ℝ=>x+t•w):=by fun_prop
 have hc:Continuous D:=((hf.continuous_fderiv one_ne_zero).comp ht).clm_apply continuous_const
 have hd (t:ℝ):HasDerivAt (fun u:ℝ=>f (x+u•w)) (D t) t:=by
   have h:HasDerivAt (fun u:ℝ=>x+u•w) w t:=by
     simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
   exact ((hf.differentiable one_ne_zero) (x+t•w)).hasFDerivAt.comp_hasDerivAt t h
 have hid:(∫ t in Icc (0:ℝ) 1,D t)=f (x+w)-f x:=by
   rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
   simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun t _=>hd t) (hc.intervalIntegrable (μ:=volume) 0 1)
 have hb:=isBounded_Icc (0:ℝ) 1
 rw [abs_sub_comm, ← hid, ← integral_const_mul]
 apply abs_integral_le_integral_abs.trans
 apply integral_mono (continuous_int hb hc.abs)
   (continuous_int hb (continuous_const.mul ((continuous_gradNorm hf).comp ht)))
 intro t
 change |D t| ≤ ‖w‖ * Real.sqrt (energy (grad f) (x+t•w))
 have h:=Real.sqrt_le_sqrt (directional_le (f:=f) (x+t•w) w)
 rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
 exact h
theorem translation_abs {f:E (N+1)→ℝ} (hf:ContDiff ℝ 1 f)
   (hΩ:Bornology.IsBounded Ω) {U:Set (E (N+1))} (hU:U⊆Ω) {w:E (N+1)}
   (h:∀ x∈ U,∀ t∈ Icc (0:ℝ) 1,x+t•w∈Ω) :
   (∫ x in U, |f x-f (x+w)|)≤‖w‖ * ∫ x in Ω,gradNorm (grad f) x:=by
 let J:=Icc (0:ℝ) 1
 let F (x:E (N+1)) (t:ℝ):=gradNorm (grad f) (x+t•w)
 have hb:=hΩ.subset hU
 have hJ:Bornology.IsBounded J:=isBounded_Icc _ _
 have hF:Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict J)) :=
   continuous_prod_int hb hJ ((continuous_gradNorm hf).comp
     (continuous_fst.add (continuous_snd.smul continuous_const)))
 have hi:(∫ x in U, |f x-f (x+w)|) ≤
     ∫ x in U,‖w‖ * ∫ t in J,F x t :=
   integral_mono (continuous_int hb ((hf.continuous.sub
     (hf.continuous.comp (continuous_id.add continuous_const))).abs))
     (hF.integral_prod_left.const_mul _) (fun x=>segment_abs hf x w)
 rw [integral_const_mul,integral_integral_swap hF] at hi
 refine hi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
 have hvol:volume.real J=1:=by simp [J]
 calc
   (∫ t in J,∫ x in U,F x t)≤∫ _t in J,∫ x in Ω,gradNorm (grad f) x:=by
     apply setIntegral_mono_on hF.integral_prod_right
       (integrableOn_const hJ.measure_lt_top.ne) measurableSet_Icc
     intro t ht
     dsimp only [Function.uncurry,F]
     rw [integral_translate]
     apply setIntegral_mono_set (continuous_int hΩ (continuous_gradNorm hf))
       (Eventually.of_forall (fun _=>Real.sqrt_nonneg _))
     exact Eventually.of_forall fun _ ⟨x,hx,heq⟩=>heq ▸ h x hx t ht
   _=_:=by rw [setIntegral_const,hvol,one_smul]
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem patch_bounded (Ω:Set (E (N+1))) (z:E (N+1)) (r:ℝ) :
   Bornology.IsBounded (patch Ω z r) :=
 isBounded_ball.subset inter_subset_right
theorem patch_mono {z:E (N+1)} {r s:ℝ} (h:r≤ s):patch Ω z r⊆ patch Ω z s :=
 inter_subset_inter (Subset.refl _) (ball_subset_ball h)
theorem patch_open (hΩ:IsOpen Ω) (z:E (N+1)) (r:ℝ):IsOpen (patch Ω z r) :=
 hΩ.inter isOpen_ball
theorem patch_nonempty {z:E (N+1)} (hz:z∈ closure Ω) {r:ℝ} (hr:0< r) :
   (patch Ω z r).Nonempty:=by
 obtain ⟨x,hx,hxz⟩:=Metric.mem_closure_iff.mp hz r hr
 exact ⟨x,hx,by rw [mem_ball,dist_comm]; exact hxz⟩
theorem volume_pos_of_open {S:Set (E (N+1))} (ho:IsOpen S) (hb:Bornology.IsBounded S)
   (hne:S.Nonempty):0< volume.real S :=
 ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hb.measure_lt_top.ne
theorem patch_pos (hΩ:IsOpen Ω) {z:E (N+1)} (hz:z∈ closure Ω)
   {r:ℝ} (hr:0< r):0< volume.real (patch Ω z r) :=
 volume_pos_of_open (patch_open hΩ z r) (patch_bounded _ _ _) (patch_nonempty hz hr)
def UniformCone.dilation (C:UniformCone Ω):ℝ:=2*C.L+1
theorem UniformCone.dilation_ge (C:UniformCone Ω):1≤ C.dilation:=by
 unfold UniformCone.dilation
 linarith [C.Lone]
theorem UniformCone.patch_dilate (C:UniformCone Ω) (z:E (N+1)) {r:ℝ} (hr:0< r) :
   patch Ω z r⊆ patch Ω z (C.dilation*r) :=
 patch_mono (le_mul_of_one_le_left hr.le C.dilation_ge)
theorem UniformCone.local_poincare (C:UniformCone Ω) (hΩ:IsOpen Ω)
   {z:E (N+1)} (hz:z∈ closure Ω) {r:ℝ} (hr:0< r) (hr':2*r≤ C.R) :
   ∃ V:Set (E (N+1)),IsCompact V∧V⊆ patch Ω z (C.dilation*r) ∧
     volume.real V=ballVol N r∧∀ f:E (N+1)→ℝ,ContDiff ℝ 1 f →
     (∫ x in patch Ω z r,(f x-spatialMean V f)^2) ≤
       (2:ℝ)^(N+1)*((2*r*C.L)^2*dirichlet (patch Ω z (C.dilation*r)) (grad f)) ∧
     (∫ x in patch Ω z r, |f x-spatialMean V f|) ≤
       (2:ℝ)^(N+1)*(2*r*C.L * ∫ x in patch Ω z (C.dilation*r),gradNorm (grad f) x):=by
 obtain ⟨v,hv,hm⟩:=C.inwardMoves z hz
 let V:=innerBall z v r
 let U:=patch Ω z (C.dilation*r)
 have hc:IsCompact V:=isCompact_closedBall _ _
 have heq:volume.real V=ballVol N r:=ballVol_eq _ hr
 have hp:0< volume.real V:=heq.symm ▸ ballVol_pos N hr
 have hB:=patch_bounded Ω z (C.dilation*r)
 have hs:=C.patch_dilate z hr
 have hw (w) (hw:w∈ closedBall ((2*r)•v) (2*r)):‖w‖ ≤ 2*r*C.L :=
   (move_length (by positivity) hw).trans (mul_le_mul_of_nonneg_left hv (by positivity))
 refine ⟨V,hc,innerBall_patch hz hr hr' hv hm,heq,?_⟩
 intro f hf
 constructor
 · refine patch_estimate (v:=v) hr hΩ hf.continuous
     (P:=fun s=>s^2) (by fun_prop) (fun t=>sq_nonneg t)
     (fun x=>sq_mean_difference hc.isBounded hf.continuous (f x) hp) ?_
   intro w hW
   exact (translation_sq hf hB hs (patch_moves hr hr' hv hm hW)).trans
     (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) (hw w hW) 2)
       (dirichlet_nonneg _ _))
 · refine patch_estimate (v:=v) hr hΩ hf.continuous
     (P:=abs) continuous_abs abs_nonneg
     (fun x=>abs_mean_difference hc.isBounded hf.continuous (f x) hp) ?_
   intro w hW
   exact (translation_abs hf hB hs (patch_moves hr hr' hv hm hW)).trans
     (mul_le_mul_of_nonneg_right (hw w hW) (integral_nonneg fun _=>Real.sqrt_nonneg _))
theorem UniformCone.density (C:UniformCone Ω) (hΩ:IsOpen Ω)
   {z:E (N+1)} (hz:z∈ closure Ω) {r:ℝ} (hr:0< r) (hr':2*r≤ C.R) :
   ballVol N (r/C.dilation)≤ volume.real (patch Ω z r):=by
 have hd:0< C.dilation:=lt_of_lt_of_le zero_lt_one C.dilation_ge
 have hle:r/C.dilation≤ r:=div_le_self hr.le C.dilation_ge
 obtain ⟨V,_,hs,heq,_⟩:=C.local_poincare hΩ hz (div_pos hr hd) (by linarith)
 rw [mul_div_cancel₀ _ hd.ne'] at hs
 rw [← heq]
 exact measureReal_mono hs (patch_bounded _ _ _).measure_lt_top.ne
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Limits
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {f:ℕ→ X→ℝ} {g:X→ℝ}
theorem tendsto_int_of_sq [IsFiniteMeasure μ] (hf:∀ j,MemLp (f j) 2 μ) (hg:MemLp g 2 μ)
   (h:Tendsto (fun j=>∫ x,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x,f j x ∂μ) atTop (𝓝 (∫ x,g x ∂μ)):=by
 have h1:MemLp (fun _=>(1:ℝ)) 2 μ:=memLp_const 1
 let u:=h1.toLp _
 have hid {v:X→ℝ} (hv:MemLp v 2 μ):⟪hv.toLp v,u⟫ = ∫ x,v x ∂μ:=by
   rw [L2.inner_def]
   apply integral_congr_ae
   filter_upwards [hv.coeFn_toLp,h1.coeFn_toLp] with x hx hx'
   unfold u
   rw [Real.inner_apply,hx,hx',mul_one]
 simpa only [hid] using (tendsto_toLp hf hg h).inner
   (tendsto_const_nhds (x:=u)) (𝕜:=ℝ)
theorem tendsto_sq_restrict {S W:Set X} (hs:S⊆ W)
   (hf:∀ j,MemLp (f j) 2 (μ.restrict W)) (hg:MemLp g 2 (μ.restrict W))
   (h:Tendsto (fun j=>∫ x in W,(f j x-g x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x in S,(f j x-g x)^2 ∂μ) atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
 · exact fun j=>integral_nonneg (fun _=>sq_nonneg _)
 intro j
 exact setIntegral_mono_set ((hf j).sub hg).integrable_sq
   (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall fun _=>@hs _)
theorem tendsto_centered [IsFiniteMeasure μ] (hf:∀ j,MemLp (f j) 2 μ) (hg:MemLp g 2 μ)
   (h:Tendsto (fun j=>∫ x,(f j x-g x)^2 ∂μ) atTop (𝓝 0))
   {c:ℕ→ℝ} {a:ℝ} (hc:Tendsto c atTop (𝓝 a)) :
   Tendsto (fun j=>∫ x,((f j x-c j)-(g x-a))^2 ∂μ) atTop (𝓝 0):=by
 have hlim:=(h.const_mul 2).add ((((hc.sub_const a).pow 2).const_mul (μ.real univ)).const_mul 2)
 simp only [sub_self,mul_zero,zero_pow (by decide:2≠0),add_zero] at hlim
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
 · exact fun j=>integral_nonneg (fun _=>sq_nonneg _)
 intro j
 have ht:=integral_sq_sub_bound ((hf j).sub hg)
   (memLp_const (c j-a) (μ:=μ) (p:=2))
 simp only [Pi.sub_apply,integral_const,smul_eq_mul] at ht
 simpa only [sub_sub_sub_comm (f j _) (g _) (c j) a] using ht
end Limits
theorem tendsto_mean {S:Set (E (N+1))} (hs:Bornology.IsBounded S)
   {φ:ℕ→ E (N+1)→ℝ} {f:E (N+1)→ℝ} (hφ:∀ j,MemLp (φ j) 2 (volume.restrict S))
   (hf:MemLp f 2 (volume.restrict S))
   (h:Tendsto (fun j=>∫ x in S,(φ j x-f x)^2) atTop (𝓝 0)) :
   Tendsto (fun j=>spatialMean S (φ j)) atTop (𝓝 (spatialMean S f)):=by
 have:IsFiniteMeasure (volume.restrict S):=isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
 exact (tendsto_int_of_sq hφ hf h).div_const _
theorem memLp_gradNorm {g:E (N+1)→ Fin (N+1)→ℝ}
   (hg:∀ i,MemLp (fun x=>g x i) 2 (volume.restrict Ω)) :
   MemLp (gradNorm g) 2 (volume.restrict Ω):=by
 have hi:IntegrableOn (energy g) Ω volume :=
   integrable_finsetSum Finset.univ fun i _=>(hg i).integrable_sq
 apply (memLp_two_iff_integrable_sq
   (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1)).mpr
 simpa only [Real.sq_sqrt (energy_nonneg g _)] using! hi
theorem gradNorm_sq_sub {g h:E (N+1)→ Fin (N+1)→ℝ} (x:E (N+1)) :
   (gradNorm g x-gradNorm h x)^2≤∑ i,(g x i-h x i)^2:=by
 let a:E (N+1):=WithLp.toLp 2 (g x)
 let b:E (N+1):=WithLp.toLp 2 (h x)
 have hga:gradNorm g x=‖a‖ := by
   rw [← Real.sqrt_sq (norm_nonneg a),EuclideanSpace.real_norm_sq_eq]
   rfl
 have hgb:gradNorm h x=‖b‖ := by
   rw [← Real.sqrt_sq (norm_nonneg b),EuclideanSpace.real_norm_sq_eq]
   rfl
 have hle:=pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) 2
 rw [sq_abs,EuclideanSpace.real_norm_sq_eq] at hle
 rw [hga,hgb]
 exact hle
theorem tendsto_gradNorm {G:ℕ→ E (N+1)→ Fin (N+1)→ℝ}
   {g:E (N+1)→ Fin (N+1)→ℝ} (hG:∀ j i,MemLp (fun x=>G j x i) 2 (volume.restrict Ω))
   (hg:∀ i,MemLp (fun x=>g x i) 2 (volume.restrict Ω))
   (h:∀ i,Tendsto (fun j=>∫ x in Ω,(G j x i-g x i)^2) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x in Ω,(gradNorm (G j) x-gradNorm g x)^2) atTop (𝓝 0):=by
 have ht:=tendsto_finsetSum (a:=fun _=>(0:ℝ)) Finset.univ (fun i _=>h i)
 rw [Finset.sum_const_zero] at ht
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
 · exact fun j=>integral_nonneg (fun _=>sq_nonneg _)
 intro j
 have hi (i) (_:i∈ Finset.univ):IntegrableOn (fun x=>(G j x i-g x i)^2) Ω volume :=
   ((hG j i).sub (hg i)).integrable_sq
 dsimp only
 rw [← integral_finsetSum _ hi]
 exact integral_mono ((memLp_gradNorm (hG j)).sub (memLp_gradNorm hg)).integrable_sq
   (integrable_finsetSum _ hi) gradNorm_sq_sub
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem transition_smooth:ContDiff ℝ 1 Real.smoothTransition :=
 Real.smoothTransition.contDiff (n:=1)
theorem transition_bound :
   ∃ A:ℝ,0< A∧∀ t:ℝ, |deriv Real.smoothTransition t| ≤ A:=by
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
   (transition_smooth.continuous_deriv le_rfl).continuousOn
 refine ⟨|C|+1,by positivity, ?_⟩
 intro t
 by_cases h0:0≤ t
 · by_cases h1:t≤1
   · have h:=hC t ⟨h0,h1⟩
     rw [Real.norm_eq_abs] at h
     exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
   · have h:Real.smoothTransition =ᶠ[𝓝 t] (fun _=>1):=by
       filter_upwards [lt_mem_nhds (lt_of_not_ge h1)] with x hx
       exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
     rw [h.deriv_eq,deriv_const,abs_zero]
     positivity
 · have h:Real.smoothTransition =ᶠ[𝓝 t] (fun _=>0):=by
     filter_upwards [gt_mem_nhds (lt_of_not_ge h0)] with x hx
     exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
   rw [h.deriv_eq,deriv_const,abs_zero]
   positivity
def cutArg (z:E (N+1)) (r m:ℝ) (x:E (N+1)) :=
 (m^2-r^2)⁻¹*(m^2-‖x-z‖^2)
theorem cutArg_smooth (z:E (N+1)) (r m:ℝ):ContDiff ℝ 1 (cutArg z r m) :=
 contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
theorem cutArg_grad (z:E (N+1)) (r m:ℝ) (x:E (N+1)) (i:Fin (N+1)) :
   grad (cutArg z r m) x i =
     (m^2-r^2)⁻¹ * -(2 * ⟪x-z,EuclideanSpace.single i 1⟫):=by
 have h:=((((hasFDerivAt_id (𝕜:=ℝ) x).sub_const z).norm_sq).const_sub (m^2)).const_smul
   ((m^2-r^2)⁻¹)
 unfold grad
 have hh:fderiv ℝ (cutArg z r m) x=_:=h.fderiv
 rw [hh]
 simp [two_smul,two_mul,inner_sub_left]
 ring
theorem spatial_cutoff (N:ℕ) :
   ∃ C:ℝ,0< C∧∀ (z:E (N+1)) (r d:ℝ),0< r→ r< d →
     ∃ η:E (N+1)→ℝ,ContDiff ℝ 1 η∧HasCompactSupport η∧tsupport η⊆ ball z d ∧
       (∀ x,0≤η x∧η x≤1)∧(∀ x∈ ball z r,η x=1)∧∀ x i, |grad η x i| ≤ C/(d-r):=by
 obtain ⟨A,hA,hbound⟩:=transition_bound
 refine ⟨4*A,by positivity,?_⟩
 intro z r d hr hd
 let m:=(r+d)/2
 have hm:r< m:=by unfold m; linarith
 have hm':m< d:=by unfold m; linarith
 have hp:0< m^2-r^2:=by nlinarith
 let η:=Real.smoothTransition∘cutArg z r m
 have hs:Function.support η⊆ closedBall z m:=by
   intro x hx
   by_contra h
   have h':m<‖x-z‖ := by
     rw [mem_closedBall,dist_eq_norm,not_le] at h
     exact h
   have hzero:η x=0:=Real.smoothTransition.zero_of_nonpos
     (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (by nlinarith))
   exact hx hzero
 have ht:tsupport η⊆ closedBall z m:=closure_minimal hs isClosed_closedBall
 refine ⟨η,transition_smooth.comp (cutArg_smooth z r m),
   HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
   ht.trans (closedBall_subset_ball hm'),fun x =>
     ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩, ?_, ?_⟩
 · intro x hx
   rw [mem_ball,dist_eq_norm] at hx
   apply Real.smoothTransition.one_of_one_le
   unfold cutArg
   rw [le_inv_mul_iff₀ hp,mul_one]
   nlinarith [norm_nonneg (x-z)]
 intro x i
 have hd':=sub_pos.mpr hd
 by_cases hx:x∈ tsupport η
 · have hx':=ht hx
   rw [mem_closedBall,dist_eq_norm] at hx'
   have hinner:=abs_real_inner_le_norm (x-z) (EuclideanSpace.single i 1)
   have hh:‖(EuclideanSpace.single i 1:E (N+1))‖ = 1:=by simp
   rw [hh,mul_one] at hinner
   unfold η
   rw [grad_comp (cutArg_smooth _ _ _) transition_smooth,cutArg_grad,abs_mul,
     abs_mul,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hp),abs_of_pos (by norm_num:(0:ℝ)<2)]
   refine (mul_le_mul (hbound _) (mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left (hinner.trans hx') (by norm_num:(0:ℝ)≤2))
     (inv_nonneg.mpr hp.le)) (by positivity) hA.le).trans ?_
   field_simp
   have hm2:2*(m^2-r^2)=(d-r)*(m+r):=by unfold m; ring
   nlinarith
 · rw [grad,fderiv_of_notMem_tsupport ℝ hx,zero_apply,abs_zero]
   positivity
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def tWindow (z:E (N+1)×ℝ) (r:ℝ):Set ℝ :=
 Ioo (z.2-r^2) z.2
def excess (u:E (N+1)×ℝ→ℝ) (s k:ℝ) (p:E (N+1)×ℝ) :=
 max (s*u p-k) 0
def cylMean (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ):ℝ :=
 (∫ p in cyl Ω z r,u p)/volume.real (cyl Ω z r)
def campE (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ):ℝ :=
 ∫ p in cyl Ω z r,(u p-cylMean Ω z r u)^2
def DGClass (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (Λ:ℝ):Prop :=
 MemLp u 2 (volume.restrict (cyl Ω z R)) ∧
 ∀ s:ℝ, |s| = 1→∀ k:ℝ,
   ∃ g:E (N+1)×ℝ→ Fin (N+1)→ℝ,
     SliceGraph (patch Ω z.1 R) (tWindow z R) (excess u s k) g ∧
     ∀ r d:ℝ,0< r→ r< d→ d< R →
     ∀ᵐ a ∂volume.restrict (tWindow z R),∀ᵐ b ∂volume.restrict (tWindow z R),a< b →
       (∫ x in patch Ω z.1 r,excess u s k (x,b)^2) +
         Λ⁻¹*(∑ i,∫ p in (patch Ω z.1 r) ×ˢ Ioo a b,g p i^2) ≤
       (∫ x in patch Ω z.1 d,excess u s k (x,a)^2) +
         Λ/(d-r)^2 * ∫ p in (patch Ω z.1 d) ×ˢ Ioo a b,excess u s k p^2
def HasCampanatoDecay (Ω:Set (E (N+1))) (Λ C γ R₀:ℝ):Prop :=
 ∀ (z:E (N+1)×ℝ),z.1∈ closure Ω→∀ R:ℝ,0< R→ R≤ R₀ →
   ∀ u:E (N+1)×ℝ→ℝ,DGClass Ω z R u Λ→∀ ρ:ℝ,0<ρ→ρ< R →
     campE Ω z ρ u≤ C*(ρ/R)^((N+1:ℝ)+2+2*γ)*campE Ω z R u
theorem InGraph.mono {S:Set (E (N+1))} {f:E (N+1)→ℝ} {g:E (N+1)→ Fin (N+1)→ℝ}
   (h:InGraph Ω f g) (hs:S⊆Ω) (hΩ:Bornology.IsBounded Ω):InGraph S f g:=by
 obtain ⟨hf,hg,φ,hφ,hf',hg'⟩:=h
 have hm:volume.restrict S≤ volume.restrict Ω:=Measure.restrict_mono hs le_rfl
 exact ⟨hf.mono_measure hm,fun i=>(hg i).mono_measure hm,φ,hφ,
   tendsto_sq_restrict hs (fun j=>memLp_two hΩ (hφ j).continuous) hf hf',
   fun i=>tendsto_sq_restrict hs (fun j=>memLp_two hΩ (continuous_grad (hφ j) i))
     (hg i) (hg' i)⟩
theorem centered_limits {S V:Set (E (N+1))} (hΩ:Bornology.IsBounded Ω)
   (hS:S⊆Ω) (hV:V⊆Ω)
   {f:E (N+1)→ℝ} {φ:ℕ→ E (N+1)→ℝ}
   (hφ:∀ j,MemLp (φ j) 2 (volume.restrict Ω)) (hf:MemLp f 2 (volume.restrict Ω))
   (h:Tendsto (fun j=>∫ x in Ω,(φ j x-f x)^2) atTop (𝓝 0)) :
   Tendsto (fun j=>∫ x in S,(φ j x-spatialMean V (φ j))^2)
     atTop (𝓝 (∫ x in S,(f x-spatialMean V f)^2)) ∧
   Tendsto (fun j=>∫ x in S, |φ j x-spatialMean V (φ j)|)
     atTop (𝓝 (∫ x in S, |f x-spatialMean V f|)):=by
 have hm:volume.restrict S≤ volume.restrict Ω:=Measure.restrict_mono hS le_rfl
 have hm':volume.restrict V≤ volume.restrict Ω:=Measure.restrict_mono hV le_rfl
 have hs:volume S < ∞ := (hΩ.subset hS).measure_lt_top
 have:IsFiniteMeasure (volume.restrict S):=isFiniteMeasure_restrict.mpr hs.ne
 have ht:=tendsto_mean (hΩ.subset hV) (fun j=>(hφ j).mono_measure hm') (hf.mono_measure hm')
   (tendsto_sq_restrict hV hφ hf h)
 have hlim:=tendsto_centered (fun j=>(hφ j).mono_measure hm) (hf.mono_measure hm)
   (tendsto_sq_restrict hS hφ hf h) ht
 have hi (j):MemLp (fun x=>φ j x-spatialMean V (φ j)) 2 (volume.restrict S) :=
   ((hφ j).mono_measure hm).sub (memLp_const _)
 have hi':MemLp (fun x=>f x-spatialMean V f) 2 (volume.restrict S) :=
   (hf.mono_measure hm).sub (memLp_const _)
 exact ⟨tendsto_sq_int hi hi' hlim,tendsto_abs_int hs hi hi' hlim⟩
theorem UniformCone.local_poincare_graph (C:UniformCone Ω) (hΩ:IsOpen Ω)
   {z:E (N+1)} (hz:z∈ closure Ω) {r:ℝ} (hr:0< r) (hr':2*r≤ C.R) :
   ∃ V:Set (E (N+1)),IsCompact V∧V⊆ patch Ω z (C.dilation*r) ∧
     volume.real V=ballVol N r ∧
     ∀ (f:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ),
     InGraph (patch Ω z (C.dilation*r)) f g →
     (∫ x in patch Ω z r,(f x-spatialMean V f)^2) ≤
       (2:ℝ)^(N+1)*((2*r*C.L)^2*dirichlet (patch Ω z (C.dilation*r)) g) ∧
     (∫ x in patch Ω z r, |f x-spatialMean V f|) ≤
       (2:ℝ)^(N+1)*(2*r*C.L * ∫ x in patch Ω z (C.dilation*r),gradNorm g x):=by
 obtain ⟨V,hc,hs,hv,hP⟩:=C.local_poincare hΩ hz hr hr'
 refine ⟨V,hc,hs,hv,?_⟩
 rintro f g ⟨hf,hg,φ,hφ,hf',hg'⟩
 let U:=patch Ω z (C.dilation*r)
 have hb:=patch_bounded Ω z (C.dilation*r)
 have:IsFiniteMeasure (volume.restrict U):=isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
 have hi j:=memLp_two hb (hφ j).continuous
 obtain ⟨h2,h1⟩:=centered_limits hb (C.patch_dilate z hr) hs hi hf hf'
 have hd:=tendsto_dirichlet hb hφ hg hg'
 have hG (j i):=memLp_two hb (continuous_grad (hφ j) i)
 have hN:=tendsto_gradNorm (G:=fun j=>grad (φ j)) hG hg hg'
 have ht:=tendsto_int_of_sq (fun j=>memLp_gradNorm (hG j)) (memLp_gradNorm hg) hN
 exact ⟨le_of_tendsto_of_tendsto h2 ((hd.const_mul _).const_mul _)
     (Eventually.of_forall fun j=>(hP _ (hφ j)).1),
   le_of_tendsto_of_tendsto h1 ((ht.const_mul _).const_mul _)
     (Eventually.of_forall fun j=>(hP _ (hφ j)).2)⟩
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Variance
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {S W:Set X} {f:X→ℝ}
theorem sq_const_int (hs:μ S < ∞) (hf:MemLp f 2 (μ.restrict S)) (a:ℝ) :
   IntegrableOn (fun x=>(f x-a)^2) S μ:=by
 have:IsFiniteMeasure (μ.restrict S):=isFiniteMeasure_restrict.mpr hs.ne
 exact (hf.sub (memLp_const a)).integrable_sq
theorem variance_expand (hs:μ S < ∞) (hf:MemLp f 2 (μ.restrict S)) (a:ℝ) :
   (∫ x in S,(f x-a)^2 ∂μ) =
     (∫ x in S,f x^2 ∂μ)-2*a*(∫ x in S,f x ∂μ)+μ.real S*a^2:=by
 have:IsFiniteMeasure (μ.restrict S):=isFiniteMeasure_restrict.mpr hs.ne
 have h1:=hf.integrable_sq
 have h2:IntegrableOn (fun x=>2*a*f x) S μ:=(hf.integrable (by norm_num)).const_mul _
 have h3:IntegrableOn (fun _=>a^2) S μ:=integrableOn_const hs.ne
 have h12:IntegrableOn (fun x=>f x^2-2*a*f x) S μ:=h1.sub h2
 rw [← integral_const_mul, ← integral_sub h1 h2]
 rw [← smul_eq_mul (μ.real S), ← setIntegral_const, ← integral_add h12 h3]
 apply integral_congr_ae
 exact Eventually.of_forall fun x=>by dsimp; ring
theorem variance_min (hs:μ S < ∞) (hpos:0<μ.real S) (hf:MemLp f 2 (μ.restrict S)) (a:ℝ) :
   (∫ x in S,(f x-((∫ y in S,f y ∂μ)/μ.real S))^2 ∂μ)≤∫ x in S,(f x-a)^2 ∂μ:=by
 rw [variance_expand hs hf,variance_expand hs hf]
 let m:=(∫ y in S,f y ∂μ)/μ.real S
 have h:μ.real S*m=∫ y in S,f y ∂μ:=mul_div_cancel₀ _ hpos.ne'
 change _-2*m*_+μ.real S*m^2≤_
 linarith only [mul_nonneg hpos.le (sq_nonneg (a-m)),congrArg (fun y=>a*y) h,
   congrArg (fun y=>m*y) h]
theorem variance_mono (hs:μ S < ∞) (hf:MemLp f 2 (μ.restrict S)) (a:ℝ) (hw:W⊆ S) :
   (∫ x in W,(f x-a)^2 ∂μ)≤∫ x in S,(f x-a)^2 ∂μ :=
 setIntegral_mono_set (sq_const_int hs hf a) (Eventually.of_forall fun _=>sq_nonneg _)
   (Eventually.of_forall fun _=>@hw _)
theorem constants_gap (hs:μ S < ∞) (hf:MemLp f 2 (μ.restrict S)) (a b:ℝ) :
   μ.real S*(a-b)^2 ≤
   2*(∫ x in S,(f x-a)^2 ∂μ)+2*(∫ x in S,(f x-b)^2 ∂μ):=by
 have h1:=sq_const_int hs hf a
 have h2:=sq_const_int hs hf b
 have h3:IntegrableOn (fun _=>(a-b)^2) S μ:=integrableOn_const hs.ne
 rw [← smul_eq_mul (μ.real S), ← setIntegral_const, ← integral_const_mul, ← integral_const_mul,
   ← integral_add (h1.const_mul _) (h2.const_mul _)]
 apply integral_mono h3 ((h1.const_mul _).add (h2.const_mul _))
 intro x
 dsimp
 nlinarith [sq_nonneg (2*f x-a-b)]
end Variance
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem exists_small_rpow {C ε δ:ℝ} (hε:0<ε) (hδ:0<δ) :
   ∃ r:ℝ,0< r∧r<1∧C*r^δ≤ε:=by
 have ht:Tendsto (fun x:ℝ=>C*x^δ) (𝓝[>] 0) (𝓝 0):=by
   have h:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) :=
     tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
   have h':=(h.rpow_const (Or.inr hδ.le)).const_mul C
   simpa only [Real.zero_rpow hδ.ne',mul_zero] using h'
 obtain ⟨x,⟨hx,hx'⟩,he⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈ Ioo 0 1 from
   Ioo_mem_nhdsGT zero_lt_one).and (ht.eventually_le_const hε)).exists
 exact ⟨x,hx,hx',he⟩
theorem dg_iteration {C B δ:ℝ} (hC:0≤ C) (hB:0≤ B) (hδ:0<δ) :
   ∃ ε:ℝ,0<ε∧∀ Y:ℕ→ℝ,(∀ j,0≤ Y j)→ Y 0≤ε →
     (∀ j,Y (j+1)≤ C*B^j*(Y j)^(1+δ))→ Tendsto Y atTop (𝓝 0):=by
 obtain ⟨r,hr,hr',hBr⟩:=exists_small_rpow (C:=B) zero_lt_one hδ
 obtain ⟨ε,hε,_,hCε⟩:=exists_small_rpow (C:=C) hr hδ
 refine ⟨ε,hε,?_⟩
 intro Y hY hY₀ hrec
 have hbound (j:ℕ):Y j≤ε*r^j:=by
   induction j with
   | zero=>simpa using hY₀
   | succ j ih =>
     refine (hrec j).trans ?_
     have hp:=Real.rpow_le_rpow (hY j) ih (by positivity:0≤1+δ)
     refine (mul_le_mul_of_nonneg_left hp (by positivity:0≤ C*B^j)).trans ?_
     have hd:(r^j)^δ=(r^δ)^j:=by
       rw [← Real.rpow_natCast_mul hr.le,mul_comm (j:ℝ),Real.rpow_mul_natCast hr.le]
     rw [Real.rpow_add (by positivity:0<ε*r^j),Real.rpow_one,
       Real.mul_rpow hε.le (by positivity),hd]
     calc
       _=ε*r^j*(C*ε^δ)*(B*r^δ)^j:=by rw [mul_pow]; ring
       _≤ε*r^j*r*1 :=
         mul_le_mul (mul_le_mul_of_nonneg_left hCε (by positivity))
           (pow_le_one₀ (by positivity) hBr) (by positivity) (by positivity)
       _=_:=by rw [pow_succ]; ring
 have ht:=(tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul ε
 rw [mul_zero] at ht
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hY hbound
theorem dg_iteration_exp {C B θ:ℝ} (hC:0≤ C) (hB:0≤ B) (hθ:1<θ) :
   ∃ ε:ℝ,0<ε∧∀ Y:ℕ→ℝ,(∀ j,0≤ Y j)→ Y 0≤ε →
     (∀ j,Y (j+1)≤ C*B^j*(Y j)^θ)→ Tendsto Y atTop (𝓝 0):=by
 simpa only [show 1+(θ-1)=θ by ring] using dg_iteration hC hB (sub_pos.mpr hθ)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
theorem cylinderL2_le {I:Set ℝ} (hI:volume I < ∞)
   {u:E (N+1)×ℝ→ℝ} (hu:MemLp u 2 (volume.restrict (Ω ×ˢ I))) {M:ℝ}
   (h:∀ᵐ t ∂volume.restrict I,(∫ x in Ω,u (x,t)^2)≤ M) :
   (∫ z in Ω ×ˢ I,u z^2)≤ volume.real I*M:=by
 rw [volume_cylinder] at hu ⊢
 have hi:=hu.integrable_sq
 rw [integral_prod_symm _ hi, ← smul_eq_mul, ← setIntegral_const]
 have hM:IntegrableOn (fun _=>M) I volume:=integrableOn_const hI.ne
 exact integral_mono_ae hi.integral_prod_right hM h
end Sobolev
end
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def precise (Ω:Set (E (N+1))) (u:E (N+1)×ℝ→ℝ) (z:E (N+1)×ℝ):ℝ :=
 limUnder atTop (fun j:ℕ=>cylMean Ω z ((1/2:ℝ)^j) u)
def CampanatoCriterion (Ω:Set (E (N+1))):Prop :=
 ∀ {S:Set (E (N+1)×ℝ)},MeasurableSet S →
 ∀ {I:Set ℝ},MeasurableSet I →
 ∀ {u:E (N+1)×ℝ→ℝ},MemLp u 2 (volume.restrict (Ω ×ˢ I)) →
 ∀ {β K R:ℝ},0<β→0≤ K→0< R →
 (∀ z∈ S,z.1∈ closure Ω∧tWindow z R⊆ I) →
 (∀ z∈ S,∀ r:ℝ,0< r→ r≤ R→ campE Ω z r u≤ K*r^((N+1:ℝ)+2+2*β)) →
 (∃ C:ℝ,0< C∧ParHold S (precise Ω u) β C) ∧
   precise Ω u =ᵐ[volume.restrict (S∩(Ω ×ˢ I))] u
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem SliceGraph.spatial {S:Set (E (N+1))} (h:SliceGraph Ω I u g)
   (hs:S⊆Ω) (hb:Bornology.IsBounded Ω):SliceGraph S I u g:=by
 have hm:volume.restrict (S ×ˢ I)≤ volume.restrict (Ω ×ˢ I) :=
   Measure.restrict_mono (Set.prod_mono hs (Subset.refl _)) le_rfl
 exact ⟨h.1.mono_measure hm,fun i=>(h.2.1 i).mono_measure hm,
   h.2.2.mono (fun _ ht=>ht.mono hs hb)⟩
def prodG (η:E (N+1)→ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (p:E (N+1)×ℝ) (i:Fin (N+1)) :=
 η p.1*g p i+grad η p.1 i*u p
theorem SliceGraph.cut (hΩ:IsOpen Ω) {S:Set (E (N+1))} (ho:MeasurableSet S)
   (hb:Bornology.IsBounded S) (hs:S⊆Ω) (hI:MeasurableSet I) (h:SliceGraph S I u g)
   {η:E (N+1)→ℝ} (hη:ContDiff ℝ 1 η)
   {B:ℝ} (hA:∀ x, |η x| ≤ 1) (hB:∀ x i, |grad η x i| ≤ B)
   (hz:∀ x∈Ω,x∉ S→ x∉ tsupport η) :
   SliceGraph Ω I (fun p=>η p.1*u p) (prodG η u g) ∧
   (∀ᵐ t ∂volume.restrict I,(∫ x in Ω,(η x*u (x,t))^2)≤∫ x in S,u (x,t)^2) ∧
   cylinderHsq Ω I (fun p=>η p.1*u p) (prodG η u g) ≤
     2*(∑ i,∫ p in S ×ˢ I,g p i^2) +
       (1+2*(N+1:ℝ)*B^2) * ∫ p in S ×ˢ I,u p^2:=by
 have hmc:Measurable (fun p:E (N+1)×ℝ=>η p.1):=hη.continuous.measurable.comp measurable_fst
 have hmd i:Measurable (fun p:E (N+1)×ℝ=>grad η p.1 i) :=
   (continuous_grad hη i).measurable.comp measurable_fst
 have hz₁ (p:E (N+1)×ℝ) (hp:p∈Ω ×ˢ I) (hn:p∉ S ×ˢ I):η p.1=0 :=
   cutoff_zero (hz p.1 hp.1 (fun h'=>hn ⟨h',hp.2⟩))
 have hz₂ i (p:E (N+1)×ℝ) (hp:p∈Ω ×ˢ I) (hn:p∉ S ×ˢ I):grad η p.1 i=0 :=
   cutoff_grad_zero (hz p.1 hp.1 (fun h'=>hn ⟨h',hp.2⟩)) i
 have ho':=ho.prod hI
 have hw':=hΩ.measurableSet.prod hI
 have hs':=Set.prod_mono hs (Subset.refl I)
 have hu:=mul_extend ho' hw' hmc (fun p=>hA p.1) hz₁ h.1
 have hg i:=mul_extend ho' hw' hmc (fun p=>hA p.1) hz₁ (h.2.1 i)
 have hd i:=mul_extend ho' hw' (hmd i) (fun p=>hB p.1 i) (hz₂ i) h.1
 refine ⟨⟨hu,fun i=>(hg i).add (hd i),?_⟩,?_,?_⟩
 · exact h.2.2.mono fun _ ht=>ht.cut hΩ ho hb hs hη hA hB hz
 · filter_upwards [h.2.2] with t ht
   simpa only [one_pow,one_mul] using mul_extend_bound ho hΩ.measurableSet hs
     hη.continuous.measurable hA (fun x hx hn=>cutoff_zero (hz x hx hn)) ht.1
 have hu':=mul_extend_bound ho' hw' hs' hmc (fun p=>hA p.1) hz₁ h.1
 have hi i:(∫ p in Ω ×ˢ I,prodG η u g p i^2) ≤
     2*(∫ p in S ×ˢ I,g p i^2)+2*(B^2 * ∫ p in S ×ˢ I,u p^2):=by
   have hg':=mul_extend_bound ho' hw' hs' hmc (fun p=>hA p.1) hz₁ (h.2.1 i)
   have hd':=mul_extend_bound ho' hw' hs' (hmd i) (fun p=>hB p.1 i) (hz₂ i) h.1
   simp only [one_pow,one_mul] at hg'
   exact (integral_sq_add_bound (hg i) (hd i)).trans
     (add_le_add (mul_le_mul_of_nonneg_left hg' (by norm_num)) (mul_le_mul_of_nonneg_left hd' (by norm_num)))
 have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hi i)
 simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
 simp only [one_pow,one_mul] at hu'
 unfold cylinderHsq
 exact (add_le_add hsum hu').trans_eq (by ring)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem timeWindow_mono (hr:0< r) (hd:r≤ d):tWindow z r⊆ tWindow z d :=
 Ioo_subset_Ioo (by nlinarith:z.2-d^2≤ z.2-r^2) le_rfl
theorem timeWindow_measurable (z:E (N+1)×ℝ) (r:ℝ):MeasurableSet (tWindow z r) :=
 measurableSet_Ioo
theorem volume_timeWindow (z:E (N+1)×ℝ) (r:ℝ):volume.real (tWindow z r)=r^2:=by
 rw [tWindow,Real.volume_real_Ioo,sub_sub_cancel,max_eq_left (sq_nonneg _)]
theorem cyl_prod (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ) :
   cyl Ω z r=patch Ω z.1 r ×ˢ tWindow z r:=rfl
theorem cyl_mono (hr:0< r) (hd:r≤ d):cyl Ω z r⊆ cyl Ω z d :=
 Set.prod_mono (patch_mono hd) (timeWindow_mono hr hd)
theorem cyl_open (hΩ:IsOpen Ω) (z:E (N+1)×ℝ) (r:ℝ):IsOpen (cyl Ω z r) :=
 (patch_open hΩ _ _).prod isOpen_Ioo
theorem cyl_bounded (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ) :
   Bornology.IsBounded (cyl Ω z r):=(patch_bounded _ _ _).prod (isBounded_Ioo _ _)
theorem volume_real_prod (Ω:Set (E (N+1))) (I:Set ℝ) :
   volume.real (Ω ×ˢ I)=volume.real Ω*volume.real I:=by
 change ((volume.prod volume) (Ω ×ˢ I)).toReal=(volume Ω).toReal*(volume I).toReal
 rw [Measure.prod_prod,ENNReal.toReal_mul]
theorem volume_cyl (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ) :
   volume.real (cyl Ω z r)=volume.real (patch Ω z.1 r)*r^2:=by
 rw [cyl_prod,volume_real_prod,volume_timeWindow]
theorem cyl_pos (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hr:0< r) :
   0< volume.real (cyl Ω z r):=by
 rw [volume_cyl]
 exact mul_pos (patch_pos hΩ hz hr) (by positivity)
theorem volume_ball_eq (x:E (N+1)) (hr:0< r):volume.real (ball x r)=ballVol N r:=by
 rw [measureReal_def,Measure.addHaar_ball _ _ hr.le,ENNReal.toReal_mul,
   finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (by positivity)]
 rfl
def unitVol (N:ℕ):=volume.real (ball (0:E (N+1)) 1)
theorem patch_upper (Ω:Set (E (N+1))) (x:E (N+1)) (hr:0< r) :
   volume.real (patch Ω x r)≤ unitVol N*r^(N+1):=by
 have h:volume.real (patch Ω x r)≤ volume.real (ball x r):=measureReal_mono (show patch Ω x r⊆ ball x r from inter_subset_right)
   isBounded_ball.measure_lt_top.ne
 rwa [volume_ball_eq x hr,ballVol,mul_comm] at h
theorem cyl_upper (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (hr:0< r) :
   volume.real (cyl Ω z r)≤ unitVol N*r^(N+1+2):=by
 rw [volume_cyl,pow_add,← mul_assoc]
 exact mul_le_mul_of_nonneg_right (patch_upper _ _ hr) (sq_nonneg _)
def UniformCone.lower (C:UniformCone Ω):=unitVol N/C.dilation^(N+1)
theorem UniformCone.lower_pos (C:UniformCone Ω):0< C.lower :=
 div_pos (unitVol_pos _) (pow_pos (lt_of_lt_of_le zero_lt_one C.dilation_ge) _)
theorem UniformCone.patch_lower (C:UniformCone Ω) (hΩ:IsOpen Ω) {x:E (N+1)}
   (hx:x∈ closure Ω) (hr:0< r) (hr':2*r≤ C.R) :
   C.lower*r^(N+1)≤ volume.real (patch Ω x r):=by
 refine le_trans (le_of_eq ?_) (C.density hΩ hx hr hr')
 unfold UniformCone.lower unitVol ballVol
 rw [div_pow]
 ring
theorem UniformCone.cyl_lower (C:UniformCone Ω) (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω)
   (hr:0< r) (hr':2*r≤ C.R):C.lower*r^(N+1+2)≤ volume.real (cyl Ω z r):=by
 rw [volume_cyl,pow_add,← mul_assoc]
 exact mul_le_mul_of_nonneg_right (C.patch_lower hΩ hz hr hr') (sq_nonneg _)
theorem SliceGraph.cyl_mono (h:SliceGraph (patch Ω z.1 R) (tWindow z R) u g)
   (hr:0< r) (hd:r≤ R):SliceGraph (patch Ω z.1 r) (tWindow z r) u g :=
 (h.mono (timeWindow_mono hr hd)).spatial (patch_mono hd) (patch_bounded _ _ _)
theorem DGClass.mono (h:DGClass Ω z R u Λ) (hr:0< r) (hd:r≤ R) :
   DGClass Ω z r u Λ:=by
 refine ⟨h.1.mono_measure (Measure.restrict_mono (cyl_mono hr hd) le_rfl),?_⟩
 intro s hs k
 obtain ⟨g,hg,he⟩:=h.2 s hs k
 refine ⟨g,hg.cyl_mono hr hd,?_⟩
 intro a b ha hab hb
 have hle:volume.restrict (tWindow z r)≤ volume.restrict (tWindow z R) :=
   Measure.restrict_mono (timeWindow_mono hr hd) le_rfl
 exact ae_mono hle ((he a b ha hab (hb.trans_le hd)).mono fun _ h'=>ae_mono hle h')
theorem campE_mono (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hr:0< r) (hd:r≤ d)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z d))):campE Ω z r u≤ campE Ω z d u :=
 (variance_min (cyl_bounded _ _ _).measure_lt_top (cyl_pos hΩ hz hr)
   (hu.mono_measure (Measure.restrict_mono (cyl_mono hr hd) le_rfl)) (cylMean Ω z d u)).trans
     (variance_mono (cyl_bounded _ _ _).measure_lt_top hu _ (cyl_mono hr hd))
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem exists_in_window {a b:ℝ} {P:ℝ→ Prop} (hab:a< b)
   (hP:∀ᵐ t ∂volume.restrict (Ioo a b),P t):∃ t∈ Ioo a b,P t:=by
 by_contra! h
 have hf:∀ᵐ _ ∂volume.restrict (Ioo a b),False:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioo,hP] with t ht ht'
   exact h t ht ht'
 have hzero:volume (Ioo a b)=0:=by simpa using ae_iff.mp hf
 exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne' hzero
theorem exists_small_initial {a b:ℝ} {P:ℝ→ Prop} {F:ℝ→ℝ} (hab:a< b)
   (hP:∀ᵐ t ∂volume.restrict (Ioo a b),P t)
   (hi:IntegrableOn F (Ioo a b) volume) {M:ℝ}
   (hM:(∫ t in Ioo a b,F t)≤(b-a)*M):∃ t∈ Ioo a b,P t∧F t≤ M:=by
 by_contra! h
 have hi':IntegrableOn (fun _=>M) (Ioo a b) volume :=
   integrableOn_const (isBounded_Ioo _ _).measure_lt_top.ne
 have hpos:∀ᵐ t ∂volume.restrict (Ioo a b),0<(F t-M):=by
   filter_upwards [ae_restrict_mem measurableSet_Ioo,hP] with t ht ht'
   exact sub_pos.mpr (h t ht ht')
 have hn:0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t=>F t-M):=hpos.mono fun _ ht=>ht.le
 have he:(∫ t in Ioo a b,F t-M)=0:=by
   refine le_antisymm ?_ (integral_nonneg_of_ae hn)
   rw [integral_sub hi hi',setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,
     max_eq_left (sub_nonneg.mpr hab.le)]
   exact sub_nonpos.mpr hM
 have hz:=(integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hi')).mp he
 obtain ⟨t,_,ht,ht'⟩:=exists_in_window hab (hpos.and hz)
 exact ht.ne' ht'
theorem mono_sq_set {X:Type*} [MeasurableSpace X] {μ:Measure X} {S W:Set X}
   {f:X→ℝ} (hs:S⊆ W) (hf:MemLp f 2 (μ.restrict W)) :
   (∫ x in S,f x^2 ∂μ)≤∫ x in W,f x^2 ∂μ :=
 setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
   (Eventually.of_forall fun _=>@hs _)
theorem tendsto_cumulative {a b:ℝ} (hab:a< b) (hΩ:IsOpen Ω)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) {M:ℝ}
   (h:∀ t∈ Ioo a b,(∑ i,∫ p in Ω ×ˢ Ioo a t,g p i^2)≤ M) :
   (∑ i,∫ p in Ω ×ˢ Ioo a b,g p i^2)≤ M:=by
 obtain ⟨t,ht,ht',hl⟩:=exists_seq_strictMono_tendsto' hab
 let U j:=Ω ×ˢ Ioo a (t j)
 have hu:(⋃ j,U j)=Ω ×ˢ Ioo a b:=by
   ext p
   constructor
   · intro hp
     obtain ⟨j,hj⟩:=mem_iUnion.mp hp
     exact ⟨hj.1,hj.2.1,hj.2.2.trans (ht' j).2⟩
   · rintro ⟨hp,hp₁,hp₂⟩
     obtain ⟨j,hj⟩:=(hl.eventually (lt_mem_nhds hp₂)).exists
     exact mem_iUnion.mpr ⟨j,hp,hp₁,hj⟩
 have hm:Monotone U:=fun _ _ hmn =>
   Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (ht.monotone hmn))
 have hlim i:Tendsto (fun j=>∫ p in U j,g p i^2) atTop
     (𝓝 (∫ p in Ω ×ˢ Ioo a b,g p i^2)):=by
   rw [← hu]
   exact tendsto_setIntegral_of_monotone (fun _=>hΩ.measurableSet.prod measurableSet_Ioo)
     hm (by rw [hu]; exact (hg i).integrable_sq)
 exact le_of_tendsto (tendsto_finsetSum _ (fun i _=>hlim i))
   (Eventually.of_forall (fun j=>h _ (ht' j)))
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
def DGTrack (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (Λ:ℝ):Prop :=
     SliceGraph (patch Ω z.1 R) (tWindow z R) u g ∧
     ∀ r d:ℝ,0< r→ r< d→ d< R →
     ∀ᵐ a ∂volume.restrict (tWindow z R),∀ᵐ b ∂volume.restrict (tWindow z R),a< b →
       (∫ x in patch Ω z.1 r,u (x,b)^2) +
         Λ⁻¹*(∑ i,∫ p in (patch Ω z.1 r) ×ˢ Ioo a b,g p i^2) ≤
       (∫ x in patch Ω z.1 d,u (x,a)^2) +
         Λ/(d-r)^2 * ∫ p in (patch Ω z.1 d) ×ˢ Ioo a b,u p^2
theorem DGClass.track (h:DGClass Ω z R u Λ) {s:ℝ} (hs : |s| = 1) (k:ℝ) :
   ∃ g,DGTrack Ω z R (excess u s k) g Λ:=h.2 s hs k
def cylSq (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ) (u:E (N+1)×ℝ→ℝ) :=
 ∫ p in cyl Ω z r,u p^2
def cylD (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):=∑ i,∫ p in cyl Ω z r,g p i^2
theorem cylSq_nonneg (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ):0≤ cylSq Ω z r u :=
 integral_nonneg (fun _=>sq_nonneg _)
theorem cylSq_mono (hr:0< r) (hd:r≤ d) (hu:MemLp u 2 (volume.restrict (cyl Ω z d))) :
   cylSq Ω z r u≤ cylSq Ω z d u:=mono_sq_set (cyl_mono hr hd) hu
theorem DGTrack.energy (hΩ:IsOpen Ω) (hΛ:1≤Λ) (h:DGTrack Ω z R u g Λ)
   (hr:0< r) (hrd:r< d) (hd:d< R) :
   (∀ᵐ t ∂volume.restrict (tWindow z r),(∫ x in patch Ω z.1 r,u (x,t)^2) ≤
     (1+Λ)*(cylSq Ω z d u/(d-r)^2)) ∧
   cylD Ω z r g≤Λ*((1+Λ)*(cylSq Ω z d u/(d-r)^2)):=by
 let A:=z.2-d^2
 let B:=z.2-r^2
 let W:=Ioo A B
 let D:=patch Ω z.1 d
 let S:=patch Ω z.1 r
 let L:=cylSq Ω z d u
 have hL:0≤ L:=cylSq_nonneg _ _ _ _
 have hΛ':0<Λ:=by linarith
 have hgap:0< d-r:=by linarith
 have hab:A< B:=by unfold A B; nlinarith
 have hb:B< z.2:=by unfold B; nlinarith
 have hw:W⊆ tWindow z d:=Ioo_subset_Ioo le_rfl hb.le
 have hrR:=timeWindow_mono (z:=z) hr (hrd.trans hd).le
 have hdR:=timeWindow_mono (z:=z) (hr.trans hrd) hd.le
 have hu:=(h.1.cyl_mono (hr.trans hrd) hd.le).1
 have hu':=(h.1.cyl_mono hr (hrd.trans hd).le).2.1
 have hsub:D ×ˢ W⊆ cyl Ω z d:=Set.prod_mono (Subset.refl _) hw
 have hi:Integrable (fun p=>u p^2)
     ((volume.restrict D).prod (volume.restrict W)):=by
   rw [← volume_cylinder]
   exact (hu.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_sq
 have hinit:(∫ t in W,∫ x in D,u (x,t)^2)≤(B-A)*(L/(d-r)^2):=by
   rw [← integral_prod_symm _ hi, ← volume_cylinder]
   refine (mono_sq_set hsub hu).trans ?_
   change L≤_
   have hba:(d-r)^2≤ B-A:=by unfold A B; nlinarith
   calc
     L=(d-r)^2*(L/(d-r)^2):=by field_simp
     _≤_:=mul_le_mul_of_nonneg_right hba (by positivity)
 obtain ⟨a,ha,he,ha'⟩:=exists_small_initial hab
   (ae_mono (Measure.restrict_mono (hw.trans hdR) le_rfl) (h.2 r d hr hrd hd))
   hi.integral_prod_right hinit
 let M:=(1+Λ)*(L/(d-r)^2)
 have hmain:∀ᵐ b ∂volume.restrict (tWindow z r),
     (∫ x in S,u (x,b)^2)+Λ⁻¹*(∑ i,∫ p in S ×ˢ Ioo a b,g p i^2)≤ M:=by
   filter_upwards [ae_mono (Measure.restrict_mono hrR le_rfl) he,
     ae_restrict_mem (timeWindow_measurable z r)] with b hbe hbr
   have hsub':D ×ˢ Ioo a b⊆ cyl Ω z d :=
     Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo ha.1.le hbr.2.le)
   refine (hbe (ha.2.trans hbr.1)).trans ?_
   refine (add_le_add ha' (mul_le_mul_of_nonneg_left (mono_sq_set hsub' hu)
     (show 0≤Λ/(d-r)^2 by positivity))).trans_eq ?_
   unfold M L cylSq
   ring
 constructor
 · filter_upwards [hmain] with b hbe
   exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hΛ'.le)
     (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _))).trans hbe
 refine tendsto_cumulative hb (patch_open hΩ _ _) hu' ?_
 intro t ht
 have hsub':Ioo t z.2⊆ tWindow z r:=Ioo_subset_Ioo ht.1.le le_rfl
 obtain ⟨b,hb',hbe⟩:=exists_in_window ht.2
   (ae_mono (Measure.restrict_mono hsub' le_rfl) hmain)
 have hbound:Λ⁻¹*(∑ i,∫ p in S ×ˢ Ioo a b,g p i^2)≤ M :=
   (le_add_of_nonneg_left (integral_nonneg (fun _=>sq_nonneg _))).trans hbe
 refine le_trans ?_ ((inv_mul_le_iff₀ hΛ').mp hbound)
 refine Finset.sum_le_sum fun i _=>mono_sq_set
   (Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo ha.2.le hb'.1.le)) ?_
 exact (h.1.2.1 i).mono_measure (Measure.restrict_mono
   (Set.prod_mono (patch_mono (hrd.trans hd).le)
     (Subset.trans (Ioo_subset_Ioo ha.1.le hb'.2.le) hdR)) le_rfl)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem local_moment (hΩ:IsBoundedLipschitzDomain Ω) (hΛ:1≤Λ) :
   ∃ C:ℝ,0< C∧∀ (z:E (N+1)×ℝ) (R:ℝ) (u:E (N+1)×ℝ→ℝ)
     (g:E (N+1)×ℝ→ Fin (N+1)→ℝ),DGTrack Ω z R u g Λ →
     ∀ r d:ℝ,0< r→ r< d→ d≤ R→ d≤1 →
     IntegrableOn (fun p => |u p| ^ (2+4/(N+1:ℝ))) (cyl Ω z r) volume ∧
     (∫ p in cyl Ω z r, |u p| ^ (2+4/(N+1:ℝ))) ≤
       C*(cylSq Ω z d u/(d-r)^2)^(1+2/(N+1:ℝ)):=by
 obtain ⟨G,hG,hGN⟩:=gn_time_two hΩ
 obtain ⟨K,hK,hcut⟩:=spatial_cutoff N
 let β:=2/(N+1:ℝ)
 let A:=9*(1+Λ)
 let B:=2*Λ*A+(1+2*(N+1:ℝ)*(3*K)^2)
 have hΛ':0<Λ:=by linarith
 have hA:0< A:=by unfold A; positivity
 have hB:0< B:=by unfold B; positivity
 refine ⟨G*A^β*B,by positivity,?_⟩
 intro z R u g h r d hr hrd hd hd'
 let a:=r+(d-r)/3
 let b:=a+(d-r)/3
 have hra:r< a:=by unfold a; linarith
 have hab:a< b:=by unfold b; linarith
 have hbd:b< d:=by unfold b a; linarith
 have ha:=hr.trans hra
 have hb:=ha.trans hab
 have hgap:=sub_pos.mpr hrd
 have hsmall:(d-r)^2≤1:=by nlinarith
 let X:=cylSq Ω z d u/(d-r)^2
 have hdL:=(h.1.cyl_mono (hr.trans hrd) hd).1
 have hX:0≤ X:=div_nonneg (cylSq_nonneg _ _ _ _) (sq_nonneg _)
 have hu:=h.1.cyl_mono ha ((hab.trans hbd).le.trans hd)
 have hU:cylSq Ω z a u≤ cylSq Ω z d u:=cylSq_mono ha (hab.trans hbd).le hdL
 have hU':cylSq Ω z a u≤ X:=hU.trans
   (le_div_self (cylSq_nonneg _ _ _ _) (by positivity) hsmall)
 obtain ⟨hmax,hD⟩:=h.energy hΩ.1 hΛ ha hab (hbd.trans_le hd)
 have hmax':(1+Λ)*(cylSq Ω z b u/(b-a)^2)≤ A*X:=by
   refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
     (cylSq_mono hb hbd.le hdL) (sq_nonneg _)) (by positivity:0≤1+Λ)).trans_eq ?_
   rw [show b-a=(d-r)/3 by unfold b; ring]
   unfold A X
   field_simp
   ring
 obtain ⟨η,hη,_,hs,hη₁,hη₂,hη₃⟩:=hcut z.1 r a hr hra
 have hη₄ x : |η x| ≤ 1:=by rw [abs_of_nonneg (hη₁ x).1]; exact (hη₁ x).2
 obtain ⟨hc,hc',hc''⟩:=hu.cut hΩ.1 (patch_open hΩ.1 _ _).measurableSet
   (patch_bounded _ _ _) inter_subset_left (timeWindow_measurable z a) hη hη₄ hη₃
   (fun x hx hn hm=>hn ⟨hx,hs hm⟩)
 have hM:∀ᵐ t ∂volume.restrict (tWindow z a),
     (∫ x in Ω,(η x*u (x,t))^2)≤ A*X:=by
   filter_upwards [hc',hmax] with t ht ht'
   exact ht.trans (ht'.trans hmax')
 have hKX:(K/(a-r))^2*cylSq Ω z a u≤(3*K)^2*X:=by
   refine (mul_le_mul_of_nonneg_left hU (sq_nonneg _)).trans_eq ?_
   rw [show a-r=(d-r)/3 by unfold a; ring]
   unfold X
   field_simp
 have hH:cylinderHsq Ω (tWindow z a) (fun p=>η p.1*u p) (prodG η u g)≤ B*X:=by
   have hD':=hD.trans (mul_le_mul_of_nonneg_left hmax' hΛ'.le)
   refine hc''.trans ?_
   change 2*cylD Ω z a g+_*cylSq Ω z a u≤ B*X
   unfold B
   linarith only [hD',hU',mul_le_mul_of_nonneg_left hKX (show 0≤(N+1:ℝ) by positivity)]
 obtain ⟨hi,he⟩:=hGN _ _ _ hc (A*X) hM
 have hsub:cyl Ω z r⊆Ω ×ˢ tWindow z a :=
   Set.prod_mono inter_subset_left (timeWindow_mono hr hra.le)
 have heq:EqOn (fun p => |η p.1*u p| ^ (2+4/(N+1:ℝ)))
     (fun p => |u p| ^ (2+4/(N+1:ℝ))) (cyl Ω z r):=by
   intro p hp
   simp [hη₂ p.1 hp.1.2]
 have ho:=(cyl_open hΩ.1 z r).measurableSet
 refine ⟨(hi.mono_set hsub).congr_fun heq ho,?_⟩
 rw [← setIntegral_congr_fun ho heq]
 refine (setIntegral_mono_set hi
   (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
   (Eventually.of_forall fun _=>@hsub _)).trans (he.trans ?_)
 refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq ?_
 have hβ:0<β:=by unfold β; positivity
 change G*(A*X)^β*(B*X)=G*A^β*B*X^(1+β)
 rw [Real.mul_rpow hA.le hX,Real.rpow_add_of_nonneg hX zero_le_one hβ.le,Real.rpow_one]
 ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem dg_scale_step {H R T X Y C:ℝ} (hH:0< H) (hR:0< R) (hT:0< T)
   (hX:0≤ X) (N:ℕ)
   (h:(H/T)^(2*(2/(N+1:ℝ)))*Y≤ C*(X/(R/T)^2)^(1+2/(N+1:ℝ))) :
   Y/(H^2*R^(N+1+2))≤ C*T^(2+4*(2/(N+1:ℝ))) *
     (X/(H^2*R^(N+1+2)))^(1+2/(N+1:ℝ)):=by
 let β:ℝ:=2/(N+1:ℝ)
 let Z:=X/(H^2*R^(N+1+2))
 have hZ:0≤ Z:=by unfold Z; positivity
 have he:X/(R/T)^2=Z*(H^2*R^(N+1)*T^2):=by
   unfold Z
   rw [pow_add]
   field_simp
 have hR':(R^(N+1))^(1+β)=R^(N+1+2):=by
   rw [← Real.rpow_natCast_mul hR.le]
   rw [show ((N+1:ℕ):ℝ)*(1+β)=((N+1+2:ℕ):ℝ) by
     push_cast
     unfold β
     field_simp]
   exact Real.rpow_natCast _ _
 have hH':(H^2)^(1+β)=H^2*H^(2*β):=by
   rw [Real.rpow_add (by positivity),Real.rpow_one,← Real.rpow_natCast_mul hH.le]
   norm_num
 have hT':T^(2+4*β)=T^(2*β)*(T^2)^(1+β):=by
   rw [← Real.rpow_natCast_mul hT.le,← Real.rpow_add hT]
   push_cast
   congr 1
   ring
 change (H/T)^(2*β)*Y≤ C*(X/(R/T)^2)^(1+β) at h
 rw [he,Real.mul_rpow hZ (by positivity),Real.mul_rpow (by positivity) (by positivity),
   Real.mul_rpow (by positivity) (by positivity),hR',hH'] at h
 change Y/(H^2*R^(N+1+2))≤ C*T^(2+4*β)*Z^(1+β)
 rw [hT',div_le_iff₀ (by positivity)]
 refine (mul_le_mul_iff_right₀ (show 0<(H/T)^(2*β) by positivity)).mp (h.trans_eq ?_)
 rw [Real.div_rpow hH.le hT.le]
 field_simp
theorem excess_jump {s k l δ β y:ℝ} (hδ:0<δ) (hkl:k+δ≤ l) (hβ:0<β) :
   δ^(2*β)*(max (s*y-l) 0)^2 ≤ |max (s*y-k) 0|^(2+2*β):=by
 by_cases hy:s*y≤ l
 · rw [max_eq_right (sub_nonpos.mpr hy),zero_pow (by decide:2≠0),mul_zero]
   exact Real.rpow_nonneg (abs_nonneg _) _
 have hx:δ≤ max (s*y-k) 0:=le_trans (by linarith) (le_max_left _ _)
 have hp:=hδ.trans_le hx
 rw [abs_of_pos hp,Real.rpow_add hp,Real.rpow_two,mul_comm]
 exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _)
   (max_le_max (by linarith) le_rfl) 2)
   (Real.rpow_le_rpow hδ.le hx (by positivity)) (by positivity) (sq_nonneg _)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
def FirstLemma (Ω:Set (E (N+1))) (Λ ε:ℝ):Prop :=
 ∀ (z:E (N+1)×ℝ) (R:ℝ),0< R→ R≤1→∀ u:E (N+1)×ℝ→ℝ,
   DGClass Ω z R u Λ→∀ s k H:ℝ, |s| = 1→0< H →
   cylSq Ω z R (excess u s k)≤ε*(H^2*R^(N+1+2)) →
   ∀ᵐ p ∂volume.restrict (cyl Ω z (R/2)),s*u p≤ k+H
theorem DGClass.excess_L2 (h:DGClass Ω z R u Λ) {s:ℝ} (hs : |s| = 1)
   (k:ℝ) (hr:0< r) (hr':r≤ R) :
   MemLp (excess u s k) 2 (volume.restrict (cyl Ω z r)):=by
 obtain ⟨_,hg,_⟩:=(h.mono hr hr').2 s hs k
 exact hg.1
theorem first_lemma (hΩ:IsBoundedLipschitzDomain Ω) (hΛ:1≤Λ) :
   ∃ ε:ℝ,0<ε∧FirstLemma Ω Λ ε:=by
 obtain ⟨C,hC,hG⟩:=local_moment hΩ hΛ
 let β:=2/(N+1:ℝ)
 let q:=2+4*β
 have hβ:0<β:=by unfold β; positivity
 obtain ⟨ε,hε,hiter⟩:=dg_iteration_exp (by positivity:0≤ C*(4:ℝ)^q)
   (by positivity:0≤(2:ℝ)^q) (by linarith:1<1+β)
 refine ⟨ε,hε,?_⟩
 intro z R hR hR' u h s k H hs hH hinit
 let T (j:ℕ):=4*(2:ℝ)^j
 let a (j:ℕ):=R/2+R/(2*2^j)
 let l (j:ℕ):=k+H-H/2^j
 let w (j:ℕ):=excess u s (l j)
 let W:=H^2*R^(N+1+2)
 let Y (j:ℕ):=cylSq Ω z (a j) (w j)/W
 have hW:0< W:=by unfold W; positivity
 have hT (j:ℕ):0< T j:=by unfold T; positivity
 have ha (j:ℕ):R/2< a j:=lt_add_of_pos_right _ (by positivity)
 have ha' j:0< a j:=(by positivity:0< R/2).trans (ha j)
 have ha₀:a 0=R:=by unfold a; norm_num
 have haR (j):a j≤ R:=by
   unfold a
   have hj:(1:ℝ)≤2^j:=one_le_pow₀ (by norm_num)
   have hle:=div_le_div_of_nonneg_left hR.le (by norm_num:(0:ℝ)<2) (show (2:ℝ)≤2*2^j by linarith)
   linarith
 have hY (j):0≤ Y j:=div_nonneg (cylSq_nonneg _ _ _ _) hW.le
 have hzero:Y 0≤ε:=by
   unfold Y
   rw [ha₀,div_le_iff₀ hW]
   simpa only [w,l,pow_zero,div_one,add_sub_cancel_right] using hinit
 have ht:Tendsto Y atTop (𝓝 0):=by
   refine hiter Y hY hzero ?_
   intro j
   have he:a j-a (j+1)=R/T j:=by
     unfold a T
     rw [pow_succ]
     field_simp
     ring
   have haj:a (j+1)< a j:=sub_pos.mp (he.symm ▸ div_pos hR (hT j))
   have hl:l j+H/T j≤ l (j+1):=by
     unfold l T
     rw [pow_succ]
     field_simp
     linarith
   obtain ⟨g,hg⟩:=h.track hs (l j)
   obtain ⟨hi,hbound⟩:=hG z R _ g hg _ _ (ha' (j+1)) haj (haR j) ((haR j).trans hR')
   have hj:=(h.excess_L2 hs (l (j+1)) (ha' (j+1)) (haR (j+1))).integrable_sq
   have hstep:(H/T j)^(2*β)*cylSq Ω z (a (j+1)) (w (j+1)) ≤
       C*(cylSq Ω z (a j) (w j)/(R/T j)^2)^(1+β):=by
     rw [← he]
     refine le_trans ?_ hbound
     unfold cylSq
     rw [← integral_const_mul]
     refine integral_mono (hj.const_mul _) hi ?_
     intro p
     change (H/T j)^(2*β)*w (j+1) p^2 ≤ |w j p|^(2+4/(N+1:ℝ))
     rw [show 4/(N+1:ℝ)=2*β by unfold β; ring]
     exact excess_jump (div_pos hH (hT j)) hl hβ
   have htj:(T j)^q=(4:ℝ)^q*((2:ℝ)^q)^j:=by
     unfold T
     rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul_natCast (by norm_num:(0:ℝ)≤2),
       mul_comm q,Real.rpow_natCast_mul (by norm_num)]
   rw [mul_assoc C,← htj]
   exact dg_scale_step hH hR (hT j) (cylSq_nonneg _ _ _ _) N hstep
 let v:=excess u s (k+H)
 have hv:=h.excess_L2 hs (k+H) (by positivity:0< R/2) (by linarith)
 have hlim:cylSq Ω z (R/2) v/W≤0:=by
   refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
   refine div_le_div_of_nonneg_right ?_ hW.le
   have hi:=h.excess_L2 hs (l j) (ha' j) (haR j)
   refine le_trans ?_ (cylSq_mono (by positivity:0< R/2) (ha j).le hi)
   refine integral_mono hv.integrable_sq
     (hi.mono_measure (Measure.restrict_mono (cyl_mono (by positivity:0< R/2) (ha j).le) le_rfl)).integrable_sq ?_
   intro p
   exact pow_le_pow_left₀ (le_max_right _ _)
     (max_le_max (sub_le_sub_left (sub_le_self _ (by positivity:0≤ H/2^j)) _) le_rfl) 2
 rw [div_le_iff₀ hW,zero_mul] at hlim
 have he:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hv.integrable_sq).mp
   (le_antisymm hlim (cylSq_nonneg _ _ _ _))
 filter_upwards [he] with p hp
 have hp':max (s*u p-(k+H)) 0=0:=sq_eq_zero_iff.mp hp
 exact sub_nonpos.mp ((le_max_left _ _).trans hp'.le)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem slice_ae {P:E (N+1)×ℝ→ Prop}
   (h:∀ᵐ p ∂volume.restrict (Ω ×ˢ I),P p) :
   ∀ᵐ t ∂volume.restrict I,∀ᵐ x ∂volume.restrict Ω,P (x,t):=by
 rw [volume_cylinder] at h
 exact Measure.ae_ae_of_ae_prod (p:=fun p=>P p.swap)
   (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
theorem setIntegral_sq_of_ae {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {f:X→ℝ} {S:Set X} {A:ℝ} (hS:μ S < ∞) (hf:MemLp f 2 (μ.restrict S))
   (h:∀ᵐ x ∂μ.restrict S, |f x| ≤ A) :
   (∫ x in S,f x^2 ∂μ)≤μ.real S*A^2:=by
 rw [← smul_eq_mul,← setIntegral_const]
 exact integral_mono_ae hf.integrable_sq (integrableOn_const hS.ne)
   (h.mono fun x hx=>sq_le_sq.mpr (hx.trans (le_abs_self A)))
theorem UniformCone.thin_shell (C:UniformCone Ω) (hΩ:IsOpen Ω) :
   ∃ κ:ℝ,1<κ∧κ<2∧∀ x∈ closure Ω,∀ r:ℝ,0< r→2*r≤ C.R →
     volume.real (patch Ω x (κ*r))≤(9/8)*volume.real (patch Ω x r):=by
 have hcoe:Continuous (fun κ:ℝ=>unitVol N*(κ^(N+1)-1)):=by fun_prop
 have hsmall:∀ᶠ κ in 𝓝[>] (1:ℝ),unitVol N*(κ^(N+1)-1)< C.lower/8 :=
   (hcoe.continuousWithinAt (x:=(1:ℝ))).eventually
     (gt_mem_nhds (by simp [C.lower_pos]))
 have htwo:∀ᶠ κ in 𝓝[>] (1:ℝ),κ<2 :=
   mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
 have hgt:∀ᶠ κ in 𝓝[>] (1:ℝ),1<κ:=self_mem_nhdsWithin
 obtain ⟨κ,hκ,hκ',hsmall'⟩:=(hgt.and (htwo.and hsmall)).exists
 refine ⟨κ,hκ,hκ',?_⟩
 intro x hx r hr hr'
 have hk:1<κ:=hκ
 have hrk:r≤κ*r:=by nlinarith
 have hρ:=hr.trans_le hrk
 have hsub:patch Ω x (κ*r) \ patch Ω x r⊆ ball x (κ*r) \ ball x r:=by
   rintro y ⟨⟨hy,hb⟩,hn⟩
   exact ⟨hb,fun h'=>hn ⟨hy,h'⟩⟩
 have hm:volume.real (patch Ω x (κ*r) \ patch Ω x r) ≤
     volume.real (ball x (κ*r) \ ball x r) :=
   measureReal_mono hsub (isBounded_ball.subset sdiff_subset).measure_lt_top.ne
 rw [measureReal_sdiff (patch_mono hrk) (patch_open hΩ x r).measurableSet
   (patch_bounded _ _ _).measure_lt_top.ne,
   measureReal_sdiff (ball_subset_ball hrk) measurableSet_ball isBounded_ball.measure_lt_top.ne,
   volume_ball_eq _ hρ,volume_ball_eq _ hr] at hm
 have he:ballVol N (κ*r)-ballVol N r=unitVol N*(κ^(N+1)-1)*r^(N+1):=by
   unfold ballVol unitVol
   rw [mul_pow]
   ring
 rw [he] at hm
 have hle:=hm.trans (mul_le_mul_of_nonneg_right hsmall'.le (by positivity))
 linarith only [hle,C.patch_lower hΩ hx hr hr']
theorem excess_nonneg (u:E (N+1)×ℝ→ℝ) (s k:ℝ) (p:E (N+1)×ℝ) :
   0≤ excess u s k p:=le_max_right _ _
theorem excess_center {A m s:ℝ} (hA:0< A) (hs : |s| = 1)
   {p:E (N+1)×ℝ} (h : |u p-m| ≤ A) : |excess u s (s*m) p| ≤ A:=by
 rw [abs_of_nonneg (excess_nonneg _ _ _ _),excess,← mul_sub]
 have h':=le_abs_self (s*(u p-m))
 rw [abs_mul,hs,one_mul] at h'
 exact max_le (h'.trans h) hA.le
theorem excess_pair (u:E (N+1)×ℝ→ℝ) (m:ℝ) (p:E (N+1)×ℝ) :
   excess u 1 (1*m) p^2+excess u (-1) (-1*m) p^2=(u p-m)^2:=by
 unfold excess
 rcases le_total m (u p) with h|h
 · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
   ring
 · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
   ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
variable {m A l s:ℝ}
def Osc (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (m A:ℝ):Prop :=
 ∀ᵐ p ∂volume.restrict (cyl Ω z R), |u p-m| ≤ A
theorem Osc.mono (h:Osc Ω z R u m A) (hr:0< r) (hr':r≤ R) :
   Osc Ω z r u m A:=ae_mono (Measure.restrict_mono (cyl_mono hr hr') le_rfl) h
def centerSq (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ) (m s t:ℝ):ℝ :=
 ∫ x in patch Ω z.1 r,excess u s (s*m) (x,t)^2
theorem DGClass.small_gain (hΛ:1≤Λ) (h:DGClass Ω z R u Λ) (hA:0< A)
   (hO:Osc Ω z R u m A) (hr:0< r) (hrd:r< d) (hd:d< R)
   (hl:0< l) (hlr:l≤ r) (hgap:12*Λ*l^2≤(d-r)^2)
   (hs : |s| = 1) :
   ∀ᵐ a ∂volume.restrict (tWindow z R),z.2-2*l^2< a→ a< z.2-l^2 →
     ∀ᵐ b ∂volume.restrict (tWindow z l),centerSq Ω z r u m s b ≤
       centerSq Ω z d u m s a+volume.real (patch Ω z.1 d)*A^2/6:=by
 let D:=patch Ω z.1 d
 have hΛ':0<Λ:=by linarith
 have hD:0≤ volume.real D:=measureReal_nonneg
 obtain ⟨g,hg,he⟩:=h.2 s hs (s*m)
 filter_upwards [he r d hr hrd hd,ae_restrict_mem (timeWindow_measurable z R)] with a hae ha
 intro hlow hhigh
 have hle:=timeWindow_mono (z:=z) hl (hlr.trans (hrd.trans hd).le)
 filter_upwards [ae_mono (Measure.restrict_mono hle le_rfl) hae,
   ae_restrict_mem (timeWindow_measurable z l)] with b hbe hb
 have hab:=hhigh.trans hb.1
 have hsub:D ×ˢ Ioo a b⊆ cyl Ω z R :=
   Set.prod_mono (patch_mono hd.le) (Ioo_subset_Ioo ha.1.le hb.2.le)
 have hh:(∫ p in D ×ˢ Ioo a b,excess u s (s*m) p^2)≤ volume.real D*(2*l^2)*A^2:=by
   have hle':=Measure.restrict_mono hsub (le_refl (volume:Measure (E (N+1)×ℝ)))
   refine (setIntegral_sq_of_ae ((patch_bounded _ _ _).prod (isBounded_Ioo a b)).measure_lt_top
     (hg.1.mono_measure hle') (Eventually.mono (ae_mono hle' hO) (fun _ hp=>excess_center hA hs hp))).trans ?_
   rw [volume_real_prod,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab.le)]
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hb.2]) hD) (sq_nonneg _)
 refine (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hΛ'.le)
   (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _))).trans ((hbe hab).trans ?_)
 refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh
   (by positivity:0≤Λ/(d-r)^2)).trans ?_)
 have hd':=sub_pos.mpr hrd
 change Λ/(d-r)^2*(volume.real D*(2*l^2)*A^2)≤ volume.real D*A^2/6
 field_simp
 nlinarith only [mul_le_mul_of_nonneg_right hgap hD]
theorem DGClass.sign (hΛ:1≤Λ) (h:DGClass Ω z R u Λ) (hA:0< A)
   (hO:Osc Ω z R u m A) (hr:0< r) (hrd:r< d) (hd:d< R)
   (hl:0< l) (hlr:2*l≤ r) (hgap:12*Λ*l^2≤(d-r)^2)
   (hthin:volume.real (patch Ω z.1 d)≤(9/8)*volume.real (patch Ω z.1 r)) :
   ∃ s:ℝ, |s| = 1∧∀ᵐ t ∂volume.restrict (tWindow z l),
     centerSq Ω z r u m s t≤(3/4)*volume.real (patch Ω z.1 r)*A^2:=by
 let D:=patch Ω z.1 d
 let J:=tWindow z R
 let W:=Ioo (z.2-2*l^2) (z.2-l^2)
 have hsub:W⊆ J:=Ioo_subset_Ioo (by nlinarith) (by nlinarith)
 have hp : |(1:ℝ)| = 1:=by norm_num
 have hn : |(-1:ℝ)| = 1:=by norm_num
 have hpair:∀ᵐ a ∂volume.restrict J,
     centerSq Ω z d u m 1 a+centerSq Ω z d u m (-1) a≤ volume.real D*A^2:=by
   have hm (s) (hs : |s|=1):∀ᵐ a ∂volume.restrict J,
       MemLp (fun x=>excess u s (s*m) (x,a)) 2 (volume.restrict D):=by
     obtain ⟨_,hg,_⟩:=h.2 s hs (s*m)
     exact ((hg.spatial (patch_mono hd.le) (patch_bounded _ _ _)).2.2).mono fun _ ht=>ht.1
   have hsub':D ×ˢ J⊆ cyl Ω z R:=Set.prod_mono (patch_mono hd.le) (Subset.refl _)
   have hoe:=slice_ae (ae_mono (Measure.restrict_mono hsub' le_rfl) hO)
   filter_upwards [hm _ hp,hm _ hn,hoe] with a ha₁ ha₂ ha
   unfold centerSq
   rw [← integral_add ha₁.integrable_sq ha₂.integrable_sq,← smul_eq_mul (volume.real D),← setIntegral_const]
   refine integral_mono_ae (ha₁.integrable_sq.add ha₂.integrable_sq)
     (integrableOn_const (patch_bounded _ _ _).measure_lt_top.ne) ?_
   filter_upwards [ha] with x hx
   exact (excess_pair u m (x,a)).le.trans (sq_le_sq.mpr (hx.trans (le_abs_self A)))
 have hg {s:ℝ} (hs : |s| = 1):=h.small_gain hΛ hA hO hr hrd hd hl (by linarith:l≤ r) hgap hs
 obtain ⟨a,ha,hpair',ha₁,ha₂⟩:=exists_in_window
   (by nlinarith:z.2-2*l^2< z.2-l^2)
   (ae_mono (Measure.restrict_mono hsub le_rfl) (hpair.and ((hg hp).and (hg hn))))
 have hthin':=mul_le_mul_of_nonneg_right hthin (sq_nonneg A)
 rcases le_total (centerSq Ω z d u m 1 a) (centerSq Ω z d u m (-1) a) with hle|hle
 · refine ⟨1,hp,?_⟩
   filter_upwards [ha₁ ha.1 ha.2] with t ht
   unfold D at hpair'
   linarith only [hthin',ht,hle,hpair']
 · refine ⟨-1,hn,?_⟩
   filter_upwards [ha₂ ha.1 ha.2] with t ht
   unfold D at hpair'
   linarith only [hthin',ht,hle,hpair']
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
structure DGScale (C:UniformCone Ω) (Λ:ℝ) where
 a:ℝ
 b:ℝ
 hb:0< b
 hba:b≤ a
 ha:C.dilation*a≤1/2
 sign:∀ (z:E (N+1)×ℝ),z.1∈ closure Ω→∀ (R:ℝ),0< R→ R≤ C.R →
   ∀ (u:E (N+1)×ℝ→ℝ) (m A:ℝ),0< A→ DGClass Ω z R u Λ→ Osc Ω z R u m A →
   ∃ s:ℝ, |s| = 1∧∀ᵐ t ∂volume.restrict (tWindow z (b*R)),
     centerSq Ω z (a*R) u m s t≤(3/4)*volume.real (patch Ω z.1 (a*R))*A^2
theorem DGScale.apos {C:UniformCone Ω} (P:DGScale C Λ):0< P.a:=P.hb.trans_le P.hba
theorem DGScale.ale {C:UniformCone Ω} (P:DGScale C Λ):P.a≤1/2 :=
 (le_mul_of_one_le_left P.apos.le C.dilation_ge).trans P.ha
theorem dg_scale (C:UniformCone Ω) (hΩ:IsOpen Ω) (hΛ:1≤Λ):Nonempty (DGScale C Λ):=by
 obtain ⟨κ,hκ,hκ',ht⟩:=C.thin_shell hΩ
 let a:=1/(4*C.dilation)
 let b:=((κ-1)*a)/(12*Λ)
 have hd:0< C.dilation:=zero_lt_one.trans_le C.dilation_ge
 have hΛ':0<Λ:=by linarith
 have h1:=sub_pos.mpr hκ
 have ha:0< a:=by unfold a; positivity
 have ha':C.dilation*a=1/4:=by unfold a; field_simp
 have ha'':a≤1/4:=(le_mul_of_one_le_left ha.le C.dilation_ge).trans ha'.le
 have hb:0< b:=by unfold b; positivity
 have he:12*Λ*b=(κ-1)*a:=by unfold b; field_simp
 have hb':2*b≤ a:=by nlinarith
 refine ⟨⟨a,b,hb,by linarith,by linarith,?_⟩⟩
 intro z hz R hR hR' u m A hA h hO
 have har:=mul_pos ha hR
 have hr:2*(a*R)≤ C.R:=by nlinarith
 have hrd:a*R<κ*(a*R):=by nlinarith
 have hdR:κ*(a*R)< R:=by nlinarith
 refine h.sign hΛ hA hO har hrd hdR (mul_pos hb hR) (by nlinarith) ?_ (ht _ hz _ har hr)
 have he':κ*(a*R)-a*R=12*Λ*(b*R):=by rw [← mul_assoc (12*Λ),he]; ring
 rw [he',mul_pow (12*Λ)]
 exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
def ramp (B t:ℝ):=Real.smoothTransition (3*t/B-1)
def weight (B t:ℝ):=(B*deriv (ramp B) t)^2
theorem ramp_smooth (B:ℝ):ContDiff ℝ 1 (ramp B) :=
 transition_smooth.comp (f:=fun t=>3*t/B-1) (by fun_prop)
theorem ramp_deriv (B t:ℝ) :
   deriv (ramp B) t=deriv Real.smoothTransition (3*t/B-1)*(3/B):=by
 have h:HasDerivAt (fun x=>3*x/B-1) (3/B) t:=by
   simpa using ((((hasDerivAt_id' t).const_mul 3).div_const B).sub_const 1)
 exact (((transition_smooth.differentiable one_ne_zero) _).hasDerivAt.comp t h).deriv
theorem ramp_zero {B t:ℝ} (hB:0< B) (ht:t≤0):ramp B t=0 :=
 Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hB).mpr (by linarith)))
theorem ramp_one {B t:ℝ} (hB:0< B) (ht:B≤ t):ramp B t=1 :=
 Real.smoothTransition.one_of_one_le (by
   have hh:2≤3*t/B:=(le_div_iff₀ hB).mpr (by linarith)
   linarith)
theorem ramp_le (B t:ℝ):ramp B t≤1:=Real.smoothTransition.le_one _
theorem ramp_deriv_bound {M B:ℝ} (hB:0< B) (hM:∀ t, |deriv Real.smoothTransition t| ≤ M)
   (t:ℝ) : |deriv (ramp B) t| ≤ M*(3/B):=by
 rw [ramp_deriv,abs_mul,abs_of_pos (by positivity:0<3/B)]
 exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
theorem weight_bound {M B:ℝ} (hB:0< B) (hM:∀ t, |deriv Real.smoothTransition t| ≤ M)
   (t:ℝ):weight B t≤(3*M)^2:=by
 apply sq_le_sq.mpr
 rw [abs_mul,abs_of_pos hB]
 exact (mul_le_mul_of_nonneg_left (ramp_deriv_bound hB hM t) hB.le).trans
   ((show B*(M*(3/B))=3*M by field_simp).le.trans (le_abs_self _))
theorem weight_zero {B t:ℝ} (hB:0< B) (ht:t≤0∨B≤ t):weight B t=0:=by
 have h:deriv (ramp B) t=0:=by
   rcases ht with ht|ht
   · have hh:ramp B =ᶠ[𝓝 t] (fun _=>0):=by
       filter_upwards [gt_mem_nhds (show t< B/3 by linarith)] with x hx
       exact Real.smoothTransition.zero_of_nonpos
         (sub_nonpos.mpr ((div_le_iff₀ hB).mpr (by linarith)))
     rw [hh.deriv_eq,deriv_const]
   · have hh:ramp B =ᶠ[𝓝 t] (fun _=>1):=by
       filter_upwards [lt_mem_nhds (show 2*B/3< t by linarith)] with x hx
       have hx':2≤3*x/B:=(le_div_iff₀ hB).mpr (by linarith)
       exact Real.smoothTransition.one_of_one_le (by linarith)
     rw [hh.deriv_eq,deriv_const]
 simp [weight,h]
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
section Ramp
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {S:Set X}
 {A B k s:ℝ} {f w v:X→ℝ}
theorem ramp_integral (hS:μ S < ∞) (hA:0< A) (hB:0< B) (hBA:64*B≤ A)
   (hf:MemLp f 2 (μ.restrict S)) (hw:MemLp w 2 (μ.restrict S))
   (he:∀ x,0< w x→ A-2*B≤ f x)
   (h:(∫ x in S,f x^2 ∂μ)≤(3/4)*μ.real S*A^2) :
   (∫ x in S,ramp B (w x) ∂μ)≤(9/10)*μ.real S:=by
 have:IsFiniteMeasure (μ.restrict S):=isFiniteMeasure_restrict.mpr hS.ne
 obtain ⟨M,_,hM⟩:=transition_bound
 have hi:=(comp_memLp_two hw (ramp_smooth B) (ramp_deriv_bound hB hM)).integrable (by norm_num)
 have h':A^2*(∫ x in S,ramp B (w x) ∂μ)≤(6/5)*(∫ x in S,f x^2 ∂μ):=by
   rw [← integral_const_mul,← integral_const_mul]
   refine integral_mono (hi.const_mul _) (hf.integrable_sq.const_mul _) ?_
   intro x
   dsimp only
   rcases le_or_gt (w x) 0 with hx|hx
   · rw [ramp_zero hB hx,mul_zero]
     positivity
   refine (mul_le_of_le_one_right (sq_nonneg A) (ramp_le B (w x))).trans ?_
   have h1:(31/32)*A≤ f x:=by linarith [he x hx]
   nlinarith only [pow_le_pow_left₀ (by positivity) h1 2,sq_nonneg A]
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos hA)
 linarith only [h,h']
theorem weight_integrable (hS:μ S < ∞) (hB:0< B) (hw:MemLp w 2 (μ.restrict S)) :
   IntegrableOn (fun x=>weight B (w x)) S μ:=by
 obtain ⟨M,_,hM⟩:=transition_bound
 have hc:Continuous (weight B):=by
   unfold weight
   exact (continuous_const.mul ((ramp_smooth B).continuous_deriv le_rfl)).pow 2
 refine (integrableOn_const (C:=(3*M)^2) hS.ne).mono'
   (hc.comp_aestronglyMeasurable hw.1) ?_
 refine Eventually.of_forall fun x => ?_
 rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤ weight B (w x) from sq_nonneg _)]
 exact weight_bound hB hM _
theorem ramp_difference (hS:μ S < ∞) (hB:0< B) (hw:MemLp w 2 (μ.restrict S))
   (hv:MemLp v 2 (μ.restrict S)) (hval:∀ᵐ x ∂μ.restrict S, |v x| ≤ B)
   (he:∀ x,v x≠0→ B≤ w x)
   (hm:(∫ x in S,ramp B (w x) ∂μ)≤(9/10)*μ.real S) (c:ℝ) :
   (∫ x in S,v x^2 ∂μ)≤20*B^2*(∫ x in S, |ramp B (w x)-c| ∂μ):=by
 have:IsFiniteMeasure (μ.restrict S):=isFiniteMeasure_restrict.mpr hS.ne
 obtain ⟨M,_,hM⟩:=transition_bound
 have hi:=(comp_memLp_two hw (ramp_smooth B) (ramp_deriv_bound hB hM)).integrable (by norm_num)
 have hc:Integrable (fun _:X=>c) (μ.restrict S):=integrable_const _
 rcases le_total c (19/20) with hc'|hc'
 · rw [← integral_const_mul]
   refine integral_mono_ae hv.integrable_sq ((hi.sub hc).abs.const_mul _) ?_
   filter_upwards [hval] with x hx
   by_cases hz:v x=0
   · rw [hz,zero_pow (by decide:2≠0)]
     positivity
   rw [ramp_one hB (he x hz)]
   refine (sq_le_sq.mpr (hx.trans (le_abs_self B))).trans ?_
   have hle:(1:ℝ)/20 ≤ |1-c| := (by linarith:(1:ℝ)/20≤1-c).trans (le_abs_self _)
   nlinarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg B)]
 · have hle:μ.real S*c-(∫ x in S,ramp B (w x) ∂μ) ≤
       ∫ x in S, |ramp B (w x)-c| ∂μ:=by
     rw [← smul_eq_mul,← setIntegral_const,← integral_sub hc hi]
     exact integral_mono (hc.sub hi) (hi.sub hc).abs (fun x=>by
       dsimp only [Pi.sub_apply,Pi.abs_apply]
       rw [abs_sub_comm]
       exact le_abs_self _)
   have hle':μ.real S≤20*(∫ x in S, |ramp B (w x)-c| ∂μ):=by
     linarith only [hm,hle,mul_le_mul_of_nonneg_left hc' (show 0≤μ.real S from measureReal_nonneg)]
   refine (setIntegral_sq_of_ae hS hv hval).trans ?_
   linarith only [mul_le_mul_of_nonneg_right hle' (sq_nonneg B)]
end Ramp
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {x:E (N+1)} {r δ A B:ℝ}
 {w v f:E (N+1)→ℝ} {g:E (N+1)→ Fin (N+1)→ℝ}
theorem ramp_young (hr:0< r) (hδ:0<δ)
   (w:E (N+1)→ℝ) (g:E (N+1)→ Fin (N+1)→ℝ) (B:ℝ) (y:E (N+1)) :
   r*B^2*gradNorm (fun x i=>deriv (ramp B) (w x)*g x i) y ≤
     δ*r^2*energy g y+B^2/δ*weight B (w y):=by
 let d:=deriv (ramp B) (w y)
 have he:gradNorm (fun x i=>deriv (ramp B) (w x)*g x i) y = |d| * gradNorm g y:=by
   unfold gradNorm energy
   simp_rw [mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
   rfl
 have hq:=sq_nonneg (δ*r*gradNorm g y-B^2*|d|)
 rw [sub_sq,mul_pow,mul_pow (B^2),sq_abs] at hq
 have hg:(gradNorm g y)^2=energy g y:=Real.sq_sqrt (energy_nonneg g y)
 rw [hg] at hq
 rw [he]
 have hn:0≤δ*r*gradNorm g y*(B^2*|d|) :=
   mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)
 change r*B^2*(|d| * gradNorm g y)≤δ*r^2*energy g y+B^2/δ*(B*d)^2
 field_simp
 nlinarith only [hq,hn]
def UniformCone.rampK (C:UniformCone Ω):ℝ:=20*2^(N+1)*2*C.L
theorem UniformCone.rampK_pos (C:UniformCone Ω):0< C.rampK:=by
 have h:=zero_lt_one.trans_le C.Lone
 unfold UniformCone.rampK
 positivity
theorem UniformCone.ramp_poincare (C:UniformCone Ω) (hΩ:IsOpen Ω)
   (hx:x∈ closure Ω) (hr:0< r) (hr':2*r≤ C.R) (hδ:0<δ)
   (hA:0< A) (hB:0< B) (hBA:64*B≤ A)
   (hw:InGraph (patch Ω x (C.dilation*r)) w g)
   (hf:MemLp f 2 (volume.restrict (patch Ω x r))) (hv:MemLp v 2 (volume.restrict (patch Ω x r)))
   (hval:∀ᵐ y ∂volume.restrict (patch Ω x r), |v y| ≤ B)
   (he:∀ y,v y≠0→ B≤ w y) (he':∀ y,0< w y→ A-2*B≤ f y)
   (h:(∫ y in patch Ω x r,f y^2)≤(3/4)*volume.real (patch Ω x r)*A^2) :
   (∫ y in patch Ω x r,v y^2)≤ C.rampK *
     (δ*r^2*dirichlet (patch Ω x (C.dilation*r)) g +
       B^2/δ*(∫ y in patch Ω x (C.dilation*r),weight B (w y))):=by
 let U:=patch Ω x (C.dilation*r)
 let G:=fun y i=>deriv (ramp B) (w y)*g y i
 have hb:=patch_bounded Ω x (C.dilation*r)
 have:IsFiniteMeasure (volume.restrict U):=isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
 have hs:=C.patch_dilate x hr
 have hS:=(patch_bounded Ω x r).measure_lt_top (μ:=volume)
 have hw':=hw.1.mono_measure (Measure.restrict_mono hs le_rfl)
 have hm:=ramp_integral hS hA hB hBA hf hw' he' h
 obtain ⟨M,_,hM⟩:=transition_bound
 have hcomp:=hw.comp hb (ramp_smooth B) (ramp_deriv_bound hB hM)
 obtain ⟨V,_,_,_,hP⟩:=C.local_poincare_graph hΩ hx hr hr'
 have hp:=(hP _ G hcomp).2
 have hd:=ramp_difference hS hB hw' hv hval he hm (spatialMean V (fun y=>ramp B (w y)))
 have hG:IntegrableOn (gradNorm G) U volume :=
   (memLp_gradNorm hcomp.2.1).integrable (by norm_num)
 have hE:IntegrableOn (energy g) U volume :=
   integrable_finsetSum _ (fun i _=>(hw.2.1 i).integrable_sq)
 have hW:=weight_integrable hb.measure_lt_top hB hw.1
 have hy:r*B^2*(∫ y in U,gradNorm G y)≤δ*r^2*dirichlet U g +
     B^2/δ*(∫ y in U,weight B (w y)):=by
   unfold dirichlet
   rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
     ← integral_add (hE.const_mul _) (hW.const_mul _)]
   exact integral_mono (hG.const_mul _) ((hE.const_mul _).add (hW.const_mul _))
     (ramp_young hr hδ w g B)
 refine hd.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy C.rampK_pos.le)
 unfold UniformCone.rampK U
 ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem integrate_slices {S U:Set (E (N+1))} {a b c:ℝ}
   {f v w:E (N+1)×ℝ→ℝ} (hf:IntegrableOn f (S ×ˢ I) volume)
   (hv:IntegrableOn v (U ×ˢ I) volume) (hw:IntegrableOn w (U ×ˢ I) volume)
   (h:∀ᵐ t ∂volume.restrict I,(∫ x in S,f (x,t)) ≤
     a*(b*(∫ x in U,v (x,t))+c*(∫ x in U,w (x,t)))) :
   (∫ p in S ×ˢ I,f p)≤ a*(b*(∫ p in U ×ˢ I,v p)+c*(∫ p in U ×ˢ I,w p)):=by
 unfold IntegrableOn at hf hv hw
 rw [volume_cylinder] at hf hv hw
 rw [volume_cylinder,volume_cylinder,integral_prod_symm _ hf,integral_prod_symm _ hv,
   integral_prod_symm _ hw,← integral_const_mul,← integral_const_mul,
   ← integral_add (hv.integral_prod_right.const_mul _) (hw.integral_prod_right.const_mul _),
   ← integral_const_mul]
 exact integral_mono_ae hf.integral_prod_right
   (((hv.integral_prod_right.const_mul _).add (hw.integral_prod_right.const_mul _)).const_mul _) h
theorem UniformCone.ramp_time (C:UniformCone Ω) (hΩ:IsOpen Ω)
   (hz:z.1∈ closure Ω) (hr:0< r) (hr':2*r≤ C.R)
   {δ A B:ℝ} (hδ:0<δ) (hA:0< A) (hB:0< B) (hBA:64*B≤ A)
   {w v f:E (N+1)×ℝ→ℝ} {gv gf:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   (hI:Bornology.IsBounded I) (hw:SliceGraph (patch Ω z.1 (C.dilation*r)) I w g)
   (hf:SliceGraph (patch Ω z.1 r) I f gf) (hv:SliceGraph (patch Ω z.1 r) I v gv)
   (hval:∀ᵐ p ∂volume.restrict (patch Ω z.1 r ×ˢ I), |v p| ≤ B)
   (he:∀ p,v p≠0→ B≤ w p) (he':∀ p,0< w p→ A-2*B≤ f p)
   (h:∀ᵐ t ∂volume.restrict I,(∫ x in patch Ω z.1 r,f (x,t)^2) ≤
     (3/4)*volume.real (patch Ω z.1 r)*A^2) :
   (∫ p in patch Ω z.1 r ×ˢ I,v p^2)≤ C.rampK *
     (δ*r^2*(∑ i,∫ p in patch Ω z.1 (C.dilation*r) ×ˢ I,g p i^2) +
       B^2/δ*(∫ p in patch Ω z.1 (C.dilation*r) ×ˢ I,weight B (w p))):=by
 have hW:=weight_integrable ((patch_bounded _ _ _).prod hI).measure_lt_top hB hw.1
 have hE (i) (_:i∈ Finset.univ):=(hw.2.1 i).integrable_sq
 rw [← integral_finsetSum _ hE]
 refine integrate_slices hv.1.integrable_sq (integrable_finsetSum _ hE) hW ?_
 filter_upwards [hw.2.2,hf.2.2,hv.2.2,slice_ae hval,h] with t hwt hft hvt hv' ht
 exact C.ramp_poincare hΩ hz hr hr' hδ hA hB hBA hwt hft.1 hvt.1 hv'
   (fun x=>he (x,t)) (fun x=>he' (x,t)) ht
theorem DGTrack.bound_grad (hΩ:IsOpen Ω) (hΛ:1≤Λ) (h:DGTrack Ω z R u g Λ)
   (hR:0< R) {A:ℝ} (hU:∀ᵐ p ∂volume.restrict (cyl Ω z R), |u p| ≤ A) :
   R^2*cylD Ω z (R/2) g≤16*Λ*(1+Λ)*unitVol N*(R^(N+1+2)*A^2):=by
 obtain ⟨_,hd⟩:=h.energy hΩ hΛ (by positivity:0< R/2)
   (by linarith:R/2<3*R/4) (by linarith)
 have hΛ':0<Λ:=by linarith
 have hle:=(cylSq_mono (by positivity:0<3*R/4) (by linarith:3*R/4≤ R) h.1.1).trans
   ((setIntegral_sq_of_ae (cyl_bounded _ _ _).measure_lt_top h.1.1 hU).trans
     (mul_le_mul_of_nonneg_right (cyl_upper Ω z hR) (sq_nonneg A)))
 refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
 refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (div_le_div_of_nonneg_right hle (sq_nonneg _)) (by positivity:0≤1+Λ)) hΛ'.le)
   (sq_nonneg _)).trans_eq ?_
 rw [show 3*R/4-R/2=R/4 by ring]
 field_simp
 ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
variable {C:UniformCone Ω} {s m A B δ:ℝ}
def topLayer (u:E (N+1)×ℝ→ℝ) (s m A B:ℝ) :=
 excess u s (s*m+(A-B))
theorem topLayer_le (hB:0< B) (hs : |s| = 1) {p:E (N+1)×ℝ}
   (hp : |u p-m| ≤ A) : |topLayer u s m A B p| ≤ B:=by
 have h:=le_abs_self (s*(u p-m))
 rw [abs_mul,hs,one_mul] at h
 unfold topLayer
 rw [abs_of_nonneg (excess_nonneg _ _ _ _),excess]
 exact max_le (by linarith) hB.le
theorem DGScale.strip (P:DGScale C Λ) (hΩ:IsOpen Ω)
   (hΛ:1≤Λ) (hz:z.1∈ closure Ω) (hR:0< R) (hR':R≤ C.R)
   (h:DGClass Ω z R u Λ) (hO:Osc Ω z R u m A) (hA:0< A)
   (hs : |s| = 1) (hmean:∀ᵐ t ∂volume.restrict (tWindow z (P.b*R)),
     centerSq Ω z (P.a*R) u m s t≤(3/4)*volume.real (patch Ω z.1 (P.a*R))*A^2)
   (hδ:0<δ) (hB:0< B) (hBA:64*B≤ A) :
   cylSq Ω z (P.b*R) (topLayer u s m A B) ≤
     B^2*(C.rampK*(δ*(64*Λ*(1+Λ)*unitVol N)*R^(N+1+2) +
       (∫ p in cyl Ω z R,weight B (topLayer u s m A (2*B) p))/δ)):=by
 let r:=P.a*R
 let l:=P.b*R
 let J:=tWindow z l
 let D:=patch Ω z.1 r
 let U:=patch Ω z.1 (C.dilation*r)
 let f:=excess u s (s*m)
 let v:=topLayer u s m A B
 let w:=topLayer u s m A (2*B)
 have hr:0< r:=mul_pos P.apos hR
 have hl:0< l:=mul_pos P.hb hR
 have hlr:l≤ r:=mul_le_mul_of_nonneg_right P.hba hR.le
 have hrR:r≤ R/2:=by unfold r; nlinarith [P.ale]
 have hdR:C.dilation*r≤ R/2:=by
   unfold r
   rw [← mul_assoc]
   nlinarith [P.ha]
 have hr':2*r≤ C.R:=by linarith
 have hd:r≤ C.dilation*r:=le_mul_of_one_le_left hr.le C.dilation_ge
 have hsub₁:U ×ˢ J⊆ cyl Ω z (R/2):=Set.prod_mono (patch_mono hdR)
   (timeWindow_mono hl (hlr.trans hrR))
 have hsub₂:U ×ˢ J⊆ cyl Ω z R :=
   hsub₁.trans (cyl_mono (by positivity) (by linarith))
 have hJ:J⊆ tWindow z R:=timeWindow_mono hl (by linarith)
 have hD:D⊆ patch Ω z.1 R:=patch_mono (by linarith)
 have hU:U⊆ patch Ω z.1 R:=patch_mono (by linarith)
 obtain ⟨gf,hf⟩:=h.track hs (s*m)
 obtain ⟨gv,hv⟩:=h.track hs (s*m+(A-B))
 obtain ⟨g,hw⟩:=h.track hs (s*m+(A-2*B))
 have hg:SliceGraph U J w g :=
   (hw.1.mono hJ).spatial hU (patch_bounded _ _ _)
 have hv':SliceGraph D J v gv :=
   (hv.1.mono hJ).spatial hD (patch_bounded _ _ _)
 have hf':SliceGraph D J f gf :=
   (hf.1.mono hJ).spatial hD (patch_bounded _ _ _)
 have hval:∀ᵐ p ∂volume.restrict (D ×ˢ J), |v p| ≤ B:=by
   filter_upwards [ae_mono (Measure.restrict_mono (Set.prod_mono hD hJ) le_rfl) hO] with p hp
   exact topLayer_le hB hs hp
 have hval':∀ᵐ p ∂volume.restrict (cyl Ω z R), |w p| ≤ 2*B :=
   Eventually.mono hO (fun _ hp=>topLayer_le (by positivity) hs hp)
 have he (p) (hp:v p≠0):B≤ w p:=by
   have h':0< s*u p-(s*m+(A-B)) :=
     lt_of_not_ge (fun h'=>hp (max_eq_right h'))
   exact le_trans (by linarith) (le_max_left _ _)
 have he' (p) (hp:0< w p):A-2*B≤ f p:=by
   have h':0< s*u p-(s*m+(A-2*B)) :=
     lt_of_not_ge (fun h'=>hp.ne' (max_eq_right h'))
   exact le_trans (by linarith) (le_max_left _ _)
 have hm:=C.ramp_time hΩ hz hr hr' hδ hA hB hBA (isBounded_Ioo _ _) hg hf' hv'
   hval he he' hmean
 have hv₀:cylSq Ω z l v≤∫ p in D ×ˢ J,v p^2 :=
   mono_sq_set (Set.prod_mono (patch_mono hlr) (Subset.refl _)) hv'.1
 have hE:r^2*(∑ i,∫ p in U ×ˢ J,g p i^2) ≤
     R^2*cylD Ω z (R/2) g:=by
   refine mul_le_mul (pow_le_pow_left₀ hr.le (by linarith) _)
     (Finset.sum_le_sum fun i _=>mono_sq_set hsub₁ ?_)
     (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _)
   exact (hw.1.cyl_mono (by positivity:0< R/2) (by linarith)).2.1 i
 have hE':=hE.trans (hw.bound_grad hΩ hΛ hR hval')
 have hW:(∫ p in U ×ˢ J,weight B (w p))≤∫ p in cyl Ω z R,weight B (w p) :=
   setIntegral_mono_set (weight_integrable (cyl_bounded _ _ _).measure_lt_top hB hw.1.1)
     (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>@hsub₂ _)
 refine hv₀.trans (hm.trans ?_)
 rw [mul_assoc δ]
 refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hE' hδ.le)
   (mul_le_mul_of_nonneg_left hW (by positivity:0≤ B^2/δ))) C.rampK_pos.le).trans_eq ?_
 unfold w
 ring
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
variable {s m A B M:ℝ}
def layerSize (A:ℝ) (j:ℕ):=A/(64*2^j)
theorem layerSize_pos (hA:0< A) (j:ℕ):0< layerSize A j:=by unfold layerSize; positivity
theorem layerSize_le (hA:0< A) (j:ℕ):64*layerSize A j≤ A:=by
 unfold layerSize
 have he:64*(A/(64*2^j))=A/2^j:=by field_simp
 rw [he]
 exact div_le_self hA.le (one_le_pow₀ (by norm_num))
theorem layerSize_anti (hA:0< A):Antitone (layerSize A):=by
 intro i j h
 exact div_le_div_of_nonneg_left hA.le (by positivity)
   (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) h) (by norm_num))
theorem layerSize_double (A:ℝ) (j:ℕ):2*layerSize A (j+1)=layerSize A j:=by
 unfold layerSize
 rw [pow_succ]
 field_simp
def above (u:E (N+1)×ℝ→ℝ) (s m A B:ℝ) (p:E (N+1)×ℝ):ℝ :=
 if s*m+(A-B)< s*u p then 1 else 0
def layerCost (u:E (N+1)×ℝ→ℝ) (s m A:ℝ) (j:ℕ) (p:E (N+1)×ℝ) :=
 weight (layerSize A j) (topLayer u s m A (2*layerSize A j) p)
theorem weight_strip (hB:0< B) (hM:∀ t, |deriv Real.smoothTransition t| ≤ M)
   (u:E (N+1)×ℝ→ℝ) (s m A:ℝ) (p:E (N+1)×ℝ) :
   weight B (topLayer u s m A (2*B) p) ≤
     (3*M)^2*(above u s m A (2*B) p-above u s m A B p):=by
 unfold above
 by_cases h:s*m+(A-2*B)< s*u p
 · rw [if_pos h]
   by_cases h':s*m+(A-B)< s*u p
   · have hx:B≤ topLayer u s m A (2*B) p:=le_trans (by linarith) (le_max_left _ _)
     rw [if_pos h',weight_zero hB (.inr hx)]
     simp
   · rw [if_neg h',sub_zero,mul_one]
     exact weight_bound hB hM _
 · have hx:topLayer u s m A (2*B) p≤0:=max_le (by linarith) le_rfl
   rw [if_neg h,if_neg (by linarith : ¬s*m+(A-B)< s*u p),weight_zero hB (.inl hx)]
   simp
theorem layerCost_sum (hA:0< A) (hM:∀ t, |deriv Real.smoothTransition t| ≤ M)
   (u:E (N+1)×ℝ→ℝ) (s m:ℝ) (L:ℕ) (p:E (N+1)×ℝ) :
   (∑ j∈ Finset.range L,layerCost u s m A j p)≤(3*M)^2:=by
 let Z j:=above u s m A (2*layerSize A j) p
 refine le_trans (b:=∑ j∈ Finset.range L,(3*M)^2*(Z j-Z (j+1))) ?_ ?_
 · refine Finset.sum_le_sum fun j _ => ?_
   unfold Z
   rw [layerSize_double]
   exact weight_strip (layerSize_pos hA j) hM u s m A p
 rw [← Finset.mul_sum,Finset.sum_range_sub']
 refine mul_le_of_le_one_right (sq_nonneg _) ?_
 have h0:Z 0≤1:=by unfold Z above; split <;> norm_num
 have hL:0≤ Z L:=by unfold Z above; split <;> norm_num
 linarith only [h0,hL]
theorem layer_pigeonhole (N:ℕ) {ε:ℝ} (hε:0<ε) :
   ∃ L:ℕ,∀ (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R Λ:ℝ),0< R →
     ∀ (u:E (N+1)×ℝ→ℝ),DGClass Ω z R u Λ→∀ s m A:ℝ, |s| = 1→0< A →
     ∃ j< L,(∫ p in cyl Ω z R,layerCost u s m A j p)≤ε*R^(N+1+2):=by
 obtain ⟨M,_,hM⟩:=transition_bound
 obtain ⟨L,hL⟩:=exists_nat_gt ((3*M)^2*unitVol N/ε)
 refine ⟨L,?_⟩
 intro Ω z R Λ hR u h s m A hs hA
 have hi (j:ℕ) (_:j∈ Finset.range L) :
     IntegrableOn (layerCost u s m A j) (cyl Ω z R) volume :=
   weight_integrable (cyl_bounded _ _ _).measure_lt_top (layerSize_pos hA j)
     (h.excess_L2 hs _ hR le_rfl)
 have hsum:(∑ j∈ Finset.range L,∫ p in cyl Ω z R,layerCost u s m A j p) <
     ∑ _j∈ Finset.range L,ε*R^(N+1+2):=by
   rw [← integral_finsetSum _ hi,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
   refine lt_of_le_of_lt (integral_mono (integrable_finsetSum _ hi)
     (integrableOn_const (cyl_bounded _ _ _).measure_lt_top.ne) (layerCost_sum hA hM u s m L)) ?_
   rw [setIntegral_const,smul_eq_mul]
   refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (cyl_upper Ω z hR) (sq_nonneg _)) ?_
   linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hL) (pow_pos hR (N+1+2))]
 obtain ⟨j,hj,hj'⟩:=Finset.exists_lt_of_sum_lt hsum
 exact ⟨j,Finset.mem_range.mp hj,hj'.le⟩
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem small_coeffs {C K T:ℝ} (hC:0< C) (hK:0< K) (hT:0< T) :
   ∃ δ ε:ℝ,0<δ∧0<ε∧C*(δ*K+ε/δ)=T:=by
 let δ:=T/(2*C*K)
 have hd:0<δ:=by unfold δ; positivity
 refine ⟨δ,δ*(T/(2*C)),hd,by positivity,?_⟩
 rw [mul_div_cancel_left₀ _ hd.ne']
 unfold δ
 field_simp
 ring
theorem shift_osc {s m A c B y:ℝ} (hs : |s| = 1) (h : |y-m| ≤ A)
   (_hA:0< A) (_hc:0< c) (hb:4*c*A≤ B)
   (h':s*y≤ s*m+(A-B)+B/2) : |y-(m-s*c*A)| ≤ (1-c)*A:=by
 rcases abs_eq (by norm_num:(0:ℝ)≤1) |>.mp hs with rfl|rfl
 · rw [abs_le] at h ⊢
   constructor <;> nlinarith
 · rw [abs_le] at h ⊢
   constructor <;> nlinarith
def OscStep (Ω:Set (E (N+1))) (Λ σ θ R₀:ℝ):Prop :=
 ∀ z:E (N+1)×ℝ,z.1∈ closure Ω→∀ R:ℝ,0< R→ R≤ R₀ →
   ∀ (u:E (N+1)×ℝ→ℝ) (m A:ℝ),DGClass Ω z R u Λ→0< A→ Osc Ω z R u m A →
     ∃ m':ℝ,Osc Ω z (σ*R) u m' (θ*A)
theorem oscillation_step (hΩ:IsBoundedLipschitzDomain Ω) (hΛ:1≤Λ) :
   ∃ σ θ R₀:ℝ,0<σ∧σ<1∧0<θ∧θ<1∧0< R₀∧R₀≤1 ∧
     OscStep Ω Λ σ θ R₀:=by
 obtain ⟨C⟩:=uniform_cone hΩ
 obtain ⟨P⟩:=dg_scale C hΩ.1 hΛ
 obtain ⟨ε₀,hε₀,hfirst⟩:=first_lemma hΩ hΛ
 let K:=64*Λ*(1+Λ)*unitVol N
 have hvol:0< unitVol N:=unitVol_pos _
 have hb:=P.hb
 have hΛ':0<Λ:=by linarith
 have hK:0< K:=by unfold K; positivity
 obtain ⟨δ,ε,hδ,hε,he⟩:=small_coeffs C.rampK_pos hK
   (by positivity:0<ε₀*P.b^(N+1+2)/4)
 obtain ⟨L,hL⟩:=layer_pigeonhole N hε
 let c:=layerSize 1 L/4
 have hc:0< c:=div_pos (layerSize_pos zero_lt_one L) (by norm_num)
 have hc':c<1:=by unfold c; linarith [layerSize_le zero_lt_one L]
 refine ⟨P.b/2,1-c,min 1 C.R,by positivity,by linarith [P.ale,P.hba],by linarith,
   by linarith,lt_min zero_lt_one C.Rpos,min_le_left _ _,?_⟩
 intro z hz R hR hR' u m A h hA hO
 obtain ⟨hR₁,hRC⟩:=le_min_iff.mp hR'
 obtain ⟨s,hs,hm⟩:=P.sign z hz R hR hRC u m A hA h hO
 obtain ⟨j,hj,hj'⟩:=hL Ω z R Λ hR u h s m A hs hA
 let B:=layerSize A j
 have hB:0< B:=layerSize_pos hA j
 have hBA:4*c*A≤ B:=by
   refine le_trans (le_of_eq ?_) (layerSize_anti hA hj.le)
   unfold c layerSize
   ring
 have hstrip:=P.strip hΩ.1 hΛ hz hR hRC h hO hA hs hm hδ hB (layerSize_le hA j)
 have hinit:cylSq Ω z (P.b*R) (topLayer u s m A B) ≤
     ε₀*((B/2)^2*(P.b*R)^(N+1+2)):=by
   refine hstrip.trans ?_
   refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
     (add_le_add le_rfl (div_le_div_of_nonneg_right hj' hδ.le)) C.rampK_pos.le)
     (sq_nonneg B)).trans_eq ?_
   change B^2*(C.rampK*(δ*K*R^(N+1+2)+ε*R^(N+1+2)/δ))=_
   calc
     _=B^2*(C.rampK*(δ*K+ε/δ))*R^(N+1+2):=by ring
     _=_:=by rw [he,mul_pow]; ring
 have hv:P.b*R≤ R:=mul_le_of_le_one_left hR.le (by linarith [P.ale,P.hba])
 have hl:=mul_pos hb hR
 have hmain:=hfirst z _ hl (hv.trans hR₁) u (h.mono hl hv) s
   (s*m+(A-B)) (B/2) hs (by positivity) hinit
 refine ⟨m-s*c*A,?_⟩
 rw [show P.b/2*R=P.b*R/2 by ring]
 have hO':=hO.mono (by positivity:0< P.b*R/2) (by linarith)
 unfold Osc at hO' ⊢
 filter_upwards [hO',hmain] with p hp hp'
 exact shift_osc hs hp hA hc hBA hp'
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
variable {ε σ θ R₀ m A ρ γ:ℝ}
theorem campE_nonneg (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ):0≤ campE Ω z r u :=
 integral_nonneg (fun _=>sq_nonneg _)
theorem Osc.camp_bound (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hr:0< r)
   (h:Osc Ω z r u m A) (hu:MemLp u 2 (volume.restrict (cyl Ω z r))) :
   campE Ω z r u≤ unitVol N*r^(N+1+2)*A^2:=by
 have hfin:=(cyl_bounded Ω z r).measure_lt_top (μ:=volume)
 have:IsFiniteMeasure (volume.restrict (cyl Ω z r)):=isFiniteMeasure_restrict.mpr hfin.ne
 have hf:MemLp (fun p=>u p-m) 2 (volume.restrict (cyl Ω z r)):=hu.sub (memLp_const _)
 exact (variance_min hfin (cyl_pos hΩ hz hr) hu m).trans
   ((setIntegral_sq_of_ae hfin hf h).trans (mul_le_mul_of_nonneg_right
     (cyl_upper Ω z hr) (sq_nonneg A)))
theorem FirstLemma.start (hfirst:FirstLemma Ω Λ ε) (hε:0<ε) (hR:0< R) (hR':R≤1)
   (h:DGClass Ω z R u Λ) (he:0< campE Ω z R u) :
   ∃ A:ℝ,0< A∧A^2=campE Ω z R u/(ε*R^(N+1+2)) ∧
     Osc Ω z (R/2) u (cylMean Ω z R u) A:=by
 let M:=campE Ω z R u
 let A:=Real.sqrt (M/(ε*R^(N+1+2)))
 let m:=cylMean Ω z R u
 have hM:0< M:=he
 have ha:0< A:=by unfold A; positivity
 have ha':A^2=M/(ε*R^(N+1+2)):=Real.sq_sqrt (by positivity)
 have hi:=sq_const_int (cyl_bounded _ _ _).measure_lt_top h.1 m
 have haux (s:ℝ) (hs : |s| = 1) :
     ∀ᵐ p ∂volume.restrict (cyl Ω z (R/2)),s*u p≤ s*m+A:=by
   apply hfirst z R hR hR' u h s (s*m) A hs ha
   rw [ha',show ε*(M/(ε*R^(N+1+2))*R^(N+1+2))=M by field_simp]
   refine integral_mono (h.excess_L2 hs _ hR le_rfl).integrable_sq hi ?_
   intro p
   apply sq_le_sq.mpr
   rw [abs_of_nonneg (excess_nonneg _ _ _ _),excess,← mul_sub]
   refine max_le ?_ (abs_nonneg _)
   nth_rw 1 [← one_mul |u p-m|,← hs,← abs_mul]
   exact le_abs_self _
 refine ⟨A,ha,ha',?_⟩
 unfold Osc
 filter_upwards [haux 1 (by norm_num),haux (-1) (by norm_num)] with p h₁ h₂
 change |u p-m| ≤ A
 rw [abs_le]
 constructor <;> linarith
theorem OscStep.iterate (hstep:OscStep Ω Λ σ θ R₀) (hσ:0<σ) (hσ':σ<1)
   (hθ:0<θ) (hz:z.1∈ closure Ω) (hR:0< R) (hR':R≤ R₀)
   (h:DGClass Ω z R u Λ) (hA:0< A) (hO:Osc Ω z R u m A) (j:ℕ) :
   ∃ m':ℝ,Osc Ω z (σ^j*R) u m' (θ^j*A):=by
 induction j with
 | zero=>simpa using (show ∃ m',Osc Ω z R u m' A from ⟨m,hO⟩)
 | succ j ih =>
   obtain ⟨m',hm'⟩:=ih
   have hsmall:σ^j*R≤ R:=mul_le_of_le_one_left hR.le (pow_le_one₀ hσ.le hσ'.le)
   have hpos:0<σ^j*R:=by positivity
   rw [pow_succ',pow_succ' θ,mul_assoc,mul_assoc θ]
   exact hstep z hz _ hpos (hsmall.trans hR') u m' _ (h.mono hpos hsmall) (by positivity) hm'
theorem positive_exponent (hσ:0<σ) (hθ:θ<1) :
   ∃ γ:ℝ,0<γ∧γ<1∧θ≤σ^γ:=by
 have ht:∀ᶠ γ in 𝓝[>] (0:ℝ),θ<σ^γ :=
   ((Real.continuous_const_rpow hσ.ne').continuousWithinAt (x:=(0:ℝ))).eventually
     (lt_mem_nhds (by simpa))
 have h0:∀ᶠ γ in 𝓝[>] (0:ℝ),0<γ:=self_mem_nhdsWithin
 have h1:∀ᶠ γ in 𝓝[>] (0:ℝ),γ<1 :=
   mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
 obtain ⟨γ,hγ,hγ',hγ''⟩:=(h0.and (h1.and ht)).exists
 exact ⟨γ,hγ,hγ',hγ''.le⟩
theorem oscillation_scale (hσ:0<σ) (hσ':σ<1) (hθ:0<θ) (hγ:0<γ)
   (hθγ:θ≤σ^γ) (hR:0< R) (hρ:0<ρ) (hρ':ρ≤ R/2) :
   ∃ j:ℕ,ρ≤σ^j*(R/2)∧θ^j≤((2/σ)*(ρ/R))^γ:=by
 have hp:0< R/2:=by positivity
 obtain ⟨j,hj,hj'⟩:=exists_nat_pow_near_of_lt_one (div_pos hρ hp)
   ((div_le_one hp).mpr hρ') hσ hσ'
 refine ⟨j,(div_le_iff₀ hp).mp hj',?_⟩
 refine (pow_le_pow_left₀ hθ.le hθγ j).trans ?_
 rw [← Real.rpow_mul_natCast hσ.le,mul_comm γ,Real.rpow_natCast_mul hσ.le]
 refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
 rw [pow_succ] at hj
 field_simp at hj ⊢
 linarith
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z:E (N+1)×ℝ} {I:Set ℝ} {u:E (N+1)×ℝ→ℝ}
 {g:E (N+1)×ℝ→ Fin (N+1)→ℝ} {Λ R r d:ℝ}
theorem decay_scaling {σ ε γ A M ρ:ℝ} (hσ:0<σ) (hε:0<ε) (hR:0< R)
   (hρ:0<ρ) (hA:A^2=M/(ε*R^(N+1+2))) :
   unitVol N*ρ^(N+1+2)*((((2/σ)*(ρ/R))^γ)*A)^2 =
     (unitVol N/ε*((2/σ)^γ)^2)*(ρ/R)^((N+1:ℝ)+2+2*γ)*M:=by
 have he:(ρ/R)^((N+1:ℝ)+2+2*γ)=(ρ/R)^(N+1+2)*((ρ/R)^γ)^2:=by
   rw [Real.rpow_add (by positivity),
     show (N+1:ℝ)+2=((N+1+2:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,
     mul_comm (2:ℝ) γ,show γ*2=γ*((2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (by positivity)]
 rw [mul_pow,hA,Real.mul_rpow (by positivity) (by positivity),he,div_pow ρ R]
 field_simp
theorem campanato_decay_strong (hΩ:IsBoundedLipschitzDomain Ω) (Λ:ℝ) (hΛ:1≤Λ) :
   ∃ C γ R₀:ℝ,0< C∧0<γ∧γ<1∧0< R₀∧HasCampanatoDecay Ω Λ C γ R₀:=by
 obtain ⟨ε,hε,hfirst⟩:=first_lemma hΩ hΛ
 obtain ⟨σ,θ,R₀,hσ,hσ',hθ,hθ',hR₀,hR₀',hstep⟩:=oscillation_step hΩ hΛ
 obtain ⟨γ,hγ,hγ',hθγ⟩:=positive_exponent hσ hθ'
 let q:=(N+1:ℝ)+2+2*γ
 let K:=unitVol N/ε*((2/σ)^γ)^2
 let C:=K+2^q
 have hV:0< unitVol N:=unitVol_pos _
 have hK:0< K:=by unfold K; positivity
 have hC:0< C:=by unfold C; positivity
 refine ⟨C,γ,R₀,hC,hγ,hγ',hR₀,?_⟩
 intro z hz R hR hR' u h ρ hρ hρ'
 have hm:=campE_mono hΩ.1 hz hρ hρ'.le h.1
 have he:=campE_nonneg Ω z R u
 change campE Ω z ρ u≤ C*(ρ/R)^q*campE Ω z R u
 rcases le_or_gt (R/2) ρ with hp|hp
 · have hq:0< q:=by unfold q; positivity
   have htwo:1≤2*(ρ/R):=by field_simp; linarith
   have hh:1≤2^q*(ρ/R)^q:=by
     rw [← Real.mul_rpow (by positivity) (by positivity)]
     exact Real.one_le_rpow htwo hq.le
   exact hm.trans (le_mul_of_one_le_left he (hh.trans
     (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity))))
 rcases he.eq_or_lt with h0|hpos
 · exact (hm.trans h0.ge).trans (by positivity)
 obtain ⟨A,hA,ha,hO⟩:=hfirst.start hε hR (hR'.trans hR₀') h hpos
 obtain ⟨j,hj,hj'⟩:=oscillation_scale hσ hσ' hθ hγ hθγ hR hρ hp.le
 have hR₂:0< R/2:=by positivity
 have hR₂':R/2≤ R:=by linarith
 obtain ⟨m,hO'⟩:=hstep.iterate hσ hσ' hθ hz hR₂ (hR₂'.trans hR')
   (h.mono hR₂ hR₂') hA hO j
 refine ((hO'.mono hρ hj).camp_bound hΩ.1 hz hρ (h.mono hρ hρ'.le).1).trans ?_
 refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
   (mul_le_mul_of_nonneg_right hj' hA.le) 2) (by positivity)).trans ?_
 rw [decay_scaling hσ hε hR hρ ha]
 exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity:0≤(2:ℝ)^q))
     (by positivity)) he
theorem campanato_decay (hΩ:IsBoundedLipschitzDomain Ω) (Λ:ℝ) (hΛ:1≤Λ) :
   ∃ C γ R₀:ℝ,0< C∧0<γ∧0< R₀∧HasCampanatoDecay Ω Λ C γ R₀:=by
 obtain ⟨C,γ,R₀,hC,hγ,_,hR₀,hd⟩:=campanato_decay_strong hΩ Λ hΛ
 exact ⟨C,γ,R₀,hC,hγ,hR₀,hd⟩
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem half_pow_tendsto:Tendsto (fun j:ℕ=>(1/2:ℝ)^j) atTop (𝓝 0) :=
 tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem campanato_rpow (N:ℕ) (β:ℝ) (hr:0< r) :
   r^((N+1:ℝ)+2+2*β)=r^(N+1+2)*(r^β)^2:=by
 rw [Real.rpow_add hr,show (N+1:ℝ)+2=((N+1+2:ℕ):ℝ) by push_cast; rfl,
   Real.rpow_natCast,mul_comm (2:ℝ) β,show β*2=β*((2:ℕ):ℝ) by norm_num,
   Real.rpow_mul_natCast hr.le]
theorem cylMean_diff (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω)
   (hr:0< r) (hs:cyl Ω z r⊆ cyl Ω w d)
   (hu:MemLp u 2 (volume.restrict (cyl Ω w d))) :
   volume.real (cyl Ω z r)*(cylMean Ω z r u-cylMean Ω w d u)^2≤4*campE Ω w d u:=by
 have hfin:=(cyl_bounded Ω z r).measure_lt_top (μ:=volume)
 have hi:=hu.mono_measure (Measure.restrict_mono hs le_rfl)
 have hm:=variance_mono (cyl_bounded _ _ _).measure_lt_top hu (cylMean Ω w d u) hs
 have hv:=variance_min hfin (cyl_pos hΩ hz hr) hi (cylMean Ω w d u)
 have hg:=constants_gap hfin hi (cylMean Ω z r u) (cylMean Ω w d u)
 unfold campE cylMean at *
 linarith only [hm,hv,hg]
def UniformCone.meanK (C:UniformCone Ω) (β K:ℝ) :=
 Real.sqrt (4*K*2^((N+1:ℝ)+2+2*β)/C.lower)
theorem UniformCone.mean_diff (C:UniformCone Ω) (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω)
   (hβ:0<β) (hK:0≤ K) (hr:0< r) (hr':2*r≤ C.R)
   (hd:0< d) (hd':d≤2*r) (hs:cyl Ω z r⊆ cyl Ω w d)
   (hu:MemLp u 2 (volume.restrict (cyl Ω w d)))
   (he:campE Ω w d u≤ K*d^((N+1:ℝ)+2+2*β)) :
   |cylMean Ω z r u-cylMean Ω w d u| ≤ C.meanK β K*r^β:=by
 have hq:0<(N+1:ℝ)+2+2*β:=by positivity
 have hle:=(mul_le_mul_of_nonneg_right (C.cyl_lower hΩ hz hr hr') (sq_nonneg _)).trans
   ((cylMean_diff hΩ hz hr hs hu).trans (mul_le_mul_of_nonneg_left (he.trans
     (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hd' hq.le) hK)) (by norm_num)))
 have hl:=C.lower_pos
 apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
 rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
 rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) hr.le,campanato_rpow N β hr] at hle
 field_simp at hle ⊢
 exact hle
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
def radialK (β M:ℝ):=M/(1-(1/2:ℝ)^β)
theorem radial_estimate {M:ℝ} {x:ℝ→ℝ} (hβ:0<β) (hM:0≤ M)
   (hlocal:∀ r d:ℝ,0< r→ r≤ d→ d≤2*r→ d≤ R → |x r-x d| ≤ M*r^β)
   (hr:0< r) (hrd:r≤ d) (hd:d≤ R) :
   |x r-x d| ≤ radialK β M*d^β:=by
 let t:=(1/2:ℝ)^β
 have ht:0< t:=by unfold t; positivity
 have ht':t<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hβ
 have hk:0≤ radialK β M:=div_nonneg hM (sub_nonneg.mpr ht'.le)
 have he:M+radialK β M*t=radialK β M:=by
   change M+M/(1-t)*t=M/(1-t)
   have hh:=sub_pos.mpr ht'
   field_simp
   ring
 obtain ⟨j,hj⟩:=(half_pow_tendsto.eventually
   (gt_mem_nhds (div_pos hr (hr.trans_le hrd)))).exists
 have hj':(1/2:ℝ)^j*d≤ r:=((lt_div_iff₀ (hr.trans_le hrd)).mp hj).le
 clear hj
 induction j generalizing d with
 | zero =>
   have heq:d=r:=le_antisymm (by simpa using hj') hrd
   rw [heq,sub_self,abs_zero]
   positivity
 | succ j ih =>
   have hd':=hr.trans_le hrd
   rcases le_total d (2*r) with h|h
   · refine (hlocal r d hr hrd h hd).trans ?_
     have hm:M≤ radialK β M:=by nlinarith only [he,mul_nonneg hk ht.le]
     exact mul_le_mul hm (Real.rpow_le_rpow hr.le hrd hβ.le) (by positivity) hk
   have hr':r≤ d/2:=by linarith
   have hj'':(1/2:ℝ)^j*(d/2)≤ r:=by rw [pow_succ] at hj'; linarith
   have h1:=ih hr' (by linarith:d/2≤ R) hj''
   have h2:=hlocal (d/2) d (by positivity) (by linarith) (by linarith) hd
   refine (abs_sub_le _ (x (d/2)) _).trans ((add_le_add h1 h2).trans ?_)
   rw [show (d/2)^β=t*d^β by unfold t; rw [← Real.mul_rpow (by norm_num) hd'.le]; ring_nf]
   have hle:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM ht'.le)
     (show 0≤ d^β by positivity)
   linarith only [hle,congrArg (fun z=>z*d^β) he]
theorem radial_limit {M:ℝ} {x:ℝ→ℝ} (hR:0< R) (hβ:0<β) (hM:0≤ M)
   (hlocal:∀ r d:ℝ,0< r→ r≤ d→ d≤2*r→ d≤ R → |x r-x d| ≤ M*r^β) :
   Tendsto (fun j:ℕ=>x ((1/2:ℝ)^j)) atTop
     (𝓝 (limUnder atTop (fun j:ℕ=>x ((1/2:ℝ)^j)))) ∧
   ∀ d:ℝ,0< d→ d≤ R →
     |limUnder atTop (fun j:ℕ=>x ((1/2:ℝ)^j))-x d| ≤ radialK β M*d^β:=by
 let Y j:=x ((1/2:ℝ)^(j:ℕ))
 have hc:CauchySeq Y:=by
   rw [Metric.cauchySeq_iff']
   intro ε hε
   have ht:=(((Real.continuous_rpow_const hβ.le).tendsto 0).comp half_pow_tendsto).const_mul
     (radialK β M)
   rw [Real.zero_rpow hβ.ne',mul_zero] at ht
   obtain ⟨j,hj,hj'⟩:=((half_pow_tendsto.eventually (gt_mem_nhds hR)).and
     (ht.eventually (gt_mem_nhds hε))).exists
   refine ⟨j,?_⟩
   intro n hn
   rw [Real.dist_eq]
   have hle:(1/2:ℝ)^n≤(1/2:ℝ)^j :=
     pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
   exact lt_of_le_of_lt (radial_estimate hβ hM hlocal (by positivity) hle (le_of_lt hj)) hj'
 obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete hc
 change Tendsto Y atTop (𝓝 (limUnder atTop Y)) ∧
   ∀ d:ℝ,0< d→ d≤ R → |limUnder atTop Y-x d| ≤ radialK β M*d^β
 rw [hy.limUnder_eq]
 refine ⟨hy,?_⟩
 intro d hd hd'
 apply le_of_tendsto (hy.sub_const (x d)).abs
 filter_upwards [half_pow_tendsto.eventually (gt_mem_nhds hd)] with j hj
 exact radial_estimate hβ hM hlocal (by positivity) (le_of_lt hj) hd'
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem pdist_nonneg (z w:E (N+1)×ℝ):0≤ pdist z w :=
 add_nonneg dist_nonneg (Real.sqrt_nonneg _)
theorem pdist_comm (z w:E (N+1)×ℝ):pdist z w=pdist w z:=by
 unfold pdist
 rw [dist_comm,abs_sub_comm]
theorem pdist_eq_zero (h:pdist z w=0):z=w:=by
 have h1:0≤ dist z.1 w.1:=dist_nonneg
 have h2:=Real.sqrt_nonneg |z.2-w.2|
 unfold pdist at h
 apply Prod.ext (dist_eq_zero.mp (by linarith))
 have h0:Real.sqrt |z.2-w.2| = 0:=by linarith
 exact sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h0))
theorem near_cyl (Ω:Set (E (N+1))) (ht:z.2≤ w.2) (hle:pdist z w≤ r) :
   cyl Ω z r⊆ cyl Ω w (2*r):=by
 have htime:w.2-z.2≤ r^2:=by
   have hle':=(le_add_of_nonneg_left (show 0≤ dist z.1 w.1 from dist_nonneg)).trans hle
   have he:=pow_le_pow_left₀ (Real.sqrt_nonneg _) hle' 2
   rwa [Real.sq_sqrt (abs_nonneg _),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)] at he
 have hspace:dist z.1 w.1≤ r:=(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hle
 rintro x ⟨⟨hx,hx'⟩,ha,hb⟩
 refine ⟨⟨hx,?_⟩,?_,hb.trans_le ht⟩
 · rw [mem_ball] at hx' ⊢
   exact (dist_triangle x.1 z.1 w.1).trans_lt (by linarith)
 · nlinarith
def CampAt (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (β K:ℝ):Prop :=
 z.1∈ closure Ω∧MemLp u 2 (volume.restrict (cyl Ω z R)) ∧
   ∀ r:ℝ,0< r→ r≤ R→ campE Ω z r u≤ K*r^((N+1:ℝ)+2+2*β)
theorem CampAt.limits (C:UniformCone Ω) (hΩ:IsOpen Ω) (hβ:0<β) (hK:0≤ K)
   (hR:0< R) (hR':2*R≤ C.R) (h:CampAt Ω z R u β K) :
   Tendsto (fun j:ℕ=>cylMean Ω z ((1/2:ℝ)^j) u) atTop (𝓝 (precise Ω u z)) ∧
   ∀ d:ℝ,0< d→ d≤ R →
     |precise Ω u z-cylMean Ω z d u| ≤ radialK β (C.meanK β K)*d^β:=by
 apply radial_limit (x:=fun t=>cylMean Ω z t u) hR hβ (show 0≤ C.meanK β K from Real.sqrt_nonneg _)
 intro r d hr hrd hd hd'
 exact C.mean_diff hΩ h.1 hβ hK hr (by linarith) (hr.trans_le hrd) hd (cyl_mono hr hrd)
   (h.2.1.mono_measure (Measure.restrict_mono (cyl_mono (hr.trans_le hrd) hd') le_rfl))
   (h.2.2 d (hr.trans_le hrd) hd')
theorem CampAt.mean_bound (C:UniformCone Ω) (hΩ:IsOpen Ω)
   (hR:0< R) (hR':2*R≤ C.R) (h:CampAt Ω z R u β K)
   {F:ℝ} (hF:cylSq Ω z R u≤ F) :
   |cylMean Ω z R u| ≤ Real.sqrt (F/(C.lower*R^(N+1+2))):=by
 have hf:=(cyl_bounded Ω z R).measure_lt_top (μ:=volume)
 have hp:=cyl_pos hΩ h.1 hR
 have:IsFiniteMeasure (volume.restrict (cyl Ω z R)):=isFiniteMeasure_restrict.mpr hf.ne
 have hsq:=sq_integral_le hf hp (h.2.1.integrable (by norm_num)) h.2.1.integrable_sq
 apply Real.le_sqrt_of_sq_le
 rw [sq_abs,le_div_iff₀ (mul_pos C.lower_pos (by positivity))]
 refine (mul_le_mul_of_nonneg_left (C.cyl_lower hΩ h.1 hR hR') (sq_nonneg _)).trans ?_
 refine le_trans ?_ hF
 unfold cylMean cylSq
 field_simp
 exact hsq
theorem CampAt.near (C:UniformCone Ω) (hΩ:IsOpen Ω) (hβ:0<β) (hK:0≤ K)
   (hR:0< R) (hR':2*R≤ C.R) (hz:CampAt Ω z R u β K) (hw:CampAt Ω w R u β K)
   (ht:z.2≤ w.2) (hd:2*pdist z w≤ R) :
   |precise Ω u z-precise Ω u w| ≤
     2*(radialK β (C.meanK β K)+C.meanK β K)*pdist z w^β:=by
 rcases (pdist_nonneg z w).eq_or_lt with h0|hpos
 · have he:=pdist_eq_zero h0.symm
   rw [← h0,he,sub_self,abs_zero,Real.zero_rpow hβ.ne',mul_zero]
 let r:=pdist z w
 have hr:0< r:=hpos
 have hr':r≤ R:=by unfold r; linarith
 have h2:2*r≤ C.R:=by unfold r; linarith
 have hu:=hw.2.1.mono_measure (Measure.restrict_mono (cyl_mono (by positivity) hd) le_rfl)
 have hmean {y:E (N+1)×ℝ} (hy:CampAt Ω y R u β K)
     (hs:cyl Ω y r⊆ cyl Ω w (2*r)) :
     |precise Ω u y-cylMean Ω w (2*r) u| ≤
       (radialK β (C.meanK β K)+C.meanK β K)*r^β:=by
   rw [add_mul]
   exact (abs_sub_le _ (cylMean Ω y r u) _).trans (add_le_add
     ((hy.limits C hΩ hβ hK hR hR').2 r hr hr')
     (C.mean_diff hΩ hy.1 hβ hK hr h2 (by positivity) le_rfl hs hu (hw.2.2 _ (by positivity) hd)))
 have h1:=hmean hz (near_cyl Ω ht le_rfl)
 have h2':=hmean hw (cyl_mono hr (by linarith))
 rw [abs_sub_comm] at h2'
 rw [mul_assoc,two_mul]
 exact (abs_sub_le _ (cylMean Ω w (2*r) u) _).trans (add_le_add h1 h2')
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem holder_of_camp (hΩ:IsBoundedLipschitzDomain Ω) (hβ:0<β) (hK:0≤ K)
   (hR:0< R) (F:ℝ) :
   ∃ H:ℝ,0< H∧∀ (S:Set (E (N+1)×ℝ)) (u:E (N+1)×ℝ→ℝ),
     (∀ z∈ S,CampAt Ω z R u β K∧cylSq Ω z R u≤ F) →
     ParHold S (precise Ω u) β H ∧
     (∀ z∈ S, |precise Ω u z| ≤ H) ∧
     ∀ z∈ S,Tendsto (fun j:ℕ=>cylMean Ω z ((1/2:ℝ)^j) u) atTop (𝓝 (precise Ω u z)):=by
 obtain ⟨C⟩:=uniform_cone hΩ
 let r:=min R (C.R/2)
 have hr:0< r:=lt_min hR (half_pos C.Rpos)
 have hr':2*r≤ C.R:=by unfold r; linarith [min_le_right R (C.R/2)]
 have hrR:r≤ R:=min_le_left _ _
 let D:=radialK β (C.meanK β K)
 let A:=D*r^β+Real.sqrt (F/(C.lower*r^(N+1+2)))
 let B:=2*(D+C.meanK β K)
 let L:=2*A/(r/2)^β
 let H:=1 + |A| + |B| + |L|
 have hH:0< H:=by unfold H; positivity
 have hA:A≤ H:=by unfold H; linarith [le_abs_self A,abs_nonneg B,abs_nonneg L]
 have hB:B≤ H:=by unfold H; linarith [le_abs_self B,abs_nonneg A,abs_nonneg L]
 have hL:L≤ H:=by unfold H; linarith [le_abs_self L,abs_nonneg A,abs_nonneg B]
 refine ⟨H,hH,?_⟩
 intro S u h
 have hc (z) (hz:z∈ S):CampAt Ω z r u β K:=by
   obtain ⟨h1,h2,h3⟩:=(h z hz).1
   exact ⟨h1,h2.mono_measure (Measure.restrict_mono (cyl_mono hr hrR) le_rfl),
     fun ρ hρ hρ'=>h3 ρ hρ (hρ'.trans hrR)⟩
 have ht (z) (hz:z∈ S):=(hc z hz).limits C hΩ.1 hβ hK hr hr'
 have hm (z) (hz:z∈ S) : |precise Ω u z| ≤ A:=by
   have hi:=(cylSq_mono hr hrR (h z hz).1.2.1).trans (h z hz).2
   have hmean:=(hc z hz).mean_bound C hΩ.1 hr hr' hi
   exact sub_le_iff_le_add.mp ((le_abs_self _).trans
     ((abs_abs_sub_abs_le _ _).trans ((ht z hz).2 r hr le_rfl))) |>.trans (add_le_add le_rfl hmean)
 refine ⟨?_,fun z hz=>(hm z hz).trans hA,fun z hz=>(ht z hz).1⟩
 intro z hz w hw
 have hp:=pdist_nonneg z w
 rcases le_total (2*pdist z w) r with hnear|hfar
 · refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hp _))
   rcases le_total z.2 w.2 with hzw|hwz
   · exact (hc z hz).near C hΩ.1 hβ hK hr hr' (hc w hw) hzw hnear
   · rw [abs_sub_comm,pdist_comm]
     rw [pdist_comm] at hnear
     exact (hc w hw).near C hΩ.1 hβ hK hr hr' (hc z hz) hwz hnear
 refine (abs_sub _ _).trans ((add_le_add (hm z hz) (hm w hw)).trans ?_)
 rw [← two_mul]
 have hle:2*A≤ H*(r/2)^β:=(div_le_iff₀ (by positivity:0<(r/2)^β)).mp hL
 exact hle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
   (by linarith:r/2≤ pdist z w) hβ.le) hH.le)
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem shift_preserving (y:E (N+1)×ℝ) :
   MeasurePreserving (fun x=>x+y) volume volume :=
 (measurePreserving_add_right volume y.1).prod (measurePreserving_add_right volume y.2)
theorem l2_translate_continuous (hu:MemLp u 2 volume) :
   Continuous (fun y=>∫ x,(u (x+y)-u x)^2):=by
 let T (y:E (N+1)×ℝ):C(E (N+1)×ℝ,E (N+1)×ℝ):=⟨fun x=>x+y,by fun_prop⟩
 have ht:Continuous T:=by
   apply ContinuousMap.continuous_of_continuous_uncurry
   exact continuous_snd.add continuous_fst
 have hmp (y):MeasurePreserving (T y) volume volume:=shift_preserving y
 let f:=hu.toLp u
 have hf:Continuous (fun _:E (N+1)×ℝ=>f):=continuous_const
 have hc:=hf.compMeasurePreservingLp ht hmp (by norm_num)
 have he (y):Lp.compMeasurePreserving (T y) (hmp y) f =
     (hu.comp_measurePreserving (hmp y)).toLp (u∘T y):=by
   apply Lp.ext
   refine (Lp.coeFn_compMeasurePreserving f (hmp y)).trans (EventuallyEq.trans ?_
     (hu.comp_measurePreserving (hmp y)).coeFn_toLp.symm)
   exact (hmp y).quasiMeasurePreserving.ae hu.coeFn_toLp
 refine (((hc.sub continuous_const).norm.pow 2) :
   Continuous (fun y=>‖Lp.compMeasurePreserving (T y) (hmp y) f-f‖^2)).congr ?_
 intro y
 dsimp only [Pi.pow_apply,Pi.sub_apply]
 rw [he]
 rw [← MemLp.toLp_sub,norm_sq_toLp]
 rfl
def trSq (u:E (N+1)×ℝ→ℝ) (p:(E (N+1)×ℝ)×(E (N+1)×ℝ)) :=
 (u (p.1+p.2)-u p.1)^2
theorem integrable_trSq (hm:Measurable u) (hu:MemLp u 2 volume) (hb:Bornology.IsBounded S) :
   Integrable (trSq u) (volume.prod (volume.restrict S)):=by
 have hs:Measurable (trSq u):=by unfold trSq; fun_prop
 rw [integrable_prod_iff' hs.aestronglyMeasurable]
 constructor
 · exact Eventually.of_forall fun y =>
     ((hu.comp_measurePreserving (shift_preserving y)).sub hu).integrable_sq
 · simp only [trSq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
   exact continuous_int hb (l2_translate_continuous hu)
def averagedSq (S:Set (E (N+1)×ℝ)) (u:E (N+1)×ℝ→ℝ) (x:E (N+1)×ℝ) :=
 (∫ y in S,(u (x+y)-u x)^2)/volume.real S
theorem averagedSq_integrable (hm:Measurable u) (hu:MemLp u 2 volume)
   (hb:Bornology.IsBounded S):Integrable (averagedSq S u) volume :=
 (integrable_trSq hm hu hb).integral_prod_left.div_const _
theorem averagedSq_integral (hm:Measurable u) (hu:MemLp u 2 volume)
   (hb:Bornology.IsBounded S) :
   (∫ x,averagedSq S u x)=(∫ y in S,∫ x,(u (x+y)-u x)^2)/volume.real S:=by
 unfold averagedSq
 rw [integral_div]
 exact congrArg (fun a=>a/volume.real S) (integral_integral_swap (integrable_trSq hm hu hb))
def seed (N:ℕ) (r:ℝ):=cyl (univ:Set (E (N+1))) 0 r
theorem seed_bound (hr:0< r) (hr':r≤1) {y:E (N+1)×ℝ}
   (hy:y∈ seed N r):dist y 0< r:=by
 rcases hy with ⟨⟨_,hspace⟩,ha,hb⟩
 rw [Prod.dist_eq,max_lt_iff]
 refine ⟨hspace,?_⟩
 change (0:ℝ)-r^2< y.2 at ha
 change y.2<0 at hb
 change dist y.2 (0:ℝ)< r
 rw [Real.dist_eq,sub_zero,abs_of_neg hb]
 nlinarith
theorem seed_pos (N:ℕ) (hr:0< r):0< volume.real (seed N r) :=
 cyl_pos isOpen_univ (by simp) hr
theorem seed_bounded (N:ℕ) (r:ℝ):Bornology.IsBounded (seed N r) :=
 cyl_bounded _ _ _
theorem seed_image (z:E (N+1)×ℝ) (r:ℝ) :
   (fun p=>p+z) '' seed N r=cyl univ z r:=by
 ext p
 have h:p∈(fun q=>q+z) '' seed N r↔ p-z∈ seed N r:=by
   constructor
   · rintro ⟨q,hq,rfl⟩
     simpa
   · exact fun hp=>⟨p-z,hp,sub_add_cancel _ _⟩
 rw [h]
 simp only [seed,cyl,univ_inter,mem_prod,mem_ball,mem_Ioo,Prod.fst_sub,Prod.snd_sub,
   Prod.fst_zero,Prod.snd_zero,sub_zero,dist_eq_norm]
 constructor
 · rintro ⟨hx,h₁,h₂⟩
   exact ⟨hx,by linarith,by linarith⟩
 · rintro ⟨hx,h₁,h₂⟩
   exact ⟨hx,by linarith,by linarith⟩
theorem seed_volume (z:E (N+1)×ℝ) (hr:0< r) :
   volume.real (seed N r)=volume.real (cyl univ z r):=by
 unfold seed
 rw [volume_cyl,volume_cyl,patch,patch,univ_inter,univ_inter,volume_ball_eq _ hr,volume_ball_eq _ hr]
theorem averagedSq_zero (hm:Measurable u) (hu:MemLp u 2 volume) :
   Tendsto (fun j:ℕ=>∫ x,averagedSq (seed N ((1/2:ℝ)^j)) u x) atTop (𝓝 0):=by
 let G:=fun y=>∫ x,(u (x+y)-u x)^2
 have hG:Continuous G:=l2_translate_continuous hu
 have h0:G 0=0:=by simp [G]
 rw [Metric.tendsto_nhds]
 intro ε hε
 obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp
   ((hG.tendsto 0).eventually (gt_mem_nhds (show G 0<ε/2 by rw [h0]; positivity)))
 filter_upwards [half_pow_tendsto.eventually (gt_mem_nhds hδ)] with j hj
 let r:=(1/2:ℝ)^j
 have hr:0< r:=by unfold r; positivity
 have hr':r≤1:=pow_le_one₀ (by norm_num) (by norm_num)
 rw [Real.dist_eq,sub_zero,averagedSq_integral hm hu (seed_bounded _ _)]
 have hp:=seed_pos N hr
 rw [abs_of_nonneg (div_nonneg (integral_nonneg (fun _ =>
   integral_nonneg (fun _=>sq_nonneg _))) hp.le)]
 refine lt_of_le_of_lt ?_ (half_lt_self hε)
 rw [div_le_iff₀ hp,mul_comm (ε/2),← smul_eq_mul (volume.real (seed N r)),← setIntegral_const]
 refine setIntegral_mono_on (continuous_int (seed_bounded N r) hG)
   (integrableOn_const (seed_bounded _ _).measure_lt_top.ne)
   (cyl_open isOpen_univ _ _).measurableSet ?_
 intro y hy
 exact le_of_lt (hδ' (mem_ball.mpr ((seed_bound hr hr' hy).trans hj)))
theorem averagedSq_subseq (hm:Measurable u) (hu:MemLp u 2 volume) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ x ∂volume,Tendsto
     (fun j=>averagedSq (seed N ((1/2:ℝ)^(σ j))) u x) atTop (𝓝 0):=by
 refine exists_ae_zero_of_nonneg (f:=fun j=>averagedSq (seed N ((1/2:ℝ)^j)) u)
   (fun j=>averagedSq_integrable hm hu (seed_bounded _ _)) ?_ (averagedSq_zero hm hu)
 exact fun _ _=>div_nonneg (integral_nonneg fun _=>sq_nonneg _) measureReal_nonneg
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem full_mean_bound (hu:MemLp u 2 volume) (hr:0< r) (z:E (N+1)×ℝ) :
   (cylMean univ z r u-u z)^2≤ averagedSq (seed N r) u z:=by
 have hi:MemLp (fun y=>u (y+z)) 2 (volume.restrict (seed N r)) :=
   (hu.comp_measurePreserving (shift_preserving z)).mono_measure Measure.restrict_le_self
 have hs:=(seed_bounded N r).measure_lt_top (μ:=volume)
 have hp:=seed_pos N hr
 have:IsFiniteMeasure (volume.restrict (seed N r)):=isFiniteMeasure_restrict.mpr hs.ne
 have hc:MemLp (fun _=>u z) 2 (volume.restrict (seed N r)):=memLp_const _
 have h1:=hi.integrable (by norm_num)
 have h2:=hc.integrable (by norm_num)
 have h:=sq_integral_le hs hp (h1.sub h2) (hi.sub hc).integrable_sq
 simp only [Pi.sub_apply] at h
 rw [integral_sub h1 h2,setIntegral_const,smul_eq_mul,
   ← (shift_preserving z).setIntegral_image_emb (MeasurableEquiv.addRight z).measurableEmbedding u,
   seed_image] at h
 unfold cylMean averagedSq
 rw [← seed_volume z hr]
 simp_rw [add_comm z]
 field_simp
 exact h
theorem full_mean_subseq (hm:Measurable u) (hu:MemLp u 2 volume) :
   ∃ σ:ℕ→ℕ,StrictMono σ∧∀ᵐ z ∂volume,Tendsto
     (fun j=>cylMean univ z ((1/2:ℝ)^(σ j)) u) atTop (𝓝 (u z)):=by
 obtain ⟨σ,hσ,h⟩:=averagedSq_subseq hm hu
 refine ⟨σ,hσ,?_⟩
 filter_upwards [h] with z hz
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have ht:=hz.sqrt
 rw [Real.sqrt_zero] at ht
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
   (fun _=>norm_nonneg _) ?_
 intro j
 dsimp only
 rw [Real.norm_eq_abs]
 apply Real.le_sqrt_of_sq_le
 rw [sq_abs]
 exact full_mean_bound hu (by positivity) z
theorem precise_ae_of_limits (hΩ:IsOpen Ω) (hI:MeasurableSet I)
   (hS:MeasurableSet S) (hu:MemLp u 2 (volume.restrict (Ω ×ˢ I)))
   (hR:0< R) (hsub:∀ z∈ S,tWindow z R⊆ I)
   (ht:∀ z∈ S,Tendsto (fun j:ℕ=>cylMean Ω z ((1/2:ℝ)^j) u)
     atTop (𝓝 (precise Ω u z))) :
   precise Ω u =ᵐ[volume.restrict (S∩(Ω ×ˢ I))] u:=by
 let W:=Ω ×ˢ I
 have ho:=hΩ.measurableSet.prod hI
 have hi:=(memLp_indicator_iff_restrict ho).mpr hu
 let g:=hi.1.aemeasurable.mk (W.indicator u)
 have hg:W.indicator u =ᵐ[volume] g:=hi.1.aemeasurable.ae_eq_mk
 have hg':MemLp g 2 volume:=hi.ae_eq hg
 have hgu:g =ᵐ[volume.restrict W] u:=by
   filter_upwards [ae_mono Measure.restrict_le_self hg,ae_restrict_mem ho] with z hz hz'
   exact hz.symm.trans (indicator_of_mem hz' u)
 obtain ⟨σ,hσ,h⟩:=full_mean_subseq hi.1.aemeasurable.measurable_mk hg'
 have hW:volume.restrict (S∩W)≤ volume.restrict W:=Measure.restrict_mono inter_subset_right le_rfl
 filter_upwards [ae_mono (hW.trans Measure.restrict_le_self) h,
   ae_mono hW hgu,ae_restrict_mem (hS.inter ho)] with z hz hg₀ hz'
 refine (tendsto_nhds_unique ((ht z hz'.1).comp hσ.tendsto_atTop)
   (hz.congr' ?_)).trans hg₀
 obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz'.2.1)
 filter_upwards [(half_pow_tendsto.comp hσ.tendsto_atTop).eventually
   (gt_mem_nhds (lt_min hR hδ))] with j hj
 let r:=(1/2:ℝ)^(σ j)
 have hr:0< r:=by unfold r; positivity
 have hle:r< min R δ:=hj
 have ht':tWindow z r⊆ I :=
   (timeWindow_mono hr (lt_min_iff.mp hle).1.le).trans (hsub z hz'.1)
 have hsub':cyl Ω z r⊆ W:=Set.prod_mono inter_subset_left ht'
 have he:cyl (univ:Set (E (N+1))) z r=cyl Ω z r:=by
   have hb:=(ball_subset_ball (lt_min_iff.mp hle).2.le).trans hball
   unfold cyl
   rw [univ_inter,inter_eq_self_of_subset_right hb]
 change cylMean univ z r g=cylMean Ω z r u
 unfold cylMean
 rw [he,integral_congr_ae (ae_mono (Measure.restrict_mono hsub' le_rfl) hgu)]
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
theorem cyl_subset_prod (Ω:Set (E (N+1))) (hr:0< r) (hr':r≤ R)
   (h:tWindow z R⊆ I):cyl Ω z r⊆Ω ×ˢ I :=
 Set.prod_mono inter_subset_left ((timeWindow_mono hr hr').trans h)
theorem campanato_holder_uniform (hΩ:IsBoundedLipschitzDomain Ω)
   (hβ:0<β) (hK:0≤ K) (hR:0< R) (F:ℝ) :
   ∃ H:ℝ,0< H∧∀ {S:Set (E (N+1)×ℝ)},MeasurableSet S →
     ∀ {I:Set ℝ},MeasurableSet I →
     ∀ {u:E (N+1)×ℝ→ℝ},MemLp u 2 (volume.restrict (Ω ×ˢ I)) →
     (∫ p in Ω ×ˢ I,u p^2)≤ F →
     (∀ z∈ S,z.1∈ closure Ω∧tWindow z R⊆ I) →
     (∀ z∈ S,∀ r:ℝ,0< r→ r≤ R→ campE Ω z r u≤ K*r^((N+1:ℝ)+2+2*β)) →
     ParHold S (precise Ω u) β H∧(∀ z∈ S, |precise Ω u z| ≤ H) ∧
     precise Ω u =ᵐ[volume.restrict (S∩(Ω ×ˢ I))] u:=by
 obtain ⟨H,hH,h⟩:=holder_of_camp hΩ hβ hK hR F
 refine ⟨H,hH,?_⟩
 intro S hS I hI u hu hF hz he
 have hsub z hzs:=cyl_subset_prod Ω hR le_rfl (hz z hzs).2
 obtain ⟨hh,hb,ht⟩:=h S u (fun z hzs=>⟨⟨(hz z hzs).1,
   hu.mono_measure (Measure.restrict_mono (hsub z hzs) le_rfl),he z hzs⟩,
   (mono_sq_set (hsub z hzs) hu).trans hF⟩)
 exact ⟨hh,hb,precise_ae_of_limits hΩ.1 hI hS hu hR (fun z hzs=>(hz z hzs).2) ht⟩
theorem campanato_holder (hΩ:IsBoundedLipschitzDomain Ω):CampanatoCriterion Ω:=by
 intro S hS I hI u hu β K R hβ hK hR hz he
 obtain ⟨H,hH,h⟩:=campanato_holder_uniform hΩ hβ hK hR (∫ p in Ω ×ˢ I,u p^2)
 obtain ⟨hh,_,hae⟩:=h hS hI hu le_rfl hz he
 exact ⟨⟨H,hH,hh⟩,hae⟩
end Sobolev
end
section
namespace Sobolev
variable {N:ℕ} {Ω:Set (E (N+1))}
variable {z w:E (N+1)×ℝ} {I:Set ℝ} {S:Set (E (N+1)×ℝ)}
 {u:E (N+1)×ℝ→ℝ} {β K R r d:ℝ}
variable {T τ F Λ:ℝ}
def slab (Ω:Set (E (N+1))) (τ T:ℝ):=closure Ω ×ˢ Icc τ T
theorem campE_le_cylSq (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hR:0< R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R))) :
   campE Ω z R u≤ cylSq Ω z R u:=by
 simpa only [sub_zero] using! variance_min (cyl_bounded _ _ _).measure_lt_top (cyl_pos hΩ hz hR) hu 0
end Sobolev
end
section
namespace Parabolic
section BackwardQuotients
def bStep (n:ℕ):ℝ:=1/((n:ℝ)+1)
def bDiff (f:ℝ→ℝ) (n:ℕ) (t:ℝ):=(f t-f (t-bStep n))/bStep n
lemma bStep_pos (n:ℕ):0< bStep n:=by unfold bStep; positivity
lemma bStep_zero:Tendsto bStep atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
lemma bDiff_tendsto {f:ℝ→ℝ} {d t:ℝ} (hf:HasDerivAt f d t) :
   Tendsto (fun n=>bDiff f n t) atTop (𝓝 d):=by
 have hh:Tendsto (fun n => -bStep n) atTop (𝓝[≠] (0:ℝ)):=by
   apply tendsto_nhdsWithin_iff.mpr
   exact ⟨by simpa using bStep_zero.neg,Eventually.of_forall
     fun n=>neg_ne_zero.mpr (bStep_pos n).ne'⟩
 apply (hf.tendsto_slope_zero.comp hh).congr
 intro n
 simp [bDiff,div_eq_mul_inv,sub_eq_add_neg]
 ring
lemma bDiff_continuous {f:ℝ→ℝ} (hf:Continuous f) (n:ℕ) :
   Continuous (bDiff f n):=(hf.sub (hf.comp (continuous_id.sub continuous_const))).div_const _
lemma bDiff_integral {f:ℝ→ℝ} {a b:ℝ} (hf:Continuous f) (hab:a≤ b) :
   Tendsto (fun n=>∫ t in Ioo a b,bDiff f n t) atTop (𝓝 (f b-f a)):=by
 let g:=fun t=>∫ x in (0:ℝ)..t,f x
 have d (t:ℝ):HasDerivAt g (f t) t :=
   intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
     (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
 apply ((bDiff_tendsto (d b)).sub (bDiff_tendsto (d a))).congr
 intro n
 have hc:Continuous (fun t=>f (t-bStep n)):=hf.comp (continuous_id.sub continuous_const)
 simp only [bDiff]
 rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
   intervalIntegral.integral_div,intervalIntegral.integral_sub (hf.intervalIntegrable a b)
     (hc.intervalIntegrable a b),
   intervalIntegral.integral_comp_sub_right,
   ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 b)
     (hf.intervalIntegrable 0 a),
   ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (b-bStep n))
     (hf.intervalIntegrable 0 (a-bStep n))]
 unfold g
 ring
lemma integral_reverse_fatou_bound {α:Type*} [MeasurableSpace α] {μ:Measure α}
   {d W:α→ℝ} {f:ℕ→α→ℝ} {r:ℝ}
   (hd:Integrable d μ) (hw:Integrable W μ) (hf:∀ n,Integrable (f n) μ)
   (hl:Tendsto (fun n=>∫ t,f n t ∂μ) atTop (𝓝 r))
   (h:∀ᵐ t ∂μ,(∀ n,f n t≤ W t) ∧
     ∃ g:ℕ→ℝ,Tendsto g atTop (𝓝 (d t))∧∀ᶠ n in atTop,f n t≤ g n) :
   r≤∫ t,d t ∂μ:=by
 let F:=fun n t=>max (f n t) (d t)
 have hF (n):Integrable (F n) μ:=(hf n).sup hd
 have ht:Tendsto (fun n=>∫ t,F n t ∂μ) atTop (𝓝 (∫ t,d t ∂μ)):=by
   apply tendsto_integral_of_dominated_convergence (fun t=>‖W t‖ + ‖d t‖)
     (fun n=>(hF n).aestronglyMeasurable) (hw.norm.add hd.norm)
   · intro n
     filter_upwards [h] with t h
     simp only [Real.norm_eq_abs,F,abs_le]
     exact ⟨(by linarith [neg_abs_le (d t),abs_nonneg (W t)] :
       -(|W t| + |d t|)≤ d t).trans (le_max_right _ _),
       max_le ((h.1 n).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
         ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
   · filter_upwards [h] with t h'
     obtain ⟨g,hg,hfg⟩:=h'.2
     have lim:Tendsto (fun n=>max (g n) (d t)) atTop (𝓝 (d t)):=by
       simpa only [max_self] using hg.max (tendsto_const_nhds (x:=d t))
     exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
       (Eventually.of_forall fun n=>le_max_right _ _)
       (hfg.mono fun n hn=>max_le_max hn le_rfl)
 exact le_of_tendsto_of_tendsto hl ht (Eventually.of_forall fun n =>
   integral_mono (hf n) (hF n) (fun _=>le_max_left _ _))
theorem integral_tangent_le {f d W:ℝ→ℝ} {a b T:ℝ}
   (hf:ContinuousOn f (Icc 0 T)) (hd:Integrable d (timeμ T))
   (hw:Integrable W (timeμ T)) (hw₀:∀ t,0≤ W t)
   (h:∀ᵐ t ∂timeμ T,∃ g:ℝ→ℝ,HasDerivAt g (d t) t ∧
     ∀ s∈ Icc 0 t,f t-f s≤ g t-g s∧g t-g s≤(t-s)*W t)
   (ha:0≤ a) (hab:a≤ b) (hb:b≤ T) :
   f b-f a≤∫ t in Ioo a b,d t:=by
 have hT:=ha.trans (hab.trans hb)
 let e:=fun t=>f (max 0 (min t T))
 have hc:Continuous e:=hf.comp_continuous
   (continuous_const.max (continuous_id.min continuous_const))
   (fun _=>⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩)
 have he (t:ℝ) (ht:t∈ Icc 0 T):e t=f t:=by
   simp only [e,min_eq_left ht.2,max_eq_right ht.1]
 rw [← he a ⟨ha,hab.trans hb⟩, ← he b ⟨ha.trans hab,hb⟩]
 have hm:(volume.restrict (Ioo a b):Measure ℝ)≤ timeμ T :=
   Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
 apply integral_reverse_fatou_bound (hd.mono_measure hm) (hw.mono_measure hm)
   (fun n=>(bDiff_continuous hc n).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
   (bDiff_integral hc hab)
 filter_upwards [h.filter_mono (ae_mono hm),ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=a) (b:=b))] with t ht ht'
 have ht₀:=ha.trans_lt ht'.1
 have htT:=ht'.2.le.trans hb
 obtain ⟨g,hg,hl⟩:=ht
 have he' (n):e (t-bStep n)=f (max 0 (t-bStep n)):=by
   exact congrArg (fun r=>f (max 0 r))
     (min_eq_left ((sub_le_self _ (bStep_pos n).le).trans htT))
 constructor
 · intro n
   rw [bDiff,div_le_iff₀ (bStep_pos n),he t ⟨ht₀.le,htT⟩,he']
   have hs:max 0 (t-bStep n)∈ Icc 0 t:=⟨le_max_left _ _,
     max_le ht₀.le (sub_le_self _ (bStep_pos n).le)⟩
   exact (hl _ hs).1.trans ((hl _ hs).2.trans (by
     rw [mul_comm (W t)]
     exact mul_le_mul_of_nonneg_right (by linarith [le_max_right (0:ℝ) (t-bStep n)]) (hw₀ t)))
 refine ⟨fun n=>bDiff g n t,bDiff_tendsto hg,?_⟩
 filter_upwards [bStep_zero.eventually (gt_mem_nhds ht₀)] with n hn
 have hs:0≤ t-bStep n:=sub_nonneg.mpr hn.le
 rw [bDiff,bDiff,he t ⟨ht₀.le,htT⟩,he',max_eq_right hs]
 exact div_le_div_of_nonneg_right (hl _ ⟨hs,sub_le_self _ (bStep_pos n).le⟩).1
   (bStep_pos n).le
end BackwardQuotients
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {T a b s t:ℝ}
lemma timeSet_mono (ha:0≤ a) (hb:b≤ T) :
   (volume.restrict (Ioo a b):Measure ℝ)≤ timeμ T :=
 Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
lemma timeIntegral_diff {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   {f:ℝ→ A} (hf:Integrable f (timeμ T))
   (ha:0≤ a) (hab:a≤ b) (hb:b≤ T) :
   (∫ s in (0:ℝ)..b,f s)-(∫ s in (0:ℝ)..a,f s)=∫ s in Ioo a b,f s:=by
 rw [intervalIntegral.integral_interval_sub_left
   ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ha.trans hab)).mpr
     (hf.mono_measure (timeMeasure_le hb)))
   ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
     (hf.mono_measure (timeMeasure_le (hab.trans hb)))),
   intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
lemma timeIntegral_ac {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   {f:ℝ→ A} (hf:Integrable f (timeμ T)) (hT:0≤ T) :
   ContinuousOn (fun t=>∫ s in (0:ℝ)..t,f s) (Icc 0 T) :=
 (ac_primitive ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hf)).continuousOn.mono
   Icc_subset_uIcc
lemma integral_flux_young {F:ℝ→ Y} (hF:MemLp F 2 (timeμ T))
   (hs:0≤ s) (hst:s≤ t) (ht:t≤ T) (y:Y) :
   -2 * ⟪(∫ r in (0:ℝ)..t,F r)-(∫ r in (0:ℝ)..s,F r),y⟫ -
     ((∫ r in (0:ℝ)..t,‖F r‖ ^ 2) - ∫ r in (0:ℝ)..s,‖F r‖ ^ 2)≤(t-s)*‖y‖ ^ 2:=by
 have hm:=timeSet_mono hs ht
 have hF₁:=hF.integrable (by norm_num:1≤(2:ℝ≥0∞))
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr (hF₁.mono_measure hm)
 have h₁:IntegrableOn (fun r=>⟪F r,y⟫) (Ioo s t) :=
   (l2_inner_integrable hF (memLp_const y)).mono_measure hm
 have h₂:=time_norm_sq_integrable hF
 have h₃:(∫ r in Ioo s t, -2 * ⟪F r,y⟫ - ‖F r‖ ^ 2)≤∫ _ in Ioo s t,‖y‖ ^ 2:=by
   refine integral_mono ((h₁.const_mul (-2)).sub (h₂.mono_measure hm)) (integrable_const _) ?_
   intro r
   have h:=sq_nonneg ‖F r+y‖
   rw [norm_add_sq_real] at h
   change -2 * ⟪F r,y⟫ - ‖F r‖ ^ 2≤‖y‖ ^ 2
   linarith
 rw [integral_sub (h₁.const_mul (-2)) (h₂.mono_measure hm),integral_const_mul,
   ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
   ← interval_inner_left hi,setIntegral_const,Real.volume_real_Ioo_of_le hst,
   smul_eq_mul] at h₃
 rw [timeIntegral_diff h₂ hs hst ht,timeIntegral_diff hF₁ hs hst ht,
   ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst]
 exact h₃
theorem convex_chain_ineq {F Z:ℝ→ Y} {B:ℝ→ℝ}
   (hF:MemLp F 2 (timeμ T)) (hZ:MemLp Z 2 (timeμ T))
   (hB:ContinuousOn B (Icc 0 T))
   (h:∀ᵐ t ∂timeμ T,∀ s∈ Icc 0 t,B t-B s ≤
     -⟪(∫ r in (0:ℝ)..t,F r)-(∫ r in (0:ℝ)..s,F r),Z t⟫)
   (ha:0≤ a) (hab:a≤ b) (hb:b≤ T) :
   B b+(∫ t in Ioo a b, ⟪F t,Z t⟫)≤ B a:=by
 have hT:=ha.trans (hab.trans hb)
 let P:=fun t=>∫ r in (0:ℝ)..t,F r
 let J:=fun t=>∫ r in (0:ℝ)..t,‖F r‖ ^ 2
 have hP:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
   (hF.integrable (by norm_num:1≤(2:ℝ≥0∞)))
 have hJ:=time_norm_sq_integrable hF
 have hI:=l2_inner_integrable hF hZ
 have hc:ContinuousOn (fun t=>2*B t-J t) (Icc 0 T) :=
   (continuousOn_const.mul hB).sub (timeIntegral_ac hJ hT)
 have hd:Integrable (fun t => -2 * ⟪F t,Z t⟫ - ‖F t‖ ^ 2) (timeμ T) :=
   (hI.const_mul (-2)).sub hJ
 have hh:∀ᵐ t ∂timeμ T,
     ∃ g:ℝ→ℝ,HasDerivAt g (-2 * ⟪F t,Z t⟫ - ‖F t‖ ^ 2) t∧∀ s∈ Icc 0 t,
       (2*B t-J t)-(2*B s-J s)≤ g t-g s ∧
       g t-g s≤(t-s)*‖Z t‖ ^ 2:=by
   filter_upwards [h,ae_time_primitive hP,
     ae_time_primitive ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hJ),
     ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T))]
     with t ht hdP hdJ ht'
   refine ⟨fun r => -2 * ⟪P r,Z t⟫ - J r,?_,?_⟩
   · have hu:HasDerivAt (fun r=>⟪P r,Z t⟫) ⟪F t,Z t⟫ t:=by
       simpa only [inner_zero_right,zero_add] using hdP.inner ℝ (hasDerivAt_const t (Z t))
     exact (hu.const_mul _).sub hdJ
   intro s hs
   have h₁:B t-B s ≤ -⟪P t-P s,Z t⟫ := ht s hs
   have h₂ : -2 * ⟪P t-P s,Z t⟫ - (J t-J s)≤(t-s)*‖Z t‖ ^ 2 :=
     integral_flux_young hF hs.1 hs.2 ht'.2.le (Z t)
   rw [inner_sub_left] at h₁ h₂
   constructor <;> linarith
 have he:=integral_tangent_le hc hd (time_norm_sq_integrable hZ) (fun _=>sq_nonneg _)
   hh ha hab hb
 have hm:=timeSet_mono ha hb
 rw [integral_sub ((hI.mono_measure hm).const_mul (-2)) (hJ.mono_measure hm),
   integral_const_mul, ← timeIntegral_diff hJ ha hab hb] at he
 unfold J at he
 linarith
namespace EnergyGraph.Evolution
variable {G:EnergyGraph V H Y} {x:H} {v:ℝ→ V} {F:ℝ→ Y} {U:ℝ→ H}
   (h:G.Evolution T x v F)
include h
lemma trace_weak (hU:ContinuousOn U (Icc 0 T))
   (hae:U =ᵐ[timeμ T] (fun t=>G.j (v t))) (ht:t∈ Icc 0 T) :
   (G.j†) (U t)=(G.j†) x-(G.k†) (∫ r in (0:ℝ)..t,F r):=by
 have e:(fun t=>(G.j†) (U t)) =ᵐ[volume.restrict (Icc 0 T)]
     (fun t=>(G.j†) x-(G.k†) (∫ r in (0:ℝ)..t,F r)):=by
   rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
   filter_upwards [hae,h.weak] with t ht ht'
   exact (congrArg (G.j†) ht).trans ht'.symm
 exact Measure.eqOn_Icc_of_ae_eq volume h.pos.ne e
   ((G.j†).continuous.comp_continuousOn hU)
   (continuousOn_const.sub ((G.k†).continuous.comp_continuousOn
     (timeIntegral_ac (h.flux.integrable (by norm_num)) h.pos.le))) ht
lemma trace_increment (hU:ContinuousOn U (Icc 0 T))
   (hae:U =ᵐ[timeμ T] (fun t=>G.j (v t))) (hs:s∈ Icc 0 T)
   (ht:t∈ Icc 0 T) (z:V) :
   ⟪U t-U s,G.j z⟫ =
     -⟪(∫ r in (0:ℝ)..t,F r)-(∫ r in (0:ℝ)..s,F r),G.k z⟫ := by
 rw [← adjoint_inner_left,map_sub,h.trace_weak hU hae ht,h.trace_weak hU hae hs,
   sub_sub_sub_cancel_left,inner_sub_left,adjoint_inner_left,adjoint_inner_left,
   inner_sub_left,neg_sub]
theorem chain_le {Z:ℝ→ Y} {B:ℝ→ℝ}
   (hU:ContinuousOn U (Icc 0 T)) (hae:U =ᵐ[timeμ T] (fun t=>G.j (v t)))
   (hZ:MemLp Z 2 (timeμ T)) (hB:ContinuousOn B (Icc 0 T))
   (htan:∀ᵐ t ∂timeμ T,∃ z:V,G.k z=Z t ∧
     ∀ s∈ Icc 0 T,B t-B s≤⟪U t-U s,G.j z⟫)
   (ha:0≤ a) (hab:a≤ b) (hb:b≤ T) :
   B b+(∫ t in Ioo a b, ⟪F t,Z t⟫)≤ B a:=by
 apply convex_chain_ineq h.flux hZ hB _ ha hab hb
 filter_upwards [htan,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=(0:ℝ)) (b:=T))] with t ht ht'
 obtain ⟨z,hz,hzt⟩:=ht
 intro s hs
 have hs':s∈ Icc 0 T:=⟨hs.1,hs.2.trans ht'.2.le⟩
 rw [← hz,← h.trace_increment hU hae hs' (Ioo_subset_Icc_self ht') z]
 exact hzt s hs'
end EnergyGraph.Evolution
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {f f':E (N+1)→ℝ} {d d':E (N+1)→ Fin (N+1)→ℝ}
   {l r:ℝ}
lemma spatial_limit (hΩ:Bornology.IsBounded Ω)
   {F:ℕ→ E (N+1)→ℝ} {D:ℕ→ E (N+1)→ Fin (N+1)→ℝ}
   (h:∀ n,Sobolev.InGraph Ω (F n) (D n))
   (hf:MemLp f 2 (volume.restrict Ω)) (hd:∀ i,MemLp (fun x=>d x i) 2 (volume.restrict Ω))
   (hl:Tendsto (fun n=>∫ x in Ω,(F n x-f x)^2) atTop (𝓝 0))
   (hl':∀ i,Tendsto (fun n=>∫ x in Ω,(D n x i-d x i)^2) atTop (𝓝 0)) :
   Sobolev.InGraph Ω f d:=by
 have h₁:=(asL2_tendsto_iff F (fun n=>(h n).1) hf).mpr hl
 have h₂ (i:Fin (N+1)):=(asL2_tendsto_iff (fun n x=>D n x i)
   (fun n=>(h n).2.1 i) (hd i)).mpr (hl' i)
 have h₃:Tendsto
     (fun n=>WithLp.toLp 2 (fun i=>asL2 (volume.restrict Ω) (fun x=>D n x i))) atTop
     (𝓝 (WithLp.toLp 2 (fun i=>asL2 (volume.restrict Ω) (fun x=>d x i)))) :=
   ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h₂)
 have h₄:=((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₃)
 have hw:Tendsto (fun n=>stateData Ω (F n) (D n)) atTop (𝓝 (stateData Ω f d)) :=
   ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₁.prodMk_nhds h₄)
 have hs:stateData Ω f d∈ stateGraph hΩ :=
   (smoothStates hΩ).isClosed_topologicalClosure.mem_of_tendsto hw
     (Eventually.of_forall fun n=>state_of_inGraph hΩ (h n))
 obtain ⟨φ,hφ,hm⟩:=state_approx (hΩ:=hΩ) ⟨_,hs⟩
 refine ⟨hf,hd,φ,hφ,?_⟩
 exact jet_limit (F:=φ) (V:=fun n=>Sobolev.grad (φ n))
   (fun n=>contL2 hΩ (hφ n).continuous) (fun n=>grad_memL2 hΩ (hφ n))
   hf hd (((WithLp.continuous_snd 2 _ _).tendsto _).comp hm)
def posSlope (x:ℝ):ℝ:=if 0< x then 1 else 0
lemma posSlope_measurable:Measurable posSlope :=
 Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
lemma posSlope_bound (x:ℝ) : |posSlope x| ≤ 1:=by
 unfold posSlope
 split <;> simp
def posSmooth (n:ℕ) (x:ℝ):ℝ:=Real.smoothTransition (n*x)*x
lemma posSmooth_c1 (n:ℕ):ContDiff ℝ 1 (posSmooth n) :=
 (Sobolev.transition_smooth.comp (contDiff_const.mul contDiff_id)).mul contDiff_id
lemma posSmooth_deriv (n:ℕ) (t:ℝ) :
   deriv (posSmooth n) t=deriv Real.smoothTransition (n*t)*(n*t) +
     Real.smoothTransition (n*t):=by
 have hd:=((Sobolev.transition_smooth.differentiable one_ne_zero _).hasDerivAt.comp t
   ((hasDerivAt_id' t).const_mul (n:ℝ))).mul (hasDerivAt_id' t)
 simpa only [Function.comp_apply,one_mul,mul_one,mul_assoc] using! hd.deriv
lemma transition_d_left {t:ℝ} (h:t<0):deriv Real.smoothTransition t=0:=by
 have he:Real.smoothTransition =ᶠ[𝓝 t] (fun _=>0):=by
   filter_upwards [gt_mem_nhds h] with x hx
   exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
 rw [he.deriv_eq,deriv_const]
lemma transition_d_right {t:ℝ} (h:1< t):deriv Real.smoothTransition t=0:=by
 have he:Real.smoothTransition =ᶠ[𝓝 t] (fun _=>1):=by
   filter_upwards [lt_mem_nhds h] with x hx
   exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
 rw [he.deriv_eq,deriv_const]
lemma posSmooth_bound:∃ C:ℝ,1≤ C∧∀ n t, |deriv (posSmooth n) t| ≤ C:=by
 obtain ⟨A,hA,h⟩:=Sobolev.transition_bound
 refine ⟨A+1,by linarith,fun n t => ?_⟩
 rw [posSmooth_deriv]
 apply (abs_add_le _ _).trans
 apply add_le_add _ (by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
                        exact Real.smoothTransition.le_one _)
 generalize (n:ℝ)*t=r
 rcases lt_or_ge r 0 with hn|hn
 · rw [transition_d_left hn,zero_mul,abs_zero]
   exact hA.le
 rcases lt_or_ge 1 r with hp|hp
 · rw [transition_d_right hp,zero_mul,abs_zero]
   exact hA.le
 rw [abs_mul,abs_of_nonneg hn]
 exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (h r)
lemma posSmooth_limit (t:ℝ) :
   Tendsto (fun n=>posSmooth n t) atTop (𝓝 (max t 0)) ∧
   Tendsto (fun n=>deriv (posSmooth n) t) atTop (𝓝 (posSlope t)):=by
 suffices hh:∀ᶠ n in atTop,posSmooth n t=max t 0 ∧
     deriv (posSmooth n) t=posSlope t from
   ⟨tendsto_const_nhds.congr' (hh.mono fun _ h=>h.1.symm),
     tendsto_const_nhds.congr' (hh.mono fun _ h=>h.2.symm)⟩
 rcases lt_or_ge 0 t with ht|ht
 · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually
     (eventually_gt_atTop 1)] with n hn
   simp only [posSmooth_deriv,posSlope,if_pos ht,max_eq_left ht.le,
     transition_d_right hn,Real.smoothTransition.one_of_one_le hn.le,
     zero_mul,zero_add]
   simp only [posSmooth,Real.smoothTransition.one_of_one_le hn.le,one_mul,true_and]
 refine Eventually.of_forall fun n => ?_
 have hn:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht
 rw [posSmooth_deriv,posSlope,if_neg ht.not_gt,max_eq_right ht]
 unfold posSmooth
 rw [Real.smoothTransition.zero_of_nonpos hn,zero_mul,add_zero]
 rcases hn.eq_or_lt with h|h
 · simp [h]
 simp [transition_d_left h]
lemma spatial_positive (hΩ:Bornology.IsBounded Ω) (h:Sobolev.InGraph Ω f d) :
   Sobolev.InGraph Ω (fun x=>max (f x) 0) (fun x i=>posSlope (f x)*d x i):=by
 obtain ⟨C,hC,hder⟩:=posSmooth_bound
 have hp:AEStronglyMeasurable (fun x=>posSlope (f x)) (volume.restrict Ω) :=
   (posSlope_measurable.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable
 have hq (i):=Sobolev.mul_memLp_two hp (fun x=>posSlope_bound (f x)) (h.2.1 i)
 have he (n):=h.comp hΩ (posSmooth_c1 n) (hder n)
 have hv:MemLp (fun x=>max (f x) 0) 2 (volume.restrict Ω):=h.1.sup MemLp.zero
 apply spatial_limit hΩ he hv hq
 · have hz:(∫ _ in Ω,(0:ℝ))=0:=by simp
   rw [← congrArg nhds hz]
   apply tendsto_integral_of_dominated_convergence (f:=fun _=>(0:ℝ))
     (F:=fun n x=>(posSmooth n (f x)-max (f x) 0)^2) (fun x=>4*(f x)^2)
     (fun n=>((he n).1.sub hv).integrable_sq.1) (h.1.integrable_sq.const_mul _)
   · intro n
     refine Eventually.of_forall fun x => ?_
     rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),show (4:ℝ)=2^2 by norm_num,
       ← mul_pow]
     apply sq_le_sq.mpr
     rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),two_mul]
     refine (abs_sub _ _).trans (add_le_add ?_ ?_)
     · rw [posSmooth,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
       exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
     · rw [abs_of_nonneg (le_max_right _ _)]
       exact max_le (le_abs_self _) (abs_nonneg _)
   exact Eventually.of_forall fun x=>by
     simpa using (((posSmooth_limit (f x)).1.sub_const (max (f x) 0)).pow 2)
 intro i
 refine Sobolev.mul_sq_limit hp (fun n =>
   ((posSmooth_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable h.1.1)
   (fun x=>(posSlope_bound (f x)).trans hC) (fun n x=>hder n (f x))
   (Eventually.of_forall fun x=>(posSmooth_limit (f x)).2) (h.2.1 i)
   (fun _=>h.2.1 i) ?_
 simp
lemma spatial_excess (hΩ:Bornology.IsBounded Ω) (h:Sobolev.InGraph Ω f d) (s k:ℝ) :
   Sobolev.InGraph Ω (fun x=>max (s*f x-k) 0)
     (fun x i=>posSlope (s*f x-k)*(s*d x i)):=by
 have he (t:ℝ):deriv (fun r=>s*r-k) t=s:=by simp
 apply spatial_positive hΩ
 simpa only [he] using h.comp hΩ (η:=fun r=>s*r-k)
   ((contDiff_const.mul contDiff_id).sub contDiff_const) (A := |s|) (fun t=>by rw [he])
end Parabolic
end
section
namespace Parabolic
section PositivePart
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
lemma pos_tangent_real (x y:ℝ) :
   (max x 0)^2-(max y 0)^2≤2*((x-y)*max x 0):=by
 rcases le_total 0 x with hx|hx
 · rw [max_eq_left hx]
   have hy:=mul_le_mul_of_nonneg_right (le_max_left y 0) hx
   nlinarith [sq_nonneg (x-max y 0)]
 rw [max_eq_right hx]
 nlinarith [sq_nonneg (max y 0)]
lemma pos_tangent_l2 (x y:Lp ℝ 2 μ) :
   ‖(Lp.posPart x)‖ ^ 2-‖(Lp.posPart y)‖ ^ 2≤2 * ⟪x-y,(Lp.posPart x)⟫ := by
 have h₁:=asL2_norm_sq (Lp.memLp (Lp.posPart x))
 have h₂:=asL2_norm_sq (Lp.memLp (Lp.posPart y))
 have h₃:=asL2_inner (Lp.memLp (x-y)) (Lp.memLp (Lp.posPart x))
 simp only [asL2_coe] at h₁ h₂ h₃
 rw [h₁,h₂,h₃,← integral_sub (Lp.memLp (Lp.posPart x)).integrable_sq
   (Lp.memLp (Lp.posPart y)).integrable_sq,← integral_const_mul]
 refine integral_mono_ae ((Lp.memLp (Lp.posPart x)).integrable_sq.sub
   (Lp.memLp (Lp.posPart y)).integrable_sq)
   (((Lp.memLp (x-y)).integrable_mul (Lp.memLp (Lp.posPart x))).const_mul 2) ?_
 filter_upwards [Lp.coeFn_posPart x,Lp.coeFn_posPart y,Lp.coeFn_sub x y] with a hx hy hxy
 simp only [hx,hy,hxy,Pi.sub_apply]
 exact pos_tangent_real _ _
def posValue (s:ℝ) (k u:Lp ℝ 2 μ):=Lp.posPart (s•u-k)
lemma posValue_continuous (s:ℝ) (k:Lp ℝ 2 μ) :
   Continuous (posValue s k) :=
 Lp.continuous_posPart.comp (show Continuous (fun u:Lp ℝ 2 μ=>s•u-k) by fun_prop)
lemma posValue_tangent (s:ℝ) (k x y:Lp ℝ 2 μ) :
   ‖posValue s k x‖^2/2-‖posValue s k y‖^2/2 ≤
     ⟪x-y,s•posValue s k x⟫ := by
 have he:=pos_tangent_l2 (s•x-k) (s•y-k)
 rw [sub_sub_sub_cancel_right, ← smul_sub,real_inner_smul_left] at he
 rw [real_inner_smul_right]
 unfold posValue
 linarith
lemma asL2_repr {f:X→ℝ} (hf:MemLp f 2 μ) :
   (asL2 μ f:X→ℝ) =ᵐ[μ] f:=by
 rw [asL2_eq hf]
 exact hf.coeFn_toLp
lemma posValue_rep (s:ℝ) {f k:X→ℝ} (hf:MemLp f 2 μ) (hk:MemLp k 2 μ) :
   posValue s (asL2 μ k) (asL2 μ f)=asL2 μ (fun x=>max (s*f x-k x) 0):=by
 have hv:MemLp (fun x=>max (s*f x-k x) 0) 2 μ :=
   ((hf.const_mul s).sub hk).sup MemLp.zero
 apply Lp.ext
 filter_upwards [Lp.coeFn_posPart (s•asL2 μ f-asL2 μ k),
   Lp.coeFn_sub (s•asL2 μ f) (asL2 μ k),Lp.coeFn_smul s (asL2 μ f),
   asL2_repr hf,asL2_repr hk,asL2_repr hv] with x hp hd hs h₁ h₂ h₃
 exact hp.trans (by simp only [hd,hs,h₁,h₂,h₃,Pi.sub_apply,Pi.smul_apply,smul_eq_mul])
end PositivePart
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
def excessGrad (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (s k:ℝ) (p:E (N+1)×ℝ) (i:Fin (N+1)) :=
 posSlope (s*u p-k)*(s*g p i)
lemma excess_graph {I:Set ℝ} (hΩ:Bornology.IsBounded Ω)
   (hI:Bornology.IsBounded I) (h:Sobolev.SliceGraph Ω I u g) (s k:ℝ) :
   Sobolev.SliceGraph Ω I (Sobolev.excess u s k) (excessGrad u g s k):=by
 have:IsFiniteMeasure (volume.restrict (Ω ×ˢ I)) :=
   isFiniteMeasure_restrict.mpr (hΩ.prod hI).measure_lt_top.ne
 have hm:=(h.1.const_mul s).sub (memLp_const k)
 have hp:AEStronglyMeasurable (fun p=>posSlope (s*u p-k)) (volume.restrict (Ω ×ˢ I)) :=
   (posSlope_measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
 refine ⟨hm.sup MemLp.zero,fun i=>Sobolev.mul_memLp_two hp
   (fun _=>posSlope_bound _) ((h.2.1 i).const_mul s),?_⟩
 exact h.2.2.mono (fun _ ht=>spatial_excess hΩ ht s k)
lemma spatial_witness (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   {f:E (N+1)→ℝ} {d:E (N+1)→ Fin (N+1)→ℝ} (h:Sobolev.InGraph Ω f d) :
   ∃ z:State hΩ,(spatialGraph hΩ ho).k z =
     jet (volume.restrict Ω) (volume.restrict Ω) f d ∧
     (spatialGraph hΩ ho).j z=asL2 (volume.restrict Ω) f :=
 ⟨⟨stateData Ω f d,state_of_inGraph hΩ h⟩,rfl,rfl⟩
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma time_translate (r a b:ℝ):MeasurePreserving (fun t=>r+t)
   (volume.restrict (Ioo a b)) (volume.restrict (Ioo (r+a) (r+b))):=by
 have h:=(measurePreserving_add_left (volume:Measure ℝ) r).restrict_preimage
   (measurableSet_Ioo (a:=r+a) (b:=r+b))
 have e:(fun t=>r+t) ⁻¹' Ioo (r+a) (r+b)=Ioo a b:=by
   ext t
   simp
 rw [e] at h
 exact h
lemma time_shift (a b:ℝ):MeasurePreserving (fun t=>a+t)
   (timeμ (b-a)) (volume.restrict (Ioo a b)):=by
 simpa only [add_zero,add_sub_cancel] using time_translate a 0 (b-a)
lemma time_unshift (a b:ℝ):MeasurePreserving (fun t=>t-a)
   (volume.restrict (Ioo a b)) (timeμ (b-a)):=by
 simpa only [neg_add_cancel,neg_add_eq_sub] using time_translate (-a) a b
lemma time_integral_translate {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
   (F:ℝ→ Y) (a s t:ℝ) :
   (∫ r in Ioo (s-a) (t-a),F (a+r))=∫ r in Ioo s t,F r:=by
 have hi:MeasurableEmbedding (fun r:ℝ=>a+r) :=
   (show Continuous (fun r:ℝ=>a+r) by fun_prop).measurableEmbedding
     (fun _ _ h=>add_left_cancel h)
 simpa only [add_sub_cancel] using (time_translate a (s-a) (t-a)).integral_comp hi F
lemma time_restrict_le {a b s t:ℝ} (ha:a≤ s) (hb:t≤ b) :
   (volume.restrict (Ioo s t):Measure ℝ)≤ volume.restrict (Ioo a b) :=
 Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
lemma time_primitive_diff {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
   {F:ℝ→ Y} {a b s t:ℝ} (h:IntegrableOn F (Ioo a b)) (hs:s∈ Icc a b)
   (ht:t∈ Icc a b) :
   (∫ r in a..t,F r)-(∫ r in a..s,F r)=∫ r in s..t,F r :=
 intervalIntegral.integral_interval_sub_left
   ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
     (h.mono_set (Ioo_subset_Ioo_right ht.2)))
   ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
     (h.mono_set (Ioo_subset_Ioo_right hs.2)))
namespace EnergyGraph
structure EvolutionOn (G:EnergyGraph V H Y) (a b:ℝ) (x:H)
   (v:ℝ→ V) (F:ℝ→ Y):Prop where
 lt:a< b
 state:MemLp v 2 (volume.restrict (Ioo a b))
 flux:MemLp F 2 (volume.restrict (Ioo a b))
 weak:∀ᵐ t ∂volume.restrict (Ioo a b),
   (G.j†) x-(G.k†) (∫ s in a..t,F s)=(G.j†) (G.j (v t))
variable {G:EnergyGraph V H Y} {a b s t T:ℝ} {x:H}
   {v:ℝ→ V} {F:ℝ→ Y} {U:ℝ→ H}
namespace EvolutionOn
variable (h:G.EvolutionOn a b x v F)
include h
lemma shift:G.Evolution (b-a) x (fun t=>v (a+t)) (fun t=>F (a+t)):=by
 refine ⟨sub_pos.mpr h.lt,h.state.comp_measurePreserving (time_shift a b),
   h.flux.comp_measurePreserving (time_shift a b),?_⟩
 filter_upwards [(time_shift a b).quasiMeasurePreserving.ae h.weak] with t ht
 rw [intervalIntegral.integral_comp_add_left,add_zero]
 exact ht
lemma trace :
   ∃ U:ℝ→ H,ContinuousOn U (Icc a b)∧U a=x ∧
     U =ᵐ[volume.restrict (Ioo a b)] (fun t=>G.j (v t)):=by
 obtain ⟨u,hc,h₀,hae,_⟩:=h.shift.continuous_representative
 refine ⟨fun t=>u (t-a),hc.comp (continuousOn_id.sub continuousOn_const)
   (fun t ht=>⟨sub_nonneg.mpr ht.1,sub_le_sub ht.2 le_rfl⟩),by simpa using h₀,?_⟩
 filter_upwards [(time_unshift a b).quasiMeasurePreserving.ae hae] with t ht
 simpa only [add_sub_cancel] using ht
lemma chain_le {Z:ℝ→ Y} {B:ℝ→ℝ}
   (hU:ContinuousOn U (Icc a b))
   (hae:U =ᵐ[volume.restrict (Ioo a b)] (fun t=>G.j (v t)))
   (hZ:MemLp Z 2 (volume.restrict (Ioo a b))) (hB:ContinuousOn B (Icc a b))
   (htan:∀ᵐ t ∂volume.restrict (Ioo a b),∃ z:V,G.k z=Z t ∧
     ∀ s∈ Icc a b,B t-B s≤⟪U t-U s,G.j z⟫)
   (ha:a≤ s) (hst:s≤ t) (hb:t≤ b) :
   B t+(∫ r in Ioo s t, ⟪F r,Z r⟫)≤ B s:=by
 have hm:MapsTo (fun r=>a+r) (Icc 0 (b-a)) (Icc a b):=by
   intro r hr
   exact ⟨le_add_of_nonneg_right hr.1,(add_le_add_right hr.2 a).trans_eq (add_sub_cancel a b)⟩
 have hc:ContinuousOn (fun r=>a+r) (Icc 0 (b-a)):=by fun_prop
 have ht:∀ᵐ t ∂timeμ (b-a),∃ z:V,G.k z=Z (a+t) ∧
     ∀ s∈ Icc 0 (b-a),B (a+t)-B (a+s)≤⟪U (a+t)-U (a+s),G.j z⟫ := by
   filter_upwards [(time_shift a b).quasiMeasurePreserving.ae htan] with r hr
   obtain ⟨z,hz,hs⟩:=hr
   exact ⟨z,hz,fun w hw=>hs _ (hm hw)⟩
 have he:=h.shift.chain_le (U:=fun t=>U (a+t)) (B:=fun t=>B (a+t))
   (Z:=fun t=>Z (a+t)) (hU.comp hc hm) ((time_shift a b).quasiMeasurePreserving.ae hae)
   (hZ.comp_measurePreserving (time_shift a b)) (hB.comp hc hm) ht (sub_nonneg.mpr ha)
   (sub_le_sub hst le_rfl) (sub_le_sub hb le_rfl)
 rw [add_sub_cancel,add_sub_cancel,time_integral_translate (fun r=>⟪F r,Z r⟫) a s t] at he
 exact he
end EvolutionOn
end EnergyGraph
lemma EnergyGraph.EvolutionOn.truncate_le {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {G:EnergyGraph V (Lp ℝ 2 μ) Y} {x k:Lp ℝ 2 μ} {v:ℝ→ V}
   {F Z:ℝ→ Y} {U:ℝ→ Lp ℝ 2 μ} {a b c T s:ℝ}
   (h:G.EvolutionOn c T x v F)
   (hU:ContinuousOn U (Icc c T)) (hae:U =ᵐ[volume.restrict (Ioo c T)] (fun t=>G.j (v t)))
   (hZ:MemLp Z 2 (volume.restrict (Ioo c T)))
   (hz:∀ᵐ t ∂volume.restrict (Ioo c T),∃ z:V,G.k z=Z t∧G.j z=posValue s k (U t))
   (ha:c≤ a) (hab:a≤ b) (hb:b≤ T) :
   ‖posValue s k (U b)‖ ^ 2+2*(∫ t in Ioo a b,s * ⟪F t,Z t⟫) ≤
     ‖posValue s k (U a)‖ ^ 2:=by
 have hc:ContinuousOn (fun t=>‖posValue s k (U t)‖ ^ 2/2) (Icc c T) :=
   (((posValue_continuous s k).comp_continuousOn hU).norm.pow 2).div_const _
 have hh:∀ᵐ t ∂volume.restrict (Ioo c T),∃ z:V,G.k z=s•Z t∧∀ r∈ Icc c T,
     ‖posValue s k (U t)‖^2/2-‖posValue s k (U r)‖^2/2≤⟪U t-U r,G.j z⟫ := by
   filter_upwards [hz] with t ht
   obtain ⟨z,hk,hj⟩:=ht
   refine ⟨s•z,by rw [map_smul,hk],fun r _ => ?_⟩
   rw [map_smul,hj]
   exact posValue_tangent s k _ _
 have he:=h.chain_le hU hae (hZ.const_smul s) hc hh ha hab hb
 simp only [Pi.smul_apply,real_inner_smul_right] at he
 linarith
end Parabolic
end
section
namespace Parabolic
section LocalMoments
open scoped ContDiff
variable {α β:ℝ}
lemma window_vanishing {f:ℝ→ℝ} (hf:Integrable f (volume.restrict (Ioo α β)))
   (h:∀ g:ℝ→ℝ,ContDiff ℝ ∞ g→ HasCompactSupport g→ tsupport g⊆ Ioo α β →
     (∫ x,g x*f x ∂volume.restrict (Ioo α β))=0) :
   ∀ᵐ x ∂volume.restrict (Ioo α β),f x=0:=by
 have h':=(show IsOpen (Ioo α β) from isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero
   (hf.integrableOn (s:=(Ioo α β))).locallyIntegrableOn (fun g hg hgc hgs=>h g hg hgc hgs)
 filter_upwards [h',ae_restrict_mem (μ:=volume) (s:=(Ioo α β)) measurableSet_Ioo] with x hx hx'
 exact hx hx'
lemma window_primitive (hα:α<β) {g:ℝ→ℝ} (hg:Continuous g) (hgc:HasCompactSupport g)
   (hgs:tsupport g⊆ Ioo α β) (hz:(∫ x,g x ∂volume.restrict (Ioo α β))=0) :
   ∃ φ:ℝ→ℝ,ContDiff ℝ 1 φ∧HasCompactSupport φ∧tsupport φ⊆ Ioo α β∧deriv φ=g:=by
 let φ:ℝ→ℝ:=fun x=>∫ y in α..x,g y
 have hd (t:ℝ):HasDerivAt φ (g t) t :=
   intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
     hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
 have hder:deriv φ=g:=funext fun t=>(hd t).deriv
 have hφ:ContDiff ℝ 1 φ:=contDiff_one_iff_deriv.mpr
   ⟨fun x=>(hd x).differentiableAt,hder.symm ▸ hg⟩
 let K:=insert ((α+β)/2) (tsupport g)
 have hk:IsCompact K:=hgc.isCompact.insert _
 have hks:K⊆ Ioo α β:=insert_subset (by constructor <;> linarith) hgs
 have hn:K.Nonempty:=⟨_,mem_insert _ _⟩
 obtain ⟨a,ha,hl⟩:=hk.exists_isMinOn hn continuousOn_id
 obtain ⟨b,hb,hr⟩:=hk.exists_isMaxOn hn continuousOn_id
 have ha':=(hks ha).1
 have hb':=(hks hb).2
 have supp:Function.support φ⊆ Icc a b:=by
   intro x hx
   change φ x≠0 at hx
   constructor
   · by_contra! h
     apply hx
     unfold φ
     calc
       _=∫ _ in α..x,(0:ℝ):=by
         apply intervalIntegral.integral_congr
         intro y hy
         by_contra hne
         have hh:a≤ y:=hl (mem_insert_of_mem _ (subset_tsupport g hne))
         exact (not_lt_of_ge hh) (lt_of_le_of_lt hy.2 (max_lt ha' h))
       _=0:=intervalIntegral.integral_zero
   · by_contra! h
     apply hx
     have aux:(∫ y in β..x,g y)=0:=by
       calc
         _=∫ _ in β..x,(0:ℝ):=by
           apply intervalIntegral.integral_congr
           intro y hy
           by_contra hne
           have hh:y≤ b:=hr (mem_insert_of_mem _ (subset_tsupport g hne))
           exact (not_lt_of_ge hh) (lt_of_lt_of_le (lt_min hb' h) hy.1)
         _=0:=intervalIntegral.integral_zero
     unfold φ
     rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable α β)
       (hg.intervalIntegrable β x),aux,add_zero,intervalIntegral.integral_of_le hα.le,
       integral_Ioc_eq_integral_Ioo]
     exact hz
 exact ⟨φ,hφ,HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp,
   (closure_minimal supp isClosed_Icc).trans
     (fun _ hx=>⟨ha'.trans_le hx.1,lt_of_le_of_lt hx.2 hb'⟩),hder⟩
lemma window_constant (hα:α<β) {f:ℝ→ℝ} (hf:Integrable f (volume.restrict (Ioo α β)))
   (h:∀ φ:ℝ→ℝ,ContDiff ℝ 1 φ→ HasCompactSupport φ→ tsupport φ⊆ Ioo α β →
     (∫ x,deriv φ x*f x ∂volume.restrict (Ioo α β))=0) :
   ∃ c:ℝ,∀ᵐ x ∂volume.restrict (Ioo α β),f x=c:=by
 have ht:∀ g:ℝ→ℝ,Continuous g→ HasCompactSupport g→ tsupport g⊆ Ioo α β →
     (∫ x,g x ∂volume.restrict (Ioo α β))=0→(∫ x,g x*f x ∂volume.restrict (Ioo α β))=0:=by
   intro g hg hgc hgs hz
   obtain ⟨φ,hφ,hφc,hφs,hder⟩:=window_primitive hα hg hgc hgs hz
   rw [← hder]
   exact h φ hφ hφc hφs
 have hi (g:ℝ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) :
     Integrable (fun x=>g x*f x) (volume.restrict (Ioo α β)):=by
   obtain ⟨C,hC⟩:=hgc.exists_bound_of_continuous hg
   exact Integrable.bdd_mul hf hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
 by_cases hb:∃ b:ℝ→ℝ,Continuous b∧HasCompactSupport b∧tsupport b⊆ Ioo α β ∧
     (∫ x,b x ∂volume.restrict (Ioo α β))≠0
 · obtain ⟨b,hb,hbc,hbs,hbz⟩:=hb
   let c:=(∫ x,b x*f x ∂volume.restrict (Ioo α β)) / ∫ x,b x ∂volume.restrict (Ioo α β)
   have hc:Integrable (fun _=>c) (volume.restrict (Ioo α β)) :=
     integrableOn_const (s:=(Ioo α β)) (by simp [Real.volume_Ioo])
   have hs:∀ᵐ x ∂volume.restrict (Ioo α β),f x-c=0:=by
     apply window_vanishing (f:=fun x=>f x-c) (hf.sub hc)
     intro g hg hgc hgs
     let A:=(∫ x,g x ∂volume.restrict (Ioo α β)) / ∫ x,b x ∂volume.restrict (Ioo α β)
     let w:=fun x=>g x-A*b x
     have hw:Continuous w:=hg.continuous.sub (continuous_const.mul hb)
     have hsupp:tsupport w⊆ tsupport g∪tsupport b:=by
       apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
       intro x hx
       by_contra! hn
       have h₁:g x=0:=not_ne_iff.mp (fun hg'=>hn (Or.inl (subset_tsupport _ hg')))
       have h₂:b x=0:=not_ne_iff.mp (fun hb'=>hn (Or.inr (subset_tsupport _ hb')))
       exact hx (by simp [w,h₁,h₂])
     have hwc:HasCompactSupport w:=(hgc.isCompact.union hbc.isCompact).of_isClosed_subset
       (isClosed_tsupport _) hsupp
     have hws:tsupport w⊆ Ioo α β:=hsupp.trans (union_subset hgs hbs)
     have hgν:Integrable g (volume.restrict (Ioo α β)):=(hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn
     have hbν:Integrable b (volume.restrict (Ioo α β)):=(hb.integrable_of_hasCompactSupport hbc).integrableOn
     have hwz:(∫ x,w x ∂volume.restrict (Ioo α β))=0:=by
       unfold w A
       rw [integral_sub hgν (hbν.const_mul _),integral_const_mul,div_mul_cancel₀ _ hbz,sub_self]
     have he:=ht w hw hwc hws hwz
     unfold w at he
     simp_rw [sub_mul,mul_assoc] at he
     rw [integral_sub (hi _ hg.continuous hgc) ((hi _ hb hbc).const_mul _),integral_const_mul] at he
     simp_rw [mul_sub]
     rw [integral_sub (hi _ hg.continuous hgc) (hgν.mul_const c),integral_mul_const]
     unfold A at he
     unfold c
     convert he using 1
     ring
   exact ⟨c,hs.mono fun _ hx=>sub_eq_zero.mp hx⟩
 · refine ⟨0,window_vanishing hf ?_⟩
   intro g hg hgc hgs
   exact ht g hg.continuous hgc hgs (by_contra fun hne=>hb ⟨g,hg.continuous,hgc,hgs,hne⟩)
lemma local_moment {m n:ℝ→ℝ} (hab:α<β)
   (hm:IntegrableOn m (Ioo α β)) (hn:IntegrableOn n (Ioo α β))
   (h:∀ η:ℝ→ℝ,ContDiff ℝ 1 η→ HasCompactSupport η→ tsupport η⊆ Ioo α β →
     (∫ t in Ioo α β,m t*deriv η t)=∫ t in Ioo α β,n t*η t) :
   ∃ c:ℝ,∀ᵐ t ∂volume.restrict (Ioo α β),m t+(∫ s in α..t,n s)=c:=by
 let f:=fun t=>0 - ∫ s in α..t,n s
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
 have hf:AbsolutelyContinuousOnInterval f α β:=(ac_constant 0 α β).fun_sub (ac_primitive hi)
 have hf':IntegrableOn f (Ioo α β) :=
   (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hf.continuousOn.intervalIntegrable
 have hw:∃ c,∀ᵐ t ∂volume.restrict (Ioo α β),m t-f t=c:=by
   apply window_constant hab (hm.sub hf')
   intro η hη hc hs
   have hz:η β=0:=by
     by_contra h'
     exact lt_irrefl β (hs (subset_tsupport η h')).2
   obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn
     ((hη.continuous_deriv le_rfl).continuousOn (s:=Icc α β))
   have hh:∀ᵐ t ∂volume.restrict (Ioo α β),‖deriv η t‖ ≤ C :=
     (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hC t (Ioo_subset_Icc_self ht))
   have hid:=(hη.continuous_deriv le_rfl).aestronglyMeasurable (μ:=volume.restrict (Ioo α β))
   simp only [mul_comm (deriv η _),Pi.sub_apply,sub_mul]
   rw [integral_sub (hm.mul_bdd hid hh) (hf'.mul_bdd hid hh),h η hη hc hs]
   unfold f
   rw [primitive_by_parts hab hn 0 hη hz]
   ring
 simpa only [f,zero_sub,sub_neg_eq_add] using hw
end LocalMoments
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
lemma tensor_support (φ₀:E (N+1)→ℝ) (η:ℝ→ℝ) :
   tsupport (tensor φ₀ η)⊆ tsupport φ₀ ×ˢ tsupport η:=by
 apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
 intro p hp
 exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),subset_tsupport _ (right_ne_zero_of_mul hp)⟩
theorem LocalEq.moment {D:Set (E (N+1))}
   (h:LocalEq Ω D (Ioo a b) u F) (hΩ:Bornology.IsBounded (Ω∩D))
   (hab:a< b)
   (hu:MemLp u 2 (volume.restrict ((Ω∩D) ×ˢ Ioo a b)))
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict ((Ω∩D) ×ˢ Ioo a b)))
   (hφ:ContDiff ℝ 1 φ₀) (hc:HasCompactSupport φ₀) (hs:tsupport φ₀⊆ D) :
   ∃ c:ℝ,∀ᵐ t ∂volume.restrict (Ioo a b),(∫ x in Ω∩D,u (x,t)*φ₀ x) +
     (∫ r in a..t,∫ x in Ω∩D,∑ i,F (x,r) i*Sobolev.grad φ₀ x i)=c:=by
 obtain ⟨hm,hn⟩:=tensor_moments_integrable hΩ hu hF hφ
 apply local_moment hab hm hn
 intro η hη hc' hs'
 obtain ⟨hl,hr⟩:=tensor_terms hΩ hu hF hφ hη
 rw [← hl,← hr]
 exact h _ (tensor_smooth hφ hη)
   ((hc.isCompact.prod hc'.isCompact).of_isClosed_subset (isClosed_tsupport _)
     (tensor_support _ _))
   ((tensor_support _ _).trans (Set.prod_mono hs hs'))
end Parabolic
end
section
namespace Parabolic
open scoped InnerProduct
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
variable {V H Y:Type*}
   [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
   [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
   [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
lemma EnergyGraph.evolution_of_constant {ι:Type*} (G:EnergyGraph V H Y)
   {a b:ℝ} {v:ℝ→ V} {F:ℝ→ Y} (tests:ι→ V)
   (dense:∀ p:ℝ→ V,(∀ i,∃ c,∀ᵐ t ∂volume.restrict (Ioo a b), ⟪p t,tests i⟫ = c) →
     ∀ᵐ s ∂volume.restrict (Ioo a b),∀ᵐ t ∂volume.restrict (Ioo a b),p s=p t)
   (hv:MemLp v 2 (volume.restrict (Ioo a b)))
   (hF:MemLp F 2 (volume.restrict (Ioo a b)))
   (h:∀ i,∃ c,∀ᵐ t ∂volume.restrict (Ioo a b), ⟪G.j (v t),G.j (tests i)⟫ +
     ⟪(∫ r in a..t,F r),G.k (tests i)⟫ = c) :
   ∀ᵐ s ∂volume.restrict (Ioo a b),G.EvolutionOn s b (G.j (v s)) v F:=by
 let p:=fun t=>(G.j†) (G.j (v t))+(G.k†) (∫ r in a..t,F r)
 have hh:∀ i,∃ c,∀ᵐ t ∂volume.restrict (Ioo a b), ⟪p t,tests i⟫ = c:=by
   intro i
   obtain ⟨c,hc⟩:=h i
   refine ⟨c,?_⟩
   filter_upwards [hc] with t ht
   unfold p
   rw [inner_add_left,adjoint_inner_left,adjoint_inner_left]
   exact ht
 filter_upwards [dense p hh,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=a) (b:=b))] with s hs hs'
 have hm:=time_restrict_le hs'.1.le (le_refl b)
 refine ⟨hs'.2,hv.mono_measure hm,hF.mono_measure hm,?_⟩
 filter_upwards [ae_mono hm hs,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=s) (b:=b))] with t ht ht'
 have he:=time_primitive_diff (hF.integrable (by norm_num)) (Ioo_subset_Icc_self hs')
   (show t∈ Icc a b from ⟨hs'.1.le.trans ht'.1.le,ht'.2.le⟩)
 rw [← he,map_sub]
 unfold p at ht
 exact (show (G.j†) (G.j (v s)) -
     ((G.k†) (∫ r in a..t,F r)-(G.k†) (∫ r in a..s,F r)) =
     (G.j†) (G.j (v s))+(G.k†) (∫ r in a..s,F r) -
       (G.k†) (∫ r in a..t,F r) by abel).trans (by rw [ht,add_sub_cancel_right])
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
lemma window_scalar_l2 (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   MemLp (scalarSlice Ω u) 2 (volume.restrict (Ioo a b)):=by
 rw [spatial_prod_eq] at hu
 exact asSlice_memL2 hu
lemma window_scalar_ae (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   ∀ᵐ t ∂volume.restrict (Ioo a b),MemLp (fun x=>u (x,t)) 2 (volume.restrict Ω):=by
 rw [spatial_prod_eq] at hu
 exact ae_memL2_slice hu
lemma window_vector_l2 (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   MemLp (vectorSlice Ω g) 2 (volume.restrict (Ioo a b)):=by
 have:Fact ((2:ℝ≥0∞) ≠ ∞):=⟨by simp⟩
 exact l2_pi (F:=fun t i=>scalarSlice Ω (fun p=>g p i) t)
   (fun i=>window_scalar_l2 (hg i))
lemma window_vector_ae (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   ∀ᵐ t ∂volume.restrict (Ioo a b),∀ i,MemLp (fun x=>g (x,t) i) 2 (volume.restrict Ω) :=
 ae_all_iff.mpr (fun i=>window_scalar_ae (hg i))
lemma window_state_l2 (hΩ:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b))) (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   MemLp (liftedState hΩ u g) 2 (volume.restrict (Ioo a b)):=by
 have hs:=window_scalar_l2 hu
 exact (l2_prod hs (l2_prod hs (window_vector_l2 hg))).continuousLinearMap_comp
   (stateProjection hΩ)
lemma window_block_l2 (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   MemLp (graphSlice Ω u g) 2 (volume.restrict (Ioo a b)) :=
 l2_prod (window_scalar_l2 hu) (window_vector_l2 hg)
lemma state_ae_eq_prod {hΩ:Bornology.IsBounded Ω} {p q:ℝ×ℝ→ State hΩ} {ν:Measure (ℝ×ℝ)}
   (h:∀ (φ:E (N+1)→ℝ) (hφ:ContDiff ℝ 1 φ),
     ∀ᵐ t ∂ν, ⟪p t,smoothState hΩ hφ⟫ = ⟪q t,smoothState hΩ hφ⟫) :
   p =ᵐ[ν] q:=by
 have:Fact ((2:ℝ≥0∞) ≠ ∞):=⟨by simp⟩
 have:SecondCountableTopology (ScalarSpace Ω):=inferInstance
 have:SecondCountableTopology (VectorSpace Ω):=inferInstance
 have:SecondCountableTopology (SpatialSpace Ω):=inferInstance
 have:SecondCountableTopology (StateData Ω):=inferInstance
 have:SecondCountableTopology (State hΩ):=inferInstance
 apply ae_eq_of_inner
 intro y
 obtain ⟨f,hf,hl⟩:=state_approx y
 have ht:Tendsto (fun n=>smoothState hΩ (hf n)) atTop (𝓝 y) :=
   tendsto_subtype_rng.mpr hl
 filter_upwards [ae_all_iff.mpr (fun n=>h (f n) (hf n))] with s hs
 exact tendsto_nhds_unique ((tendsto_const_nhds (x:=p s)).inner ht)
   (((tendsto_const_nhds (x:=q s)).inner ht).congr fun n=>(hs n).symm)
lemma state_const_pairs {hΩ:Bornology.IsBounded Ω} {p:ℝ→ State hΩ} {ν:Measure ℝ}
   [IsFiniteMeasure ν]
   (h:∀ (φ:E (N+1)→ℝ) (hφ:ContDiff ℝ 1 φ),
     ∃ c,∀ᵐ t ∂ν, ⟪p t,smoothState hΩ hφ⟫ = c) :
   ∀ᵐ s ∂ν,∀ᵐ t ∂ν,p s=p t:=by
 have he:(fun r:ℝ×ℝ=>p r.1) =ᵐ[ν.prod ν] (fun r=>p r.2):=by
   apply state_ae_eq_prod
   intro φ hφ
   obtain ⟨c,hc⟩:=h φ hφ
   filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
     Measure.quasiMeasurePreserving_snd.ae hc] with r hr hr'
   exact hr.trans hr'.symm
 exact Measure.ae_ae_of_ae_prod he
lemma window_evolution (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   {v:ℝ→ State hΩ} {B:ℝ→ SpatialSpace Ω}
   (hv:MemLp v 2 (volume.restrict (Ioo a b)))
   (hB:MemLp B 2 (volume.restrict (Ioo a b)))
   (h:∀ (φ:E (N+1)→ℝ) (hφ:ContDiff ℝ 1 φ),
     ∃ c,∀ᵐ t ∂volume.restrict (Ioo a b),
       ⟪stateValue hΩ (v t),stateValue hΩ (smoothState hΩ hφ)⟫ +
         ⟪(∫ r in a..t,B r),stateBlock hΩ (smoothState hΩ hφ)⟫ = c) :
   ∀ᵐ s ∂volume.restrict (Ioo a b),
     (spatialGraph hΩ ho).EvolutionOn s b (stateValue hΩ (v s)) v B:=by
 let f:{φ:E (N+1)→ℝ // ContDiff ℝ 1 φ} → State hΩ:=fun φ =>
   smoothState hΩ φ.property
 exact (spatialGraph hΩ ho).evolution_of_constant f
   (fun _ hd=>state_const_pairs (fun φ hφ=>hd ⟨φ,hφ⟩)) hv hB
   (fun φ=>h φ.val φ.property)
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {D:Set (E (N+1))} {χ:E (N+1)→ℝ} {B:ℝ}
structure Cutoff (χ:E (N+1)→ℝ) (D:Set (E (N+1))) (B:ℝ):Prop where
 smooth:ContDiff ℝ 1 χ
 compact:HasCompactSupport χ
 support:tsupport χ⊆ D
 range:∀ x,0≤χ x∧χ x≤1
 slope:∀ x i, |Sobolev.grad χ x i| ≤ B
def cutValue (χ:E (N+1)→ℝ) (u:E (N+1)×ℝ→ℝ)
   (p:E (N+1)×ℝ):ℝ:=χ p.1*u p
def cutGradient (χ:E (N+1)→ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (p:E (N+1)×ℝ) (i:Fin (N+1)):ℝ :=
 χ p.1*g p i+Sobolev.grad χ p.1 i*u p
def cutForce (χ:E (N+1)→ℝ) (F:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (p:E (N+1)×ℝ) (i:Fin (N+1)):ℝ:=χ p.1*F p i
def cutSource (χ:E (N+1)→ℝ) (F:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (p:E (N+1)×ℝ):ℝ:=∑ i,Sobolev.grad χ p.1 i*F p i
def cutBlock (Ω:Set (E (N+1))) (χ:E (N+1)→ℝ)
   (F:E (N+1)×ℝ→ Fin (N+1)→ℝ):ℝ→ SpatialSpace Ω :=
 graphSlice Ω (cutSource χ F) (cutForce χ F)
namespace Cutoff
variable (h:Cutoff χ D B)
include h
lemma abs_bound (x) : |χ x| ≤ 1:=by
 rw [abs_of_nonneg (h.range x).1]
 exact (h.range x).2
lemma value_l2 {μ:Measure (E (N+1)×ℝ)} (hu:MemLp u 2 μ) :
   MemLp (cutValue χ u) 2 μ :=
 Sobolev.mul_memLp_two (h.smooth.continuous.comp continuous_fst).aestronglyMeasurable
   (fun _=>h.abs_bound _) hu
lemma grad_mul_l2 {μ:Measure (E (N+1)×ℝ)} (i:Fin (N+1)) (hu:MemLp u 2 μ) :
   MemLp (fun p=>Sobolev.grad χ p.1 i*u p) 2 μ :=
 Sobolev.mul_memLp_two ((grad_continuous h.smooth i).comp continuous_fst).aestronglyMeasurable
   (fun _=>h.slope _ i) hu
lemma force_l2 {μ:Measure (E (N+1)×ℝ)}
   (hF:∀ i,MemLp (fun p=>F p i) 2 μ) (i) :
   MemLp (fun p=>cutForce χ F p i) 2 μ:=h.value_l2 (hF i)
lemma source_l2 {μ:Measure (E (N+1)×ℝ)}
   (hF:∀ i,MemLp (fun p=>F p i) 2 μ) :
   MemLp (cutSource χ F) 2 μ :=
 memLp_finsetSum _ (fun i _=>h.grad_mul_l2 i (hF i))
lemma block_l2 (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   MemLp (cutBlock Ω χ F) 2 (volume.restrict (Ioo a b)) :=
 window_block_l2 (h.source_l2 hF) (h.force_l2 hF)
lemma graph {I:Set ℝ} (hΩ:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:Sobolev.SliceGraph Ω I u g) :
   Sobolev.SliceGraph Ω I (cutValue χ u) (cutGradient χ u g):=by
 refine ⟨h.value_l2 hu.1,fun i=>(h.value_l2 (hu.2.1 i)).add (h.grad_mul_l2 i hu.1),?_⟩
 filter_upwards [hu.2.2] with t ht
 exact ht.cut ho ho.measurableSet hΩ Subset.rfl h.smooth h.abs_bound h.slope
   (fun _ hx hn=>(hn hx).elim)
lemma test_pair (hΩ:Bornology.IsBounded Ω)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hφ:ContDiff ℝ 1 φ₀) :
   ∀ᵐ r ∂volume.restrict (Ioo a b), ⟪cutBlock Ω χ F r,stateBlock hΩ (smoothState hΩ hφ)⟫ =
     ∫ x in Ω,∑ i,F (x,r) i*Sobolev.grad (fun y=>χ y*φ₀ y) x i:=by
 filter_upwards [window_scalar_ae (h.source_l2 hF),window_vector_ae (h.force_l2 hF)]
   with r hr hr'
 have hφ':=contL2 (μ:=volume) hΩ hφ.continuous
 have hgr:=grad_memL2 hΩ hφ
 refine (block_pair hr hφ' (d:=fun x=>cutForce χ F (x,r))
   (d':=Sobolev.grad φ₀) hr' hgr).trans ?_
 have h₁:IntegrableOn (fun x=>cutSource χ F (x,r)*φ₀ x) Ω:=hr.integrable_mul hφ'
 have h₂:IntegrableOn (fun x=>∑ i,cutForce χ F (x,r) i*Sobolev.grad φ₀ x i) Ω :=
   integrable_finsetSum _ (fun i _=>(hr' i).integrable_mul (hgr i))
 rw [← integral_add h₁ h₂]
 apply integral_congr_ae
 filter_upwards with x
 simp only [cutSource,cutForce,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 rw [Sobolev.grad_mul h.smooth hφ]
 unfold Sobolev.productGrad
 ring
lemma test_integral (hΩ:Bornology.IsBounded Ω)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hφ:ContDiff ℝ 1 φ₀) {t:ℝ} (ht:t∈ Icc a b) :
   ⟪(∫ r in a..t,cutBlock Ω χ F r),stateBlock hΩ (smoothState hΩ hφ)⟫ =
     ∫ r in a..t,∫ x in Ω,∑ i,F (x,r) i*Sobolev.grad (fun y=>χ y*φ₀ y) x i:=by
 have hm:=time_restrict_le (le_refl a) ht.2
 have hi:=(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
   (((h.block_l2 hF).integrable (by norm_num)).mono_measure hm)
 rw [interval_inner_left hi,intervalIntegral.integral_of_le ht.1,
   intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
 exact integral_congr_ae (ae_mono hm (h.test_pair hΩ hF hφ))
end Cutoff
set_option maxHeartbeats 1200000 in
theorem LocalEq.cutEvolution (h:LocalEq Ω D (Ioo a b) u F)
   (hΩ:Bornology.IsBounded (Ω∩D)) (ho:IsOpen (Ω∩D)) (hab:a< b)
   (hu:Sobolev.SliceGraph (Ω∩D) (Ioo a b) u g)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict ((Ω∩D) ×ˢ Ioo a b)))
   (hχ:Cutoff χ D B) :
   ∀ᵐ s ∂volume.restrict (Ioo a b),
     (spatialGraph hΩ ho).EvolutionOn s b (scalarSlice (Ω∩D) (cutValue χ u) s)
       (liftedState hΩ (cutValue χ u) (cutGradient χ u g)) (cutBlock (Ω∩D) χ F):=by
 have hz:=hχ.graph hΩ ho hu
 have hstate:=liftedState_ae hΩ hz
 have he:=window_evolution hΩ ho (window_state_l2 hΩ hz.1 hz.2.1) (hχ.block_l2 hF)
 have hv:∀ᵐ s ∂volume.restrict (Ioo a b),
     (spatialGraph hΩ ho).EvolutionOn s b
       (stateValue hΩ (liftedState hΩ (cutValue χ u) (cutGradient χ u g) s))
       (liftedState hΩ (cutValue χ u) (cutGradient χ u g)) (cutBlock (Ω∩D) χ F):=by
   apply he
   intro φ hφ
   obtain ⟨c,hc⟩:=h.moment hΩ hab hu.1 hF (φ₀:=fun x=>χ x*φ x)
     (hχ.smooth.mul hφ) (hχ.compact.mul_right (f':=φ))
     (tsupport_mul_subset_left.trans hχ.support)
   refine ⟨c,?_⟩
   filter_upwards [hc,hstate,hz.2.2,ae_restrict_mem (μ:=volume)
     (measurableSet_Ioo (a:=a) (b:=b))] with t ht ht' hz' ht''
   rw [ht'.1,scalarSlice,asSlice,smooth_scalar_test hΩ hz'.1 hφ,
     hχ.test_integral hΩ hF hφ (Ioo_subset_Icc_self ht'')]
   have hu':(∫ x in Ω∩D,cutValue χ u (x,t)*φ x) =
       ∫ x in Ω∩D,u (x,t)*(χ x*φ x):=by
     apply integral_congr_ae
     filter_upwards with x
     simp only [cutValue]
     ring
   rw [hu']
   exact ht
 filter_upwards [hv,hstate] with s hs hs'
 rw [← hs'.1]
 exact hs
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {D:Set (E (N+1))} {χ:E (N+1)→ℝ} {B:ℝ}
lemma ae_window_right {a b s:ℝ} {P:ℝ→ Prop}
   (h:∀ᵐ t ∂volume.restrict (Ioo s b),P t) :
   ∀ᵐ t ∂volume.restrict (Ioo a b),s< t→ P t:=by
 apply (ae_restrict_iff' measurableSet_Ioo).mpr
 filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with t ht
 exact fun ht' hst=>ht ⟨hst,ht'.2⟩
lemma Cutoff.posValue_slice (hχ:Cutoff χ D B) (hΩ:Bornology.IsBounded Ω)
   (σ k t:ℝ) (ht:MemLp (fun x=>u (x,t)) 2 (volume.restrict Ω)) :
   posValue σ (asL2 (volume.restrict Ω) (fun x=>χ x*k))
       (scalarSlice Ω (cutValue χ u) t) =
     scalarSlice Ω (cutValue χ (Sobolev.excess u σ k)) t:=by
 have hv:=Sobolev.mul_memLp_two hχ.smooth.continuous.aestronglyMeasurable hχ.abs_bound ht
 have hk:=contL2 (μ:=volume) hΩ (hχ.smooth.continuous.mul
   (continuous_const (y:=k)))
 refine (posValue_rep σ hv hk).trans (congrArg (asL2 (volume.restrict Ω)) ?_)
 funext x
 change max (σ*(χ x*u (x,t))-χ x*k) 0=χ x*max (σ*u (x,t)-k) 0
 rw [mul_max_of_nonneg _ _ (hχ.range x).1,mul_zero,mul_sub,mul_left_comm σ]
lemma Cutoff.excess_norm (hχ:Cutoff χ D B) (hΩ:Bornology.IsBounded Ω)
   (σ k t:ℝ) (ht:MemLp (fun x=>u (x,t)) 2 (volume.restrict Ω)) :
   ‖posValue σ (asL2 (volume.restrict Ω) (fun x=>χ x*k))
       (scalarSlice Ω (cutValue χ u) t)‖ ^ 2 =
     ∫ x in Ω,(χ x*Sobolev.excess u σ k (x,t))^2:=by
 have:IsFiniteMeasure (volume.restrict Ω):=isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
 have hv:=Sobolev.mul_memLp_two hχ.smooth.continuous.aestronglyMeasurable hχ.abs_bound
   (((ht.const_mul σ).sub (memLp_const k)).sup MemLp.zero)
 rw [hχ.posValue_slice hΩ σ k t ht]
 exact asL2_norm_sq hv
def cutTest (Ω:Set (E (N+1))) (χ:E (N+1)→ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):ℝ→ SpatialSpace Ω :=
 graphSlice Ω (cutValue χ u) (cutGradient χ u g)
theorem LocalEq.cut_energy (h:LocalEq Ω D (Ioo a b) u F)
   (hΩ:Bornology.IsBounded (Ω∩D)) (ho:IsOpen (Ω∩D)) (hab:a< b)
   (hu:Sobolev.SliceGraph (Ω∩D) (Ioo a b) u g)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict ((Ω∩D) ×ˢ Ioo a b)))
   (hχ:Cutoff χ D B) (σ k:ℝ) :
   ∀ᵐ s ∂volume.restrict (Ioo a b),∀ᵐ t ∂volume.restrict (Ioo a b),s< t →
     (∫ x in Ω∩D,(χ x*Sobolev.excess u σ k (x,t))^2) +
       2*(∫ r in Ioo s t,σ * ⟪cutBlock (Ω∩D) χ F r,
         cutTest (Ω∩D) χ (Sobolev.excess u σ k) (excessGrad u g σ k) r⟫) ≤
     ∫ x in Ω∩D,(χ x*Sobolev.excess u σ k (x,s))^2:=by
 let K:=asL2 (volume.restrict (Ω∩D)) (fun x=>χ x*k)
 let Z:=cutTest (Ω∩D) χ (Sobolev.excess u σ k) (excessGrad u g σ k)
 have hw:=excess_graph hΩ (Metric.isBounded_Ioo a b) hu σ k
 have hv:=hχ.graph hΩ ho hu
 have hz:=hχ.graph hΩ ho hw
 have hZ:MemLp Z 2 (volume.restrict (Ioo a b)):=window_block_l2 hz.1 hz.2.1
 have hstate:=liftedState_ae hΩ hv
 filter_upwards [h.cutEvolution hΩ ho hab hu hF hχ,hu.2.2,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=a) (b:=b))] with s hs hs' hs''
 have hm:=time_restrict_le hs''.1.le (le_refl b)
 obtain ⟨U,hc,h₀,hae⟩:=hs.trace
 have hrep:U =ᵐ[volume.restrict (Ioo s b)] scalarSlice (Ω∩D) (cutValue χ u):=by
   filter_upwards [hae,ae_mono hm hstate] with t ht ht'
   exact ht.trans ht'.1
 have htst:∀ᵐ t ∂volume.restrict (Ioo s b),∃ z:State hΩ,
     (spatialGraph hΩ ho).k z=Z t∧(spatialGraph hΩ ho).j z=posValue σ K (U t):=by
   filter_upwards [hrep,ae_mono hm hu.2.2,ae_mono hm hz.2.2] with t ht ht' ht''
   rw [ht]
   obtain ⟨z,hk,hj⟩:=spatial_witness hΩ ho ht''
   exact ⟨z,hk,hj.trans (hχ.posValue_slice hΩ σ k t ht'.1).symm⟩
 apply ae_window_right
 filter_upwards [hrep,ae_mono hm hu.2.2,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=s) (b:=b))] with t ht ht' ht''
 have he:=hs.truncate_le hc hae (hZ.mono_measure hm) htst le_rfl ht''.1.le ht''.2.le
 unfold K at he
 rw [h₀,ht,hχ.excess_norm hΩ σ k s hs'.1,hχ.excess_norm hΩ σ k t ht'.1] at he
 exact he
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {D:Set (E (N+1))} {χ:E (N+1)→ℝ} {B:ℝ}
variable {v:E (N+1)×ℝ→ℝ} {d:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {κ Λ σ k s t:ℝ}
def blockProduct (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (v:E (N+1)×ℝ→ℝ) (d:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (p:E (N+1)×ℝ):=u p*v p + ∑ i,g p i*d p i
def cutProduct (χ:E (N+1)→ℝ) (F:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (v:E (N+1)×ℝ→ℝ) (d:E (N+1)×ℝ→ Fin (N+1)→ℝ) :=
 blockProduct (cutSource χ F) (cutForce χ F) (cutValue χ v) (cutGradient χ v d)
lemma blockProduct_integrable {μ:Measure (E (N+1)×ℝ)}
   (hu:MemLp u 2 μ) (hg:∀ i,MemLp (fun p=>g p i) 2 μ)
   (hv:MemLp v 2 μ) (hd:∀ i,MemLp (fun p=>d p i) 2 μ) :
   Integrable (blockProduct u g v d) μ :=
 (hu.integrable_mul hv).add (integrable_finsetSum _ fun i _=>(hg i).integrable_mul (hd i))
lemma blockProduct_integral
   (hu:MemLp u 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hv:MemLp v 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hd:∀ i,MemLp (fun p=>d p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   (∫ r in Ioo a b, ⟪graphSlice Ω u g r,graphSlice Ω v d r⟫) =
     ∫ p in Ω ×ˢ Ioo a b,blockProduct u g v d p:=by
 have hi:=blockProduct_integrable hu hg hv hd
 rw [spatial_prod_eq] at hi ⊢
 rw [integral_prod_symm _ hi]
 apply integral_congr_ae
 filter_upwards [window_scalar_ae hu,window_vector_ae hg,window_scalar_ae hv,window_vector_ae hd]
   with r h₁ h₂ h₃ h₄
 have h₅:IntegrableOn (fun x=>u (x,r)*v (x,r)) Ω:=h₁.integrable_mul h₃
 have h₆:IntegrableOn (fun x=>∑ i,g (x,r) i*d (x,r) i) Ω :=
   integrable_finsetSum _ fun i _=>(h₂ i).integrable_mul (h₄ i)
 refine (block_pair h₁ h₃ (d:=fun x=>g (x,r)) (d':=fun x=>d (x,r)) h₂ h₄).trans ?_
 exact (integral_add h₅ h₆).symm
lemma Cutoff.cutProduct_integrable {μ:Measure (E (N+1)×ℝ)} (hχ:Cutoff χ D B)
   (hF:∀ i,MemLp (fun p=>F p i) 2 μ)
   (hv:MemLp v 2 μ) (hd:∀ i,MemLp (fun p=>d p i) 2 μ) :
   Integrable (cutProduct χ F v d) μ :=
 blockProduct_integrable (hχ.source_l2 hF) (hχ.force_l2 hF) (hχ.value_l2 hv)
   (d:=cutGradient χ v d) (fun i=>(hχ.value_l2 (hd i)).add (hχ.grad_mul_l2 i hv))
lemma Cutoff.cutProduct_integral (hχ:Cutoff χ D B)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hv:MemLp v 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hd:∀ i,MemLp (fun p=>d p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) (σ:ℝ) :
   (∫ r in Ioo a b,σ * ⟪cutBlock Ω χ F r,cutTest Ω χ v d r⟫) =
     ∫ p in Ω ×ˢ Ioo a b,σ*cutProduct χ F v d p:=by
 rw [integral_const_mul,integral_const_mul]
 exact congrArg (σ * ·) (blockProduct_integral (hχ.source_l2 hF) (hχ.force_l2 hF)
   (hχ.value_l2 hv) (d:=cutGradient χ v d)
   (fun i=>(hχ.value_l2 (hd i)).add (hχ.grad_mul_l2 i hv)))
lemma cut_young_real {κ Λ A B e:ℝ} (hκ:0<κ) (hl:κ≤ A) (hu:A≤Λ)
   (he : |e| ≤ B) (σ z g c:ℝ) :
   let w:=max z 0
   let d:=posSlope z*(σ*g)
   κ*(c*d)^2≤2*(σ*(e*(A*g)*(c*w)+c*(A*g)*(c*d+e*w))) +
     4 * |Λ| * B^2*w^2:=by
 dsimp only
 have hA:=hκ.le.trans hl
 rcases lt_or_ge 0 z with hz|hz
 · rw [max_eq_left hz.le,posSlope,if_pos hz,one_mul]
   have h₁:=mul_le_mul_of_nonneg_right hl (sq_nonneg (c*(σ*g)))
   have h₂:4*A*(e*z)^2≤4 * |Λ| * B^2*z^2:=by
     rw [mul_pow,← mul_assoc]
     exact mul_le_mul_of_nonneg_right
       (mul_le_mul (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self _)) (by norm_num))
         (sq_le_sq.mpr (he.trans (le_abs_self _))) (sq_nonneg _) (by positivity))
       (sq_nonneg _)
   have h₃:=mul_nonneg hA (sq_nonneg (c*(σ*g)+2*(e*z)))
   linarith
 simp [posSlope,hz.not_gt,max_eq_right hz]
lemma Cutoff.cutProduct_bound (hχ:Cutoff χ D B)
   (hκ:0<κ) (σ k:ℝ) (p:E (N+1)×ℝ) (hl:κ≤ A p) (hu:A p≤Λ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :
   κ*(∑ i,(χ p.1*excessGrad u g σ k p i)^2) ≤
     2*(σ*cutProduct χ (fun p i=>A p*g p i) (Sobolev.excess u σ k)
       (excessGrad u g σ k) p) +
     (N+1:ℝ)*(4 * |Λ| * B^2)*(Sobolev.excess u σ k p)^2:=by
 have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
   cut_young_real hκ hl hu (hχ.slope p.1 i) σ (σ*u p-k) (g p i) (χ p.1))
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
 unfold cutProduct blockProduct cutSource cutForce cutGradient cutValue
 rw [Finset.sum_mul,mul_assoc (N+1:ℝ),mul_left_comm (N+1:ℝ)]
 exact hh
lemma setIntegral_shrink {X:Type*} [MeasurableSpace X] {μ:Measure X}
   {S W:Set X} {f:X→ℝ} (hs:S⊆ W) (hm:MeasurableSet S) (hw:MeasurableSet W)
   (h:∀ x∈ W,x∉ S→ f x=0) :
   (∫ x in W,f x ∂μ)=∫ x in S,f x ∂μ:=by
 have he:=setIntegral_eq_integral_of_ae_compl_eq_zero (μ:=μ.restrict W) (s:=S)
   (f:=f) ((ae_restrict_mem hw).mono fun x hx=>h x hx)
 rw [Measure.restrict_restrict hm,inter_eq_self_of_subset_left hs] at he
 exact he.symm
lemma Cutoff.product_shrink {S:Set (E (N+1))} (_hχ:Cutoff χ D B)
   (hs:S⊆Ω) (hm:MeasurableSet S) (hw:MeasurableSet Ω)
   (hz:∀ x∈Ω,x∉ S→ x∉ tsupport χ) :
   (∫ p in Ω ×ˢ Ioo a b,σ*cutProduct χ F v d p) =
     ∫ p in S ×ˢ Ioo a b,σ*cutProduct χ F v d p:=by
 apply setIntegral_shrink (Set.prod_mono hs Subset.rfl) (hm.prod measurableSet_Ioo)
   (hw.prod measurableSet_Ioo)
 intro p hp hp'
 have h₀:=Sobolev.cutoff_zero (hz _ hp.1 (fun hx=>hp' ⟨hx,hp.2⟩))
 simp [cutProduct,blockProduct,cutValue,cutForce,h₀]
lemma Cutoff.energy_shrink {S:Set (E (N+1))} (hχ:Cutoff χ D B)
   (hs:S⊆Ω) (hm:MeasurableSet S) (hw:MeasurableSet Ω)
   (hz:∀ x∈Ω,x∉ S→ x∉ tsupport χ) {f:E (N+1)→ℝ}
   (hf:MemLp f 2 (volume.restrict Ω)) :
   (∫ x in Ω,(χ x*f x)^2)≤∫ x in S,f x^2:=by
 rw [setIntegral_shrink (f:=fun x=>(χ x*f x)^2) hs hm hw (fun x hx hx'=>by simp [Sobolev.cutoff_zero (hz x hx hx')])]
 have hfs:=hf.mono_measure (Measure.restrict_mono hs le_rfl)
 have hg:=Sobolev.mul_memLp_two hχ.smooth.continuous.aestronglyMeasurable hχ.abs_bound hfs
 exact integral_mono hg.integrable_sq hfs.integrable_sq (fun x=>sq_le_sq.mpr
   (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hχ.abs_bound _)))
lemma Cutoff.energy_plateau {S:Set (E (N+1))} (hχ:Cutoff χ D B)
   (hs:S⊆Ω) (hm:MeasurableSet S) (ho:∀ x∈ S,χ x=1)
   {f:E (N+1)→ℝ} (hf:MemLp f 2 (volume.restrict Ω)) :
   (∫ x in S,f x^2)≤∫ x in Ω,(χ x*f x)^2:=by
 have hg:=Sobolev.mul_memLp_two hχ.smooth.continuous.aestronglyMeasurable hχ.abs_bound hf
 refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hs le_rfl)
   (Eventually.of_forall fun x=>sq_nonneg _) hg.integrable_sq)
 apply le_of_eq
 apply integral_congr_ae
 filter_upwards [ae_restrict_mem hm] with x hx
 simp only [ho x hx,one_mul]
end Parabolic
end
section
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T:ℝ}
   {u₀:E (N+1)→ℝ} {u φ ψ A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {a b:ℝ} {φ₀:E (N+1)→ℝ} {η:ℝ→ℝ}
   {F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
variable {D:Set (E (N+1))} {χ:E (N+1)→ℝ} {B:ℝ}
variable {v:E (N+1)×ℝ→ℝ} {d:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {κ Λ σ k s t:ℝ}
lemma Cutoff.gradient_plateau {S:Set (E (N+1))} (hχ:Cutoff χ D B)
   (hs:S⊆Ω) (hm:MeasurableSet S) (ho:∀ x∈ S,χ x=1)
   (hd:∀ i,MemLp (fun p=>d p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   (∑ i,∫ p in S ×ˢ Ioo a b,d p i^2) ≤
     ∫ p in Ω ×ˢ Ioo a b,∑ i,(χ p.1*d p i)^2:=by
 have hI (i):IntegrableOn (fun p=>(χ p.1*d p i)^2) (Ω ×ˢ Ioo a b) :=
   (hχ.value_l2 (hd i)).integrable_sq
 rw [integral_finsetSum _ (fun i _=>hI i)]
 apply Finset.sum_le_sum
 intro i _
 refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono (Set.prod_mono hs Subset.rfl)
   le_rfl) (Eventually.of_forall fun x=>sq_nonneg _) (hI i))
 apply le_of_eq
 apply integral_congr_ae
 filter_upwards [ae_restrict_mem (hm.prod measurableSet_Ioo)] with p hp
 simp only [ho p.1 hp.1,one_mul]
lemma Cutoff.flux_lower {S:Set (E (N+1))} (hχ:Cutoff χ D B)
   (hs:S⊆Ω) (hm:MeasurableSet S) (ho:∀ x∈ S,χ x=1)
   (hA:Elliptic (volume.restrict (Ω ×ˢ Ioo a b)) A κ Λ)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hv:MemLp (Sobolev.excess u σ k) 2 (volume.restrict (Ω ×ˢ Ioo a b)))
   (hd:∀ i,MemLp (fun p=>excessGrad u g σ k p i) 2 (volume.restrict (Ω ×ˢ Ioo a b))) :
   κ*(∑ i,∫ p in S ×ˢ Ioo a b,excessGrad u g σ k p i^2) ≤
     2*(∫ p in Ω ×ˢ Ioo a b,σ*cutProduct χ (fun p i=>A p*g p i)
       (Sobolev.excess u σ k) (excessGrad u g σ k) p) +
     (N+1:ℝ)*(4 * |Λ| * B^2) * ∫ p in Ω ×ˢ Ioo a b,(Sobolev.excess u σ k p)^2:=by
 let C:=(N+1:ℝ)*(4 * |Λ| * B^2)
 let P:=cutProduct χ (fun p i=>A p*g p i) (Sobolev.excess u σ k) (excessGrad u g σ k)
 let I:=Ω ×ˢ Ioo a b
 have h₁:IntegrableOn (fun p=>∑ i,(χ p.1*excessGrad u g σ k p i)^2) I :=
   integrable_finsetSum _ fun i _=>(hχ.value_l2 (hd i)).integrable_sq
 have h₂:IntegrableOn (fun p=>2*(σ*P p)) I :=
   ((hχ.cutProduct_integrable (F:=fun p i=>A p*g p i)
     (fun i=>hA.mul (hg i)) hv hd).const_mul σ).const_mul 2
 have h₃:=hv.integrable_sq.const_mul C
 refine (mul_le_mul_of_nonneg_left (hχ.gradient_plateau hs hm ho hd) hA.positive.le).trans ?_
 have hh:(∫ p in I,κ*(∑ i,(χ p.1*excessGrad u g σ k p i)^2)) ≤
     ∫ p in I,2*(σ*P p)+C*(Sobolev.excess u σ k p)^2:=by
   apply integral_mono_ae (h₁.const_mul κ) (h₂.add h₃)
   filter_upwards [hA.bounds] with p hp
   exact hχ.cutProduct_bound hA.positive σ k p hp.1 hp.2 u g
 rw [integral_add h₂ h₃,integral_const_mul κ,integral_const_mul 2,integral_const_mul C] at hh
 exact hh
lemma Elliptic.restrict_measure {X:Type*} [MeasurableSpace X] {μ ν:Measure X} {A:X→ℝ}
   (hA:Elliptic μ A κ Λ) (hm:ν≤μ):Elliptic ν A κ Λ :=
 ⟨hA.measurable.mono_measure hm,hA.positive,ae_mono hm hA.bounds⟩
theorem LocalEq.caccioppoli {P Q:Set (E (N+1))}
   (h:LocalEq Ω D (Ioo a b) u (fun p i=>A p*g p i))
   (hΩ:Bornology.IsBounded (Ω∩D)) (ho:IsOpen (Ω∩D)) (hab:a< b)
   (hu:Sobolev.SliceGraph (Ω∩D) (Ioo a b) u g)
   (hA:Elliptic (volume.restrict ((Ω∩D) ×ˢ Ioo a b)) A κ Λ)
   (hχ:Cutoff χ D B) (hp:MeasurableSet P) (hq:MeasurableSet Q)
   (hpq:P⊆ Q) (hqd:Q⊆Ω∩D) (h₁:∀ x∈ P,χ x=1)
   (h₀:∀ x∈Ω∩D,x∉ Q→ x∉ tsupport χ) (σ k:ℝ) :
   ∀ᵐ s ∂volume.restrict (Ioo a b),∀ᵐ t ∂volume.restrict (Ioo a b),s< t →
     (∫ x in P,Sobolev.excess u σ k (x,t)^2) +
       κ*(∑ i,∫ p in P ×ˢ Ioo s t,excessGrad u g σ k p i^2) ≤
     (∫ x in Q,Sobolev.excess u σ k (x,s)^2) +
       (N+1:ℝ)*(4 * |Λ| * B^2) * ∫ p in Q ×ˢ Ioo s t,Sobolev.excess u σ k p^2:=by
 let w:=Sobolev.excess u σ k
 let d:=excessGrad u g σ k
 let F:=fun p i=>A p*g p i
 have hF i:MemLp (fun p=>F p i) 2 (volume.restrict ((Ω∩D) ×ˢ Ioo a b)) :=
   hA.mul (hu.2.1 i)
 have hw:=excess_graph hΩ (Metric.isBounded_Ioo a b) hu σ k
 have he:=h.cut_energy hΩ ho hab hu hF hχ σ k
 filter_upwards [he,hw.2.2,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=a) (b:=b))] with s hs hs' hs''
 filter_upwards [hs,hw.2.2,ae_restrict_mem (μ:=volume)
   (measurableSet_Ioo (a:=a) (b:=b))] with t ht ht' ht''
 intro hst
 have hm:volume.restrict ((Ω∩D) ×ˢ Ioo s t) ≤
     (volume.restrict ((Ω∩D) ×ˢ Ioo a b):Measure (E (N+1)×ℝ)) :=
   Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo hs''.1.le ht''.2.le)) le_rfl
 have hm':volume.restrict (Q ×ˢ Ioo s t) ≤
     (volume.restrict ((Ω∩D) ×ˢ Ioo a b):Measure (E (N+1)×ℝ)) :=
   Measure.restrict_mono (Set.prod_mono hqd (Ioo_subset_Ioo hs''.1.le ht''.2.le)) le_rfl
 have hgr:=hχ.flux_lower hpq hp h₁ (hA.restrict_measure hm')
   (fun i=>(hu.2.1 i).mono_measure hm') (hw.1.mono_measure hm')
   (fun i=>(hw.2.1 i).mono_measure hm')
 have hval:=hχ.energy_plateau (hpq.trans hqd) hp h₁ ht'.1
 have hinit:=hχ.energy_shrink hqd hq ho.measurableSet h₀ hs'.1
 have hi:=hχ.cutProduct_integral (F:=F) (v:=w) (d:=d)
   (fun i=>(hF i).mono_measure hm) (hw.1.mono_measure hm)
   (fun i=>(hw.2.1 i).mono_measure hm) σ
 have hi':=hχ.product_shrink (F:=F) (v:=w) (d:=d) (σ:=σ) (a:=s) (b:=t)
   hqd hq ho.measurableSet h₀
 have hh:=ht hst
 unfold w d F at hi hi'
 rw [hi,hi'] at hh
 linarith only [hgr,hval,hinit,hh]
end Parabolic
end
section
namespace Parabolic
open Sobolev
theorem exists_track_constant (N:ℕ) (κ Λ:ℝ) (hκ:0<κ) :
   ∃ C:ℝ,1≤ C∧∀ (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
     (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ)
     (A:E (N+1)×ℝ→ℝ),
     IsOpen Ω→0< R→ LocalGraph (patch Ω z.1 R) (tWindow z R) u g →
     Elliptic (volume.restrict (cyl Ω z R)) A κ Λ →
     LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>A p*g p i) →
     ∀ σ k:ℝ,DGTrack Ω z R (excess u σ k) (excessGrad u g σ k) C:=by
 obtain ⟨M,_hM,hcut⟩:=spatial_cutoff N
 let C:=max 1 (max κ⁻¹ ((N+1:ℝ)*(4 * |Λ| * M^2)))
 have hC:1≤ C:=le_max_left _ _
 have h₁:C⁻¹≤κ:=by
   have hle:κ⁻¹≤ C:=(le_max_left _ _).trans (le_max_right _ _)
   simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hκ) hle
 have h₂:(N+1:ℝ)*(4 * |Λ| * M^2)≤ C:=(le_max_right _ _).trans (le_max_right _ _)
 refine ⟨C,hC,?_⟩
 intro Ω z R u g A ho hR hu hA he
 have hΩ:Bornology.IsBounded (patch Ω z.1 R):=(isBounded_ball).subset inter_subset_right
 have hΩ':IsOpen (patch Ω z.1 R):=ho.inter isOpen_ball
 have hI:Bornology.IsBounded (tWindow z R):=isBounded_Ioo _ _
 have ha:z.2-R^2< z.2:=sub_lt_self _ (sq_pos_of_pos hR)
 have hv:=hu.sliceGraph hΩ hI
 intro σ k
 have hw:=excess_graph hΩ hI hv σ k
 refine ⟨hw,?_⟩
 intro r d hr hrd hd
 obtain ⟨χ,hχ,hc,hs,hb,hp,hg⟩:=hcut z.1 r d hr hrd
 have ht:Cutoff χ (ball z.1 R) (M/(d-r)) :=
   ⟨hχ,hc,hs.trans (ball_subset_ball hd.le),hb,hg⟩
 have hpq:patch Ω z.1 r⊆ patch Ω z.1 d :=
   inter_subset_inter_right _ (ball_subset_ball hrd.le)
 have hqd:patch Ω z.1 d⊆ patch Ω z.1 R :=
   inter_subset_inter_right _ (ball_subset_ball hd.le)
 have hm (r):MeasurableSet (patch Ω z.1 r):=(ho.inter isOpen_ball).measurableSet
 have h:=he.caccioppoli hΩ hΩ' ha hv hA ht (hm r) (hm d) hpq hqd
   (fun x hx=>hp x hx.2) (fun _ hx hn hχ=>hn ⟨hx.1,hs hχ⟩) σ k
 filter_upwards [h] with a h
 filter_upwards [h] with b h
 intro hab
 have hscale:(N+1:ℝ)*(4 * |Λ| * (M/(d-r))^2)≤ C/(d-r)^2:=by
   rw [div_pow,← mul_div_assoc,← mul_div_assoc]
   exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
 refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁
   (Finset.sum_nonneg fun i _=>integral_nonneg fun p=>sq_nonneg _))) ?_
 exact (h hab).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hscale
   (integral_nonneg fun p=>sq_nonneg _)))
theorem exists_dg_constant (N:ℕ) (κ Λ:ℝ) (hκ:0<κ) :
   ∃ C:ℝ,1≤ C∧∀ (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
     (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ)
     (A:E (N+1)×ℝ→ℝ),
     IsOpen Ω→0< R→ LocalGraph (patch Ω z.1 R) (tWindow z R) u g →
     Elliptic (volume.restrict (cyl Ω z R)) A κ Λ →
     LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>A p*g p i) →
     DGClass Ω z R u C:=by
 obtain ⟨C,hC,ht⟩:=exists_track_constant N κ Λ hκ
 refine ⟨C,hC,?_⟩
 intro Ω z R u g A ho hR hu hA he
 exact ⟨hu.1,fun σ _ k=>⟨excessGrad u g σ k,ht Ω z R u g A ho hR hu hA he σ k⟩⟩
end Parabolic
end
end
end
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
section
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section LocalAlgebra
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
 {f j:X→ℝ} {p q:ℕ→ X→ℝ}
theorem squareLimit_sub (hf:MemLp f 2 μ) (hp:∀ n,MemLp (p n) 2 μ)
   (hj:MemLp j 2 μ) (hq:∀ n,MemLp (q n) 2 μ)
   (ht:Tendsto (fun n=>∫ x,(p n x-f x)^2 ∂μ) atTop (𝓝 0))
   (hs:Tendsto (fun n=>∫ x,(q n x-j x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun n=>∫ x,(p n x-q n x-(f x-j x))^2 ∂μ) atTop (𝓝 0):=by
 have hh:=((asL2_tendsto_iff p hp hf).mpr ht).sub ((asL2_tendsto_iff q hq hj).mpr hs)
 apply (asL2_tendsto_iff (fun n=>p n-q n) (fun n=>(hp n).sub (hq n)) (hf.sub hj)).mp
 simp only [asL2_sub (hp _) (hq _),asL2_sub hf hj]
 exact hh
theorem squareLimit_smul (a:ℝ) (hf:MemLp f 2 μ) (hp:∀ n,MemLp (p n) 2 μ)
   (ht:Tendsto (fun n=>∫ x,(p n x-f x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun n=>∫ x,(a*p n x-a*f x)^2 ∂μ) atTop (𝓝 0):=by
 have hh:=((asL2_tendsto_iff p hp hf).mpr ht).const_smul a
 apply (asL2_tendsto_iff (fun n=>a•p n) (fun n=>(hp n).const_smul a) (hf.const_smul a)).mp
 simp only [asL2_smul a (hp _),asL2_smul a hf]
 exact hh
theorem squareLimit_restrict {S W:Set X} (h:W⊆ S)
   (hf:MemLp f 2 (μ.restrict S)) (hp:∀ n,MemLp (p n) 2 (μ.restrict S))
   (ht:Tendsto (fun n=>∫ x in S,(p n x-f x)^2 ∂μ) atTop (𝓝 0)) :
   Tendsto (fun n=>∫ x in W,(p n x-f x)^2 ∂μ) atTop (𝓝 0):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
   (fun _=>integral_nonneg fun _=>sq_nonneg _) ?_
 exact fun n=>setIntegral_mono_set ((hp n).sub hf).integrable_sq
   (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>@h _)
end LocalAlgebra
section LocalGraphAlgebra
theorem LocalGraph.restrict (hu:LocalGraph D I u g)
   (hb:Bornology.IsBounded (D ×ˢ I)) (hD:D'⊆ D) (hI:I'⊆ I) :
   LocalGraph D' I' u g:=by
 have h:=Set.prod_mono hD hI
 obtain ⟨h₁,h₂,F,hF,h₃,h₄⟩:=hu
 exact ⟨h₁.mono_measure (Measure.restrict_mono h le_rfl),
   fun i=>(h₂ i).mono_measure (Measure.restrict_mono h le_rfl),F,hF,
   squareLimit_restrict h h₁ (fun n=>contL2 hb (hF n).continuous) h₃,
   fun i=>squareLimit_restrict h (h₂ i)
     (fun n=>contL2 hb (continuous_partialX (hF n) i)) (h₄ i)⟩
theorem LocalGraph.sub (hu:LocalGraph D I u g) (hv:LocalGraph D I v G)
   (hb:Bornology.IsBounded (D ×ˢ I)):LocalGraph D I (u-v) (g-G):=by
 obtain ⟨hu,hg,F,hF,ht,hs⟩:=hu
 obtain ⟨hv,hG,H,hH,he,hj⟩:=hv
 refine ⟨hu.sub hv,fun i=>(hg i).sub (hG i),fun n=>F n-H n,
   fun n=>(hF n).sub (hH n),
   squareLimit_sub hu (fun n=>contL2 hb (hF n).continuous)
     hv (fun n=>contL2 hb (hH n).continuous) ht he, ?_⟩
 intro i
 have hsub (n:ℕ) (p:E (N+1)×ℝ):partialX (F n-H n) p i =
     partialX (F n) p i-partialX (H n) p i:=by
   rw [partialX,fderiv_sub ((hF n).differentiable one_ne_zero p)
     ((hH n).differentiable one_ne_zero p)]
   rfl
 simp only [hsub,Pi.sub_apply]
 exact squareLimit_sub (hg i) (fun n=>contL2 hb (continuous_partialX (hF n) i))
   (hG i) (fun n=>contL2 hb (continuous_partialX (hH n) i)) (hs i) (hj i)
theorem LocalGraph.smul (hu:LocalGraph D I u g) (a:ℝ) (hb:Bornology.IsBounded (D ×ˢ I)) :
   LocalGraph D I (a•u) (a•g):=by
 obtain ⟨hu,hg,F,hF,ht,hs⟩:=hu
 refine ⟨hu.const_smul a,fun i=>(hg i).const_smul a,fun n=>a•F n,
   fun n=>(hF n).const_smul a,
   squareLimit_smul a hu (fun n=>contL2 hb (hF n).continuous) ht, ?_⟩
 intro i
 simp only [partialX_smul,Pi.smul_apply,smul_eq_mul]
 exact squareLimit_smul a (hg i) (fun n=>contL2 hb (continuous_partialX (hF n) i)) (hs i)
end LocalGraphAlgebra
section SpatialShift
local instance spaceHaar (n:ℕ) :
   (volume:Measure (E (n+1)×ℝ)).IsAddHaarMeasure:=by
 change ((volume:Measure (E (n+1))).prod (volume:Measure ℝ)).IsAddHaarMeasure
 infer_instance
variable {S W:Set (E (N+1)×ℝ)} {w:E (N+1)×ℝ}
theorem shift_memL2 (hf:MemLp u 2 (volume.restrict W))
   (h:∀ p∈ S,p+w∈ W) :
   MemLp (fun p=>u (p+w)) 2 (volume.restrict S):=by
 have h':(fun x=>x+w) '' S⊆ W:=image_subset_iff.mpr h
 exact (hf.mono_measure (Measure.restrict_mono h' le_rfl)).comp_measurePreserving
   ((measurePreserving_add_right volume w).restrict_image_emb
     (MeasurableEquiv.addRight w).measurableEmbedding S)
theorem shift_integral (u:E (N+1)×ℝ→ℝ) (S:Set (E (N+1)×ℝ)) (w:E (N+1)×ℝ) :
   (∫ x in S,u (x+w))=∫ x in (fun y=>y+w) '' S,u x :=
 ((measurePreserving_add_right volume w).setIntegral_image_emb
   (MeasurableEquiv.addRight w).measurableEmbedding u S).symm
theorem shift_square_le (hf:MemLp u 2 (volume.restrict W))
   (h:∀ p∈ S,p+w∈ W) :
   (∫ p in S,u (p+w)^2)≤∫ p in W,u p^2:=by
 rw [shift_integral (fun p=>u p^2)]
 exact setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
   (Eventually.of_forall fun x hx=>(image_subset_iff.mpr h) hx)
theorem shift_fderiv (hφ:ContDiff ℝ 1 φ) (w p:E (N+1)×ℝ) :
   fderiv ℝ (fun x=>φ (x+w)) p=fderiv ℝ φ (p+w):=by
 have h:=((hφ.differentiable one_ne_zero) (p+w)).hasFDerivAt.comp p
   ((hasFDerivAt_id (𝕜:=ℝ) p).add_const w)
 exact h.fderiv
theorem LocalGraph.shift (hu:LocalGraph D I u g)
   (hb:Bornology.IsBounded (D ×ˢ I)) (h:∀ p∈ D' ×ˢ I',p+w∈ D ×ˢ I) :
   LocalGraph D' I' (fun p=>u (p+w)) (fun p=>g (p+w)):=by
 obtain ⟨hu,hg,F,hF,ht,hs⟩:=hu
 refine ⟨shift_memL2 hu h,fun i=>shift_memL2 (hg i) h,
   fun n p=>F n (p+w),fun n=>(hF n).comp (contDiff_id.add contDiff_const), ?_, ?_⟩
 · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
     (fun _=>integral_nonneg fun _=>sq_nonneg _)
     (fun n=>shift_square_le ((contL2 hb (hF n).continuous).sub hu) h)
 · intro i
   have h' (n:ℕ) (p:E (N+1)×ℝ) :
       partialX (fun y=>F n (y+w)) p i=partialX (F n) (p+w) i:=by
     rw [partialX,shift_fderiv (hF n)]
     rfl
   simp only [h']
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs i)
     (fun _=>integral_nonneg fun _=>sq_nonneg _)
     (fun n=>shift_square_le
       ((contL2 hb (continuous_partialX (hF n) i)).sub (hg i)) h)
theorem shift_uniform_limit {f:ℕ→ E (N+1)×ℝ→ℝ} {V:Set ℝ}
   (hu:MemLp u 2 (volume.restrict W))
   (hf:∀ n,MemLp (f n) 2 (volume.restrict W))
   (ht:Tendsto (fun n=>∫ p in W,(f n p-u p)^2) atTop (𝓝 0))
   (h:∀ t∈ V,∀ p∈ S,p+t•w∈ W) :
   TendstoUniformlyOn (fun n t=>asL2 (volume.restrict S) (fun p=>f n (p+t•w)))
     (fun t=>asL2 (volume.restrict S) (fun p=>u (p+t•w))) atTop V:=by
 rw [Metric.tendstoUniformlyOn_iff]
 intro ε hε
 filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
 intro t ht'
 rw [dist_comm,dist_eq_norm]
 apply lt_of_pow_lt_pow_left₀ 2 hε.le
 rw [← asL2_sub (shift_memL2 (hf n) (h t ht')) (shift_memL2 hu (h t ht')),
   asL2_norm_sq ((shift_memL2 (hf n) (h t ht')).sub (shift_memL2 hu (h t ht')))]
 exact (shift_square_le ((hf n).sub hu) (h t ht')).trans_lt hn
end SpatialShift
section L2Differentiation
theorem unit_slope_point {f g:ℝ→ℝ} (he:∀ t,HasDerivAt f (g t) t)
   {h:ℝ} (hh : |h| ≤ 1) (hne:h≠0) (x:ℝ) :
   ∃ y∈ Icc (x-1) (x+1),h⁻¹*(f (x+h)-f x)=g y:=by
 let F (t:ℝ):=f (x+t*h)
 have hd:∀ t,HasDerivAt F (g (x+t*h)*h) t:=by
   intro t
   have hp:=(((hasDerivAt_id' t).mul_const h).const_add x)
   simpa only [one_mul] using! (he _).comp t hp
 have hf:Differentiable ℝ F:=fun t=>(hd t).differentiableAt
 obtain ⟨t,ht,heq⟩:=exists_deriv_eq_slope F (a:=0) (b:=1) zero_lt_one
   hf.continuous.continuousOn hf.differentiableOn
 rw [(hd t).deriv] at heq
 simp only [F,one_mul,zero_mul,add_zero,sub_zero,div_one] at heq
 have htl : |t*h| ≤ 1:=by
   rw [abs_mul,abs_of_pos ht.1]
   exact (mul_le_of_le_one_right ht.1.le hh).trans ht.2.le
 refine ⟨x+t*h, ?_, ?_⟩
 · constructor <;> linarith [(abs_le.mp htl).1,(abs_le.mp htl).2]
 · rw [← heq]
   field_simp
theorem asL2_deriv_of_joint {X:Type*} [MeasurableSpace X] [MetricSpace X]
   [ProperSpace X] [OpensMeasurableSpace X] {μ:Measure X} [IsFiniteMeasureOnCompacts μ]
   {S:Set X} (hb:Bornology.IsBounded S) (hm:MeasurableSet S)
   (f g:ℝ→ X→ℝ) (hf:Continuous (Function.uncurry f))
   (hg:Continuous (Function.uncurry g))
   (hd:∀ t p,HasDerivAt (fun x=>f x p) (g t p) t) (x:ℝ) :
   HasDerivAt (fun t=>asL2 (μ.restrict S) (f t)) (asL2 (μ.restrict S) (g x)) x:=by
 let ν:=μ.restrict S
 have hF:∀ t,MemLp (f t) 2 ν:=fun t =>
   contL2 hb (hf.comp (continuous_const.prodMk continuous_id))
 have hG:MemLp (g x) 2 ν:=contL2 hb (hg.comp (continuous_const.prodMk continuous_id))
 let E (h:ℝ):=h⁻¹•(f (x+h)-f x)-g x
 have hmE (h:ℝ):MemLp (E h) 2 ν:=(((hF _).sub (hF _)).const_smul _).sub hG
 obtain ⟨C,hC⟩:=((isCompact_Icc (a:=x-1) (b:=x+1)).prod hb.isCompact_closure).exists_bound_of_continuousOn hg.continuousOn
 have hlim:Tendsto (fun h=>∫ p,E h p^2 ∂ν) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
   have hh:∀ᶠ h:ℝ in 𝓝[≠] 0, |h| < 1:=by
     exact (continuous_abs.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto.eventually
       (gt_mem_nhds (by norm_num))
   have hbnd:∀ᶠ h:ℝ in 𝓝[≠] 0,∀ᵐ p ∂ν,‖E h p^2‖ ≤ (C+C)^2:=by
     filter_upwards [hh,eventually_mem_nhdsWithin] with h h1 hne
     apply ae_restrict_of_forall_mem hm
     intro p hp
     obtain ⟨y,hy,he⟩:=unit_slope_point (f:=fun t=>f t p)
       (g:=fun t=>g t p) (fun t=>hd t p) h1.le hne x
     have h₁:‖g y p‖ ≤ C:=hC (y,p) ⟨hy,subset_closure hp⟩
     have h₂:‖g x p‖ ≤ C:=hC (x,p) ⟨⟨by linarith,by linarith⟩,subset_closure hp⟩
     change ‖(h⁻¹*(f (x+h) p-f x p)-g x p)^2‖ ≤ _
     rw [he,norm_pow]
     exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) 2
   have hpt:∀ᵐ p ∂ν,Tendsto (fun h=>E h p^2) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
     refine Eventually.of_forall fun p => ?_
     have he:Tendsto (fun h=>E h p) (𝓝[≠] (0:ℝ)) (𝓝 (g x p-g x p)) :=
       (hd x p).tendsto_slope_zero.sub tendsto_const_nhds
     simpa using he.pow 2
   have hdom:=tendsto_integral_filter_of_dominated_convergence
     (F:=fun h p=>E h p^2) (f:=fun _=>0) (μ:=ν) (fun _=>(C+C)^2)
     (Eventually.of_forall fun h=>(hmE h).integrable_sq.aestronglyMeasurable)
     hbnd (integrableOn_const hb.measure_lt_top.ne) hpt
   simpa using hdom
 have heq (h:ℝ):(∫ p,E h p^2 ∂ν) =
     ‖h⁻¹•(asL2 ν (f (x+h))-asL2 ν (f x))-asL2 ν (g x)‖^2:=by
   rw [← asL2_norm_sq (hmE h)]
   unfold E
   rw [asL2_sub (((hF _).sub (hF _)).const_smul _) hG,
     asL2_smul _ ((hF _).sub (hF _)),asL2_sub (hF _) (hF _)]
 simp_rw [heq] at hlim
 rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
 simpa [Real.sqrt_sq (norm_nonneg _),ν] using hlim.sqrt
end L2Differentiation
section DifferenceQuotients
variable {S:Set (E (N+1)×ℝ)} {V:Set ℝ}
def spatialAxis (i:Fin (N+1)):E (N+1)×ℝ:=(EuclideanSpace.single i 1,0)
def spatialQuotient {Y:Type*} [AddCommGroup Y] [Module ℝ Y]
   (i:Fin (N+1)) (t:ℝ) (f:E (N+1)×ℝ→ Y) :=
 t⁻¹•((fun p=>f (p+t•spatialAxis i))-f)
theorem smooth_translation_deriv (hφ:ContDiff ℝ 1 φ) (i:Fin (N+1))
   (hb:Bornology.IsBounded S) (hm:MeasurableSet S) (t:ℝ) :
   HasDerivAt (fun x:ℝ=>asL2 (volume.restrict S) (fun p=>φ (p+x•spatialAxis i)))
     (asL2 (volume.restrict S) (fun p=>partialX φ (p+t•spatialAxis i) i)) t:=by
 apply asL2_deriv_of_joint hb hm
   (fun x p=>φ (p+x•spatialAxis i)) (fun x p=>partialX φ (p+x•spatialAxis i) i)
 · exact hφ.continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))
 · exact (continuous_partialX hφ i).comp
     (continuous_snd.add (continuous_fst.smul continuous_const))
 · intro t p
   have h:HasDerivAt (fun x:ℝ=>p+x•spatialAxis i) (spatialAxis i) t:=by
     simpa using (((hasDerivAt_id' t).smul_const (spatialAxis i)).const_add p)
   exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
theorem LocalGraph.translation_deriv (hu:LocalGraph D I u g) (i:Fin (N+1))
   (hb:Bornology.IsBounded (D ×ˢ I)) (hm:MeasurableSet S)
   (ho:IsOpen V) (h0:(0:ℝ)∈ V)
   (h:∀ t∈ V,∀ p∈ S,p+t•spatialAxis i∈ D ×ˢ I) :
   HasDerivAt (fun x:ℝ=>asL2 (volume.restrict S) (fun p=>u (p+x•spatialAxis i)))
     (asL2 (volume.restrict S) (fun p=>g p i)) 0:=by
 obtain ⟨hu,hg,F,hF,ht,hs⟩:=hu
 have hbS:Bornology.IsBounded S:=hb.subset (fun p hp=>by simpa using h 0 h0 p hp)
 have he:=shift_uniform_limit hu (fun n=>contL2 hb (hF n).continuous) ht h
 have hd:=shift_uniform_limit (hg i)
   (fun n=>contL2 hb (continuous_partialX (hF n) i)) (hs i) h
 have hd':=hasDerivAt_of_tendstoUniformlyOn ho hd
   (f:=fun n t=>asL2 (volume.restrict S) (fun p=>F n (p+t•spatialAxis i)))
   (g:=fun t=>asL2 (volume.restrict S) (fun p=>u (p+t•spatialAxis i)))
   (Eventually.of_forall fun n t _=>smooth_translation_deriv (hF n) i hbS hm t)
   (fun t ht'=>he.tendsto_at ht') h0
 simpa only [zero_smul,add_zero] using hd'
theorem LocalGraph.quotient_tendsto (hu:LocalGraph D I u g) (i:Fin (N+1))
   (hb:Bornology.IsBounded (D ×ˢ I)) (hm:MeasurableSet S)
   (ho:IsOpen V) (h0:(0:ℝ)∈ V)
   (h:∀ t∈ V,∀ p∈ S,p+t•spatialAxis i∈ D ×ˢ I) :
   Tendsto (fun t=>asL2 (volume.restrict S) (spatialQuotient i t u))
     (𝓝[≠] (0:ℝ)) (𝓝 (asL2 (volume.restrict S) (fun p=>g p i))):=by
 have hd:=(hu.translation_deriv i hb hm ho h0 h).tendsto_slope_zero
 simp only [zero_add,zero_smul,add_zero] at hd
 have hsub:S⊆ D ×ˢ I:=fun p hp=>by simpa using h 0 h0 p hp
 have hmS:=hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)
 apply hd.congr'
 filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h0)] with t ht
 have hm':=shift_memL2 hu.1 (h t ht)
 unfold spatialQuotient
 rw [asL2_smul _ (hm'.sub hmS),asL2_sub hm' hmS]
theorem LocalGraph.quotient (hu:LocalGraph D I u g) (i:Fin (N+1)) (t:ℝ)
   (hb:Bornology.IsBounded (D ×ˢ I)) (hD:D'⊆ D) (hI:I'⊆ I)
   (h:∀ p∈ D' ×ˢ I',p+t•spatialAxis i∈ D ×ˢ I) :
   LocalGraph D' I' (spatialQuotient i t u) (spatialQuotient i t g):=by
 have hb':=hb.subset (Set.prod_mono hD hI)
 exact ((hu.shift hb h).sub (hu.restrict hb hD hI) hb').smul t⁻¹ hb'
end DifferenceQuotients
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section EquationAlgebra
variable {S:Set (E (N+1)×ℝ)}
theorem local_flux_integrable (hb:Bornology.IsBounded S)
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict S)) (hφ:ContDiff ℝ 1 φ) :
   IntegrableOn (fun p=>∑ i,F p i*partialX φ p i) S:=by
 apply integrable_finsetSum
 intro i _
 exact (hF i).integrable_mul (contL2 hb (continuous_partialX hφ i))
theorem LocalEq.sub (hu:LocalEq Ω U I u F) (hv:LocalEq Ω U I v G)
   (hb:Bornology.IsBounded ((Ω∩U) ×ˢ I))
   (hu':MemLp u 2 (volume.restrict ((Ω∩U) ×ˢ I)))
   (hv':MemLp v 2 (volume.restrict ((Ω∩U) ×ˢ I)))
   (hf:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict ((Ω∩U) ×ˢ I)))
   (hg:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict ((Ω∩U) ×ˢ I))) :
   LocalEq Ω U I (u-v) (F-G):=by
 intro φ hφ hc ht
 have hm:=contL2 (μ:=volume) hb (continuous_partialT hφ)
 have hu₁:IntegrableOn (fun p=>u p*partialT φ p) ((Ω∩U) ×ˢ I):=hu'.integrable_mul hm
 have hv₁:IntegrableOn (fun p=>v p*partialT φ p) ((Ω∩U) ×ˢ I):=hv'.integrable_mul hm
 simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
 rw [integral_sub hu₁ hv₁,integral_sub (local_flux_integrable hb hf hφ)
   (local_flux_integrable hb hg hφ),hu φ hφ hc ht,hv φ hφ hc ht]
theorem LocalEq.smul (hu:LocalEq Ω U I u F) (c:ℝ) :
   LocalEq Ω U I (c•u) (c•F):=by
 intro φ hφ hc ht
 simp only [Pi.smul_apply,smul_eq_mul,mul_assoc, ← Finset.mul_sum]
 rw [integral_const_mul,integral_const_mul,hu φ hφ hc ht]
theorem local_test_partial_zero (h:tsupport φ⊆ S) {p:E (N+1)×ℝ} (hp:p∉ S) :
   fderiv ℝ φ p=0:=by
 exact not_ne_iff.mp (fun hn=>hp (h (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
theorem local_test_time (h:tsupport φ⊆ S) (u:E (N+1)×ℝ→ℝ) :
   (∫ p in S,u p*partialT φ p)=∫ p,u p*partialT φ p:=by
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro p hp
 rw [partialT,local_test_partial_zero h hp,zero_apply,mul_zero]
theorem local_test_space (h:tsupport φ⊆ S)
   (F:E (N+1)×ℝ→ Fin (N+1)→ℝ) :
   (∫ p in S,∑ i,F p i*partialX φ p i)=∫ p,∑ i,F p i*partialX φ p i:=by
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro p hp
 simp only [partialX,local_test_partial_zero h hp,zero_apply,mul_zero,
   Finset.sum_const_zero]
theorem LocalEq.interior (hu:LocalEq Ω U I u F) (hU:U⊆Ω)
   (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) (ht:tsupport φ⊆ U ×ˢ I) :
   (∫ p,u p*partialT φ p)=∫ p,∑ i,F p i*partialX φ p i:=by
 have h:=hu φ hφ hc ht
 rw [inter_eq_self_of_subset_right hU,local_test_time ht,local_test_space ht] at h
 exact h
theorem Neumann.local_equation {u₀:E (N+1)→ℝ} (hu:Neumann Ω T u₀ u F)
   (hU:U⊆Ω) (hI:I⊆ Ioo 0 T):LocalEq Ω U I u F:=by
 intro φ hφ hc ht
 have hs:tsupport φ⊆ spaceTime Ω T:=ht.trans (Set.prod_mono hU hI)
 have hzero:∀ x:E (N+1),φ (x,0)=0:=fun x=>not_ne_iff.mp
   (fun hn=>(lt_irrefl (0:ℝ)) ((hs (subset_tsupport φ hn)).2.1))
 have h:=hu φ hφ (fun x _=>not_ne_iff.mp
   (fun hn=>(lt_irrefl T) ((hs (subset_tsupport φ hn)).2.2)))
 rw [local_test_time hs,local_test_space hs] at h
 simp only [hzero,mul_zero,integral_zero,sub_zero] at h
 rw [inter_eq_self_of_subset_right hU,local_test_time ht,local_test_space ht]
 exact h
end EquationAlgebra
section TranslatedEquation
local instance stableVolume1 (n:ℕ):(volume:Measure (E (n+1)×ℝ)).IsAddHaarMeasure:=Parabolic.spaceHaar n
theorem LocalEq.shift (hu:LocalEq Ω U I u F) (hU:U⊆Ω)
   (hU':U'⊆Ω) {w:E (N+1)×ℝ} (h:∀ p∈ U' ×ˢ I',p+w∈ U ×ˢ I) :
   LocalEq Ω U' I' (fun p=>u (p+w)) (fun p=>F (p+w)):=by
 intro φ hφ hc ht
 let ψ:=fun p=>φ (p+ -w)
 have hψ:ContDiff ℝ 1 ψ:=hφ.comp (contDiff_id.add contDiff_const)
 have hcψ:HasCompactSupport ψ:=hc.comp_homeomorph (Homeomorph.addRight (-w))
 have htψ:tsupport ψ⊆ U ×ˢ I:=by
   intro p hp
   have ht':p+ -w∈ tsupport φ :=
     (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const)) hp
   simpa only [add_assoc,neg_add_cancel,add_zero] using h (p+ -w) (ht ht')
 have he:=hu.interior hU hψ hcψ htψ
 rw [← integral_add_right_eq_self (fun p=>u p*partialT ψ p) w,
   ← integral_add_right_eq_self (fun p=>∑ i,F p i*partialX ψ p i) w] at he
 rw [inter_eq_self_of_subset_right hU',local_test_time ht,local_test_space ht]
 simpa only [partialT,partialX,ψ,shift_fderiv hφ,add_neg_cancel_right] using he
theorem LocalEq.restrict (hu:LocalEq Ω U I u F) (hU:U⊆Ω)
   (hU':U'⊆ U) (hI:I'⊆ I):LocalEq Ω U' I' u F:=by
 simpa only [add_zero] using hu.shift hU (hU'.trans hU)
   (I':=I') (w:=0) (fun p hp=>by simpa using Set.prod_mono hU' hI hp)
theorem LocalEq.quotient (hu:LocalEq Ω U I u F) (hU:U⊆Ω)
   (hb:Bornology.IsBounded (U ×ˢ I)) (hU':U'⊆ U) (hI:I'⊆ I)
   (hu':MemLp u 2 (volume.restrict (U ×ˢ I)))
   (hF:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (U ×ˢ I)))
   (i:Fin (N+1)) (t:ℝ) (h:∀ p∈ U' ×ˢ I',p+t•spatialAxis i∈ U ×ˢ I) :
   LocalEq Ω U' I' (spatialQuotient i t u) (spatialQuotient i t F):=by
 have hs:=Set.prod_mono hU' hI
 have ha:(Ω∩U') ×ˢ I'=U' ×ˢ I':=by rw [inter_eq_self_of_subset_right (hU'.trans hU)]
 apply LocalEq.smul
 apply (hu.shift hU (hU'.trans hU) h).sub (hu.restrict hU hU' hI)
 · rw [ha]
   exact hb.subset hs
 · rw [ha]
   exact shift_memL2 hu' h
 · rw [ha]
   exact hu'.mono_measure (Measure.restrict_mono hs le_rfl)
 · rw [ha]
   exact fun j=>shift_memL2 (hF j) h
 · rw [ha]
   exact fun j=>(hF j).mono_measure (Measure.restrict_mono hs le_rfl)
end TranslatedEquation
theorem int_cyl_eq (hU:ball z.1 R⊆Ω) :
   cyl Ω z R=ball z.1 R ×ˢ tWindow z R:=by
 rw [cyl,inter_eq_self_of_subset_right hU,tWindow]
theorem int_cyl_bounded (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ) :
   Bornology.IsBounded (cyl Ω z R) :=
 (Metric.isBounded_ball.subset inter_subset_right).prod (Metric.isBounded_Ioo _ _)
theorem int_cyl_measurable (hΩ:IsOpen Ω) (z:E (N+1)×ℝ) (R:ℝ) :
   MeasurableSet (cyl Ω z R) :=
 ((hΩ.inter isOpen_ball).prod isOpen_Ioo).measurableSet
theorem int_time_mono (z:E (N+1)×ℝ) (hr:0≤ r) (h:r≤ R) :
   tWindow z r⊆ tWindow z R:=by
 exact Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr h 2) z.2) le_rfl
theorem int_cyl_mono (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (hr:0≤ r) (h:r≤ R) :
   cyl Ω z r⊆ cyl Ω z R :=
 Set.prod_mono (inter_subset_inter_right _ (ball_subset_ball h)) (int_time_mono z hr h)
theorem int_cyl_shift (z:E (N+1)×ℝ) (hr:0< r) (h:r≤ R/2)
   (i:Fin (N+1)) (t:ℝ) (ht:t∈ Ioo (-(R/2)) (R/2)) :
   ∀ p∈ ball z.1 r ×ˢ tWindow z r,p+t•spatialAxis i∈ ball z.1 R ×ˢ tWindow z R:=by
 intro p hp
 constructor
 · have h₁:=Metric.mem_ball.mp hp.1
   have h₂:=(abs_lt.mpr ht : |t| < R/2)
   have h₃:dist (p+t•spatialAxis i).1 p.1 = |t| := by
     simp only [spatialAxis,Prod.fst_add,Prod.smul_fst,dist_eq_norm,add_sub_cancel_left,
       norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]
   exact Metric.mem_ball.mpr ((dist_triangle _ p.1 _).trans_lt (by linarith))
 · simpa only [spatialAxis,Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using
     int_time_mono z hr.le (show r≤ R by linarith) hp.2
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section CylinderLimits
theorem int_cyl_finite (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ) :
   IsFiniteMeasure (volume.restrict (cyl Ω z r)) :=
 ⟨by rw [Measure.restrict_apply_univ]; exact (int_cyl_bounded Ω z r).measure_lt_top⟩
theorem int_campE_asL2 (hu:MemLp u 2 (volume.restrict (cyl Ω z r))) :
   campE Ω z r u =
     ‖asL2 (volume.restrict (cyl Ω z r)) u -
       (⟪asL2 (volume.restrict (cyl Ω z r)) u,
           asL2 (volume.restrict (cyl Ω z r)) (fun _=>(1:ℝ))⟫ /
         volume.real (cyl Ω z r))•asL2 (volume.restrict (cyl Ω z r)) (fun _=>(1:ℝ))‖ ^ 2:=by
 let _:=int_cyl_finite Ω z r
 have h1:MemLp (fun _=>(1:ℝ)) 2 (volume.restrict (cyl Ω z r)):=memLp_const 1
 rw [asL2_inner hu h1, ← asL2_smul _ h1, ← asL2_sub hu (h1.const_smul _),
   asL2_norm_sq (hu.sub (h1.const_smul _))]
 simp only [campE,cylMean,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]
theorem int_campE_tendsto {w:ℝ→ E (N+1)×ℝ→ℝ}
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r)))
   (hw:∀ᶠ t in 𝓝[≠] (0:ℝ),MemLp (w t) 2 (volume.restrict (cyl Ω z r)))
   (ht:Tendsto (fun t=>asL2 (volume.restrict (cyl Ω z r)) (w t))
     (𝓝[≠] (0:ℝ)) (𝓝 (asL2 (volume.restrict (cyl Ω z r)) u))) :
   Tendsto (fun t=>campE Ω z r (w t)) (𝓝[≠] (0:ℝ)) (𝓝 (campE Ω z r u)):=by
 rw [int_campE_asL2 hu]
 refine Tendsto.congr' ?_ ((ht.sub (((ht.inner tendsto_const_nhds).div_const _).smul
   tendsto_const_nhds)).norm.pow 2)
 filter_upwards [hw] with t h
 exact (int_campE_asL2 h).symm
theorem LocalGraph.quotient_campE (hu:LocalGraph (ball z.1 R) (tWindow z R) u g)
   (hΩ:IsOpen Ω) (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R/2)
   (i:Fin (N+1)) :
   Tendsto (fun t=>campE Ω z r (spatialQuotient i t u)) (𝓝[≠] (0:ℝ))
     (𝓝 (campE Ω z r (fun p=>g p i))):=by
 have hm:=int_cyl_measurable hΩ z r
 have hh:r≤ R:=by linarith
 have h':=ball_subset_ball (x:=z.1) hh
 have ht:=int_time_mono z hr.le hh
 have hb:Bornology.IsBounded (ball z.1 R ×ˢ tWindow z R) :=
   Metric.isBounded_ball.prod (Metric.isBounded_Ioo _ _)
 have h0:(0:ℝ)∈ Ioo (-(R/2)) (R/2):=⟨by linarith,by linarith⟩
 apply int_campE_tendsto
 · rw [int_cyl_eq (h'.trans hU)]
   exact (hu.2.1 i).mono_measure (Measure.restrict_mono (Set.prod_mono h' ht) le_rfl)
 · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)] with t ht'
   rw [int_cyl_eq (h'.trans hU)]
   exact (hu.quotient i t hb h' ht (int_cyl_shift z hr h i t ht')).1
 · apply hu.quotient_tendsto i hb hm isOpen_Ioo h0
   rw [int_cyl_eq (h'.trans hU)]
   exact int_cyl_shift z hr h i
end CylinderLimits
def InteriorDG (N:ℕ) (κ Λ L:ℝ):Prop :=
 ∀ (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (A:E (N+1)×ℝ→ℝ),
   IsOpen Ω→0< R→ LocalGraph (patch Ω z.1 R) (tWindow z R) u g →
   Elliptic (volume.restrict (cyl Ω z R)) A κ Λ →
   LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>A p*g p i) →
   DGClass Ω z R u L
section HomogeneousDecay
variable {κ Λ L C γ R₀:ℝ}
theorem interior_quotient_DG (hdg:InteriorDG N κ Λ L)
   (hκ:0<κ) (ha:κ≤ a) (ha':a≤Λ)
   (hΩ:IsOpen Ω) (hU:ball z.1 R⊆Ω) (hR:0< R)
   (hu:LocalGraph (ball z.1 R) (tWindow z R) u g)
   (hE:LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>a*g p i))
   (i:Fin (N+1)) (t:ℝ) (ht:t∈ Ioo (-(R/2)) (R/2)) :
   DGClass Ω z (R/2) (spatialQuotient i t u) L:=by
 have hR':=half_pos hR
 have hh:=half_le_self hR.le
 have h':=ball_subset_ball (x:=z.1) hh
 have ht':=int_time_mono z hR'.le hh
 have hb:Bornology.IsBounded (ball z.1 R ×ˢ tWindow z R) :=
   Metric.isBounded_ball.prod (Metric.isBounded_Ioo _ _)
 have hs:=int_cyl_shift z hR' le_rfl i t ht
 apply hdg Ω z (R/2) _ (spatialQuotient i t g) (fun _=>a) hΩ hR'
 · rw [patch,inter_eq_self_of_subset_right (h'.trans hU)]
   exact hu.quotient i t hb h' ht' hs
 · exact ⟨aestronglyMeasurable_const,hκ,Eventually.of_forall fun _=>⟨ha,ha'⟩⟩
 · have heq:(fun p j=>a*spatialQuotient i t g p j) =
       spatialQuotient i t (fun p j=>a*g p j):=by
     funext p j
     simp only [spatialQuotient,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
     ring
   rw [heq]
   exact hE.quotient hU hb h' ht' hu.1 (fun j=>(hu.2.1 j).const_mul a) i t hs
theorem interior_caloric_decay (hdg:InteriorDG N κ Λ L)
   (hdec:HasCampanatoDecay Ω L C γ R₀)
   (hκ:0<κ) (ha:κ≤ a) (ha':a≤Λ)
   (hΩ:IsOpen Ω) (hU:ball z.1 R⊆Ω) (hR:0< R) (h₀:R≤ R₀)
   (hu:LocalGraph (ball z.1 R) (tWindow z R) u g)
   (hE:LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>a*g p i))
   (i:Fin (N+1)) (hr:0< r) (hr':r< R/2) :
   campE Ω z r (fun p=>g p i) ≤
     C*(r/(R/2))^((N+1:ℝ)+2+2*γ)*campE Ω z (R/2) (fun p=>g p i):=by
 have hR':=half_pos hR
 have h0:(0:ℝ)∈ Ioo (-(R/2)) (R/2):=⟨neg_lt_zero.mpr hR',hR'⟩
 apply le_of_tendsto_of_tendsto (hu.quotient_campE hΩ hU hr hr'.le i)
   ((hu.quotient_campE hΩ hU hR' le_rfl i).const_mul _)
 filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)] with t ht
 exact hdec z (subset_closure (hU (mem_ball_self hR))) (R/2) hR'
   ((half_le_self hR.le).trans h₀) _ (interior_quotient_DG hdg hκ ha ha' hΩ hU hR hu hE i t ht)
   r hr hr'
end HomogeneousDecay
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section FrozenSource
variable {κ Λ:ℝ} {Y:E (N+1)×ℝ→ Fin (N+1)→ℝ}
theorem LocalEq.congr_flux (hu:LocalEq Ω U I u F)
   (h:∀ᵐ p ∂volume.restrict ((Ω∩U) ×ˢ I),F p=G p):LocalEq Ω U I u G:=by
 intro φ hφ hc ht
 rw [hu φ hφ hc ht]
 exact integral_congr_ae (h.mono fun p hp=>by simp only [hp])
theorem int_equation_const (hb:Bornology.IsBounded Ω) (hU:U⊆Ω) (hI:I⊆ Ioo 0 T)
   (c:Fin (N+1)→ℝ):LocalEq Ω U I 0 (fun _=>c):=by
 intro φ hφ hc ht
 have hs:tsupport φ⊆ spaceTime Ω T:=ht.trans (Set.prod_mono hU hI)
 rw [inter_eq_self_of_subset_right hU,local_test_space ht, ← local_test_space hs]
 simp only [Pi.zero_apply,zero_mul,integral_zero]
 rw [integral_finsetSum]
 · symm
   apply Finset.sum_eq_zero
   intro i _
   have h:=smooth_spatial_ibp (φ:=fun _=>c i) contDiff_const hφ hc hs i
   simpa only [partialX,fderiv_const_apply,zero_apply,zero_mul,integral_zero,neg_zero] using h
 · intro i _
   exact (memL2_cyl hb (continuous_const (y:=c i))).integrable_mul (memL2_dx hb hφ i)
theorem LocalEq.sub_const (hu:LocalEq Ω U I u F) (hb:Bornology.IsBounded Ω)
   (hU:U⊆Ω) (hI:I⊆ Ioo 0 T) (hu':MemLp u 2 (volume.restrict (U ×ˢ I)))
   (hf:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (U ×ˢ I))) (c:Fin (N+1)→ℝ) :
   LocalEq Ω U I u (F-fun _=>c):=by
 have hb':=(cylinder_bounded hb T).subset (Set.prod_mono hU hI)
 have h₁:(Ω∩U) ×ˢ I=U ×ˢ I:=by rw [inter_eq_self_of_subset_right hU]
 simpa only [sub_zero] using hu.sub (int_equation_const hb hU hI c)
   (by rw [h₁]; exact hb') (by rw [h₁]; exact hu') (MemLp.zero)
   (by rw [h₁]; exact hf) (fun i=>by rw [h₁]; exact contL2 hb' continuous_const)
def int_energy (S:Set (E (N+1)×ℝ)) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :=
 ∑ i,∫ p in S,(g p i)^2
theorem int_energy_nonneg (S:Set (E (N+1)×ℝ)) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :
   0≤ int_energy S g:=Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
theorem int_energy_mono {S W:Set (E (N+1)×ℝ)} (hs:S⊆ W)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict W)) :
   int_energy S g≤ int_energy W g :=
 Finset.sum_le_sum fun i _=>setIntegral_mono_set (hg i).integrable_sq
   (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>@hs _)
theorem int_energy_indicator {S W:Set (E (N+1)×ℝ)} (hs:S⊆ W) (hm:MeasurableSet S)
   (F:E (N+1)×ℝ→ Fin (N+1)→ℝ) :
   int_energy W (fun p i=>S.indicator (fun q=>F q i) p)=int_energy S F:=by
 apply Finset.sum_congr rfl
 intro i _
 have heq:(fun p=>S.indicator (fun q=>F q i) p^2) =
     S.indicator (fun p=>F p i^2):=by
   funext p
   by_cases h:p∈ S <;> simp [h]
 rw [heq,integral_indicator hm,Measure.restrict_restrict_of_subset hs]
theorem int_frozen_response (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hT:0< T) (hU:U⊆Ω) (hI:I⊆ Ioo 0 T) (hm:MeasurableSet (U ×ˢ I))
   (hκ:0<κ) (ha:κ≤ a) (ha':a≤Λ)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (U ×ˢ I))) :
   ∃ y Y,LocalGraph U I y Y∧LocalEq Ω U I y (flux (fun _=>a) Y F) ∧
     int_energy (U ×ˢ I) Y≤((1+T)/min (1/2) κ)^2*int_energy (U ×ˢ I) F:=by
 let S:=U ×ˢ I
 let H:=fun p i=>S.indicator (fun q=>F q i) p
 have hs:S⊆ spaceTime Ω T:=Set.prod_mono hU hI
 have hH:∀ i,MemLp (fun p=>H p i) 2 (cylinder Ω T):=by
   intro i
   apply (memLp_indicator_iff_restrict hm).mpr
   rw [cylinder,Measure.restrict_restrict_of_subset hs]
   exact hf i
 have hell:Elliptic (cylinder Ω T) (fun _=>a) κ Λ :=
   ⟨aestronglyMeasurable_const,hκ,Eventually.of_forall fun _=>⟨ha,ha'⟩⟩
 obtain ⟨y,Y,hy,_,_,he,hen⟩:=exists_neumann hb ho.measurableSet hT hell (u₀:=0) MemLp.zero hH
 refine ⟨y,Y,LocalGraph.restrict (D:=Ω) (I:=Ioo 0 T) hy (cylinder_bounded hb T) hU hI,
   (he.local_equation hU hI).congr_flux ?_, ?_⟩
 · rw [inter_eq_self_of_subset_right hU]
   filter_upwards [ae_restrict_mem hm] with p hp
   funext i
   exact congrArg (a*Y p i + ·) (indicator_of_mem hp _)
 · have h₀:0≤∫ p in spaceTime Ω T,y p^2:=integral_nonneg fun _=>sq_nonneg _
   have h₁:int_energy (spaceTime Ω T) Y ≤
       ((1+T)/min (1/2) κ)^2*int_energy (spaceTime Ω T) H:=by
     simp only [Pi.zero_apply,zero_pow (by decide:2≠0),integral_zero,zero_add] at hen
     exact (le_add_of_nonneg_left h₀).trans hen
   unfold H at h₁
   rw [int_energy_indicator hs hm F] at h₁
   exact (int_energy_mono hs hy.2.1).trans h₁
end FrozenSource
section FrozenComparison
variable {κ Λ:ℝ} {c:Fin (N+1)→ℝ}
def int_defect (F g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (a:ℝ)
   (c:Fin (N+1)→ℝ) (p:E (N+1)×ℝ) (i:Fin (N+1)):ℝ :=
 F p i-a*g p i-c i
theorem int_frozen_comparison (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hT:0< T) (hU:U⊆Ω) (hI:I⊆ Ioo 0 T) (hm:MeasurableSet (U ×ˢ I))
   (hκ:0<κ) (ha:κ≤ a) (ha':a≤Λ)
   (hu:LocalGraph U I u g) (he:LocalEq Ω U I u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (U ×ˢ I)))
   (c:Fin (N+1)→ℝ) :
   ∃ y Y,LocalGraph U I y Y∧LocalGraph U I (u-y) (g-Y) ∧
     LocalEq Ω U I (u-y) (fun p i=>a*(g-Y) p i) ∧
     int_energy (U ×ˢ I) Y ≤
       ((1+T)/min (1/2) κ)^2*int_energy (U ×ˢ I) (int_defect F g a c):=by
 have hb':=(cylinder_bounded hb T).subset (Set.prod_mono hU hI)
 have h₁:(Ω∩U) ×ˢ I=U ×ˢ I:=by rw [inter_eq_self_of_subset_right hU]
 have hd (i:Fin (N+1)) :
     MemLp (fun p=>int_defect F g a c p i) 2 (volume.restrict (U ×ˢ I)) :=
   ((hf i).sub ((hu.2.1 i).const_mul a)).sub (contL2 hb' continuous_const)
 obtain ⟨y,Y,hy,hyE,hY⟩:=int_frozen_response hb ho hT hU hI hm hκ ha ha' hd
 refine ⟨y,Y,hy,hu.sub hy hb',?_,hY⟩
 have hE:=(he.sub_const hb hU hI hu.1 hf c).sub hyE (by rw [h₁]; exact hb')
   (by rw [h₁]; exact hu.1) (by rw [h₁]; exact hy.1)
   (fun i=>by rw [h₁]; exact (hf i).sub (contL2 hb' continuous_const))
   (fun i=>by rw [h₁]; exact ((hy.2.1 i).const_mul a).add (hd i))
 apply hE.congr_flux
 exact Eventually.of_forall fun p=>by
   funext i
   simp only [Pi.sub_apply,flux,int_defect]
   ring
theorem int_defect_pointwise {B:ℝ} {p:E (N+1)×ℝ} {i:Fin (N+1)}
   (hf:F p i=A p*g p i+G p i)
   (ha : |A p-a| ≤ B) (hg : |G p i-c i| ≤ B) :
   (int_defect F g a c p i)^2≤2*B^2*((g p i)^2+1):=by
 have h₁:((A p-a)*g p i)^2≤ B^2*(g p i)^2:=by
   rw [mul_pow]
   exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2) (sq_nonneg _)
 have h₂:=sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2
 rw [int_defect,hf,show A p*g p i+G p i-a*g p i-c i =
   (A p-a)*g p i+(G p i-c i) by ring]
 nlinarith only [h₁,h₂,sq_nonneg ((A p-a)*g p i-(G p i-c i))]
theorem int_energy_of_bound {S:Set (E (N+1)×ℝ)} {B:ℝ}
   (hb:Bornology.IsBounded S)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict S))
   (hf:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict S))
   (h:∀ᵐ p ∂volume.restrict S,∀ i,(int_defect F g a c p i)^2≤2*B^2*((g p i)^2+1)) :
   int_energy S (int_defect F g a c) ≤
     2*B^2*(int_energy S g+(N+1:ℝ)*volume.real S):=by
 let _:IsFiniteMeasure (volume.restrict S) :=
   ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
 have hd (i:Fin (N+1)) :
     MemLp (fun p=>int_defect F g a c p i) 2 (volume.restrict S) :=
   ((hf i).sub ((hg i).const_mul a)).sub (memLp_const _)
 calc
   _≤∑ i,∫ p in S,2*B^2*((g p i)^2+1) :=
     Finset.sum_le_sum fun i _=>integral_mono_ae (hd i).integrable_sq
       (((hg i).integrable_sq.add (integrable_const (1:ℝ))).const_mul _)
       (h.mono fun _ hp=>hp i)
   _=_:=by
     simp only [integral_const_mul,integral_add (hg _).integrable_sq (integrable_const (1:ℝ)),
       setIntegral_const,smul_eq_mul,mul_one, ← Finset.mul_sum,Finset.sum_add_distrib,
       Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
       Nat.cast_one,int_energy]
end FrozenComparison
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
def int_dim (N:ℕ):ℝ:=(N+1:ℝ)+2
def int_ball_vol (N:ℕ):ℝ:=volume.real (ball (0:E (N+1)) 1)
theorem int_dim_pos (N:ℕ):0< int_dim N:=by unfold int_dim; positivity
theorem int_ball_vol_pos (N:ℕ):0< int_ball_vol N:=by
 exact ENNReal.toReal_pos (ne_of_gt (isOpen_ball.measure_pos _
   (Metric.nonempty_ball.mpr zero_lt_one))) (ne_of_lt Metric.isBounded_ball.measure_lt_top)
theorem int_cyl_volume (hU:ball z.1 r⊆Ω) (hr:0< r) :
   volume.real (cyl Ω z r)=int_ball_vol N*r^int_dim N:=by
 rw [int_cyl_eq hU,tWindow]
 change ((volume:Measure (E (N+1))).prod (volume:Measure ℝ)).real _=_
 rw [measureReal_prod_prod,Real.volume_real_Ioo,sub_sub_cancel,max_eq_left (sq_nonneg r)]
 have hdim:Module.finrank ℝ (E (N+1))=N+1:=by
   unfold E
   rw [finrank_euclideanSpace,Fintype.card_fin]
 unfold Measure.real
 rw [Measure.addHaar_ball volume _ hr.le,hdim,ENNReal.toReal_mul,
   ENNReal.toReal_ofReal (pow_nonneg hr.le _),int_dim,Real.rpow_add hr,Real.rpow_two,
   show (N:ℝ)+1=((N+1:ℕ):ℝ) by simp,Real.rpow_natCast]
 unfold int_ball_vol Measure.real
 ring
theorem int_cyl_volume_pos (hU:ball z.1 r⊆Ω) (hr:0< r) :
   0< volume.real (cyl Ω z r):=by
 rw [int_cyl_volume hU hr]
 exact mul_pos (int_ball_vol_pos N) (Real.rpow_pos_of_pos hr _)
theorem int_cyl_volume_ratio (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R) :
   volume.real (cyl Ω z r)=(r/R)^int_dim N*volume.real (cyl Ω z R):=by
 have hR:=hr.trans_le h
 rw [int_cyl_volume ((ball_subset_ball h).trans hU) hr,int_cyl_volume hU hR,
   Real.div_rpow hr.le hR.le, ← mul_assoc,mul_right_comm,div_mul_cancel₀ _
     (Real.rpow_pos_of_pos hR _).ne',mul_comm]
theorem int_pdist_cyl (hr:0< r) {p:E (N+1)×ℝ} (hp:p∈ cyl Ω z r) :
   pdist p z≤2*r:=by
 have h₁:=Metric.mem_ball.mp hp.1.2
 have h₂:Real.sqrt |p.2-z.2| ≤ r:=by
   rw [abs_of_neg (sub_neg.mpr hp.2.2)]
   exact (Real.sqrt_le_iff.mpr ⟨hr.le,by linarith [hp.2.1]⟩)
 unfold pdist
 linarith
section Variance
theorem int_camp_nonneg (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (u:E (N+1)×ℝ→ℝ):0≤ campE Ω z r u :=
 integral_nonneg fun _=>sq_nonneg _
theorem int_camp_exact (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r))) (b:ℝ) :
   (∫ p in cyl Ω z r,(u p-b)^2)=campE Ω z r u +
     volume.real (cyl Ω z r)*(cylMean Ω z r u-b)^2:=by
 let _:=int_cyl_finite Ω z r
 let m:=cylMean Ω z r u
 have h₀:IntegrableOn (fun p=>u p-m) (cyl Ω z r) :=
   (hu.integrable (by norm_num)).sub (integrable_const _)
 have h₁:IntegrableOn (fun p=>(u p-m)^2) (cyl Ω z r) :=
   (hu.sub (memLp_const m)).integrable_sq
 have h₂:(∫ p in cyl Ω z r,(u p-m))=0:=by
   unfold m
   rw [integral_sub (hu.integrable (by norm_num)) (integrable_const _),setIntegral_const,
     smul_eq_mul,cylMean,mul_div_cancel₀ _
       (int_cyl_volume_pos hU hr).ne',sub_self]
 have heq:(fun p=>(u p-b)^2) =
     fun p=>(u p-m)^2+(2*(m-b))*(u p-m)+(m-b)^2:=by
   funext p
   ring
 have h₃:IntegrableOn (fun p=>(u p-m)^2+2*(m-b)*(u p-m)) (cyl Ω z r) :=
   h₁.add (h₀.const_mul _)
 rw [heq,integral_add h₃ (integrable_const _),
   integral_add h₁ (h₀.const_mul _),integral_const_mul,h₂,mul_zero,add_zero,
   setIntegral_const,smul_eq_mul]
 rfl
theorem int_camp_min (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r))) (b:ℝ) :
   campE Ω z r u≤∫ p in cyl Ω z r,(u p-b)^2:=by
 rw [int_camp_exact hU hr hu b]
 exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))
theorem int_camp_zero (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r))) :
   (∫ p in cyl Ω z r,(u p)^2)=campE Ω z r u +
     volume.real (cyl Ω z r)*(cylMean Ω z r u)^2:=by
 simpa only [sub_zero] using int_camp_exact hU hr hu 0
theorem int_camp_mono (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R))) :
   campE Ω z r u≤ campE Ω z R u:=by
 let _:=int_cyl_finite Ω z R
 have hs:=int_cyl_mono Ω z hr.le h
 have hu':=hu.mono_measure (Measure.restrict_mono hs le_rfl)
 have hb:=memLp_const (μ:=volume.restrict (cyl Ω z R)) (p:=2) (cylMean Ω z R u)
 apply (int_camp_min ((ball_subset_ball h).trans hU) hr hu' (cylMean Ω z R u)).trans
 exact setIntegral_mono_set (hu.sub hb).integrable_sq
   (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>@hs _)
theorem int_sq_sub_le {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ}
   (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
   (∫ p,(f p-g p)^2 ∂μ)≤2*(∫ p,f p^2 ∂μ)+2*(∫ p,g p^2 ∂μ):=by
 rw [← integral_const_mul, ← integral_const_mul, ← integral_add
   (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _)]
 exact integral_mono (hf.sub hg).integrable_sq
   ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _))
   (fun p=>by nlinarith only [sq_nonneg (f p+g p)])
theorem int_camp_sub (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r)))
   (hv:MemLp v 2 (volume.restrict (cyl Ω z r))) :
   campE Ω z r (u-v)≤2*campE Ω z r u+2 * ∫ p in cyl Ω z r,v p^2:=by
 let _:=int_cyl_finite Ω z r
 have hm:=memLp_const (μ:=volume.restrict (cyl Ω z r)) (p:=2) (cylMean Ω z r u)
 apply (int_camp_min hU hr (hu.sub hv) (cylMean Ω z r u)).trans
 simp only [Pi.sub_apply,sub_right_comm (u _) (v _)]
 exact int_sq_sub_le (hu.sub hm) hv
theorem int_camp_addback (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z r)))
   (hv:MemLp v 2 (volume.restrict (cyl Ω z r))) :
   campE Ω z r u≤2*campE Ω z r (u-v)+2 * ∫ p in cyl Ω z r,v p^2:=by
 have h:=int_camp_sub hU hr (hu.sub hv) hv.neg
 simpa only [sub_neg_eq_add,sub_add_cancel,Pi.neg_apply,neg_sq] using h
end Variance
theorem int_local_energy_decay (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R))) :
   (∫ p in cyl Ω z r,(u p)^2)≤2*campE Ω z R u +
     2*(r/R)^int_dim N * ∫ p in cyl Ω z R,(u p)^2:=by
 let _:=int_cyl_finite Ω z R
 let _:=int_cyl_finite Ω z r
 let m:=cylMean Ω z R u
 have hs:=int_cyl_mono Ω z hr.le h
 have hm:=memLp_const (μ:=volume.restrict (cyl Ω z R)) (p:=2) m
 have hu':=(hu.sub hm).mono_measure (Measure.restrict_mono hs le_rfl)
 have h₁:(∫ p in cyl Ω z r,(u p-m)^2)≤ campE Ω z R u :=
   setIntegral_mono_set (hu.sub hm).integrable_sq
     (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>@hs _)
 have h₂:volume.real (cyl Ω z R)*m^2≤∫ p in cyl Ω z R,(u p)^2:=by
   rw [int_camp_zero hU (hr.trans_le h) hu]
   exact le_add_of_nonneg_left (int_camp_nonneg _ _ _ _)
 have h₃:=int_sq_sub_le hu' (memLp_const (μ:=volume.restrict (cyl Ω z r)) (-m))
 simp only [Pi.sub_apply,sub_neg_eq_add,sub_add_cancel,neg_sq,setIntegral_const,
   smul_eq_mul] at h₃
 rw [int_cyl_volume_ratio hU hr h] at h₃
 have hp:=Real.rpow_nonneg (div_nonneg hr.le (hr.trans_le h).le) (int_dim N)
 exact h₃.trans (by nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp])
def int_osc (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :=
 ∑ i,campE Ω z r (fun p=>g p i)
theorem int_osc_nonneg (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (r:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :
   0≤ int_osc Ω z r g:=Finset.sum_nonneg fun _ _=>int_camp_nonneg _ _ _ _
theorem int_osc_mono (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   int_osc Ω z r g≤ int_osc Ω z R g :=
 Finset.sum_le_sum fun i _=>int_camp_mono hU hr h (hg i)
theorem int_osc_le (hU:ball z.1 R⊆Ω) (hR:0< R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   int_osc Ω z R g≤ int_energy (cyl Ω z R) g:=by
 apply Finset.sum_le_sum
 intro i _
 simpa only [sub_zero] using int_camp_min hU hR (hg i) 0
theorem int_osc_sub (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z r)))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict (cyl Ω z r))) :
   int_osc Ω z r (g-G)≤2*int_osc Ω z r g+2*int_energy (cyl Ω z r) G:=by
 unfold int_osc int_energy
 rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun i _=>int_camp_sub hU hr (hg i) (hG i)
theorem int_osc_addback (hU:ball z.1 r⊆Ω) (hr:0< r)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z r)))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict (cyl Ω z r))) :
   int_osc Ω z r g≤2*int_osc Ω z r (g-G)+2*int_energy (cyl Ω z r) G:=by
 unfold int_osc int_energy
 rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun i _=>int_camp_addback hU hr (hg i) (hG i)
theorem int_energy_decay (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   int_energy (cyl Ω z r) g≤2*int_osc Ω z R g +
     2*(r/R)^int_dim N*int_energy (cyl Ω z R) g:=by
 unfold int_osc int_energy
 rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun i _=>int_local_energy_decay hU hr h (hg i)
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
def int_src_weight (N:ℕ):ℝ:=(N+1:ℝ)*int_ball_vol N
theorem int_src_weight_nonneg (N:ℕ):0≤ int_src_weight N :=
 mul_nonneg (by positivity) (int_ball_vol_pos _).le
def int_surplus (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) :=
 int_energy (cyl Ω z R) g+int_src_weight N*R^int_dim N
def int_excess (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (α:ℝ) :=
 int_osc Ω z R g+R^α*int_surplus Ω z R g
theorem int_surplus_nonneg (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (hR:0≤ R)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):0≤ int_surplus Ω z R g :=
 add_nonneg (int_energy_nonneg _ _) (mul_nonneg (int_src_weight_nonneg _)
   (Real.rpow_nonneg hR _))
theorem int_excess_mono {α:ℝ} (hα:0≤α)
   (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   int_excess Ω z r g α≤ int_excess Ω z R g α:=by
 apply add_le_add (int_osc_mono hU hr h hg)
 apply mul_le_mul (Real.rpow_le_rpow hr.le h hα) _ (int_surplus_nonneg Ω z hr.le g)
   (Real.rpow_nonneg (hr.le.trans h) _)
 exact add_le_add (int_energy_mono (int_cyl_mono Ω z hr.le h) hg)
   (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h (int_dim_pos N).le)
     (int_src_weight_nonneg _))
theorem int_surplus_decay (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r≤ R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   int_surplus Ω z r g≤2*int_osc Ω z R g+2*(r/R)^int_dim N*int_surplus Ω z R g:=by
 have hR:=hr.trans_le h
 have hv:int_src_weight N*r^int_dim N =
     (r/R)^int_dim N*(int_src_weight N*R^int_dim N):=by
   rw [Real.div_rpow hr.le hR.le, ← mul_assoc,mul_right_comm,
     div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne',mul_comm]
 have hv':=mul_nonneg (int_src_weight_nonneg N) (Real.rpow_nonneg hr.le (int_dim N))
 unfold int_surplus
 nlinarith only [hv,hv',int_energy_decay hU hr h hg]
theorem int_osc_comparison (hU:ball z.1 R⊆Ω) (hr:0< r) (h:r< R/2)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R)))
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict (cyl Ω z R)))
   {P:ℝ} (hP:0≤ P)
   (hdec:int_osc Ω z r (g-G)≤ P*int_osc Ω z (R/2) (g-G)) :
   int_osc Ω z r g≤(4*P)*int_osc Ω z R g +
     (4*P+2)*int_energy (cyl Ω z R) G:=by
 have hr':r≤ R:=by linarith
 have hs:=int_cyl_mono Ω z hr.le hr'
 have h₁:=int_osc_addback ((ball_subset_ball hr').trans hU) hr
   (fun i=>(hg i).mono_measure (Measure.restrict_mono hs le_rfl))
   (fun i=>(hG i).mono_measure (Measure.restrict_mono hs le_rfl))
 have h₂:=int_osc_mono hU (hr.trans h) (show R/2≤ R by linarith)
   (g:=g-G) (fun i=>(hg i).sub (hG i))
 have h₃:=int_osc_sub hU (show 0< R by linarith) hg hG
 have h₄:=mul_le_mul_of_nonneg_left (h₂.trans h₃) hP
 nlinarith only [h₁,hdec,h₄,int_energy_mono hs hG]
structure IntCylinderData (Ω:Set (E (N+1))) (T:ℝ) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (g F:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (κ Λ α K:ℝ):Prop where
 space:ball z.1 R⊆Ω
 time:tWindow z R⊆ Ioo 0 T
 graph:LocalGraph (ball z.1 R) (tWindow z R) u g
 eqn:LocalEq Ω (ball z.1 R) (tWindow z R) u F
 mem:∀ i,MemLp (fun p=>F p i) 2 (volume.restrict (cyl Ω z R))
 frozen:∃ a c,κ≤ a∧a≤Λ∧∀ᵐ p ∂volume.restrict (cyl Ω z R),
     ∀ i,(int_defect F g a c p i)^2≤2*(K*R^α)^2*((g p i)^2+1)
section Oscillation
variable {κ Λ α K L C γ R₀:ℝ}
theorem IntCylinderData.grad (hd:IntCylinderData Ω T z R u g F κ Λ α K) (i:Fin (N+1)) :
   MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R)):=by
 rw [int_cyl_eq hd.space]
 exact hd.graph.2.1 i
def int_scale (N:ℕ) (C γ θ:ℝ):ℝ:=4*(C*(2*θ)^(int_dim N+2*γ))
def int_cost (T κ K:ℝ):ℝ:=((1+T)/min (1/2) κ)^2*(2*K^2)
theorem int_cost_nonneg (T κ K:ℝ):0≤ int_cost T κ K:=by unfold int_cost; positivity
theorem int_scale_nonneg (N:ℕ) (hC:0≤ C) (γ:ℝ) {θ:ℝ} (ht:0≤θ) :
   0≤ int_scale N C γ θ:=by unfold int_scale; positivity
theorem IntCylinderData.compare (hd:IntCylinderData Ω T z R u g F κ Λ α K)
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω) (hT:0< T) (hκ:0<κ)
   (hR:0< R) :
   ∃ a y Y,κ≤ a∧a≤Λ∧LocalGraph (ball z.1 R) (tWindow z R) (u-y) (g-Y) ∧
     LocalEq Ω (ball z.1 R) (tWindow z R) (u-y) (fun p i=>a*(g-Y) p i) ∧
     (∀ i,MemLp (fun p=>Y p i) 2 (volume.restrict (cyl Ω z R))) ∧
     int_energy (cyl Ω z R) Y≤ int_cost T κ K*(R^α)^2*int_surplus Ω z R g:=by
 obtain ⟨a,c,ha,ha',he⟩:=hd.frozen
 have hmem:=hd.mem
 have hm:=int_cyl_measurable ho z R
 rw [int_cyl_eq hd.space] at hmem hm
 obtain ⟨y,Y,hy,hg,heq,hY⟩:=int_frozen_comparison hb ho hT hd.space hd.time hm hκ ha ha'
   hd.graph hd.eqn hmem c
 refine ⟨a,y,Y,ha,ha',hg,heq,?_,?_⟩
 · rw [int_cyl_eq hd.space]
   exact hy.2.1
 · have h₁:=int_energy_of_bound (int_cyl_bounded Ω z R) hd.grad hd.mem he
   rw [← int_cyl_eq hd.space] at hY
   apply hY.trans
   apply (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
   rw [int_cyl_volume hd.space hR]
   unfold int_cost int_surplus int_src_weight
   exact le_of_eq (by ring)
theorem IntCylinderData.osc_decay (hd:IntCylinderData Ω T z R u g F κ Λ α K)
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω) (hT:0< T) (hκ:0<κ)
   (hdg:InteriorDG N κ Λ L) (hdec:HasCampanatoDecay Ω L C γ R₀) (hC:0≤ C)
   (hR:0< R) (h₀:R≤ R₀) {θ:ℝ} (ht:0<θ) (ht':θ<1/2) :
   int_osc Ω z (θ*R) g≤ int_scale N C γ θ*int_osc Ω z R g +
     (int_scale N C γ θ+2)*(int_cost T κ K*(R^α)^2*int_surplus Ω z R g):=by
 obtain ⟨a,y,Y,ha,ha',hg,heq,hm,hY⟩:=hd.compare hb ho hT hκ hR
 have hr:=mul_pos ht hR
 have hr':θ*R< R/2:=by linarith [mul_lt_mul_of_pos_right ht' hR]
 let P:=C*(2*θ)^(int_dim N+2*γ)
 have hP:0≤ P:=by unfold P; positivity
 have hdec':int_osc Ω z (θ*R) (g-Y)≤ P*int_osc Ω z (R/2) (g-Y):=by
   unfold int_osc
   rw [Finset.mul_sum]
   apply Finset.sum_le_sum
   intro i _
   have h:=interior_caloric_decay hdg hdec hκ ha ha' ho hd.space hR h₀ hg heq i hr hr'
   rw [show θ*R/(R/2)=2*θ by field_simp] at h
   exact h
 apply (int_osc_comparison hd.space hr hr' hd.grad hm hP hdec').trans
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hY (by positivity))
end Oscillation
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section SmallScales
variable {m κ Λ α K L C γ R₀ θ β b H:ℝ}
theorem int_small_power (A:ℝ) (hα:0<α) (hb:0< b) :
   ∀ᶠ t in 𝓝[>] (0:ℝ),A*t^α≤ b:=by
 have h:=((Real.continuous_rpow_const hα.le).tendsto 0).const_mul A
 rw [Real.zero_rpow hα.ne',mul_zero] at h
 exact ((h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)).mono
   (fun _ hx=>le_of_lt hx)
theorem int_small_theta (N:ℕ) (C:ℝ) (hα:0<α) (hγ:0<γ) :
   ∃ β θ:ℝ,0<β∧0<θ∧θ<1/2 ∧
     int_scale N C γ θ≤θ^(int_dim N+2*β)/2 ∧
     2*θ^(int_dim N+α)≤θ^(int_dim N+2*β)/2:=by
 let β:=min α γ/4
 have hb:0<β:=div_pos (lt_min hα hγ) (by norm_num)
 have h₁:0<2*γ-2*β:=by unfold β; linarith [min_le_right α γ]
 have h₂:0<α-2*β:=by unfold β; linarith [min_le_left α γ]
 have hs₁:=int_small_power (4*C*2^(int_dim N+2*γ)) h₁ (by norm_num:(0:ℝ)<1/2)
 have hs₂:=int_small_power 2 h₂ (by norm_num:(0:ℝ)<1/2)
 obtain ⟨θ,⟨ht,ht'⟩,ha,hg⟩ :=
   ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2))).and (hs₁.and hs₂)).exists
 refine ⟨β,θ,hb,ht,ht',?_,?_⟩
 · have hp:=Real.rpow_pos_of_pos ht (int_dim N+2*β)
   have h₃:θ^(int_dim N+2*γ) =
       θ^(int_dim N+2*β)*θ^(2*γ-2*β):=by
     rw [← Real.rpow_add ht]
     congr 1
     ring
   unfold int_scale
   rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) ht.le,h₃]
   nlinarith only [mul_le_mul_of_nonneg_left ha hp.le]
 · have hp:=Real.rpow_pos_of_pos ht (int_dim N+2*β)
   have h₃:θ^(int_dim N+α) =
       θ^(int_dim N+2*β)*θ^(α-2*β):=by
     rw [← Real.rpow_add ht]
     congr 1
     ring
   rw [h₃]
   nlinarith only [mul_le_mul_of_nonneg_left hg hp.le]
theorem int_small_radius (N:ℕ) (C γ K κ T β:ℝ) (hα:0<α) (ht:0<θ)
   (h₀:0< R₀):∃ ρ:ℝ,0<ρ∧ρ≤ R₀∧ρ≤1 ∧
     ∀ R:ℝ,0< R→ R≤ρ →
       (2+(int_scale N C γ θ+2)*int_cost T κ K)*R^α ≤
         θ^(int_dim N+2*β)/2:=by
 let A:=2+(int_scale N C γ θ+2)*int_cost T κ K
 have hs:=int_small_power |A| hα (half_pos (Real.rpow_pos_of_pos ht (int_dim N+2*β)))
 obtain ⟨ρ,⟨hρ,hρ'⟩,hρ''⟩ :=
   ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min h₀ zero_lt_one))).and hs).exists
 refine ⟨ρ,hρ,(lt_min_iff.mp hρ').1.le,(lt_min_iff.mp hρ').2.le,?_⟩
 intro R hR h
 exact (mul_le_mul (le_abs_self A) (Real.rpow_le_rpow hR.le h hα.le)
   (Real.rpow_nonneg hR.le _) (abs_nonneg A)).trans hρ''
end SmallScales
section Contraction
theorem int_absorb {E D E' D' S L x y z q:ℝ}
   (hE:0≤ E) (hD:0≤ D) (hS:0≤ S) (hL:0≤ L)
   (hx:0≤ x) (hy:0≤ y) (hy':y≤1)
   (hs:S≤ q/2) (ht:2*(y*z)≤ q/2)
   (hr:(2+(S+2)*L)*x≤ q/2)
   (he:E'≤ S*E+(S+2)*(L*x^2*D))
   (hd:D'≤2*E+2*z*D) :
   E'+(y*x)*D'≤ q*(E+x*D):=by
 have h₁:S+2*(y*x)≤ q:=by
   nlinarith only [hs,hr,mul_le_of_le_one_left hx hy',mul_nonneg
     (mul_nonneg (add_nonneg hS (by norm_num:(0:ℝ)≤2)) hL) hx]
 have h₂:(S+2)*L*x+2*(y*z)≤ q:=by nlinarith only [ht,hr,hx]
 exact (add_le_add he (mul_le_mul_of_nonneg_left hd (mul_nonneg hy hx))).trans
   (by nlinarith only [mul_le_mul_of_nonneg_right h₁ hE,
     mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx hD)])
variable {κ Λ α K L C γ R₀ θ β:ℝ}
theorem IntCylinderData.contract (hd:IntCylinderData Ω T z R u g F κ Λ α K)
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω) (hT:0< T) (hκ:0<κ)
   (hdg:InteriorDG N κ Λ L) (hdec:HasCampanatoDecay Ω L C γ R₀) (hC:0≤ C)
   (hR:0< R) (h₀:R≤ R₀) (hα:0<α) (ht:0<θ) (ht':θ<1/2)
   (hs:int_scale N C γ θ≤θ^(int_dim N+2*β)/2)
   (ht₁:2*θ^(int_dim N+α)≤θ^(int_dim N+2*β)/2)
   (hr:(2+(int_scale N C γ θ+2)*int_cost T κ K)*R^α≤θ^(int_dim N+2*β)/2) :
   int_excess Ω z (θ*R) g α≤θ^(int_dim N+2*β)*int_excess Ω z R g α:=by
 have ht₀:θ≤1:=by linarith
 have he:=hd.osc_decay hb ho hT hκ hdg hdec hC hR h₀ ht ht'
 have hd':=int_surplus_decay hd.space (mul_pos ht hR) (mul_le_of_le_one_left hR.le ht₀) hd.grad
 rw [mul_div_cancel_right₀ _ hR.ne'] at hd'
 unfold int_excess
 rw [Real.mul_rpow ht.le hR.le]
 apply int_absorb (int_osc_nonneg _ _ _ _) (int_surplus_nonneg _ _ hR.le _)
   (int_scale_nonneg N hC γ ht.le) (int_cost_nonneg _ _ _)
   (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg ht.le _)
   (Real.rpow_le_one ht.le ht₀ hα.le) hs _ hr he hd'
 rw [mul_comm (θ^α), ← Real.rpow_add ht]
 exact ht₁
end Contraction
theorem int_geometric_iterate {θ ρ m B:ℝ} {f:ℝ→ℝ}
   (ht:0<θ) (ht':θ<1) (hρ:0<ρ) (hm:0< m)
   (hB:f ρ≤ B) (hB':0≤ B)
   (hmono:∀ r R:ℝ,0< r→ r≤ R→ R≤ρ→ f r≤ f R)
   (hstep:∀ R:ℝ,0< R→ R≤ρ→ f (θ*R)≤θ^m*f R)
   (hr:0< r) (hr':r≤ρ) :
   f r≤(B/(θ*ρ)^m)*r^m:=by
 have hpow (n:ℕ):f (θ^n*ρ)≤(θ^n)^m*B:=by
   induction n with
   | zero =>
     simpa using hB
   | succ n ih =>
     rw [pow_succ',mul_assoc,Real.mul_rpow ht.le (pow_nonneg ht.le n),mul_assoc]
     exact (hstep _ (by positivity) (mul_le_of_le_one_left hρ.le
       (pow_le_one₀ ht.le ht'.le))).trans (mul_le_mul_of_nonneg_left ih (by positivity))
 obtain ⟨n,hl,hu⟩:=exists_nat_pow_near_of_lt_one (div_pos hr hρ)
   ((div_le_one hρ).mpr hr') ht ht'
 have hm₁:=hmono r (θ^n*ρ) hr ((div_le_iff₀ hρ).mp hu)
   (mul_le_of_le_one_left hρ.le (pow_le_one₀ ht.le ht'.le))
 have hm₂:(θ^n)^m*(θ*ρ)^m≤ r^m:=by
   rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← pow_succ]
   exact Real.rpow_le_rpow (by positivity) ((lt_div_iff₀ hρ).mp hl).le hm.le
 apply (hm₁.trans (hpow n)).trans
 rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 nlinarith only [mul_le_mul_of_nonneg_left hm₂ hB']
section InteriorIteration
variable {κ Λ α K L C γ R₀ θ β:ℝ} {S:Set (E (N+1)×ℝ)}
theorem IntCylinderData.excess_upper (hd:IntCylinderData Ω T z R u g F κ Λ α K)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T))
   (hα:0<α) (hR:0< R) (hR':R≤1) :
   int_excess Ω z R g α≤2*int_energy (spaceTime Ω T) g+int_src_weight N:=by
 have hs:cyl Ω z R⊆ spaceTime Ω T:=Set.prod_mono inter_subset_left hd.time
 have h₁:=int_energy_mono hs hg
 have h₂:=int_osc_le hd.space hR hd.grad
 have h₃:=mul_le_of_le_one_left (int_surplus_nonneg Ω z hR.le g)
   (Real.rpow_le_one hR.le hR' hα.le)
 have h₄:=mul_le_of_le_one_right (int_src_weight_nonneg N)
   (Real.rpow_le_one hR.le hR' (int_dim_pos N).le)
 unfold int_excess
 unfold int_surplus at *
 linarith
theorem exists_interior_campanato
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω) (hT:0< T) (hκ:0<κ)
   (hdg:InteriorDG N κ Λ L) (hdec:HasCampanatoDecay Ω L C γ R₀)
   (hC:0≤ C) (hγ:0<γ) (h₀:0< R₀)
   (hα:0<α) (hR:0< R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (cylinder Ω T))
   (hd:∀ z∈ S,∀ r:ℝ,0< r→ r≤ R→ IntCylinderData Ω T z r u g F κ Λ α K) :
   ∃ β M ρ:ℝ,0<β∧0≤ M∧0<ρ∧ρ≤ R ∧
     ∀ z∈ S,∀ r:ℝ,0< r→ r≤ρ→∀ i,
       campE Ω z r (fun p=>g p i)≤ M*r^((N+1:ℝ)+2+2*β):=by
 obtain ⟨β,θ,hβ,ht,ht',hs,ht₁⟩:=int_small_theta N C hα hγ
 obtain ⟨ρ,hρ,hρ',hρ₁,hr₀⟩:=int_small_radius N C γ K κ T β hα ht (lt_min h₀ hR)
 have hρ₀:=(le_min_iff.mp hρ').1
 have hρR:=(le_min_iff.mp hρ').2
 let B:=2*int_energy (spaceTime Ω T) g+int_src_weight N
 have hB:0≤ B:=add_nonneg
   (mul_nonneg (by norm_num) (int_energy_nonneg _ _)) (int_src_weight_nonneg _)
 refine ⟨β,B/(θ*ρ)^(int_dim N+2*β),ρ,hβ,by positivity,hρ,hρR,?_⟩
 intro z hz r hr hr' i
 have hdata (t:ℝ) (hp:0< t) (hq:t≤ρ):=hd z hz t hp (hq.trans hρR)
 have hm:0< int_dim N+2*β:=add_pos (int_dim_pos _) (by positivity)
 have h₁:campE Ω z r (fun p=>g p i)≤ int_osc Ω z r g :=
   Finset.single_le_sum (f:=fun j=>campE Ω z r (fun p=>g p j))
     (fun j _=>int_camp_nonneg _ _ _ _) (Finset.mem_univ i)
 have h₂:int_osc Ω z r g≤ int_excess Ω z r g α :=
   le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr.le _)
     (int_surplus_nonneg _ _ hr.le _))
 apply (h₁.trans h₂).trans
 apply int_geometric_iterate (f:=fun s=>int_excess Ω z s g α) ht
   (show θ<1 by linarith) hρ hm ((hdata ρ hρ le_rfl).excess_upper hg hα hρ hρ₁)
   hB _ _ hr hr'
 · intro s t hp hq h
   have H:=hdata t (hp.trans_le hq) h
   exact int_excess_mono hα.le H.space hp hq H.grad
 · intro t hp hq
   exact (hdata t hp hq).contract hb ho hT hκ hdg hdec hC hp (hq.trans hρ₀)
     hα ht ht' hs ht₁ (hr₀ t hp hq)
end InteriorIteration
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
def InteriorHolder (Ω:Set (E (N+1))) (T:ℝ) (u:E (N+1)×ℝ→ℝ):Prop :=
 ∀ S:Set (E (N+1)×ℝ),IsCompact S→ S⊆ spaceTime Ω T →
   ∃ α K:ℝ,0<α∧0< K∧ParHold S u α K
def preciseGrad (Ω:Set (E (N+1))) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ)
   (z:E (N+1)×ℝ) (i:Fin (N+1)):=precise Ω (fun p=>g p i) z
section InteriorHolderBasic
variable {α K β C:ℝ} {S:Set (E (N+1)×ℝ)}
theorem int_pdist_nonneg (p q:E (N+1)×ℝ):0≤ pdist p q :=
 add_nonneg dist_nonneg (Real.sqrt_nonneg _)
theorem int_pdist_self (p:E (N+1)×ℝ):pdist p p=0:=by simp [pdist]
theorem int_pdist_cont (p:E (N+1)×ℝ):Continuous (fun q=>pdist q p):=by
 unfold pdist
 fun_prop
theorem int_holder_continuous (hα:0<α) (hu:ParHold S u α K) :
   ContinuousOn u S:=by
 intro p hp
 have ht:Tendsto (fun q=>K*pdist q p^α) (𝓝[S] p) (𝓝 0):=by
   have h:=((Real.continuous_rpow_const hα.le).comp (int_pdist_cont p)).continuousWithinAt
     (s:=S) (x:=p)
   simpa only [Function.comp_def,int_pdist_self,Real.zero_rpow hα.ne',mul_zero] using
     (h.tendsto.const_mul K)
 apply tendsto_iff_dist_tendsto_zero.mpr
 refine squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_ ht
 filter_upwards [self_mem_nhdsWithin] with q hq
 rw [Real.dist_eq]
 exact hu q hq p hp
theorem InteriorHolder.continuous (hu:InteriorHolder Ω T u) (ho:IsOpen Ω) :
   ContinuousOn u (spaceTime Ω T):=by
 intro z hz
 have hopen:IsOpen (spaceTime Ω T):=ho.prod isOpen_Ioo
 obtain ⟨r,hr,h⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hz)
 obtain ⟨α,K,hα,_,hh⟩:=hu _ (isCompact_closedBall z r) h
 exact ((int_holder_continuous hα hh).continuousAt (closedBall_mem_nhds z hr)).continuousWithinAt
theorem int_holder_small (hu:ParHold S u α K)
   (hK:0< K) (hβ:β≤α) (hC:K≤ C) {z p:E (N+1)×ℝ}
   (hp:p∈ S) (hz:z∈ S) (hs:pdist p z≤1) (hb:0<β) :
   |u p-u z| ≤ C*pdist p z^β:=by
 have h:=int_pdist_nonneg p z
 have hpow:pdist p z^α≤ pdist p z^β:=by
   rcases h.eq_or_lt with h|h
   · rw [← h,Real.zero_rpow hb.ne',Real.zero_rpow (hb.trans_le hβ).ne']
   exact Real.rpow_le_rpow_of_exponent_ge h hs hβ
 exact (hu p hp z hz).trans (mul_le_mul hC hpow
   (Real.rpow_nonneg h _) (hK.le.trans hC))
theorem int_holder_common (hA:InteriorHolder Ω T A)
   (hG:∀ i,InteriorHolder Ω T (fun p=>G p i))
   (hS:IsCompact S) (hs:S⊆ spaceTime Ω T) :
   ∃ β C:ℝ,0<β∧0< C∧∀ p∈ S,∀ z∈ S,pdist p z≤1 →
     |A p-A z| ≤ C*pdist p z^β∧∀ i, |G p i-G z i| ≤ C*pdist p z^β:=by
 obtain ⟨α,K,hα,hK,hA⟩:=hA S hS hs
 choose e M he hM h using fun i=>hG i S hS hs
 obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ e Finset.univ_nonempty
 obtain ⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ M Finset.univ_nonempty
 have hb:=lt_min hα (he i)
 refine ⟨min α (e i),max K (M j),hb,lt_max_of_lt_left hK,?_⟩
 intro p hp z hz hsmall
 exact ⟨int_holder_small hA hK (min_le_left _ _) (le_max_left _ _) hp hz hsmall hb,
   fun k=>int_holder_small (h k) (hM k) ((min_le_right _ _).trans (hi k (Finset.mem_univ k)))
     ((hj k (Finset.mem_univ k)).trans (le_max_right _ _)) hp hz hsmall hb⟩
end InteriorHolderBasic
section InteriorCylinderConstruction
variable {S:Set (E (N+1)×ℝ)} {δ κ Λ:ℝ} {u₀:E (N+1)→ℝ}
theorem int_ball_interior (hz:z∈ S) (hr:r≤δ)
   (h:cthickening δ S⊆ spaceTime Ω T):ball z.1 r⊆Ω:=by
 intro x hx
 have h₁:dist (x,z.2) z≤δ:=by
   rw [Prod.dist_eq]
   simpa only [dist_self,max_eq_left dist_nonneg] using (mem_ball.mp hx).le.trans hr
 exact (h (closedBall_subset_cthickening hz δ (mem_closedBall.mpr h₁))).1
theorem int_time_interior (hz:z∈ S) (hr:0< r) (h₁:r≤1) (hr':r≤δ)
   (h:cthickening δ S⊆ spaceTime Ω T):tWindow z r⊆ Ioo 0 T:=by
 intro t ht
 have h₂:dist (z.1,t) z≤δ:=by
   rw [Prod.dist_eq]
   simp only [dist_self,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
   exact max_le (hr.le.trans hr') (by nlinarith [ht.1])
 exact (h (closedBall_subset_cthickening hz δ (mem_closedBall.mpr h₂))).2
theorem int_cyl_interior (Ω:Set (E (N+1))) (hz:z∈ S)
   (hr:0< r) (h₁:r≤1) (hr':r≤δ) :
   cyl Ω z r⊆ cthickening δ S:=by
 intro p hp
 apply closedBall_subset_cthickening hz δ
 rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hp.2.2)]
 exact max_le ((mem_ball.mp hp.1.2).le.trans hr') (by nlinarith [hp.2.1])
theorem int_exists_data (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hflux:F =ᵐ[cylinder Ω T] flux A g G)
   (hell:∀ p∈ spaceTime Ω T,κ≤ A p∧A p≤Λ)
   (hA:InteriorHolder Ω T A) (hG:∀ i,InteriorHolder Ω T (fun p=>G p i))
   (hS:IsCompact S) (hs:S⊆ spaceTime Ω T) :
   ∃ α K R:ℝ,0<α∧0< R ∧
     ∀ z∈ S,∀ r:ℝ,0< r→ r≤ R→ IntCylinderData Ω T z r u g F κ Λ α K:=by
 obtain ⟨δ,hδ,hδ'⟩:=hS.exists_cthickening_subset_open (ho.prod isOpen_Ioo) hs
 obtain ⟨α,C,hα,hC,hcommon⟩:=int_holder_common hA hG hS.cthickening hδ'
 refine ⟨α,C*2^α,min δ (1/2),hα,lt_min hδ (by norm_num),?_⟩
 intro z hz r hr h
 obtain ⟨hr',hr''⟩:=le_min_iff.mp h
 have h₁:r≤1:=by linarith
 have hU:=int_ball_interior hz hr' hδ'
 have hI:=int_time_interior hz hr h₁ hr' hδ'
 have hsub:cyl Ω z r⊆ spaceTime Ω T:=Set.prod_mono inter_subset_left hI
 have hzc:z∈ cthickening δ S :=
   closedBall_subset_cthickening hz δ (mem_closedBall_self hδ.le)
 refine ⟨hU,hI,LocalGraph.restrict (D:=Ω) (I:=Ioo 0 T) hu (cylinder_bounded hb T) hU hI,
   he.local_equation hU hI,fun i=>(hf i).mono_measure (Measure.restrict_mono hsub le_rfl),
   A z,G z,(hell z (hs hz)).1,(hell z (hs hz)).2, ?_⟩
 filter_upwards [ae_restrict_mem (int_cyl_measurable ho z r),
   ae_restrict_of_ae_restrict_of_subset hsub hflux] with p hp hfp
 have hd:=int_pdist_cyl hr hp
 have hsmall:pdist p z≤1:=by linarith
 obtain ⟨ha,hg⟩:=hcommon p (int_cyl_interior Ω hz hr h₁ hr' hp) z hzc hsmall
 have hbound:C*pdist p z^α≤ C*2^α*r^α:=by
   rw [mul_assoc, ← Real.mul_rpow (by norm_num:(0:ℝ)≤2) hr.le]
   exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (int_pdist_nonneg _ _) hd hα.le) hC.le
 intro i
 exact int_defect_pointwise (congrFun hfp i) (ha.trans hbound) ((hg i).trans hbound)
end InteriorCylinderConstruction
structure InteriorTheory (Ω:Set (E (N+1))):Prop where
 bounded:Bornology.IsBounded Ω
 isOpen:IsOpen Ω
 criterion:CampanatoCriterion Ω
 decay:∀ κ Λ:ℝ,0<κ→∃ L C γ R₀:ℝ,InteriorDG N κ Λ L ∧
   HasCampanatoDecay Ω L C γ R₀∧0≤ C∧0<γ∧0< R₀
theorem interior_theory (hΩ:IsBoundedLipschitzDomain Ω)
   (hcrit:CampanatoCriterion Ω)
   (hdec:∀ L:ℝ,1≤ L→∃ C γ R₀:ℝ,0< C∧0<γ∧0< R₀ ∧
     HasCampanatoDecay Ω L C γ R₀)
   (hdg:∀ κ Λ:ℝ,0<κ→∃ L:ℝ,1≤ L∧InteriorDG N κ Λ L) :
   InteriorTheory Ω:=by
 refine ⟨hΩ.2.2.1,hΩ.1,hcrit,?_⟩
 intro κ Λ hκ
 obtain ⟨L,hL,hdg⟩:=hdg κ Λ hκ
 obtain ⟨C,γ,R₀,hC,hγ,h₀,hdec⟩:=hdec L hL
 exact ⟨L,C,γ,R₀,hdg,hdec,hC.le,hγ,h₀⟩
section InteriorConclusions
variable {S:Set (E (N+1)×ℝ)} {κ Λ:ℝ} {u₀:E (N+1)→ℝ}
theorem int_gradient_compact (hΩ:InteriorTheory Ω) (hT:0< T) (hκ:0<κ)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hflux:F =ᵐ[cylinder Ω T] flux A g G)
   (hell:∀ p∈ spaceTime Ω T,κ≤ A p∧A p≤Λ)
   (hA:InteriorHolder Ω T A) (hG:∀ i,InteriorHolder Ω T (fun p=>G p i))
   (hS:IsCompact S) (hs:S⊆ spaceTime Ω T) :
   ∃ β:ℝ,0<β∧∀ i,(∃ M:ℝ,0< M ∧
      ParHold S (fun p=>preciseGrad Ω g p i) β M) ∧
      (fun p=>preciseGrad Ω g p i) =ᵐ[volume.restrict S] (fun p=>g p i):=by
 obtain ⟨α,K,R,hα,hR,hd⟩:=int_exists_data hΩ.bounded hΩ.isOpen hu he hf hflux hell hA hG hS hs
 obtain ⟨L,C,γ,R₀,hdg,hdec,hC,hγ,h₀⟩:=hΩ.decay κ Λ hκ
 obtain ⟨β,M,ρ,hβ,hM,hρ,hρ',hb⟩:=exists_interior_campanato hΩ.bounded hΩ.isOpen
   hT hκ hdg hdec hC hγ h₀ hα hR hu.2.1 hd
 refine ⟨β,hβ,?_⟩
 intro i
 have h:=hΩ.criterion hS.measurableSet measurableSet_Ioo (hu.2.1 i) hβ hM hρ
   (fun z hz=>⟨subset_closure (hs hz).1,(hd z hz ρ hρ hρ').time⟩)
   (fun z hz r hr hr'=>hb z hz r hr hr' i)
 rw [inter_eq_self_of_subset_left (show S⊆Ω ×ˢ Ioo 0 T from hs)] at h
 exact h
theorem interior_gradient_holder (hΩ:InteriorTheory Ω) (hT:0< T) (hκ:0<κ)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hflux:F =ᵐ[cylinder Ω T] flux A g G)
   (hell:∀ p∈ spaceTime Ω T,κ≤ A p∧A p≤Λ)
   (hA:InteriorHolder Ω T A) (hG:∀ i,InteriorHolder Ω T (fun p=>G p i)) :
   (∀ i,InteriorHolder Ω T (fun p=>preciseGrad Ω g p i)) ∧
     preciseGrad Ω g =ᵐ[cylinder Ω T] g∧ContinuousOn (preciseGrad Ω g) (spaceTime Ω T):=by
 have hlocal:=fun {S} hS hs =>
   int_gradient_compact (S:=S) hΩ hT hκ hu he hf hflux hell hA hG hS hs
 have hhold (i:Fin (N+1)):InteriorHolder Ω T (fun p=>preciseGrad Ω g p i):=by
   intro S hS hs
   obtain ⟨β,hβ,h⟩:=hlocal hS hs
   obtain ⟨M,hM,hh⟩:=(h i).1
   exact ⟨β,M,hβ,hM,hh⟩
 refine ⟨hhold,?_,continuousOn_pi.mpr fun i=>(hhold i).continuous hΩ.isOpen⟩
 have hopen:IsOpen (spaceTime Ω T):=hΩ.isOpen.prod isOpen_Ioo
 obtain ⟨S,hclosed,hsub,heq,_⟩:=hopen.exists_iUnion_isClosed
 rw [cylinder, ← heq,ae_eq_restrict_iUnion_iff]
 intro n
 have hS:=Metric.isCompact_iff_isClosed_bounded.mpr
   ⟨hclosed n,(cylinder_bounded hΩ.bounded T).subset (hsub n)⟩
 obtain ⟨β,_,h⟩:=hlocal hS (hsub n)
 filter_upwards [ae_all_iff.mpr (fun i=>(h i).2)] with p hp
 exact funext hp
end InteriorConclusions
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section InteriorHolderArithmetic
variable {S:Set (E (N+1)×ℝ)} {α K β:ℝ}
theorem int_bound_compact (hS:IsCompact S) (hu:ContinuousOn u S) :
   ∃ M:ℝ,0< M∧∀ p∈ S, |u p| ≤ M:=by
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hu
 refine ⟨max M 1,lt_max_of_lt_right zero_lt_one,?_⟩
 exact fun p hp=>by simpa only [Real.norm_eq_abs] using (hM p hp).trans (le_max_left M 1)
end InteriorHolderArithmetic
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section KernelConstruction
structure InteriorKernel (N:ℕ) (r τ C:ℝ) (φ:E (N+1)×ℝ→ℝ):Prop where
 smooth:ContDiff ℝ 1 φ
 nonneg:∀ p,0≤φ p
 mass:(∫ p,φ p)=1
 support:tsupport φ⊆ closedBall (0:E (N+1)) r ×ˢ closedBall (0:ℝ) τ
 grad:∀ i,(∫ p, |partialX φ p i|)≤ C/r
def int_kernel (f:E (N+1)→ℝ) (b:ℝ→ℝ) (r:ℝ) (p:E (N+1)×ℝ) :=
 (r^Module.finrank ℝ (E (N+1)))⁻¹*f (r⁻¹•p.1)*b p.2
variable {f:E (N+1)→ℝ} {b:ℝ→ℝ} {τ C:ℝ}
theorem int_kernel_smooth (hf:ContDiff ℝ 1 f) (hb:ContDiff ℝ 1 b) (r:ℝ) :
   ContDiff ℝ 1 (int_kernel f b r):=by
 unfold int_kernel
 fun_prop
theorem int_prod_mul (f:E (N+1)→ℝ) (b:ℝ→ℝ) :
   (∫ p:E (N+1)×ℝ,f p.1*b p.2)=(∫ x,f x) * ∫ t,b t :=
 integral_prod_mul (μ:=volume) (ν:=volume) f b
theorem int_kernel_mass (hf:(∫ x,f x)=1) (hb:(∫ t,b t)=1) (hr:0< r) :
   (∫ p,int_kernel f b r p)=1:=by
 unfold int_kernel
 rw [int_prod_mul (fun x=>(r^Module.finrank ℝ (E (N+1)))⁻¹*f (r⁻¹•x)) b,
   integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,
   smul_eq_mul,hf,hb,mul_one,mul_one,inv_mul_cancel₀ (by positivity)]
theorem int_ray_deriv {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
   {f:X→ℝ} (hf:ContDiff ℝ 1 f) (x v:X) (t:ℝ) :
   HasDerivAt (fun s:ℝ=>f (x+s•v)) (fderiv ℝ f (x+t•v) v) t:=by
 have h:HasDerivAt (fun s:ℝ=>x+s•v) v t:=by
   simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
 exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
theorem int_kernel_partial (hf:ContDiff ℝ 1 f) (hb:ContDiff ℝ 1 b) (r:ℝ)
   (p:E (N+1)×ℝ) (i:Fin (N+1)) :
   partialX (int_kernel f b r) p i =
     (r^Module.finrank ℝ (E (N+1)))⁻¹*r⁻¹ *
       grad f (r⁻¹•p.1) i*b p.2:=by
 have h₁:=int_ray_deriv (int_kernel_smooth hf hb r) p (spatialAxis i) 0
 have h₂:=((int_ray_deriv hf (r⁻¹•p.1) (r⁻¹•EuclideanSpace.single i 1) 0).const_mul
   (r^Module.finrank ℝ (E (N+1)))⁻¹).mul_const (b p.2)
 simp only [zero_smul,add_zero] at h₁ h₂
 have heq:(fun s:ℝ=>int_kernel f b r (p+s•spatialAxis i)) =
     (fun s:ℝ=>(r^Module.finrank ℝ (E (N+1)))⁻¹ *
       f (r⁻¹•p.1+s•r⁻¹•EuclideanSpace.single i 1)*b p.2):=by
   funext s
   simp only [int_kernel,spatialAxis,Prod.fst_add,Prod.smul_fst,Prod.snd_add,
     Prod.smul_snd,smul_zero,add_zero,smul_add,smul_comm r⁻¹ s]
 rw [heq] at h₁
 have h:=h₁.unique h₂
 rw [map_smul,smul_eq_mul, ← mul_assoc] at h
 exact h
theorem int_kernel_grad (hf:ContDiff ℝ 1 f) (hb:ContDiff ℝ 1 b) (hr:0< r)
   (hb₁:(∫ t,b t)=1) (hb₀:∀ t,0≤ b t) (i:Fin (N+1)) :
   (∫ p, |partialX (int_kernel f b r) p i|)=(∫ x, |grad f x i|)/r:=by
 simp only [int_kernel_partial hf hb,abs_mul,abs_of_nonneg (hb₀ _),
   abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr (pow_pos hr _))]
 rw [int_prod_mul (fun x=>(r^Module.finrank ℝ (E (N+1)))⁻¹*r⁻¹ *
   |grad f (r⁻¹•x) i|) b,integral_const_mul,
   Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |grad f x i|) hr.le,hb₁,
   smul_eq_mul]
 field_simp
theorem int_kernel_support (hr:0< r)
   (hf:tsupport f⊆ closedBall 0 1) (hb:tsupport b⊆ closedBall 0 τ) :
   tsupport (int_kernel f b r)⊆ closedBall 0 r ×ˢ closedBall 0 τ:=by
 apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
 intro p hp
 have h₁:f (r⁻¹•p.1)≠0:=fun h=>hp (by simp [int_kernel,h])
 have h₂:b p.2≠0:=fun h=>hp (by simp [int_kernel,h])
 refine ⟨?_,hb (subset_tsupport _ h₂)⟩
 have h:=mem_closedBall.mp (hf (subset_tsupport _ h₁))
 rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
   inv_mul_le_iff₀ hr,mul_one] at h
 exact mem_closedBall.mpr (by rwa [dist_zero_right])
theorem exists_interior_kernel (N:ℕ):∃ C:ℝ,0< C ∧
   ∀ r τ:ℝ,0< r→0<τ→∃ φ,InteriorKernel N r τ C φ:=by
 let B:ContDiffBump (0:E (N+1)):=⟨1/2,1,by norm_num,by norm_num⟩
 let f:=B.normed volume
 have hf:ContDiff ℝ 1 f:=B.contDiff_normed (n:=1)
 let D (i:Fin (N+1)):=∫ x, |grad f x i|
 obtain ⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ D Finset.univ_nonempty
 refine ⟨max 1 (D j),lt_max_of_lt_left zero_lt_one,?_⟩
 intro r τ hr ht
 let H:ContDiffBump (0:ℝ):=⟨τ/2,τ,half_pos ht,half_lt_self ht⟩
 let b:=H.normed volume
 have hb:ContDiff ℝ 1 b:=H.contDiff_normed (n:=1)
 refine ⟨int_kernel f b r,int_kernel_smooth hf hb r,?_,
   int_kernel_mass B.integral_normed H.integral_normed hr,?_,?_⟩
 · exact fun p=>mul_nonneg (mul_nonneg (by positivity) (B.nonneg_normed _))
     (H.nonneg_normed _)
 · exact int_kernel_support hr B.tsupport_normed_eq.subset H.tsupport_normed_eq.subset
 · intro i
   rw [int_kernel_grad hf hb hr H.integral_normed H.nonneg_normed]
   exact div_le_div_of_nonneg_right ((hj i (Finset.mem_univ _)).trans (le_max_right _ _)) hr.le
end KernelConstruction
section TranslatedKernel
local instance stableVolume2 (n:ℕ):(volume:Measure (E (n+1)×ℝ)).IsAddHaarMeasure:=Parabolic.spaceHaar n
variable {r τ C:ℝ} {w:E (N+1)×ℝ} {S:Set (E (N+1)×ℝ)}
def int_translate (φ:E (N+1)×ℝ→ℝ) (z:E (N+1)×ℝ) (p:E (N+1)×ℝ) :=
 φ (p + -z)
def int_rect (z:E (N+1)×ℝ) (r τ:ℝ):=closedBall z.1 r ×ˢ closedBall z.2 τ
theorem InteriorKernel.smooth_at (hφ:InteriorKernel N r τ C φ) (z:E (N+1)×ℝ) :
   ContDiff ℝ 1 (int_translate φ z):=hφ.smooth.comp (contDiff_id.add contDiff_const)
theorem InteriorKernel.support_at (hφ:InteriorKernel N r τ C φ) (z:E (N+1)×ℝ) :
   tsupport (int_translate φ z)⊆ int_rect z r τ:=by
 intro p hp
 have h:p + -z∈ tsupport φ :=
   (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const)) hp
 have h':=hφ.support h
 simpa only [int_rect,mem_prod,mem_closedBall,dist_eq_norm,neg_zero,add_zero,Prod.fst_add,
   Prod.fst_neg,Prod.snd_add,Prod.snd_neg,sub_eq_add_neg] using h'
theorem InteriorKernel.compact_at (hφ:InteriorKernel N r τ C φ) (z:E (N+1)×ℝ) :
   HasCompactSupport (int_translate φ z) :=
 ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
   (isClosed_tsupport _) (hφ.support_at z)
theorem InteriorKernel.mass_at (hφ:InteriorKernel N r τ C φ) (hs:int_rect z r τ⊆ S) :
   (∫ p in S,int_translate φ z p)=1:=by
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
   not_ne_iff.mp (fun h=>hp (hs (hφ.support_at z (subset_tsupport _ h)))))]
 exact (integral_add_right_eq_self φ (-z)).trans hφ.mass
theorem InteriorKernel.grad_at (hφ:InteriorKernel N r τ C φ) (hs:int_rect z r τ⊆ S)
   (i:Fin (N+1)):(∫ p in S, |partialX (int_translate φ z) p i|)≤ C/r:=by
 have ht:=(hφ.support_at z).trans hs
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=>by
   rw [partialX,local_test_partial_zero ht hp,zero_apply,abs_zero])]
 unfold partialX int_translate
 simp only [shift_fderiv hφ.smooth]
 exact (integral_add_right_eq_self (fun p => |partialX φ p i|) (-z)).le.trans (hφ.grad i)
theorem int_rect_subset (z:E (N+1)×ℝ) {δ:ℝ} (hr:r≤δ) (ht:τ≤δ) :
   int_rect z r τ⊆ closedBall z δ:=by
 intro p hp
 rw [mem_closedBall,Prod.dist_eq]
 exact max_le ((mem_closedBall.mp hp.1).trans hr) ((mem_closedBall.mp hp.2).trans ht)
def int_probe (Ω:Set (E (N+1))) (T:ℝ) (u φ:E (N+1)×ℝ→ℝ)
   (z:E (N+1)×ℝ) :=
 ∫ p in spaceTime Ω T,u p*int_translate φ z p
theorem int_probe_approx (hb:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hφ:InteriorKernel N r τ C φ)
   (hs:int_rect z r τ⊆ spaceTime Ω T) {B:ℝ} (hh:∀ p∈ int_rect z r τ, |u p-u z| ≤ B) :
   |int_probe Ω T u φ z-u z| ≤ B:=by
 let μ:=cylinder Ω T
 have hmass:=hφ.mass_at hs
 have hm:MemLp (int_translate φ z) 2 μ:=memL2_cyl hb (hφ.smooth_at z).continuous
 have hz:MemLp (fun _=>u z) 2 μ:=memL2_cyl hb continuous_const
 have hB:MemLp (fun _=>B) 2 μ:=memL2_cyl hb continuous_const
 have h₁:int_probe Ω T u φ z-u z =
     ∫ p,(u p-u z)*int_translate φ z p ∂μ:=by
   simp only [sub_mul]
   have h₃:Integrable (fun p=>u p*int_translate φ z p) μ:=hu.integrable_mul hm
   have h₄:Integrable (fun p=>u z*int_translate φ z p) μ:=hz.integrable_mul hm
   rw [integral_sub h₃ h₄,integral_const_mul,
     show (∫ p,int_translate φ z p ∂μ)=1 from hmass,mul_one]
   rfl
 rw [h₁, ← Real.norm_eq_abs]
 apply (norm_integral_le_integral_norm _).trans
 have h₂:(∫ p,B*int_translate φ z p ∂μ)=B:=by
   rw [integral_const_mul,show (∫ p,int_translate φ z p ∂μ)=1 from hmass,mul_one]
 apply le_trans _ h₂.le
 apply integral_mono ((hu.sub hz).integrable_mul hm).norm (hB.integrable_mul hm)
 intro p
 change ‖(u p-u z)*int_translate φ z p‖ ≤ _
 have hp:0≤ int_translate φ z p:=hφ.nonneg _
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
 by_cases h:int_translate φ z p=0
 · simp [h]
 exact mul_le_mul_of_nonneg_right (hh p (hφ.support_at z (subset_tsupport _ h))) hp
end TranslatedKernel
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section ProbeDerivative
variable {z w v:E (N+1)×ℝ}
theorem int_shift_derivative (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hφ:ContDiff ℝ 1 φ) (v:E (N+1)×ℝ) (t:ℝ) :
   HasDerivAt (fun s:ℝ=>∫ p in spaceTime Ω T,u p*φ (p+s•v))
     (∫ p in spaceTime Ω T,u p*fderiv ℝ φ (p+t•v) v) t:=by
 let f:=fun s:ℝ=>fun p=>φ (p+s•v)
 let d:=fun s:ℝ=>fun p=>fderiv ℝ φ (p+s•v) v
 have hf:Continuous (Function.uncurry f) :=
   hφ.continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))
 have hd:Continuous (Function.uncurry d) :=
   ((hφ.continuous_fderiv one_ne_zero).comp
     (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
 have h:=asL2_deriv_of_joint (μ:=volume) (cylinder_bounded hb T)
   (ho.prod isOpen_Ioo).measurableSet f d hf hd (fun s p=>int_ray_deriv hφ p v s) t
 have hh:=HasDerivAt.inner ℝ (hasDerivAt_const t (asL2 (cylinder Ω T) u)) h
 have hf' (s:ℝ):MemLp (f s) 2 (cylinder Ω T) :=
   memL2_cyl hb (hf.comp (continuous_const.prodMk continuous_id))
 have hd':MemLp (d t) 2 (cylinder Ω T) :=
   memL2_cyl hb (hd.comp (continuous_const.prodMk continuous_id))
 simp only [inner_zero_left,add_zero,asL2_inner hu hd',asL2_inner hu (hf' _)] at hh
 exact hh
theorem int_probe_mvt (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hφ:ContDiff ℝ 1 φ) (z w:E (N+1)×ℝ) :
   ∃ c:E (N+1)×ℝ,dist c w≤ dist z w ∧
     int_probe Ω T u φ z-int_probe Ω T u φ w =
     ∫ p in spaceTime Ω T,u p*fderiv ℝ (int_translate φ c) p (w-z):=by
 let f:=fun t:ℝ=>∫ p in spaceTime Ω T,u p*int_translate φ w (p+t•(w-z))
 have hψ:ContDiff ℝ 1 (int_translate φ w):=hφ.comp (contDiff_id.add contDiff_const)
 have hd:=int_shift_derivative hb ho hu hψ (w-z)
 have hf:Differentiable ℝ f:=fun t=>(hd t).differentiableAt
 obtain ⟨t,ht,he⟩:=exists_deriv_eq_slope f (a:=0) (b:=1) zero_lt_one
   hf.continuous.continuousOn hf.differentiableOn
 rw [(hd t).deriv] at he
 let c:=w-t•(w-z)
 refine ⟨c,?_,?_⟩
 · rw [dist_eq_norm,show c-w = -(t•(w-z)) by unfold c; abel,
     norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1, ← dist_eq_norm,dist_comm w z]
   exact mul_le_of_le_one_left dist_nonneg ht.2.le
 · have h₁:f 1=int_probe Ω T u φ z:=by
     unfold f int_probe int_translate
     simp only [one_smul,add_assoc,sub_eq_add_neg]
     congr 1
     funext p
     congr 2
     abel
   have h₀:f 0=int_probe Ω T u φ w:=by simp [f,int_probe]
   rw [h₁,h₀,sub_zero,div_one] at he
   rw [← he]
   apply integral_congr_ae
   refine Eventually.of_forall fun p => ?_
   dsimp only
   unfold int_translate
   rw [shift_fderiv hφ,shift_fderiv hφ,
     show p+t•(w-z) + -w=p + -c by unfold c; abel]
end ProbeDerivative
theorem int_axes (v:E (N+1)×ℝ) :
   v=(∑ i,v.1 i•spatialAxis i)+v.2•(0,(1:ℝ)):=by
 apply Prod.ext
 · simp only [Prod.fst_add,Prod.fst_sum,spatialAxis,Prod.smul_fst,smul_zero,add_zero]
   simpa using ((EuclideanSpace.basisFun (Fin (N+1)) ℝ).sum_repr v.1).symm
 · simp [Prod.snd_sum,spatialAxis]
theorem int_directional (φ:E (N+1)×ℝ→ℝ) (p v:E (N+1)×ℝ) :
   fderiv ℝ φ p v=(∑ i,v.1 i*partialX φ p i)+v.2*partialT φ p:=by
 calc
   _=fderiv ℝ φ p ((∑ i,v.1 i•spatialAxis i)+v.2•(0,(1:ℝ))) :=
     congrArg (fderiv ℝ φ p) (int_axes v)
   _=_:=by simp only [map_add,map_sum,map_smul,smul_eq_mul,spatialAxis,partialX,partialT]
theorem int_directional_integral (hb:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hφ:ContDiff ℝ 1 φ) (v:E (N+1)×ℝ) :
   (∫ p in spaceTime Ω T,u p*fderiv ℝ φ p v) =
     (∑ i,v.1 i * ∫ p in spaceTime Ω T,u p*partialX φ p i) +
       v.2 * ∫ p in spaceTime Ω T,u p*partialT φ p:=by
 have h₁ (i:Fin (N+1)):Integrable (fun p=>v.1 i*(u p*partialX φ p i)) (cylinder Ω T) :=
   (hu.integrable_mul (memL2_dx hb hφ i)).const_mul _
 have h₂:Integrable (fun p=>v.2*(u p*partialT φ p)) (cylinder Ω T) :=
   (hu.integrable_mul (memL2_cyl hb (continuous_partialT hφ))).const_mul _
 simp only [int_directional,mul_add,Finset.mul_sum,mul_left_comm (u _) (v.1 _),
   mul_left_comm (u _) v.2]
 rw [integral_add (integrable_finsetSum _ fun i _=>h₁ i) h₂,
   integral_finsetSum _ (fun i _=>h₁ i)]
 simp only [integral_const_mul]
section ProbeBounds
variable {r τ C M:ℝ} {S:Set (E (N+1)×ℝ)} {u₀:E (N+1)→ℝ}
theorem int_product_bound (hb:Bornology.IsBounded Ω)
   (hu:MemLp u 2 (cylinder Ω T)) (hφ:MemLp φ 2 (cylinder Ω T))
   (h:∀ᵐ p ∂cylinder Ω T,p∈ S → |u p| ≤ M)
   (hs:∀ p,p∉ S→φ p=0) :
   |∫ p in spaceTime Ω T,u p*φ p| ≤ M * ∫ p in spaceTime Ω T, |φ p| := by
 have hm:MemLp (fun _=>M) 2 (cylinder Ω T):=memL2_cyl hb continuous_const
 rw [← Real.norm_eq_abs, ← integral_const_mul]
 apply (norm_integral_le_integral_norm _).trans
 apply integral_mono_ae (hu.integrable_mul hφ).norm (hm.integrable_mul hφ.norm |>.congr
   (Eventually.of_forall fun p=>by simp only [Pi.mul_apply,Real.norm_eq_abs]))
 filter_upwards [h] with p hp
 change ‖u p*φ p‖ ≤ M * |φ p|
 rw [Real.norm_eq_abs,abs_mul]
 by_cases hs':p∈ S
 · exact mul_le_mul_of_nonneg_right (hp hs') (abs_nonneg _)
 simp [hs p hs']
theorem int_probe_space_bound (hb:Bornology.IsBounded Ω)
   (hu:InGraph Ω T u g) (hφ:InteriorKernel N r τ C φ)
   (hs:int_rect z r τ⊆ S) (hs':S⊆ spaceTime Ω T) (i:Fin (N+1))
   (hg:∀ᵐ p ∂cylinder Ω T,p∈ S → |g p i| ≤ M) :
   |∫ p in spaceTime Ω T,u p*partialX (int_translate φ z) p i| ≤ M:=by
 have ht:=(hφ.support_at z).trans hs
 rw [(hu.weak hb).2.2 i _ (hφ.smooth_at z) (hφ.compact_at z) (ht.trans hs'),abs_neg]
 have hm:=int_product_bound hb (hu.2.1 i) (memL2_cyl hb (hφ.smooth_at z).continuous)
   hg (fun p hp=>not_ne_iff.mp fun h=>hp (ht (subset_tsupport _ h)))
 have h₁:∀ p, |int_translate φ z p| = int_translate φ z p :=
   fun _=>abs_of_nonneg (hφ.nonneg _)
 simpa only [h₁,hφ.mass_at (hs.trans hs'),mul_one] using hm
theorem int_probe_time_bound (hb:Bornology.IsBounded Ω)
   (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hφ:InteriorKernel N r τ C φ)
   (hs:int_rect z r τ⊆ S) (hs':S⊆ spaceTime Ω T) (hM:0< M)
   (hF:∀ i,∀ᵐ p ∂cylinder Ω T,p∈ S → |F p i| ≤ M) :
   |∫ p in spaceTime Ω T,u p*partialT (int_translate φ z) p| ≤
     (N+1:ℝ)*(M*(C/r)):=by
 have ht:=(hφ.support_at z).trans hs
 have h:=he.local_equation (U:=Ω) (I:=Ioo 0 T) (Subset.refl _) (Subset.refl _)
   _ (hφ.smooth_at z) (hφ.compact_at z) (ht.trans hs')
 rw [inter_self] at h
 have hfi (i:Fin (N+1)) :
     Integrable (fun p=>F p i*partialX (int_translate φ z) p i) (cylinder Ω T) :=
   (hf i).integrable_mul (memL2_dx hb (hφ.smooth_at z) i)
 change (∫ p in spaceTime Ω T,u p*partialT (int_translate φ z) p) =
   ∫ p in spaceTime Ω T,∑ i,F p i*partialX (int_translate φ z) p i at h
 rw [h,integral_finsetSum _ (fun i _=>hfi i)]
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 calc
   _≤∑ _i:Fin (N+1),M*(C/r):=by
     apply Finset.sum_le_sum
     intro i _
     exact (int_product_bound hb (hf i) (memL2_dx hb (hφ.smooth_at z) i) (hF i)
       (fun p hp=>by rw [partialX,local_test_partial_zero ht hp,zero_apply])).trans
       (mul_le_mul_of_nonneg_left (hφ.grad_at (hs.trans hs') i) hM.le)
   _=_:=by simp
end ProbeBounds
section ProbeIncrement
variable {r τ C M:ℝ} {S:Set (E (N+1)×ℝ)} {u₀:E (N+1)→ℝ}
theorem int_probe_increment (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hφ:InteriorKernel N r τ C φ) (hS:S⊆ spaceTime Ω T) (hM:0< M)
   (hg:∀ i,∀ᵐ p ∂cylinder Ω T,p∈ S → |g p i| ≤ M)
   (hF:∀ i,∀ᵐ p ∂cylinder Ω T,p∈ S → |F p i| ≤ M)
   (z w:E (N+1)×ℝ)
   (hs:∀ c,dist c w≤ dist z w→ int_rect c r τ⊆ S) :
   |int_probe Ω T u φ z-int_probe Ω T u φ w| ≤
     (N+1:ℝ)*(dist z.1 w.1*M) + |z.2-w.2| * ((N+1:ℝ)*(M*(C/r))):=by
 obtain ⟨c,hc,heq⟩:=int_probe_mvt hb ho hu.1 hφ.smooth z w
 rw [heq,int_directional_integral hb hu.1 (hφ.smooth_at c)]
 apply (abs_add_le _ _).trans
 apply add_le_add
 · apply (Finset.abs_sum_le_sum_abs _ _).trans
   calc
     _≤∑ _i:Fin (N+1),dist z.1 w.1*M:=by
       apply Finset.sum_le_sum
       intro i _
       rw [abs_mul]
       have h₁ : |(w-z).1 i| ≤ dist z.1 w.1:=by
         rw [dist_comm,dist_eq_norm,← Real.norm_eq_abs]
         exact PiLp.norm_apply_le _ _
       exact mul_le_mul h₁ (int_probe_space_bound hb hu hφ (hs c hc) hS i (hg i))
         (abs_nonneg _) dist_nonneg
     _=_:=by simp
 · rw [abs_mul,Prod.snd_sub,abs_sub_comm w.2 z.2]
   exact mul_le_mul_of_nonneg_left (int_probe_time_bound hb he hf hφ (hs c hc) hS hM hF)
     (abs_nonneg _)
end ProbeIncrement
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
def InteriorBounded (Ω:Set (E (N+1))) (T:ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop :=
 ∀ S:Set (E (N+1)×ℝ),IsCompact S→ S⊆ spaceTime Ω T→∃ M:ℝ,0< M ∧
   ∀ i,∀ᵐ p ∂cylinder Ω T,p∈ S → |g p i| ≤ M
theorem interior_bounded_of_continuous (hG:ContinuousOn G (spaceTime Ω T))
   (hg:g =ᵐ[cylinder Ω T] G):InteriorBounded Ω T g:=by
 intro S hS hs
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn (hG.mono hs)
 refine ⟨max M 1,lt_max_of_lt_right zero_lt_one,?_⟩
 intro i
 filter_upwards [hg] with p hp
 intro h
 rw [hp, ← Real.norm_eq_abs]
 exact (norm_le_pi_norm (G p) i).trans ((hM p h).trans (le_max_left _ _))
theorem interior_bounded_flux (hg:InteriorBounded Ω T g) (hA:ContinuousOn A (spaceTime Ω T))
   (hG:ContinuousOn G (spaceTime Ω T)) (hf:F =ᵐ[cylinder Ω T] flux A g G) :
   InteriorBounded Ω T F:=by
 intro S hS hs
 obtain ⟨P,hP,hp⟩:=int_bound_compact hS (hA.mono hs)
 obtain ⟨M,hM,hm⟩:=hg S hS hs
 obtain ⟨K,hK,hk⟩:=interior_bounded_of_continuous hG (Filter.EventuallyEq.refl _ _)
   S hS hs
 refine ⟨P*M+K,by positivity,?_⟩
 intro i
 filter_upwards [hf,hm i,hk i] with p hfp hmp hkp
 intro h
 rw [hfp,flux]
 apply (abs_add_le _ _).trans
 rw [abs_mul]
 exact add_le_add (mul_le_mul (hp _ h) (hmp h) (abs_nonneg _) hP.le) (hkp h)
def InteriorProbeModulus (Ω:Set (E (N+1))) (T:ℝ) (u:E (N+1)×ℝ→ℝ):Prop :=
 ∀ S:Set (E (N+1)×ℝ),IsCompact S→ S⊆ spaceTime Ω T →
 ∃ δ P Q:ℝ,0<δ∧δ≤1∧0< P∧0< Q ∧
   ∀ z∈ S,∀ w∈ S,dist z w≤δ →
   ∀ r τ B:ℝ,0< r→ r≤δ→0<τ→τ≤δ →
     (∀ p∈ int_rect z r τ, |u p-u z| ≤ B) →
     (∀ p∈ int_rect w r τ, |u p-u w| ≤ B) →
     |u z-u w| ≤ 2*B+P*dist z.1 w.1+Q*(|z.2-w.2|/r)
theorem interior_probe_modulus {u₀:E (N+1)→ℝ}
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hg:InteriorBounded Ω T g) (hF:InteriorBounded Ω T F) :
   InteriorProbeModulus Ω T u:=by
 intro S hS hs
 obtain ⟨ε,hε,hε'⟩:=hS.exists_cthickening_subset_open (ho.prod isOpen_Ioo) hs
 obtain ⟨M,hM,hm⟩:=hg _ hS.cthickening hε'
 obtain ⟨K,hK,hk⟩:=hF _ hS.cthickening hε'
 obtain ⟨C,hC,hc⟩:=exists_interior_kernel N
 let δ:=min (ε/2) 1
 let L:=max M K
 have hL:0< L:=lt_max_of_lt_left hM
 have hδ:δ≤ε/2:=min_le_left _ _
 refine ⟨δ,(N+1:ℝ)*L,(N+1:ℝ)*L*C,lt_min (half_pos hε) zero_lt_one,min_le_right _ _,
   by positivity,by positivity,?_⟩
 intro z hz w hw hzw r τ B hr hr' ht ht' hz' hw'
 obtain ⟨φ,hφ⟩:=hc r τ hr ht
 have hsub (c:E (N+1)×ℝ) (h:dist c w≤ dist z w) :
     int_rect c r τ⊆ cthickening ε S:=by
   intro p hp
   apply closedBall_subset_cthickening hw ε
   exact mem_closedBall.mpr ((dist_triangle p c w).trans (by
     linarith [mem_closedBall.mp (int_rect_subset c hr' ht' hp)]))
 have hm':=fun i=>(hm i).mono fun p hp h=>(hp h).trans (le_max_left M K)
 have hk':=fun i=>(hk i).mono fun p hp h=>(hp h).trans (le_max_right M K)
 have h₁:=int_probe_increment hb ho hu he hf hφ hε' hL hm' hk' z w hsub
 have h₂:=int_probe_approx hb hu.1 hφ ((hsub z le_rfl).trans hε') hz'
 have h₃:=int_probe_approx hb hu.1 hφ
   ((hsub w (by rw [dist_self]; exact dist_nonneg)).trans hε') hw'
 rw [abs_sub_le_iff] at h₁ h₂ h₃ ⊢
 constructor <;> simp only [div_eq_mul_inv] at * <;> linarith
section InteriorModulus
variable {S:Set (E (N+1)×ℝ)} {w:E (N+1)×ℝ} {δ ε:ℝ}
theorem int_continuity_radius (ho:IsOpen Ω) (hu:ContinuousOn u (spaceTime Ω T))
   (hS:IsCompact S) (hs:S⊆ spaceTime Ω T) (hδ:0<δ) (hε:0<ε) :
   ∃ r:ℝ,0< r∧r≤δ∧∀ z∈ S,∀ p∈ int_rect z r r, |u p-u z| ≤ ε:=by
 obtain ⟨d,hd,hd'⟩:=hS.exists_cthickening_subset_open (ho.prod isOpen_Ioo) hs
 have hc:=hS.cthickening.uniformContinuousOn_of_continuous (hu.mono hd')
 obtain ⟨b,hb,hb'⟩:=Metric.uniformContinuousOn_iff.mp hc ε hε
 let r:=min δ (min d (b/2))
 have hr:r≤ d:=(min_le_right _ _).trans (min_le_left _ _)
 have hr':r≤ b/2:=(min_le_right _ _).trans (min_le_right _ _)
 refine ⟨r,lt_min hδ (lt_min hd (half_pos hb)),min_le_left _ _,?_⟩
 intro z hz p hp
 have h₁:=mem_closedBall.mp (int_rect_subset z (le_refl r) (le_refl r) hp)
 have h₂:=closedBall_subset_cthickening hz d (mem_closedBall.mpr (h₁.trans hr))
 have h₃:=closedBall_subset_cthickening hz d (mem_closedBall_self hd.le)
 rw [← Real.dist_eq]
 exact (hb' p h₂ z h₃ (h₁.trans_lt (hr'.trans_lt (half_lt_self hb)))).le
theorem int_far_bound {M:ℝ} (hδ:0<δ) (hM:0< M) (hb:∀ p∈ S, |u p| ≤ M)
   (hz:z∈ S) (hw:w∈ S) (hr:δ≤ r) :
   |u z-u w| ≤ (2*M/δ)*r:=by
 have h₁ : |u z-u w| ≤ 2*M:=by linarith [abs_sub (u z) (u w),hb z hz,hb w hw]
 apply h₁.trans
 rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
 exact mul_le_mul_of_nonneg_left hr (by positivity)
theorem int_space_lipschitz (ho:IsOpen Ω) (hu:ContinuousOn u (spaceTime Ω T))
   (hmod:InteriorProbeModulus Ω T u) (hS:IsCompact S) (hs:S⊆ spaceTime Ω T) :
   ∃ L:ℝ,0< L∧∀ z∈ S,∀ w∈ S,z.2=w.2 → |u z-u w| ≤ L*dist z.1 w.1:=by
 obtain ⟨δ,P,Q,hδ,_,hP,_,hm⟩:=hmod S hS hs
 obtain ⟨M,hM,hb⟩:=int_bound_compact hS (hu.mono hs)
 refine ⟨max P (2*M/δ),lt_max_of_lt_left hP,?_⟩
 intro z hz w hw he
 rcases le_total (dist z.1 w.1) δ with h|h
 · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
   apply le_of_forall_pos_le_add
   intro ε hε
   obtain ⟨r,hr,hr',hb'⟩:=int_continuity_radius ho hu hS hs hδ (half_pos hε)
   have h':dist z w≤δ:=by
     rw [Prod.dist_eq,he,dist_self,max_eq_left dist_nonneg]
     exact h
   have hh:=hm z hz w hw h' r r (ε/2) hr hr' hr hr' (hb' z hz) (hb' w hw)
   rw [he,sub_self,abs_zero,zero_div,mul_zero,add_zero] at hh
   linarith
 exact (int_far_bound hδ hM hb hz hw h).trans
   (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
theorem int_pdist_space (z w:E (N+1)×ℝ):dist z.1 w.1≤ pdist z w :=
 le_add_of_nonneg_right (Real.sqrt_nonneg _)
theorem int_pdist_time (z w:E (N+1)×ℝ) : |z.2-w.2| ≤ (pdist z w)^2:=by
 rw [← Real.sq_sqrt (abs_nonneg (z.2-w.2))]
 exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left dist_nonneg) _
theorem int_small_pdist (h:pdist z w≤1):dist z w≤ pdist z w:=by
 rw [Prod.dist_eq,Real.dist_eq]
 exact max_le (int_pdist_space z w)
   ((int_pdist_time z w).trans (by nlinarith [int_pdist_nonneg z w]))
end InteriorModulus
def InteriorLipschitz (Ω:Set (E (N+1))) (T:ℝ) (u:E (N+1)×ℝ→ℝ):Prop :=
 ∀ S:Set (E (N+1)×ℝ),IsCompact S→ S⊆ spaceTime Ω T →
   ∃ L:ℝ,0< L∧ParHold S u 1 L
theorem interior_lipschitz_of_probe (ho:IsOpen Ω) (hu:ContinuousOn u (spaceTime Ω T))
   (hmod:InteriorProbeModulus Ω T u):InteriorLipschitz Ω T u:=by
 intro S hS hs
 obtain ⟨δ,P,Q,hδ,hδ',hP,hQ,hm⟩:=hmod S hS hs
 obtain ⟨M,hM,hb⟩:=int_bound_compact hS (hu.mono hs)
 obtain ⟨d,hd,hd'⟩:=hS.exists_cthickening_subset_open (ho.prod isOpen_Ioo) hs
 obtain ⟨A,hA,ha⟩:=int_space_lipschitz ho hu hmod hS.cthickening hd'
 let D:=min δ d
 have hD:=lt_min hδ hd
 refine ⟨max (2*A+P+Q) (2*M/D),lt_max_of_lt_left (by positivity),?_⟩
 intro z hz w hw
 rw [Real.rpow_one]
 let r:=pdist z w
 have hnn:=int_pdist_nonneg z w
 rcases le_total r D with h|h
 · have hr:=(le_min_iff.mp h).1
   have hr':=(le_min_iff.mp h).2
   have hdist:=int_small_pdist (hr.trans hδ')
   rcases hnn.eq_or_lt with h₀|h₀
   · have he:=dist_le_zero.mp (hdist.trans h₀.ge)
     subst w
     simp [int_pdist_self]
   apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
   apply le_of_forall_pos_le_add
   intro ε hε
   obtain ⟨τ,ht,ht',hc⟩:=int_continuity_radius ho hu hS hs hD (half_pos hε)
   have ht₁:=(le_min_iff.mp ht').1
   have ht₂:=(le_min_iff.mp ht').2
   have happrox (q:E (N+1)×ℝ) (hq:q∈ S) :
       ∀ p∈ int_rect q r τ, |u p-u q| ≤ A*r+ε/2:=by
     intro p hp
     let y:=(q.1,p.2)
     have hy:y∈ int_rect q τ τ:=⟨mem_closedBall_self ht.le,hp.2⟩
     have h₁:=closedBall_subset_cthickening hq d (int_rect_subset q hr' ht₂ hp)
     have h₂:=closedBall_subset_cthickening hq d (int_rect_subset q ht₂ ht₂ hy)
     apply (abs_sub_le (u p) (u y) (u q)).trans
     exact add_le_add ((ha p h₁ y h₂ rfl).trans
       (mul_le_mul_of_nonneg_left (mem_closedBall.mp hp.1) hA.le)) (hc q hq y hy)
   have he:=hm z hz w hw (hdist.trans hr) r τ (A*r+ε/2) h₀ hr ht ht₁
     (happrox z hz) (happrox w hw)
   have h₁:=mul_le_mul_of_nonneg_left (int_pdist_space z w) hP.le
   have h₂ : |z.2-w.2|/r≤ r:=(div_le_iff₀ h₀).mpr (by rw [← sq]; exact int_pdist_time z w)
   have h₃:=mul_le_mul_of_nonneg_left h₂ hQ.le
   unfold r at *
   linarith
 exact (int_far_bound hD hM hb hz hw h).trans
   (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
theorem interior_lipschitz {u₀:E (N+1)→ℝ}
   (hb:Bornology.IsBounded Ω) (ho:IsOpen Ω)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hg:InteriorBounded Ω T g) (hF:InteriorBounded Ω T F)
   (hc:ContinuousOn u (spaceTime Ω T)):InteriorLipschitz Ω T u :=
 interior_lipschitz_of_probe ho hc (interior_probe_modulus hb ho hu he hf hg hF)
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section PatchRestriction
theorem InGraph.local_on_patch (h:InGraph Ω T u g)
   (hb:Bornology.IsBounded Ω) (U:Set (E (N+1))) (hI:I⊆ Ioo 0 T) :
   LocalGraph (Ω∩U) I u g :=
 LocalGraph.restrict (D:=Ω) (I:=Ioo 0 T) h (cylinder_bounded hb T) inter_subset_left hI
theorem Neumann.local_on_patch {u₀:E (N+1)→ℝ} (h:Neumann Ω T u₀ u F)
   (hU:MeasurableSet U) (hm:MeasurableSet I) (hI:I⊆ Ioo 0 T) :
   LocalEq Ω U I u F:=by
 intro φ hφ hc ht
 have hzero:∀ x:E (N+1),φ (x,0)=0:=fun x=>not_ne_iff.mp
   (fun hn=>(lt_irrefl (0:ℝ)) (hI (ht (subset_tsupport φ hn)).2).1)
 have he:=h φ hφ (fun x _=>not_ne_iff.mp
   (fun hn=>(lt_irrefl T) (hI (ht (subset_tsupport φ hn)).2).2))
 simp only [hzero,mul_zero,integral_zero,sub_zero] at he
 have hμ:volume.restrict ((Ω∩U) ×ˢ I)=(volume.restrict (spaceTime Ω T)).restrict (U ×ˢ I):=by
   rw [Measure.restrict_restrict (hU.prod hm),spaceTime,Set.prod_inter_prod,
     inter_comm U Ω,inter_eq_self_of_subset_left hI]
 rw [hμ,setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U ×ˢ I) (fun p hp=>by
   rw [partialT,local_test_partial_zero ht hp,zero_apply,mul_zero]),
   setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U ×ˢ I) (fun p hp=>by
     simp only [partialX,local_test_partial_zero ht hp,zero_apply,mul_zero,Finset.sum_const_zero])]
 exact he
end PatchRestriction
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
def tShift {Y:Type*} (a:ℝ) (f:E (N+1)×ℝ→ Y) (p:E (N+1)×ℝ) :=
 f (p+(0,a))
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
section TemporalChanges
variable {a b:ℝ} {S:Set (E (N+1)×ℝ)} {α K:ℝ}
theorem timeTranslate_cyl (Ω:Set (E (N+1))) (a:ℝ) (z:E (N+1)×ℝ) (r:ℝ) :
   (fun p=>p+((0,a):E (N+1)×ℝ)) '' cyl Ω z r=cyl Ω (z+(0,a)) r:=by
 ext p
 constructor
 · rintro ⟨q,hq,rfl⟩
   simp only [cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
   exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
 · intro hp
   refine ⟨p-(0,a),?_,sub_add_cancel _ _⟩
   simp only [cyl,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
   simp only [cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo] at hp
   exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
theorem timeTranslate_mean (Ω:Set (E (N+1))) (a:ℝ) (u:E (N+1)×ℝ→ℝ)
   (z:E (N+1)×ℝ) (r:ℝ) :
   cylMean Ω z r (tShift a u)=cylMean Ω (z+(0,a)) r u:=by
 have h:=shift_integral (fun _=>(1:ℝ)) (cyl Ω z r) (0,a)
 rw [timeTranslate_cyl] at h
 simp only [setIntegral_const,smul_eq_mul,mul_one] at h
 unfold cylMean tShift
 rw [shift_integral,timeTranslate_cyl,h]
theorem timeTranslate_precise (Ω:Set (E (N+1))) (a:ℝ) (u:E (N+1)×ℝ→ℝ) :
   precise Ω (tShift a u)=tShift a (precise Ω u):=by
 funext z
 unfold tShift precise
 simp only [show (fun p=>u (p+(0,a)))=tShift a u from rfl,timeTranslate_mean]
end TemporalChanges
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
structure InteriorRegular (Ω:Set (E (N+1))) (T:ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop where
 lip:InteriorLipschitz Ω T u
 grad:∀ i,InteriorHolder Ω T (fun p=>g p i)
section SolutionRegularity
variable {κ Λ:ℝ} {u₀:E (N+1)→ℝ}
theorem Elliptic.interior_bounds (h:Elliptic (cylinder Ω T) A κ Λ)
   (ho:IsOpen Ω) (hc:ContinuousOn A (spaceTime Ω T)) :
   ∀ p∈ spaceTime Ω T,κ≤ A p∧A p≤Λ:=by
 let L:=fun p=>max κ (A p)
 let U:=fun p=>min Λ (A p)
 have hL:L =ᵐ[cylinder Ω T] A :=
   h.bounds.mono fun p hp=>max_eq_right hp.1
 have hU:U =ᵐ[cylinder Ω T] A :=
   h.bounds.mono fun p hp=>min_eq_right hp.2
 have h₁:=Measure.eqOn_open_of_ae_eq hL (ho.prod isOpen_Ioo)
   (continuousOn_const.sup hc) hc
 have h₂:=Measure.eqOn_open_of_ae_eq hU (ho.prod isOpen_Ioo)
   (continuousOn_const.inf hc) hc
 exact fun _ hp=>⟨max_eq_right_iff.mp (h₁ hp),min_eq_right_iff.mp (h₂ hp)⟩
theorem interior_regular (hΩ:InteriorTheory Ω) (hT:0< T)
   (hu:InGraph Ω T u g) (he:Neumann Ω T u₀ u F)
   (hf:∀ i,MemLp (fun p=>F p i) 2 (cylinder Ω T))
   (hflux:F =ᵐ[cylinder Ω T] flux A g G)
   (hell:Elliptic (cylinder Ω T) A κ Λ)
   (hA:InteriorHolder Ω T A) (hG:∀ i,InteriorHolder Ω T (fun p=>G p i))
   (hc:ContinuousOn u (spaceTime Ω T)) :
   InteriorRegular Ω T u (preciseGrad Ω g)∧preciseGrad Ω g =ᵐ[cylinder Ω T] g:=by
 have hac:=hA.continuous hΩ.isOpen
 obtain ⟨hgrad,hprec,hcont⟩:=interior_gradient_holder hΩ hT hell.positive hu he hf hflux
   (hell.interior_bounds hΩ.isOpen hac) hA hG
 have hgb:=interior_bounded_of_continuous hcont hprec.symm
 have hGc:ContinuousOn G (spaceTime Ω T) :=
   continuousOn_pi.mpr fun i=>(hG i).continuous hΩ.isOpen
 have hFb:=interior_bounded_flux hgb hac hGc hflux
 exact ⟨⟨interior_lipschitz hΩ.bounded hΩ.isOpen hu he hf hgb hFb hc,hgrad⟩,hprec⟩
end SolutionRegularity
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
def fluxSq (W:Set (E (N+1)×ℝ)) (G:E (N+1)×ℝ→ Fin (N+1)→ℝ) :=
 ∫ p in W,∑ i,G p i^2
theorem fluxSq_int {W:Set (E (N+1)×ℝ)}
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict W)) :
   IntegrableOn (fun p=>∑ i,G p i^2) W volume :=
 integrable_finsetSum _ (fun i _=>(hG i).integrable_sq)
theorem fluxSq_eq {W:Set (E (N+1)×ℝ)}
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict W)) :
   fluxSq W G=∑ i,∫ p in W,G p i^2 :=
 integral_finsetSum _ (fun i _=>(hG i).integrable_sq)
theorem fluxSq_mono {W D:Set (E (N+1)×ℝ)} (hs:D⊆ W)
   (hG:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict W)) :
   fluxSq D G≤ fluxSq W G :=
 setIntegral_mono_set (fluxSq_int hG) (Eventually.of_forall fun _ =>
   Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Eventually.of_forall fun _=>@hs _)
theorem energy_flux_point {a x y:ℝ} (hκ:0<κ) (h:κ≤ a) :
   -κ⁻¹*y^2≤2*((a*x+y)*x):=by
 field_simp
 nlinarith only [sq_nonneg (κ*x+y),mul_nonneg (by linarith:0≤2*a-κ)
   (mul_nonneg hκ.le (sq_nonneg x))]
theorem Neumann.comparison_time (hΩ:IsBoundedLipschitzDomain Ω)
   (hT:0< T) (hg:InGraph Ω T u g) (hA:Elliptic (cylinder Ω T) A κ Λ)
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T))
   (he:Neumann Ω T 0 u (flux A g G)) :
   ∀ᵐ t ∂volume.restrict (Ioo 0 T),(∫ x in Ω,u (x,t)^2)≤κ⁻¹*fluxSq (spaceTime Ω T) G:=by
 have hF:=flux_l2 hA hg.2.1 hG
 obtain ⟨U,_,_,ha,hb⟩:=he.trace_energy hΩ.2.2.1 hΩ.1 hT MemLp.zero hg hF
 have ht:=(hg.slices hΩ.2.2.1).2.2
 filter_upwards [ha,ht,ae_restrict_mem measurableSet_Ioo] with t hut hgt htime
 have ht':=hb t ⟨htime.1.le,htime.2.le⟩
 have hnorm:‖U t‖^2=∫ x in Ω,u (x,t)^2:=by
   rw [hut]
   exact asL2_norm_sq hgt.1
 rw [hnorm] at ht'
 simp only [Pi.zero_apply,zero_pow (by decide:2≠0),integral_zero] at ht'
 have hsub:spaceTime Ω t⊆ spaceTime Ω T :=
   Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl htime.2.le)
 have hle:cylinder Ω t≤ cylinder Ω T:=Measure.restrict_mono hsub le_rfl
 have huu:=fluxSq_mono hsub hG
 have hl : -κ⁻¹*fluxSq (spaceTime Ω t) G ≤
     2 * ∫ p in spaceTime Ω t,∑ i,flux A g G p i*g p i:=by
   have hi:IntegrableOn (fun p=>∑ i,flux A g G p i*g p i) (spaceTime Ω t) volume :=
     (integrable_finsetSum _ (fun i _=>(hF i).integrable_mul (hg.2.1 i))).mono_measure hle
   unfold fluxSq
   rw [← integral_const_mul,← integral_const_mul]
   refine integral_mono_ae (((fluxSq_int hG).mono_set hsub).const_mul _) (hi.const_mul _) ?_
   filter_upwards [ae_mono hle hA.bounds] with p hp
   rw [Finset.mul_sum,Finset.mul_sum]
   exact Finset.sum_le_sum fun i _=>energy_flux_point hA.positive hp.1
 linarith only [ht',hl,mul_le_mul_of_nonneg_left huu (inv_nonneg.mpr hA.positive.le)]
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
theorem local_comparison (hΩ:IsBoundedLipschitzDomain Ω)
   (hT:0< T) (hg:InGraph Ω T u g) (hA:Elliptic (cylinder Ω T) A κ Λ)
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T))
   (he:Neumann Ω T u₀ u (flux A g G)) (hR:0< R) (hI:tWindow z R⊆ Ioo 0 T) :
   ∃ (y:E (N+1)×ℝ→ℝ) (b:E (N+1)×ℝ→ Fin (N+1)→ℝ),
     InGraph Ω T y b ∧
     cylSq Ω z R y≤ R^2*(κ⁻¹*fluxSq (cyl Ω z R) G) ∧
     fluxSq (cyl Ω z R) b≤((1+T)/min (1/2) κ)^2*fluxSq (cyl Ω z R) G ∧
     LocalGraph (patch Ω z.1 R) (tWindow z R) (u-y) (g-b) ∧
     LocalEq Ω (ball z.1 R) (tWindow z R) (u-y)
       (fun p i=>A p*(g-b) p i):=by
 let W:=cyl Ω z R
 let H (p) (i):=W.indicator (fun q=>G q i) p
 have hw:=(cyl_open hΩ.1 z R).measurableSet
 have hs:W⊆ spaceTime Ω T:=cyl_subset_prod Ω hR le_rfl hI
 have hle:volume.restrict W≤ cylinder Ω T:=Measure.restrict_mono hs le_rfl
 have hH (i):MemLp (fun p=>H p i) 2 (cylinder Ω T):=(hG i).indicator hw
 have hEq:fluxSq (spaceTime Ω T) H=fluxSq W G:=by
   rw [fluxSq_eq hH,fluxSq_eq (fun i=>(hG i).mono_measure hle)]
   refine Finset.sum_congr rfl fun i _ => ?_
   have hx:(fun p=>H p i^2)=W.indicator (fun p=>G p i^2):=by
     funext p
     by_cases hp:p∈ W <;> simp [H,hp]
   rw [hx,setIntegral_indicator hw,inter_eq_self_of_subset_right hs]
 obtain ⟨y,b,hy,_,hb,hey,henergy⟩:=exists_neumann hΩ.2.2.1 hΩ.1.measurableSet
   hT hA (MemLp.zero:MemLp (0:E (N+1)→ℝ) 2 (volume.restrict Ω)) hH
 have htime:=hey.comparison_time hΩ hT hy hA hH
 rw [hEq] at htime
 have hsq:cylSq Ω z R y≤ R^2*(κ⁻¹*fluxSq W G):=by
   have hu:MemLp y 2 (volume.restrict (Ω ×ˢ tWindow z R)) :=
     hy.1.mono_measure (Measure.restrict_mono (Set.prod_mono (Subset.refl Ω) hI) le_rfl)
   have hbound:=cylinderL2_le (I:=tWindow z R) (isBounded_Ioo _ _).measure_lt_top hu
     (ae_mono (Measure.restrict_mono hI le_rfl) htime)
   rw [volume_timeWindow] at hbound
   exact (mono_sq_set (Set.prod_mono inter_subset_left (Subset.refl _)) hu).trans hbound
 have hD:fluxSq W b≤((1+T)/min (1/2) κ)^2*fluxSq W G:=by
   rw [← fluxSq_eq hy.2.1,← fluxSq_eq hH,hEq] at henergy
   simp only [Pi.zero_apply,zero_pow (by decide:2≠0),integral_zero,zero_add] at henergy
   exact (fluxSq_mono hs hy.2.1).trans
     ((le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)).trans henergy)
 have hgu:=hg.local_on_patch hΩ.2.2.1 (ball z.1 R) hI
 have hgy:=hy.local_on_patch hΩ.2.2.1 (ball z.1 R) hI
 have hv:=hgu.sub hgy (cyl_bounded Ω z R)
 refine ⟨y,b,hy,hsq,hD,hv,?_⟩
 have he':=(he.local_on_patch measurableSet_ball (timeWindow_measurable z R) hI).sub
   (hey.local_on_patch measurableSet_ball (timeWindow_measurable z R) hI)
   (cyl_bounded Ω z R) hgu.1 hgy.1
   (fun i=>(flux_l2 hA hg.2.1 hG i).mono_measure hle) (fun i=>(hb i).mono_measure hle)
 intro φ hφ hc ht
 refine (he' φ hφ hc ht).trans (integral_congr_ae ?_)
 filter_upwards [ae_restrict_mem hw] with p hp
 refine Finset.sum_congr rfl fun i _ => ?_
 have hx:H p i=G p i:=indicator_of_mem hp _
 simp only [Pi.sub_apply,flux,hx]
 ring
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {y:E (N+1)×ℝ→ℝ}
theorem campE_comparison (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hR:0< R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R)))
   (hv:MemLp v 2 (volume.restrict (cyl Ω z R))) :
   campE Ω z R u≤2*campE Ω z R v+2*cylSq Ω z R (u-v):=by
 let m:=cylMean Ω z R v
 have hf:=(cyl_bounded Ω z R).measure_lt_top (μ:=volume)
 have:IsFiniteMeasure (volume.restrict (cyl Ω z R)):=isFiniteMeasure_restrict.mpr hf.ne
 have hv':MemLp (fun p=>v p-m) 2 (volume.restrict (cyl Ω z R)) :=
   hv.sub (memLp_const _)
 refine (variance_min hf (cyl_pos hΩ hz hR) hu m).trans ?_
 have h:=integral_sq_add_bound hv' (hu.sub hv)
 simpa only [Pi.sub_apply,show ∀ p,v p-m+(u p-v p)=u p-m by intro p; ring] using! h
theorem campE_shift (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω) (hR:0< R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R)))
   (hy:MemLp y 2 (volume.restrict (cyl Ω z R))) :
   campE Ω z R (u-y)≤2*campE Ω z R u+2*cylSq Ω z R y ∧
   campE Ω z R u≤2*campE Ω z R (u-y)+2*cylSq Ω z R y:=by
 constructor
 · have h:=campE_comparison hΩ hz hR (hu.sub hy) hu
   rw [sub_right_comm,sub_self,zero_sub] at h
   simpa only [cylSq,Pi.neg_apply,neg_sq] using h
 · simpa only [sub_sub_cancel] using campE_comparison hΩ hz hR hu (hu.sub hy)
theorem fluxSq_comparison (hu:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R)))
   (hv:∀ i,MemLp (fun p=>G p i) 2 (volume.restrict (cyl Ω z R))) :
   fluxSq (cyl Ω z R) g≤2*fluxSq (cyl Ω z R) (g-G)+2*fluxSq (cyl Ω z R) G:=by
 rw [fluxSq_eq hu,fluxSq_eq (G:=g-G) (fun i=>(hu i).sub (hv i)),fluxSq_eq hv,
   Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _ => ?_
 simpa only [Pi.sub_apply,sub_add_cancel] using! integral_sq_add_bound ((hu i).sub (hv i)) (hv i)
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {D:ℝ}
def FullTracks (Ω:Set (E (N+1))) (z:E (N+1)×ℝ) (R:ℝ)
   (u:E (N+1)×ℝ→ℝ) (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (D:ℝ):Prop :=
 ∀ s k:ℝ,DGTrack Ω z R (excess u s k) (excessGrad u g s k) D
theorem FullTracks.dg (h:FullTracks Ω z R u g D)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R))):DGClass Ω z R u D :=
 ⟨hu,fun s _ k=>⟨_,h s k⟩⟩
theorem split_shift {e:ℝ} (he:0< e) (a m x:ℝ) :
   x^2≤(posSlope (1*a-(1*m-e))*(1*x))^2 +
     (posSlope (-1*a-(-1*m-e))*(-1*x))^2:=by
 rcases le_total m a with h|h
 · have hp:0<1*a-(1*m-e):=by linarith
   rw [show posSlope (1*a-(1*m-e))=1 by exact if_pos hp]
   simp only [one_mul]
   exact le_add_of_nonneg_right (sq_nonneg _)
 have hn:0 < -1*a-(-1*m-e):=by linarith
 rw [show posSlope (-1*a-(-1*m-e))=1 by exact if_pos hn]
 simp only [one_mul,neg_one_mul,neg_sq]
 exact le_add_of_nonneg_left (sq_nonneg _)
theorem FullTracks.split_D (h:FullTracks Ω z R u g D) (hR:0< R)
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R)))
   {e:ℝ} (he:0< e) (m:ℝ) :
   fluxSq (cyl Ω z (R/2)) g ≤
     cylD Ω z (R/2) (excessGrad u g 1 (1*m-e)) +
     cylD Ω z (R/2) (excessGrad u g (-1) (-1*m-e)):=by
 have hR₂:0< R/2:=by positivity
 have hm:=Measure.restrict_mono (cyl_mono (Ω:=Ω) (z:=z) hR₂
   (by linarith:R/2≤ R)) (le_refl volume)
 rw [fluxSq_eq (fun i=>(hg i).mono_measure hm),cylD,cylD,← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _ => ?_
 have hi (s:ℝ):=(((h s (s*m-e)).1.2.1 i).mono_measure hm).integrable_sq
 rw [← integral_add (hi 1) (hi (-1))]
 exact integral_mono ((hg i).mono_measure hm).integrable_sq ((hi 1).add (hi (-1)))
   (fun p=>split_shift he (u p) m (g p i))
theorem shift_excess {e s:ℝ} (hs : |s| = 1) (a m:ℝ) :
   (max (s*a-(s*m-e)) 0)^2≤2*(a-m)^2+2*e^2:=by
 rcases le_or_gt (s*a-(s*m-e)) 0 with h|h
 · rw [max_eq_right h,zero_pow (by decide:2≠0)]
   positivity
 rw [max_eq_left h.le,show s*a-(s*m-e)=s*(a-m)+e by ring]
 have hs':(s*(a-m))^2=(a-m)^2:=by
   rw [mul_pow,← sq_abs s,hs,one_pow,one_mul]
 nlinarith only [hs',sq_nonneg (s*(a-m)-e)]
theorem FullTracks.excess_bound (h:FullTracks Ω z R u g D)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R))) {s:ℝ} (hs : |s| = 1) (e:ℝ) :
   cylSq Ω z R (excess u s (s*cylMean Ω z R u-e)) ≤
     2*campE Ω z R u+2*volume.real (cyl Ω z R)*e^2:=by
 let m:=cylMean Ω z R u
 have hf:=(cyl_bounded Ω z R).measure_lt_top (μ:=volume)
 have hi:=sq_const_int hf hu m
 have he:IntegrableOn (fun _=>2*e^2) (cyl Ω z R) volume:=integrableOn_const hf.ne
 have hle:cylSq Ω z R (excess u s (s*m-e)) ≤
     ∫ p in cyl Ω z R,2*(u p-m)^2+2*e^2 :=
   integral_mono (h s _).1.1.integrable_sq ((hi.const_mul 2).add he)
     (fun p=>shift_excess hs (u p) m)
 refine hle.trans_eq ?_
 rw [integral_add (hi.const_mul 2) he,integral_const_mul,setIntegral_const,smul_eq_mul]
 unfold campE m
 ring
theorem FullTracks.gradient (hΩ:IsOpen Ω) (hD:1≤ D)
   (h:FullTracks Ω z R u g D) (hR:0< R)
   (hu:MemLp u 2 (volume.restrict (cyl Ω z R)))
   (hg:∀ i,MemLp (fun p=>g p i) 2 (volume.restrict (cyl Ω z R))) :
   R^2*fluxSq (cyl Ω z (R/2)) g≤64*D*(1+D)*campE Ω z R u:=by
 let m:=cylMean Ω z R u
 let M (e:ℝ):=campE Ω z R u+volume.real (cyl Ω z R)*e^2
 have hD':0< D:=by linarith
 have hsingle (e s:ℝ) (hs : |s| = 1) :
     R^2*cylD Ω z (R/2) (excessGrad u g s (s*m-e))≤32*D*(1+D)*M e:=by
   have hw:=h s (s*m-e)
   have hi:=(hw.energy hΩ hD (by positivity:0< R/2)
     (by linarith:R/2<3*R/4) (by linarith)).2
   have hle:=(cylSq_mono (by positivity:0<3*R/4) (by linarith:3*R/4≤ R)
     hw.1.1).trans (h.excess_bound hu hs e)
   refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
   refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
     (div_le_div_of_nonneg_right hle (sq_nonneg _)) (by positivity:0≤1+D)) hD'.le)
     (sq_nonneg _)).trans_eq ?_
   unfold M
   rw [show 3*R/4-R/2=R/4 by ring]
   field_simp
   ring
 have hc:Continuous (fun e:ℝ=>64*D*(1+D)*M e):=by unfold M; fun_prop
 have ht:=hc.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
 have hle:R^2*fluxSq (cyl Ω z (R/2)) g≤64*D*(1+D)*M 0:=by
   apply ge_of_tendsto ht
   filter_upwards [self_mem_nhdsWithin] with e he
   have he':0< e:=he
   have hp:=mul_le_mul_of_nonneg_left (h.split_D hR hg he' m) (sq_nonneg R)
   linarith only [hp,hsingle e 1 (by norm_num),hsingle e (-1) (by norm_num)]
 simpa [M] using hle
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
structure RegularityData (Ω:Set (E (N+1))) (κ Λ:ℝ) where
 C:ℝ
 D:ℝ
 γ:ℝ
 L:ℝ
 hC:0< C
 hD:1≤ D
 hγ:0<γ
 hγ':γ<1
 hL:0< L
 hκ:0<κ
 domain:IsBoundedLipschitzDomain Ω
 decay:HasCampanatoDecay Ω D C γ L
 tracks:∀ (z:E (N+1)×ℝ) (R:ℝ) (u:E (N+1)×ℝ→ℝ)
   (g:E (N+1)×ℝ→ Fin (N+1)→ℝ) (A:E (N+1)×ℝ→ℝ),
   0< R→ LocalGraph (patch Ω z.1 R) (tWindow z R) u g →
   Elliptic (volume.restrict (cyl Ω z R)) A κ Λ →
   LocalEq Ω (ball z.1 R) (tWindow z R) u (fun p i=>A p*g p i) →
   FullTracks Ω z R u g D
theorem regularity_data (hΩ:IsBoundedLipschitzDomain Ω) (hκ:0<κ) (Λ:ℝ) :
   Nonempty (RegularityData Ω κ Λ):=by
 obtain ⟨D,hD,htr⟩:=exists_track_constant N κ Λ hκ
 obtain ⟨C,γ,L,hC,hγ,hγ',hL,hd⟩:=campanato_decay_strong hΩ D hD
 exact ⟨⟨C,D,γ,L,hC,hD,hγ,hγ',hL,hκ,hΩ,hd,fun z R u g A=>htr Ω z R u g A hΩ.1⟩⟩
def RegularityData.coeff (P:RegularityData Ω κ Λ):=256*P.D*(1+P.D)
def RegularityData.loss (P:RegularityData Ω κ Λ) (T:ℝ) :=
 P.coeff*κ⁻¹+2*((1+T)/min (1/2) κ)^2
def RegularityData.cost (P:RegularityData Ω κ Λ):=(4*P.C+2)*κ⁻¹
theorem RegularityData.coeff_pos (P:RegularityData Ω κ Λ):0< P.coeff:=by
 have hh:=zero_lt_one.trans_le P.hD
 unfold coeff
 positivity
theorem RegularityData.loss_pos (P:RegularityData Ω κ Λ) (T:ℝ):0< P.loss T:=by
 have hc:=P.coeff_pos
 have hk:=P.hκ
 unfold loss
 positivity
theorem RegularityData.cost_pos (P:RegularityData Ω κ Λ):0< P.cost:=by
 have hc:=P.hC
 have hk:=P.hκ
 unfold cost
 positivity
theorem RegularityData.estimate (P:RegularityData Ω κ Λ)
   (hT:0< T) (hg:InGraph Ω T u g) (hA:Elliptic (cylinder Ω T) A κ Λ)
   (hG:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T))
   (he:Neumann Ω T u₀ u (flux A g G)) (hz:z.1∈ closure Ω)
   (hR:0< R) (hI:tWindow z R⊆ Ioo 0 T) :
   (∀ ρ:ℝ,0<ρ→ρ< R→ R≤ P.L →
     campE Ω z ρ u≤4*P.C*(ρ/R)^((N+1:ℝ)+2+2*P.γ)*campE Ω z R u +
       P.cost*(R^2*fluxSq (cyl Ω z R) G)) ∧
   R^2*fluxSq (cyl Ω z (R/2)) g ≤
     P.coeff*campE Ω z R u+P.loss T*(R^2*fluxSq (cyl Ω z R) G):=by
 have hΩ:=P.domain
 obtain ⟨y,b,hy,hy',hb,hv,hev⟩:=local_comparison hΩ hT hg hA hG he hR hI
 have hsub:volume.restrict (cyl Ω z R)≤ cylinder Ω T :=
   Measure.restrict_mono (cyl_subset_prod Ω hR le_rfl hI) le_rfl
 have hA':Elliptic (volume.restrict (cyl Ω z R)) A κ Λ :=
   ⟨hA.measurable.mono_measure hsub,hA.positive,ae_mono hsub hA.bounds⟩
 have ht:=P.tracks z R (u-y) (g-b) A hR hv hA' hev
 have hu:=hg.1.mono_measure hsub
 have hyR:=hy.1.mono_measure hsub
 have hcomp:=(campE_shift hΩ.1 hz hR hu hyR).1
 have hC:=P.hC
 have hD:=zero_lt_one.trans_le P.hD
 have hγ:=P.hγ
 constructor
 · intro ρ hρ hρ' hL
   have hmono:volume.restrict (cyl Ω z ρ)≤ volume.restrict (cyl Ω z R) :=
     Measure.restrict_mono (cyl_mono hρ hρ'.le) le_rfl
   have hshift:=(campE_shift hΩ.1 hz hρ (hu.mono_measure hmono) (hyR.mono_measure hmono)).2
   have hsub':=cylSq_mono hρ hρ'.le hyR
   have hdec:=P.decay z hz R hR hL _ (ht.dg hv.1) ρ hρ hρ'
   let q:=(N+1:ℝ)+2+2*P.γ
   have hq:0≤ q:=by unfold q; positivity
   have hp:0≤(ρ/R)^q:=by positivity
   have hp':(ρ/R)^q≤1 :=
     Real.rpow_le_one (by positivity) ((div_le_one hR).mpr hρ'.le) hq
   have hy0:=cylSq_nonneg Ω z R y
   have hle:=mul_le_mul_of_nonneg_left hcomp (mul_nonneg hC.le hp)
   have hcut:=mul_le_mul_of_nonneg_right hp' (mul_nonneg hC.le hy0)
   unfold cost
   unfold q at hle hcut
   linarith only [hshift,hsub',hdec,hle,hcut,
     mul_le_mul_of_nonneg_left hy' (show 0≤4*P.C+2 by positivity)]
 · have hhalf:0< R/2:=by positivity
   have hhalf':R/2≤ R:=by linarith
   have hle:volume.restrict (cyl Ω z (R/2))≤ volume.restrict (cyl Ω z R) :=
     Measure.restrict_mono (cyl_mono hhalf hhalf') le_rfl
   have h1:=fluxSq_comparison (fun i=>(hg.2.1 i).mono_measure (hle.trans hsub))
     (fun i=>(hy.2.1 i).mono_measure (hle.trans hsub))
   have h2:=ht.gradient hΩ.1 P.hD hR hv.1 hv.2.1
   have h3:=(fluxSq_mono (cyl_mono hhalf hhalf')
     (fun i=>(hy.2.1 i).mono_measure hsub)).trans hb
   unfold loss coeff
   linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg R),h2,
     mul_le_mul_of_nonneg_left h3 (sq_nonneg R),
     mul_le_mul_of_nonneg_left hcomp (show 0≤ P.D*(1+P.D) by positivity),
     mul_le_mul_of_nonneg_left hy' (show 0≤ P.D*(1+P.D) by positivity)]
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
theorem small_factor {p m:ℝ} (A:ℝ) (hpm:m< p) :
   ∃ θ:ℝ,0<θ∧θ<1∧A*θ^p≤θ^m/2:=by
 have hx:=sub_pos.mpr hpm
 have h:=((Real.continuous_rpow_const hx.le).tendsto 0).const_mul A
 rw [Real.zero_rpow hx.ne',mul_zero] at h
 have h':∀ᶠ θ in 𝓝[>] (0:ℝ),A*θ^(p-m)<1/2 :=
   (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))
 obtain ⟨θ,⟨ht,ht'⟩,hθ⟩ :=
   ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and h').exists
 refine ⟨θ,ht,ht',?_⟩
 rw [Real.rpow_sub ht] at hθ
 have hpos:=Real.rpow_pos_of_pos ht m
 field_simp at hθ ⊢
 exact hθ.le
theorem morrey_iteration {p q m ρ L F:ℝ} (A:ℝ) (hm:0< m) (hp:m< p)
   (hq:m≤ q) (hρ:0<ρ) (hρ':ρ≤1) (hL:0≤ L) (hF:0≤ F) :
   ∃ K:ℝ,0< K∧∀ f:ℝ→ℝ,f ρ≤ F →
     (∀ r:ℝ,0< r→ r≤ρ→0≤ f r) →
     (∀ r R:ℝ,0< r→ r≤ R→ R≤ρ→ f r≤ f R) →
     (∀ r R:ℝ,0< r→ r< R→ R≤ρ→ f r≤ A*(r/R)^p*f R+L*R^q) →
     ∀ r:ℝ,0< r→ r≤ρ→ f r≤ K*r^m:=by
 obtain ⟨θ,ht,ht',hθ⟩:=small_factor A hp
 let B:=1+F/ρ^m+2*L/θ^m
 have hB:0< B:=by unfold B; positivity
 have hBF:F≤ B*ρ^m:=by
   rw [← div_le_iff₀ (by positivity:0<ρ^m)]
   unfold B
   linarith only [show 0≤2*L/θ^m by positivity]
 have hBL:L≤ B*θ^m/2:=by
   have hle:2*L/θ^m≤ B:=le_add_of_nonneg_left (by positivity)
   linarith only [(div_le_iff₀ (by positivity:0<θ^m)).mp hle]
 refine ⟨B/θ^m,by positivity,?_⟩
 intro f hf hn hmono hstep
 have hi (n:ℕ):f (θ^n*ρ)≤ B*(θ^n*ρ)^m:=by
   induction n with
   | zero=>simpa only [pow_zero,one_mul] using hf.trans hBF
   | succ n ih =>
     rw [pow_succ',mul_assoc]
     let R:=θ^n*ρ
     have hr:0< R:=by unfold R; positivity
     have hr':R≤ρ:=mul_le_of_le_one_left hρ.le (pow_le_one₀ ht.le ht'.le)
     have hlt:=mul_lt_of_lt_one_left hr ht'
     refine (hstep (θ*R) R (mul_pos ht hr) hlt hr').trans ?_
     rw [mul_div_cancel_right₀ _ hr.ne',Real.mul_rpow ht.le hr.le]
     have ha:=mul_le_mul_of_nonneg_right hθ (hn R hr hr')
     have hb:=mul_le_mul_of_nonneg_left ih (show 0≤θ^m/2 by positivity)
     have hc:=mul_le_mul hBL (Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans hρ') hq)
       (by positivity) (by positivity)
     change A*θ^p*f R+L*R^q≤ B*(θ^m*R^m)
     change θ^m/2*f R≤θ^m/2*(B*R^m) at hb
     linarith only [ha,hb,hc]
 intro r hr hr'
 obtain ⟨n,hl,hu⟩:=exists_nat_pow_near_of_lt_one (div_pos hr hρ)
   ((div_le_one hρ).mpr hr') ht ht'
 have hle:=hmono r (θ^n*ρ) hr ((div_le_iff₀ hρ).mp hu)
   (mul_le_of_le_one_left hρ.le (pow_le_one₀ ht.le ht'.le))
 have hm':θ^m*(θ^n*ρ)^m≤ r^m:=by
   rw [← Real.mul_rpow (by positivity) (by positivity),← mul_assoc,← pow_succ']
   exact Real.rpow_le_rpow (by positivity) ((lt_div_iff₀ hρ).mp hl).le hm.le
 refine (hle.trans (hi n)).trans ?_
 rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 linarith only [mul_le_mul_of_nonneg_left hm' hB.le]
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {S:Set (E (N+1)×ℝ)} {α β K ρ:ℝ}
def Admissible (Ω:Set (E (N+1))) (T:ℝ) (S:Set (E (N+1)×ℝ)) (R:ℝ) :=
 ∀ z∈ S,z.1∈ closure Ω∧tWindow z R⊆ Ioo 0 T
theorem Admissible.mono (h:Admissible Ω T S R) (hr:0< r) (hr':r≤ R) :
   Admissible Ω T S r :=
 fun z hz=>⟨(h z hz).1,(timeWindow_mono hr hr').trans (h z hz).2⟩
structure ForcedFlow (Ω:Set (E (N+1))) (T κ Λ:ℝ) (u:E (N+1)×ℝ→ℝ)
   (g G:E (N+1)×ℝ→ Fin (N+1)→ℝ):Prop where
 positive:0< T
 graph:InGraph Ω T u g
 forcing:∀ i,MemLp (fun p=>G p i) 2 (cylinder Ω T)
 equation:∃ A u₀,Elliptic (cylinder Ω T) A κ Λ∧Neumann Ω T u₀ u (flux A g G)
theorem ForcedFlow.l2 (h:ForcedFlow Ω T κ Λ u g G) (had:Admissible Ω T S R)
   (hz:z∈ S) (hr:0< r) (hr':r≤ R) :
   MemLp u 2 (volume.restrict (cyl Ω z r)) :=
 h.graph.1.mono_measure (Measure.restrict_mono (cyl_subset_prod Ω hr hr' (had z hz).2) le_rfl)
theorem forcing_scale (h:MorreyOn Ω S G α K R)
   (hz:z∈ S) (hr:0< r) (hr':r≤ R) :
   r^2*fluxSq (cyl Ω z r) G≤ K*r^((N+1:ℝ)+2+2*α):=by
 refine (mul_le_mul_of_nonneg_left (h z hz r hr hr') (sq_nonneg r)).trans_eq ?_
 rw [show (N+1:ℝ)+2+2*α=2+((N+1:ℝ)+2*α) by ring,Real.rpow_add hr (2:ℝ) ((N+1:ℝ)+2*α),Real.rpow_two]
 ring
theorem RegularityData.uniform_camp (P:RegularityData Ω κ Λ)
   (hβ:0<β) (hβα:β≤α) (hβγ:β< P.γ) (hK:0≤ K) (hF:0≤ F)
   (hρ:0<ρ) (hρ':ρ≤1) (hρL:ρ≤ P.L) (hρR:ρ≤ R) :
   ∃ B:ℝ,0< B∧∀ (T:ℝ) (u:E (N+1)×ℝ→ℝ)
     (g G:E (N+1)×ℝ→ Fin (N+1)→ℝ) (S:Set (E (N+1)×ℝ)),
     ForcedFlow Ω T κ Λ u g G→(∫ p in spaceTime Ω T,u p^2)≤ F →
     Admissible Ω T S R→ MorreyOn Ω S G α K R →
     ∀ z∈ S,CampAt Ω z ρ u β B∧cylSq Ω z ρ u≤ F:=by
 let m:=(N+1:ℝ)+2+2*β
 have hm:0< m:=by unfold m; positivity
 obtain ⟨B,hB,hiter⟩:=morrey_iteration (4*P.C) hm
   (by unfold m; linarith:m<(N+1:ℝ)+2+2*P.γ)
   (by unfold m; linarith:m≤(N+1:ℝ)+2+2*α)
   hρ hρ' (mul_nonneg P.cost_pos.le hK) hF
 refine ⟨B,hB,?_⟩
 intro T u g G S h hfu had hM z hz
 have hΩ:=P.domain.1
 have hz':=(had z hz).1
 have hI:=(had z hz).2
 have hu:=h.l2 had hz hρ hρR
 have hf:=(mono_sq_set (cyl_subset_prod Ω hρ hρR hI) h.graph.1).trans hfu
 refine ⟨⟨hz',hu,?_⟩,hf⟩
 apply hiter (fun r=>campE Ω z r u) ((campE_le_cylSq hΩ hz' hρ hu).trans hf)
   (fun _ _ _=>campE_nonneg _ _ _ _)
 · intro r d hr hr' hd
   exact campE_mono hΩ hz' hr hr' (h.l2 had hz (hr.trans_le hr') (hd.trans hρR))
 intro r d hr hr' hd
 have hdR:=hd.trans hρR
 have hd':=hr.trans hr'
 obtain ⟨A,u₀,hA,he⟩:=h.equation
 have hmain:=(P.estimate h.positive h.graph hA h.forcing he hz' hd'
   ((timeWindow_mono hd' hdR).trans hI)).1 r hr hr' (hd.trans hρL)
 refine hmain.trans (add_le_add le_rfl ?_)
 rw [mul_assoc P.cost]
 exact mul_le_mul_of_nonneg_left (forcing_scale hM hz hd' hdR) P.cost_pos.le
theorem RegularityData.gradient (P:RegularityData Ω κ Λ)
   (_hβ:0<β) (hβα:β≤α) (hK:0≤ K) {B:ℝ}
   (hρ':ρ≤1) (hρR:ρ≤ R) (h:ForcedFlow Ω T κ Λ u g G)
   (had:Admissible Ω T S R) (hM:MorreyOn Ω S G α K R)
   (hc:∀ z∈ S,CampAt Ω z ρ u β B) :
   MorreyOn Ω S g β ((P.coeff*B+P.loss T*K)*2^((N+1:ℝ)+2*β)) (ρ/2):=by
 intro z hz r hr hr'
 have hd:2*r≤ρ:=by linarith
 have hdR:=hd.trans hρR
 have hd':0<2*r:=by positivity
 obtain ⟨A,u₀,hA,he⟩:=h.equation
 have hmain:=(P.estimate h.positive h.graph hA h.forcing he (had z hz).1 hd'
   ((timeWindow_mono hd' hdR).trans (had z hz).2)).2
 rw [mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)] at hmain
 have h1:=mul_le_mul_of_nonneg_left ((hc z hz).2.2 (2*r) hd' hd) P.coeff_pos.le
 have h2:=mul_le_mul_of_nonneg_left (forcing_scale hM hz hd' hdR) (P.loss_pos T).le
 let p:=(N+1:ℝ)+2*β
 have h3:(2*r)^((N+1:ℝ)+2+2*α)≤(2*r)^((N+1:ℝ)+2+2*β) :=
   Real.rpow_le_rpow_of_exponent_ge hd' (hd.trans hρ') (by linarith)
 have h4:=h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) (P.loss_pos T).le)
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd')
 refine hmain.trans ((add_le_add h1 h4).trans_eq ?_)
 rw [show (N+1:ℝ)+2+2*β=2+p by unfold p; ring,Real.rpow_add hd',Real.rpow_two,
   Real.mul_rpow (by norm_num:(0:ℝ)≤2) hr.le]
 unfold p
 ring
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {S:Set (E (N+1)×ℝ)} {α β K ρ:ℝ}
theorem neumann_camp_uniform (hΩ:IsBoundedLipschitzDomain Ω) (hκ:0<κ) (Λ:ℝ)
   (hα:0<α) (hK:0≤ K) (hF:0≤ F) (hR:0< R) :
   ∃ β B ρ:ℝ,0<β∧β<1∧β≤α∧0< B∧0<ρ∧ρ≤ R∧ρ≤1 ∧
     ∀ (T:ℝ) (u:E (N+1)×ℝ→ℝ) (g G:E (N+1)×ℝ→ Fin (N+1)→ℝ)
     (S:Set (E (N+1)×ℝ)),
     ForcedFlow Ω T κ Λ u g G→(∫ p in spaceTime Ω T,u p^2)≤ F →
     Admissible Ω T S R→ MorreyOn Ω S G α K R →
     ∀ z∈ S,CampAt Ω z ρ u β B∧cylSq Ω z ρ u≤ F:=by
 obtain ⟨P⟩:=regularity_data hΩ hκ Λ
 let β:=min α P.γ/2
 have hβ:0<β:=half_pos (lt_min hα P.hγ)
 have hβ':β≤α:=by unfold β; linarith [min_le_left α P.γ]
 have hβγ:β< P.γ:=by unfold β; linarith [min_le_right α P.γ,P.hγ]
 let ρ:=min P.L (min R 1)
 have hρ:0<ρ:=lt_min P.hL (lt_min hR zero_lt_one)
 have hρL:ρ≤ P.L:=min_le_left _ _
 have hρR:ρ≤ R:=(min_le_right _ _).trans (min_le_left _ _)
 have hρ':ρ≤1:=(min_le_right _ _).trans (min_le_right _ _)
 obtain ⟨B,hB,h⟩:=P.uniform_camp hβ hβ' hβγ hK hF hρ hρ' hρL hρR
 exact ⟨β,B,ρ,hβ,hβγ.trans P.hγ',hβ',hB,hρ,hρR,hρ',h⟩
theorem neumann_morrey_uniform (hΩ:IsBoundedLipschitzDomain Ω) (hκ:0<κ) (Λ T:ℝ)
   (hα:0<α) (hK:0≤ K) (hF:0≤ F) (hR:0< R) :
   ∃ β B ρ:ℝ,0<β∧β<1∧β≤α∧0< B∧0<ρ∧ρ≤ R ∧
     ∀ (u:E (N+1)×ℝ→ℝ) (g G:E (N+1)×ℝ→ Fin (N+1)→ℝ)
       (S:Set (E (N+1)×ℝ)),
     MeasurableSet S→ ForcedFlow Ω T κ Λ u g G→(∫ p in spaceTime Ω T,u p^2)≤ F →
     Admissible Ω T S R→ MorreyOn Ω S G α K R →
     ParHold S (precise Ω u) β B∧(∀ z∈ S, |precise Ω u z| ≤ B) ∧
     (precise Ω u =ᵐ[volume.restrict (S∩spaceTime Ω T)] u)∧MorreyOn Ω S g β B ρ:=by
 obtain ⟨P⟩:=regularity_data hΩ hκ Λ
 obtain ⟨β,M,r,hβ,hβ',hβα,hM,hr,hrR,hr',hc⟩:=neumann_camp_uniform hΩ hκ Λ hα hK hF hR
 obtain ⟨H,hH,hh⟩:=campanato_holder_uniform hΩ hβ hM.le hr F
 let D:=(P.coeff*M+P.loss T*K)*2^((N+1:ℝ)+2*β)
 let B:=max H D
 have hHB:H≤ B:=le_max_left _ _
 have hDB:D≤ B:=le_max_right _ _
 refine ⟨β,B,r/2,hβ,hβ',hβα,hH.trans_le hHB,half_pos hr,by linarith,?_⟩
 intro u g G S hS h hfu had hM'
 have hcamp z hz:=(hc T u g G S h hfu had hM' z hz).1
 obtain ⟨hhold,hb,ha⟩:=hh hS measurableSet_Ioo h.graph.1 hfu (had.mono hr hrR)
   (fun z hz=>(hcamp z hz).2.2)
 refine ⟨?_,fun z hz=>(hb z hz).trans hHB,ha,?_⟩
 · intro z hz w hw
   exact (hhold z hz w hw).trans (mul_le_mul_of_nonneg_right hHB
     (Real.rpow_nonneg (pdist_nonneg z w) _))
 intro z hz s hs hs'
 have hbound:=P.gradient hβ hβα hK hr' hrR h had hM' hcamp
 exact (hbound z hz s hs hs').trans (mul_le_mul_of_nonneg_right hDB (by positivity))
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {S:Set (E (N+1)×ℝ)} {α β K ρ:ℝ}
theorem camp_mean_error (P:UniformCone Ω) (hΩ:IsOpen Ω) (hβ:0<β) (hK:0≤ K)
   (hρ:0<ρ) (hρ':2*ρ≤ P.R)
   (hu:CampAt Ω z ρ u β K) (hv:CampAt Ω z ρ v β K)
   (hr:0< r) (hr':r≤ρ) {δ:ℝ} (hδ:0<δ)
   (hd:cylSq Ω z r (u-v)≤ P.lower*r^(N+1+2)*δ^2) :
   |precise Ω u z-precise Ω v z| ≤ 2*radialK β (P.meanK β K)*r^β+δ:=by
 have h1:=(hu.limits P hΩ hβ hK hρ hρ').2 r hr hr'
 have h2:=(hv.limits P hΩ hβ hK hρ hρ').2 r hr hr'
 have hs:=Measure.restrict_mono (cyl_mono (Ω:=Ω) (z:=z) hr hr') (le_refl volume)
 have hi:=hu.2.1.mono_measure hs
 have hj:=hv.2.1.mono_measure hs
 have hf:=(cyl_bounded Ω z r).measure_lt_top (μ:=volume)
 have:IsFiniteMeasure (volume.restrict (cyl Ω z r)):=isFiniteMeasure_restrict.mpr hf.ne
 have hp:=cyl_pos hΩ hu.1 hr
 have hm : |cylMean Ω z r u-cylMean Ω z r v| ≤ δ:=by
   have hh:=(sq_integral_le hf hp ((hi.sub hj).integrable (by norm_num))
     (hi.sub hj).integrable_sq).trans (mul_le_mul_of_nonneg_left (hd.trans
     (mul_le_mul_of_nonneg_right (P.cyl_lower hΩ hu.1 hr (by linarith)) (sq_nonneg _))) hp.le)
   apply le_of_sq_le_sq _ hδ.le
   unfold cylMean
   rw [sq_abs,← sub_div,← integral_sub (hi.integrable (by norm_num)) (hj.integrable (by norm_num)),div_pow,
     div_le_iff₀ (sq_pos_of_pos hp)]
   simpa only [Pi.sub_apply, ← mul_assoc, ← sq,mul_comm (volume.real _^2)] using hh
 rw [abs_sub_comm] at h2
 linarith only [h1,h2,hm,abs_sub_le (precise Ω u z) (cylMean Ω z r u) (cylMean Ω z r v),
   abs_sub_le (precise Ω u z) (cylMean Ω z r v) (precise Ω v z)]
theorem camp_exterior (hΩ:IsBoundedLipschitzDomain Ω)
   (hβ:0<β) (hK:0≤ K) (hρ:0<ρ) {ε:ℝ} (hε:0<ε) :
   ∃ δ:ℝ,0<δ∧∀ (u v:E (N+1)×ℝ→ℝ) (z:E (N+1)×ℝ),
     CampAt Ω z ρ u β K→ CampAt Ω z ρ v β K →
     cylSq Ω z ρ (u-v)≤δ → |precise Ω u z-precise Ω v z| < ε:=by
 obtain ⟨P⟩:=uniform_cone hΩ
 let d:=min ρ (P.R/2)
 have hd:0< d:=lt_min hρ (half_pos P.Rpos)
 have hd':2*d≤ P.R:=by unfold d; linarith [min_le_right ρ (P.R/2)]
 have hdρ:d≤ρ:=min_le_left _ _
 have hsmall:=((Real.continuous_rpow_const hβ.le).tendsto 0).const_mul
   (2*radialK β (P.meanK β K))
 rw [Real.zero_rpow hβ.ne',mul_zero] at hsmall
 obtain ⟨r,⟨hr,hr'⟩,he⟩:=((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and
   ((hsmall.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hε)))).exists
 have hp:=P.lower_pos
 refine ⟨P.lower*r^(N+1+2)*(ε/2)^2,by positivity,?_⟩
 intro u v z hu hv hdiff
 have hshrink {f:E (N+1)×ℝ→ℝ} (h:CampAt Ω z ρ f β K):CampAt Ω z d f β K :=
   ⟨h.1,h.2.1.mono_measure (Measure.restrict_mono (cyl_mono hd hdρ) le_rfl),
     fun t ht ht'=>h.2.2 t ht (ht'.trans hdρ)⟩
 have hle:=(cylSq_mono hr (hr'.le.trans hdρ) (hu.2.1.sub hv.2.1)).trans hdiff
 refine lt_of_le_of_lt (camp_mean_error P hΩ.1 hβ hK hd hd' (hshrink hu) (hshrink hv)
   hr hr'.le (half_pos hε) hle) ?_
 exact (add_lt_add_left he _).trans_eq (add_halves ε)
theorem neumann_exterior (hΩ:IsBoundedLipschitzDomain Ω) (hκ:0<κ) (Λ:ℝ)
   (hα:0<α) (hK:0≤ K) (hF:0≤ F) (hR:0< R) {ε:ℝ} (hε:0<ε) :
   ∃ δ:ℝ,0<δ∧∀ (T:ℝ) (S:Set (E (N+1)×ℝ))
     (u v:E (N+1)×ℝ→ℝ) (g G b H:E (N+1)×ℝ→ Fin (N+1)→ℝ),
     Admissible Ω T S R →
     ForcedFlow Ω T κ Λ u g G→(∫ p in spaceTime Ω T,u p^2)≤ F →
     ForcedFlow Ω T κ Λ v b H→(∫ p in spaceTime Ω T,v p^2)≤ F →
     MorreyOn Ω S G α K R→ MorreyOn Ω S H α K R →
     (∫ p in spaceTime Ω T,(u p-v p)^2)≤δ →
     ∀ z∈ S, |precise Ω u z-precise Ω v z| < ε:=by
 obtain ⟨β,B,d,hβ,_,_,hB,hd,hd',_,hc⟩:=neumann_camp_uniform hΩ hκ Λ hα hK hF hR
 obtain ⟨δ,hδ,h⟩:=camp_exterior hΩ hβ hB.le hd hε
 refine ⟨δ,hδ,?_⟩
 intro T S u v g G b H had hu hfu hv hfv hG hH he z hz
 have hi:=hu.graph.1.sub hv.graph.1
 exact h u v z (hc T u g G S hu hfu had hG z hz).1 (hc T v b H S hv hfv had hH z hz).1
   ((mono_sq_set (cyl_subset_prod Ω hd hd' (had z hz).2) hi).trans he)
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω:Set (E (N+1))} {T κ Λ τ F:ℝ}
   {u₀:E (N+1)→ℝ} {u v A:E (N+1)×ℝ→ℝ}
   {g G:E (N+1)×ℝ→ Fin (N+1)→ℝ} {z:E (N+1)×ℝ} {r R:ℝ}
variable {S:Set (E (N+1)×ℝ)} {α β K ρ:ℝ}
theorem precise_eq_continuous (hΩ:IsOpen Ω) (hz:z.1∈ closure Ω)
   (ht:0< z.2) (ht':z.2≤ T)
   (hv:ContinuousOn v (slab Ω 0 T))
   (hu:MemLp u 2 (cylinder Ω T)) (he:u =ᵐ[cylinder Ω T] v) :
   precise Ω u z=v z:=by
 apply Tendsto.limUnder_eq
 rw [Metric.tendsto_nhds]
 intro ε hε
 obtain ⟨δ,hδ,hδ'⟩:=Metric.continuousWithinAt_iff.mp
   (hv z ⟨hz,ht.le,ht'⟩) (ε/2) (half_pos hε)
 have hd:0< min 1 (min z.2 δ):=lt_min zero_lt_one (lt_min ht hδ)
 filter_upwards [half_pow_tendsto.eventually (gt_mem_nhds hd)] with j hj
 let r:=(1/2:ℝ)^j
 have hr:0< r:=by unfold r; positivity
 have h1:r< min 1 (min z.2 δ):=hj
 obtain ⟨hr₁,hr₂,hr₃⟩:=(show r<1∧r< z.2∧r<δ by simpa only [lt_min_iff] using h1)
 have hi:tWindow z r⊆ Ioo 0 T:=Ioo_subset_Ioo (by nlinarith) ht'
 have hs:cyl Ω z r⊆ spaceTime Ω T:=cyl_subset_prod Ω hr le_rfl hi
 have hle:volume.restrict (cyl Ω z r)≤ cylinder Ω T:=Measure.restrict_mono hs le_rfl
 have hp:=cyl_pos hΩ hz hr
 have hf:=(cyl_bounded Ω z r).measure_lt_top (μ:=volume)
 have:IsFiniteMeasure (volume.restrict (cyl Ω z r)):=isFiniteMeasure_restrict.mpr hf.ne
 have hiu:=(hu.mono_measure hle).integrable (by norm_num)
 have hic:Integrable (fun _=>v z) (volume.restrict (cyl Ω z r)):=integrable_const _
 have hdiff : |∫ p in cyl Ω z r,u p-v z| ≤ volume.real (cyl Ω z r)*(ε/2):=by
   refine abs_integral_le_integral_abs.trans ?_
   rw [← smul_eq_mul (volume.real _),← setIntegral_const]
   refine integral_mono_ae (hiu.sub hic).abs (integrableOn_const hf.ne) ?_
   filter_upwards [ae_mono hle he,ae_restrict_mem (cyl_open hΩ z r).measurableSet] with p hep hp'
   have hx:=hs hp'
   have hd':dist p z<δ:=by
     rw [Prod.dist_eq,max_lt_iff]
     refine ⟨(mem_ball.mp hp'.1.2).trans hr₃,?_⟩
     rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hp'.2.2)]
     nlinarith [hp'.2.1]
   have hh:=hδ' ⟨subset_closure hx.1,hx.2.1.le,hx.2.2.le⟩ hd'
   rw [Real.dist_eq,← hep] at hh
   exact hh.le
 change dist (cylMean Ω z r u) (v z)<ε
 rw [Real.dist_eq,cylMean,div_sub' hp.ne',abs_div,abs_of_pos hp]
 refine lt_of_le_of_lt ((div_le_iff₀ hp).mpr ?_) (half_lt_self hε)
 rw [integral_sub hiu hic,setIntegral_const,smul_eq_mul] at hdiff
 simpa only [mul_comm] using hdiff
end Parabolic
end
section
open Sobolev
namespace Parabolic
variable {N:ℕ} {Ω D D' U U':Set (E (N+1))} {I I':Set ℝ} {T:ℝ}
   {u v φ ψ A:E (N+1)×ℝ→ℝ} {g G F:E (N+1)×ℝ→ Fin (N+1)→ℝ}
   {z:E (N+1)×ℝ} {r R a:ℝ}
theorem interior_theory_of_domain (hΩ:IsBoundedLipschitzDomain Ω) :
   InteriorTheory Ω :=
 interior_theory hΩ (campanato_holder hΩ) (campanato_decay hΩ) (exists_dg_constant N)
end Parabolic
end
end
end
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped NNReal ENNReal RealInnerProductSpace
open Parabolic Sobolev
set_option maxHeartbeats 950000 in
theorem OMA.solution : OMA.R_arxiv_2304_04329_R1_H2_R1.H4 := by
  refine fun N Ω hΩ => ⟨precise Ω,?_,?_,?_⟩
  · exact fun u a z => congrFun (timeTranslate_precise Ω a u) z
  · intro u T _ hc z hz
    have hK : IsCompact (slab Ω 0 T) :=
      hΩ.2.2.1.isCompact_closure.prod isCompact_Icc
    have hm : MemLp u 2 (volume.restrict (slab Ω 0 T)) :=
      (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable hK.measurableSet)).mpr
        ((hc.pow 2).integrableOn_compact hK)
    have hs : spaceTime Ω T ⊆ slab Ω 0 T :=
      Set.prod_mono subset_closure Ioo_subset_Icc_self
    exact precise_eq_continuous hΩ.1 hz.1 hz.2.1 hz.2.2 hc
      (hm.mono_measure (Measure.restrict_mono hs le_rfl)) (EventuallyEq.refl _ _)
  · refine fun T hT κ Λ α K B R hκ hα hK hB hR => ?_
    have had {S : Set (E (N+1) × ℝ)}
        (h : S ⊆ slab Ω 0 T ∧ ∀ z ∈ S, R^2 ≤ z.2) : Admissible Ω T S R :=
      fun z hz => ⟨(h.1 hz).1,Ioo_subset_Ioo (sub_nonneg.mpr (h.2 z hz)) (h.1 hz).2.2⟩
    have flow {u A : E (N+1) × ℝ → ℝ} {g G : E (N+1) × ℝ → Fin (N+1) → ℝ}
        (hu : MemLp u 2 (cylinder Ω T))
        (hg : ∀ i, MemLp (g · i) 2 (cylinder Ω T) ∧ MemLp (G · i) 2 (cylinder Ω T))
        (hd : ∃ f : ℕ → E (N+1) × ℝ → ℝ, (∀ j,ContDiff ℝ 1 (f j)) ∧
          Tendsto (fun j => ∫ y in spaceTime Ω T,(f j y-u y)^2) atTop (𝓝 0) ∧
          ∀ i,Tendsto (fun j => ∫ y in spaceTime Ω T,(partialX (f j) y i-g y i)^2) atTop (𝓝 0))
        (ha : AEStronglyMeasurable A (cylinder Ω T))
        (hb : ∀ᵐ y ∂cylinder Ω T,A y ∈ Icc κ Λ)
        (he : ∃ a,Neumann Ω T a u (flux A g G)) : ForcedFlow Ω T κ Λ u g G := by
      obtain ⟨a,he⟩ := he
      exact ⟨hT,⟨hu,fun i => (hg i).1,hd⟩,fun i => (hg i).2,A,a,⟨ha,hκ,hb⟩,he⟩
    refine ⟨?_,?_,?_⟩
    · obtain ⟨β,C,r,hβ,hβ',_,hC,hr,hr',hc⟩ := neumann_morrey_uniform hΩ hκ Λ T hα hK hB hR
      refine ⟨β,C,r,hβ,hβ'.le,hC,hr,hr',?_⟩
      intro u A g G hu S hS hs hM
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hu
      obtain ⟨hh,_,he,hm⟩ := hc u g G S hS (flow h₁ h₂ h₃ h₄ h₅ h₇) h₆ (had hs) hM
      exact ⟨by rw [Measure.restrict_restrict hS]; exact he,hh,hm⟩
    · intro ε hε
      obtain ⟨δ,hδ,hd⟩ := neumann_exterior hΩ hκ Λ hα hK hB hR hε
      refine ⟨δ,hδ,?_⟩
      intro S hS u A g G v D b J hu hv
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hu
      obtain ⟨h₁',h₂',h₃',h₄',h₅',h₆',h₇'⟩ := hv
      exact hd T S u v g G b J (had hS) (flow h₁ h₂ h₃ h₄ h₅ h₇) h₆
        (flow h₁' h₂' h₃' h₄' h₅' h₇') h₆'
    · intro u A g G hu hA hG
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,a,he⟩ := hu
      have hg : Parabolic.InGraph Ω T u g := ⟨h₁,fun i => (h₂ i).1,h₃⟩
      have ha : Elliptic (cylinder Ω T) A κ Λ := ⟨h₄,hκ,h₅⟩
      have hn : Neumann Ω T a u (flux A g G) := he
      have hf := flux_l2 ha hg.2.1 (G := G) (fun i => (h₂ i).2)
      have hi := interior_theory_of_domain hΩ
      have hA' : InteriorHolder Ω T A := hA
      obtain ⟨hh,hp,_⟩ := interior_gradient_holder hi hT hκ hg hn hf
        (EventuallyEq.refl _ _) (ha.interior_bounds hΩ.1 (hA'.continuous hΩ.1)) hA' hG
      exact ⟨hp,hh,fun hc => (interior_regular hi hT hg hn hf
        (EventuallyEq.refl _ _) ha hA' hG hc).1.lip⟩
