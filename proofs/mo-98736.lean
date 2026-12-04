import OMAStatements.S_mo_98736

/- Source: john mangual, MO98736, and the registered statement’s proposed formula.
The exact8pattern calculation and full irrational-rotation empirical-distribution
argument below were independently assembled by d7. Mathlib ingredients are credited
in the submission Uses line. -/

open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace D7NilDensity
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
abbrev T := AddCircle (1:ℝ)

noncomputable def empirical (θ : T) (N : ℕ) : ProbabilityMeasure T :=
  ⟨(((N+1:ℕ):ℝ≥0∞)⁻¹) • ∑ k : Fin (N+1), Measure.dirac ((k.val+1) • θ),by
    constructor
    simp [Measure.smul_apply,ENNReal.inv_mul_cancel]⟩

noncomputable def haar : ProbabilityMeasure T := ⟨volume,by constructor; simp⟩

lemma continuous_integrable (μ : ProbabilityMeasure T) (f : C(T,ℂ)) : Integrable f (μ:Measure T) := by
  simpa using ContinuousOn.integrableOn_compact (μ:=(μ:Measure T)) isCompact_univ f.continuous.continuousOn

lemma empirical_integral (θ : T) (N : ℕ) (f : C(T,ℂ)) :
    (∫ x, f x ∂(empirical θ N : Measure T)) =
      (((N+1:ℕ):ℝ)⁻¹) • (∑ k : Fin (N+1), f ((k.val+1) • θ)) := by
  change (∫ x, f x ∂((((N+1:ℕ):ℝ≥0∞)⁻¹) • ∑ k : Fin (N+1), Measure.dirac ((k.val+1) • θ))) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [integral_finsetSum_measure (fun k hk => integrable_dirac (by finiteness))]
  simp

lemma prob_integral_dist (μ : ProbabilityMeasure T) (f g : C(T,ℂ)) :
    dist (∫ x, f x ∂(μ:Measure T)) (∫ x, g x ∂(μ:Measure T)) ≤ dist f g := by
  rw [dist_eq_norm,← integral_sub (continuous_integrable μ f) (continuous_integrable μ g),dist_eq_norm]
  have h := norm_integral_le_of_norm_le (μ:=(μ:Measure T)) (integrable_const ‖f-g‖)
    (ae_of_all _ (fun x => (f-g).norm_coe_le_norm x))
  simpa using h

noncomputable def geomMean (z : ℂ) (N : ℕ) : ℂ :=
  (∑ k ∈ Finset.range (N+1), z^(k+1)) / ((N+1:ℕ):ℂ)

lemma geomMean_bound {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ 1) (N : ℕ) :
    ‖geomMean z N‖ ≤ (2/‖z-1‖)/((N+1:ℕ):ℝ) := by
  have hnorm : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsum : ‖∑ k ∈ Finset.range (N+1),z^k‖ ≤ 2/‖z-1‖ := by
    apply (le_div_iff₀ hnorm).mpr
    rw [← norm_mul,geom_sum_mul]
    calc
      ‖z^(N+1)-1‖ ≤ ‖z^(N+1)‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow,hz]
  have he : (∑ k ∈ Finset.range (N+1),z^(k+1)) =
      (∑ k ∈ Finset.range (N+1),z^k)*z := by simp only [pow_succ,Finset.sum_mul]
  rw [geomMean,he,norm_div,norm_mul,hz,mul_one,Complex.norm_natCast]
  simpa using div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ ((N+1:ℕ):ℝ))

lemma geomMean_tendsto {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ 1) :
    Tendsto (geomMean z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => geomMean_bound hz hne N)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

noncomputable def mean (μ : ProbabilityMeasure T) (f : C(T,ℂ)) : ℂ := ∫ x, f x ∂(μ:Measure T)

lemma mean_add (μ : ProbabilityMeasure T) (f g : C(T,ℂ)) :
    mean μ (f+g) = mean μ f+mean μ g :=
  integral_add (continuous_integrable μ f) (continuous_integrable μ g)

lemma mean_smul (μ : ProbabilityMeasure T) (c : ℂ) (f : C(T,ℂ)) :
    mean μ (c • f) = c • mean μ f := by simp [mean,integral_const_mul]

lemma fourier_nsmul (θ : T) (n : ℤ) (k : ℕ) :
    fourier n (k • θ) = (fourier n θ)^k := by
  rw [fourier_apply,smul_comm n k θ,AddCircle.toCircle_nsmul]
  rfl

lemma fourier_ne_one (θ : T) (hθ : addOrderOf θ=0) {n : ℤ} (hn : n ≠ 0) :
    fourier n θ ≠ 1 := by
  intro he
  have hc : AddCircle.toCircle (n • θ) = 1 := Subtype.ext he
  have ha : n • θ = 0 := by
    apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
    simpa only [AddCircle.toCircle_zero] using hc
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr ha
  have h0 : n=0 := by simpa [hθ] using hd
  exact hn h0

lemma fourier_integral (n : ℤ) : mean haar (fourier n) = if n=0 then 1 else 0 := by
  split_ifs with hn
  · subst n; simp [mean,haar,Measure.real]
  · have h := integral_eq_zero_of_add_right_eq_neg (μ:=AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hn (by norm_num : (0:ℝ)<1))
    change (∫ x, fourier n x ∂(volume:Measure T)) = 0
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa only [ENNReal.ofReal_one,one_smul] using h

lemma fourier_mean_tendsto (θ : T) (hθ : addOrderOf θ=0) (n : ℤ) :
    Tendsto (fun N => mean (empirical θ N) (fourier n)) atTop
      (𝓝 (mean haar (fourier n))) := by
  by_cases hn : n=0
  · subst n
    simpa [mean] using (tendsto_const_nhds : Tendsto (fun N : ℕ => (1:ℂ)) atTop (𝓝 1))
  · rw [fourier_integral,if_neg hn]
    have he : (fun N => mean (empirical θ N) (fourier n)) = geomMean (fourier n θ) := by
      funext N
      rw [mean,empirical_integral]
      simp only [fourier_nsmul]
      rw [(Finset.sum_range (fun k : ℕ => (fourier n θ)^(k+1))).symm]
      simp only [geomMean,real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
      ring
    rw [he]
    apply geomMean_tendsto _ (fourier_ne_one θ hθ hn)
    simp only [fourier_apply,Circle.norm_coe]

lemma span_mean_tendsto (θ : T) (hθ : addOrderOf θ=0) (f : C(T,ℂ))
    (hf : f ∈ Submodule.span ℂ (range (@fourier (1:ℝ)))) :
    Tendsto (fun N => mean (empirical θ N) f) atTop (𝓝 (mean haar f)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    exact fourier_mean_tendsto θ hθ n
  | zero => simp only [mean,ContinuousMap.coe_zero,Pi.zero_apply,integral_zero]; exact tendsto_const_nhds
  | add f g hf hg ihf ihg =>
    simpa only [mean_add] using ihf.add ihg
  | smul c f hf ih =>
    simpa only [mean_smul] using ih.const_smul c

lemma continuous_mean_tendsto (θ : T) (hθ : addOrderOf θ=0) (f : C(T,ℂ)) :
    Tendsto (fun N => mean (empirical θ N) f) atTop (𝓝 (mean haar f)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hf : f ∈ closure (Submodule.span ℂ (range (@fourier (1:ℝ))) : Set C(T,ℂ)) := by
    change f ∈ (Submodule.span ℂ (range (@fourier (1:ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hgf⟩ := Metric.mem_closure_iff.mp hf (ε/3) (by linarith)
  have hfg : dist f g < ε/3 := by simpa only [dist_comm] using hgf
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (span_mean_tendsto θ hθ g hg) (ε/3) (by linarith)
  refine ⟨N,?_⟩
  intro m hm
  have h0 := hN m hm
  have h1 := prob_integral_dist (empirical θ m) f g
  have h2 := prob_integral_dist haar g f
  have h3 := dist_triangle (mean (empirical θ m) f) (mean (empirical θ m) g) (mean haar f)
  have h4 := dist_triangle (mean (empirical θ m) g) (mean haar g) (mean haar f)
  change dist (mean (empirical θ m) f) (mean (empirical θ m) g) ≤ dist f g at h1
  change dist (mean haar g) (mean haar f) ≤ dist g f at h2
  rw [dist_comm g f] at h2
  linarith

lemma empirical_tendsto (θ : T) (hθ : addOrderOf θ=0) : Tendsto (empirical θ) atTop (𝓝 haar) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  exact continuous_mean_tendsto θ hθ f.toContinuousMap

lemma floor_increment (X H : ℝ) :
    (⌊X+H⌋-⌊X⌋-⌊H⌋:ℤ)=0 ∨ (⌊X+H⌋-⌊X⌋-⌊H⌋:ℤ)=1 := by
  have hl := Int.le_floor_add X H
  have hu := Int.le_floor_add_floor X H
  omega

lemma bits_event {n r d0 d1 d2 : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (h0 : d0=0 ∨ d0=1) (h1 : d1=0 ∨ d1=1) (h2 : d2=0 ∨ d2=1) :
    n*(-d0+2*d1-d2)+3*r*(d1-d2)=0 ↔ d0+d1+d2=0 ∨ d0+d1+d2=3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  all_goals norm_num
  all_goals intro h; nlinarith

lemma floor_three (X H : ℝ) :
    (⌊X+3*H⌋-⌊X⌋-3*⌊H⌋:ℤ) = ⌊Int.fract X+3*Int.fract H⌋ := by
  have he : X+3*H = (Int.fract X+3*Int.fract H)+(⌊X⌋+3*⌊H⌋:ℤ) := by
    simp only [Int.fract,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [he,Int.floor_add_intCast]
  ring

lemma endpoint_event (X H : ℝ) :
    (((⌊Int.fract X+3*Int.fract H⌋:ℤ):ℝ)=0 ∨
      ((⌊Int.fract X+3*Int.fract H⌋:ℤ):ℝ)=3) ↔
    Int.fract X < 1-3*Int.fract H ∨ 3-3*Int.fract H ≤ Int.fract X := by
  let y := Int.fract X+3*Int.fract H
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy4 : y < 4 := by dsimp [y]; linarith [Int.fract_lt_one X,Int.fract_lt_one H]
  have h0 : ((⌊y⌋:ℤ):ℝ)=0 ↔ y<1 := by
    constructor
    · intro h; have hh := Int.lt_floor_add_one y; rw [h] at hh; linarith
    · intro h; have hh : ⌊y⌋=0 := Int.floor_eq_zero_iff.mpr ⟨hy0,h⟩; exact_mod_cast hh
  have h3 : ((⌊y⌋:ℤ):ℝ)=3 ↔ 3≤y := by
    constructor
    · intro h; have hh := Int.floor_le y; rwa [h] at hh
    · intro h
      have hh : ⌊y⌋=3 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
      exact_mod_cast hh
  change (((⌊y⌋:ℤ):ℝ)=0 ∨ ((⌊y⌋:ℤ):ℝ)=3) ↔ _
  rw [h0,h3]
  dsimp [y]
  constructor <;> intro h <;> rcases h with h|h
  all_goals first | left; linarith | right; linarith

lemma generic_event (X H n r : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    n*(⌊X⌋:ℝ)-3*(n+r)*(⌊X+H⌋:ℝ)+3*(n+2*r)*(⌊X+2*H⌋:ℝ)-(n+3*r)*(⌊X+3*H⌋:ℝ)=0 ↔
      Int.fract X<1-3*Int.fract H ∨ 3-3*Int.fract H≤Int.fract X := by
  let b0 : ℤ := ⌊X+H⌋-⌊X⌋-⌊H⌋
  let b1 : ℤ := ⌊X+2*H⌋-⌊X+H⌋-⌊H⌋
  let b2 : ℤ := ⌊X+3*H⌋-⌊X+2*H⌋-⌊H⌋
  have hb0 := floor_increment X H
  have hb1 := floor_increment (X+H) H
  have hb2 := floor_increment (X+2*H) H
  rw [show (X+H)+H=X+2*H by ring] at hb1
  rw [show (X+2*H)+H=X+3*H by ring] at hb2
  have h0 : (b0:ℝ)=0 ∨ (b0:ℝ)=1 := by exact_mod_cast hb0
  have h1 : (b1:ℝ)=0 ∨ (b1:ℝ)=1 := by exact_mod_cast hb1
  have h2 : (b2:ℝ)=0 ∨ (b2:ℝ)=1 := by exact_mod_cast hb2
  have he : n*(⌊X⌋:ℝ)-3*(n+r)*(⌊X+H⌋:ℝ)+3*(n+2*r)*(⌊X+2*H⌋:ℝ)-(n+3*r)*(⌊X+3*H⌋:ℝ) =
      n*(-(b0:ℝ)+2*(b1:ℝ)-(b2:ℝ))+3*r*((b1:ℝ)-(b2:ℝ)) := by
    dsimp [b0,b1,b2]
    push_cast
    ring
  have hsumZ : b0+b1+b2 = ⌊Int.fract X+3*Int.fract H⌋ := by
    calc
      _ = ⌊X+3*H⌋-⌊X⌋-3*⌊H⌋ := by dsimp [b0,b1,b2]; ring
      _ = _ := floor_three X H
  have hsum : (b0:ℝ)+(b1:ℝ)+(b2:ℝ) = ((⌊Int.fract X+3*Int.fract H⌋:ℤ):ℝ) := by exact_mod_cast hsumZ
  rw [he,bits_event hn hr h0 h1 h2,hsum,endpoint_event]

lemma third_event (n r : ℕ) (hn : 0 < n) :
    OMA.S_mo_98736.thirdDifference n r = 0 ↔
      Int.fract ((n:ℝ)*Real.sqrt 3) < 1-3*Int.fract ((r:ℝ)*Real.sqrt 3) ∨
      3-3*Int.fract ((r:ℝ)*Real.sqrt 3) ≤ Int.fract ((n:ℝ)*Real.sqrt 3) := by
  have h1 : ((n+r:ℕ):ℝ)*Real.sqrt 3 = (n:ℝ)*Real.sqrt 3+(r:ℝ)*Real.sqrt 3 := by push_cast; ring
  have h2 : ((n+2*r:ℕ):ℝ)*Real.sqrt 3 = (n:ℝ)*Real.sqrt 3+2*((r:ℝ)*Real.sqrt 3) := by push_cast; ring
  have h3 : ((n+3*r:ℕ):ℝ)*Real.sqrt 3 = (n:ℝ)*Real.sqrt 3+3*((r:ℝ)*Real.sqrt 3) := by push_cast; ring
  have hscalar : OMA.S_mo_98736.thirdDifference n r = Real.sqrt 2 *
      ((n:ℝ)*(⌊(n:ℝ)*Real.sqrt 3⌋:ℝ)-3*((n:ℝ)+(r:ℝ))*(⌊(n:ℝ)*Real.sqrt 3+(r:ℝ)*Real.sqrt 3⌋:ℝ)+
       3*((n:ℝ)+2*(r:ℝ))*(⌊(n:ℝ)*Real.sqrt 3+2*((r:ℝ)*Real.sqrt 3)⌋:ℝ)-
       ((n:ℝ)+3*(r:ℝ))*(⌊(n:ℝ)*Real.sqrt 3+3*((r:ℝ)*Real.sqrt 3)⌋:ℝ)) := by
    unfold OMA.S_mo_98736.thirdDifference OMA.S_mo_98736.sequence
    rw [h1,h2,h3]
    push_cast
    ring
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  rw [hscalar,mul_eq_zero]
  simp only [hne,false_or]
  exact generic_event _ _ _ _ (Nat.cast_pos.mpr hn) (Nat.cast_nonneg r)

noncomputable def coord (z : T) : ℝ := (AddCircle.equivIco (1:ℝ) 0 z : ℝ)
def event (A B : ℝ) : Set T := {z | coord z<A ∨ B≤coord z}

lemma coord_mk (x : ℝ) : coord (x:T) = Int.fract x := by
  rw [coord,AddCircle.coe_equivIco_mk_apply]
  simp

lemma coe_coord (z : T) : ((coord z:ℝ):T) = z :=
  (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply z

lemma coord_continuousAt {z : T} (hz : z ≠ 0) : ContinuousAt coord z :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco (1:ℝ) 0 hz)

lemma coord_measurable : Measurable coord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable

lemma event_measurable (A B : ℝ) : MeasurableSet (event A B) :=
  (measurableSet_Iio.preimage coord_measurable).union (measurableSet_Ici.preimage coord_measurable)

lemma frontier_event (A B : ℝ) : frontier (event A B) ⊆ {(0:T),(A:T),(B:T)} := by
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff]
  by_cases h0 : z=0
  · exact Or.inl h0
  by_cases hA : coord z=A
  · right; left; rw [← coe_coord z,hA]
  by_cases hB : coord z=B
  · right; right; rw [← coe_coord z,hB]
  have hc := coord_continuousAt h0
  by_cases hlow : coord z<A
  · have hN : event A B ∈ 𝓝 z := Filter.mem_of_superset
      (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hlow)) (fun x hx => Or.inl hx)
    exact (hz.2 (mem_interior_iff_mem_nhds.mpr hN)).elim
  by_cases hhigh : B<coord z
  · have hN : event A B ∈ 𝓝 z := Filter.mem_of_superset
      (hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hhigh)) (fun x hx => Or.inr hx.le)
    exact (hz.2 (mem_interior_iff_mem_nhds.mpr hN)).elim
  have hgap : coord z ∈ Ioo A B := ⟨lt_of_le_of_ne (le_of_not_gt hlow) (Ne.symm hA),
    lt_of_le_of_ne (le_of_not_gt hhigh) hB⟩
  have hN : (event A B)ᶜ ∈ 𝓝 z := Filter.mem_of_superset
    (hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hgap)) (fun x hx => by
      intro hh; rcases hh with hh|hh <;> linarith [hx.1,hx.2])
  have hi := mem_interior_iff_mem_nhds.mpr hN
  rw [interior_compl] at hi
  exact (hi hz.1).elim

lemma frontier_event_null (A B : ℝ) : volume (frontier (event A B)) = 0 := by
  letI : NullSingletonClass (volume:Measure T) := ⟨fun z => by
    simpa using AddCircle.volume_closedBall (T:=(1:ℝ)) (x:=z) 0⟩
  have hf : (volume:Measure T) {(0:T),(A:T),(B:T)}=0 :=
    (((Set.finite_singleton (B:T)).insert (A:T)).insert (0:T)).measure_zero (volume:Measure T)
  exact measure_mono_null (μ:=(volume:Measure T)) (frontier_event A B) hf

lemma mk_preserving_Ico : MeasurePreserving (fun x : ℝ => (x:T))
    (volume.restrict (Ico (0:ℝ) 1)) volume := by
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ:=volume))]
  simpa using AddCircle.measurePreserving_mk (1:ℝ) 0

lemma event_preimage (A B : ℝ) (hA : A≤1) (hB : 0≤B) :
    ((fun x : ℝ => (x:T)) ⁻¹' event A B) ∩ Ico (0:ℝ) 1 =
      Ico 0 (max 0 A) ∪ Ico (min 1 B) 1 := by
  ext x
  constructor
  · rintro ⟨hx,hI⟩
    change coord (x:T)<A ∨ B≤coord (x:T) at hx
    rw [coord_mk,Int.fract_eq_self.mpr hI] at hx
    rcases hx with hx|hx
    · exact Or.inl ⟨hI.1,hx.trans_le (le_max_right 0 A)⟩
    · exact Or.inr ⟨(min_le_right 1 B).trans hx,hI.2⟩
  · intro hx
    have hI : x ∈ Ico (0:ℝ) 1 := by
      rcases hx with hx|hx
      · exact ⟨hx.1,hx.2.trans_le (max_le (by norm_num) hA)⟩
      · exact ⟨(le_min (by norm_num) hB).trans hx.1,hx.2⟩
    refine ⟨?_,hI⟩
    change coord (x:T)<A ∨ B≤coord (x:T)
    rw [coord_mk,Int.fract_eq_self.mpr hI]
    rcases hx with hx|hx
    · by_cases ha : 0≤A
      · left; simpa only [max_eq_right ha] using hx.2
      · rw [max_eq_left (le_of_not_ge ha)] at hx
        exact (not_lt_of_ge hx.1 hx.2).elim
    · by_cases hb : B≤1
      · right; simpa only [min_eq_right hb] using hx.1
      · rw [min_eq_left (le_of_not_ge hb)] at hx
        exact (not_lt_of_ge hx.1 hx.2).elim

lemma event_volume (A B : ℝ) (hA : A≤1) (hB : 0≤B) (hAB : A≤B) :
    volume (event A B) = ENNReal.ofReal (max 0 A)+ENNReal.ofReal (max 0 (1-B)) := by
  have hpre : MeasurableSet ((fun x : ℝ => (x:T)) ⁻¹' event A B) :=
    (event_measurable A B).preimage AddCircle.measurable_mk'
  have hgap : max 0 A ≤ min 1 B := le_min (max_le (by norm_num) hA) (max_le hB hAB)
  have hd : Disjoint (Ico (0:ℝ) (max 0 A)) (Ico (min 1 B) 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (hgap.trans hy.1) hx.2
  calc
    _ = (volume.restrict (Ico (0:ℝ) 1)) ((fun x : ℝ => (x:T)) ⁻¹' event A B) :=
      (mk_preserving_Ico.measure_preimage (event_measurable A B).nullMeasurableSet).symm
    _ = volume (((fun x : ℝ => (x:T)) ⁻¹' event A B) ∩ Ico (0:ℝ) 1) := Measure.restrict_apply hpre
    _ = volume (Ico (0:ℝ) (max 0 A) ∪ Ico (min 1 B) 1) := by rw [event_preimage A B hA hB]
    _ = _ := by
      have he : 1-min 1 B = max 0 (1-B) := by
        by_cases h : B≤1
        · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
        · rw [min_eq_left (le_of_not_ge h),sub_self,max_eq_left (by linarith)]
      rw [measure_union hd measurableSet_Ico,Real.volume_Ico,Real.volume_Ico,sub_zero,he]

noncomputable def theta : T := Real.sqrt 3
noncomputable def hit (r : ℕ) : Set T :=
  event (1-3*Int.fract ((r:ℝ)*Real.sqrt 3)) (3-3*Int.fract ((r:ℝ)*Real.sqrt 3))

lemma theta_order : addOrderOf theta=0 := by
  change addOrderOf ((Real.sqrt 3:ℝ):AddCircle (1:ℝ))=0
  apply AddCircle.denseRange_zsmul_iff.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  have hi : Irrational (Real.sqrt 3) := by simpa using (show Nat.Prime 3 by norm_num).irrational_sqrt
  simpa only [div_one] using hi

lemma coord_orbit (m : ℕ) : coord (m • theta) = Int.fract ((m:ℝ)*Real.sqrt 3) := by
  have he : m • theta = (((m:ℝ)*Real.sqrt 3):T) := by
    simp only [theta,← AddCircle.coe_nsmul,nsmul_eq_mul]
  rw [he,coord_mk]

lemma orbit_hit_iff (m r : ℕ) (hm : 0 < m) :
    m • theta ∈ hit r ↔ OMA.S_mo_98736.thirdDifference m r=0 := by
  change (coord (m • theta)<1-3*Int.fract ((r:ℝ)*Real.sqrt 3) ∨
    3-3*Int.fract ((r:ℝ)*Real.sqrt 3)≤coord (m • theta)) ↔ _
  rw [coord_orbit]
  exact (third_event m r hm).symm

lemma empirical_apply (θ : T) (N : ℕ) (E : Set T) :
    (empirical θ N : Measure T) E = (((N+1:ℕ):ℝ≥0∞)⁻¹) *
      ((Finset.univ.filter (fun k : Fin (N+1) => (k.val+1) • θ ∈ E)).card:ℝ≥0∞) := by
  classical
  change ((((N+1:ℕ):ℝ≥0∞)⁻¹) • ∑ k : Fin (N+1), Measure.dirac ((k.val+1) • θ)) E = _
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [smul_eq_mul,Measure.dirac_apply,Set.indicator_apply,Pi.one_apply]
  rw [← Finset.sum_filter]
  simp

lemma hit_card (r N : ℕ) :
    (Finset.univ.filter (fun k : Fin (N+1) => (k.val+1) • theta ∈ hit r)).card =
      ((Finset.Icc 1 (N+1)).filter (fun m => OMA.S_mo_98736.thirdDifference m r=0)).card := by
  classical
  apply Finset.card_bij (fun k hk => k.val+1)
  · intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    exact (orbit_hit_iff _ r (by omega)).mp (Finset.mem_filter.mp hk).2
  · intro k hk j hj he
    apply Fin.ext
    omega
  · intro m hm
    obtain ⟨hI,hE⟩ := Finset.mem_filter.mp hm
    have hb := Finset.mem_Icc.mp hI
    refine ⟨⟨m-1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by change m-1+1=m; omega⟩
    change (m-1+1) • theta ∈ hit r
    rw [show m-1+1=m by omega]
    exact (orbit_hit_iff m r (by omega)).mpr hE

lemma empirical_hit_real (r N : ℕ) :
    ((empirical theta N : Measure T) (hit r)).toReal = OMA.S_mo_98736.proportion r (N+1) := by
  rw [empirical_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,hit_card]
  unfold OMA.S_mo_98736.proportion
  ring

lemma hit_volume (r : ℕ) :
    volume (hit r) = ENNReal.ofReal (max 0 (1-3*Int.fract ((r:ℝ)*Real.sqrt 3)))+
      ENNReal.ofReal (max 0 (3*Int.fract ((r:ℝ)*Real.sqrt 3)-2)) := by
  have hs0 := Int.fract_nonneg ((r:ℝ)*Real.sqrt 3)
  have hs1 := Int.fract_lt_one ((r:ℝ)*Real.sqrt 3)
  rw [hit,event_volume _ _ (by linarith) (by linarith) (by linarith)]
  congr 3
  ring

lemma whole : type_of% @OMA.S_mo_98736.main := by
  intro r hr
  dsimp only
  have hnull : (haar:Measure T) (frontier (hit r))=0 := frontier_event_null _ _
  have hcount := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empirical_tendsto theta theta_order) hnull
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (haar:Measure T) (hit r))).tendsto.comp hcount
  have hv : ((haar:Measure T) (hit r)).toReal =
      max 0 (1-3*Int.fract ((r:ℝ)*Real.sqrt 3))+max 0 (3*Int.fract ((r:ℝ)*Real.sqrt 3)-2) := by
    change (volume (hit r)).toReal = _
    rw [hit_volume,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_max_left 0 _),ENNReal.toReal_ofReal (le_max_left 0 _)]
  rw [hv] at hreal
  simp only [Function.comp_def,empirical_hit_real] at hreal
  exact (tendsto_add_atTop_iff_nat 1).mp hreal

end D7NilDensity

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := D7NilDensity.whole
