import OMAStatements.S_mo_447679

/- Bruce Blackadar, MO447679 and comments1156932/1156968, has prior credit
for the closed-extreme distinction and a different sequence/square nonuniqueness example.
The explicit parabola hull and registered-definition refutation below were independently
assembled by d7. This does not refute the original usual-Choquet existence question. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace D7Choquet
open Classical OMA.S_mo_447679

variable {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [LocallyConvexSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

def Rep (K : Set F) (x : F) (μ : Measure F) : Prop :=
  IsProbabilityMeasure μ ∧ HasBarycenter μ x ∧ IsSupportedOnExtreme μ K

lemma rep_dirac {K : Set F} {z : F} (hz : z ∈ closure (K.extremePoints ℝ)) : Rep K z (Measure.dirac z) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro φ
    exact ⟨integrable_dirac (by finiteness),by simp⟩
  · intro C hC hEC
    exact Measure.dirac_apply_of_mem ((closure_minimal hEC hC) hz)

lemma barycenter_dirac {x z : F} (h : HasBarycenter (Measure.dirac z) x) : x=z := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R:=ℝ)).mpr
  intro φ
  simpa using (h φ).2.symm

lemma eq_dirac_of_compl_null {μ : Measure F} [IsProbabilityMeasure μ] (z : F)
    (h : μ {z}ᶜ=0) : μ=Measure.dirac z := by
  have hAE : (fun x : F => x) =ᵐ[μ] (fun _ => z) := by
    change μ {x | x ≠ z}=0
    exact h
  have he : μ.map (id : F → F) = μ.map (fun _ : F => z) := Measure.map_congr hAE
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using he

lemma mix_rep {K : Set F} {x y : F} {μ ν : Measure F} (hx : Rep K x μ) (hy : Rep K y ν)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    Rep K (a • x+b • y) (ENNReal.ofReal a • μ+ENNReal.ofReal b • ν) := by
  letI : IsProbabilityMeasure μ := hx.1
  letI : IsProbabilityMeasure ν := hy.1
  refine ⟨⟨?_⟩,?_,?_⟩
  · simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add ha.le hb.le,hab,ENNReal.ofReal_one]
  · intro φ
    have hμ := (hx.2.1 φ).1.smul_measure (c:=ENNReal.ofReal a) ENNReal.ofReal_ne_top
    have hν := (hy.2.1 φ).1.smul_measure (c:=ENNReal.ofReal b) ENNReal.ofReal_ne_top
    refine ⟨integrable_add_measure.mpr ⟨hμ,hν⟩,?_⟩
    rw [integral_add_measure hμ hν,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,(hx.2.1 φ).2,(hy.2.1 φ).2,
      map_add,map_smul,map_smul]
  · intro C hC hEC
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    rw [hx.2.2 C hC hEC,hy.2.2 C hC hEC,mul_one,mul_one,
      ← ENNReal.ofReal_add ha.le hb.le,hab,ENNReal.ofReal_one]

lemma extremes_closed {K : Set F} (hK : IsChoquetSimplex K) : IsClosed (K.extremePoints ℝ) := by
  rw [← closure_eq_iff_isClosed]
  apply subset_antisymm _ subset_closure
  intro z hz
  have hzK : z∈K := (closure_minimal extremePoints_subset hK.1.isClosed) hz
  refine ⟨hzK,?_⟩
  intro x hx y hy hzxy
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hzxy
  obtain ⟨μ,hμ,_⟩ := hK.2.2 x hx
  obtain ⟨ν,hν,_⟩ := hK.2.2 y hy
  letI : IsProbabilityMeasure μ := hμ.1
  letI : IsProbabilityMeasure ν := hν.1
  have hmix : Rep K z (ENNReal.ofReal a • μ+ENNReal.ofReal b • ν) := by
    simpa only [heq] using mix_rep hμ hν ha hb hab
  have he : ENNReal.ofReal a • μ+ENNReal.ofReal b • ν = Measure.dirac z :=
    (hK.2.2 z hzK).unique hmix (rep_dirac hz)
  have hnull : (ENNReal.ofReal a • μ+ENNReal.ofReal b • ν) {z}ᶜ=0 := by rw [he]; simp
  have hmul : ENNReal.ofReal a*μ {z}ᶜ=0 := by
    have hh : ENNReal.ofReal a*μ {z}ᶜ=0 ∧ ENNReal.ofReal b*ν {z}ᶜ=0 := by
      simpa only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,add_eq_zero] using hnull
    exact hh.1
  have hμnull : μ {z}ᶜ=0 := (mul_eq_zero.mp hmul).resolve_left (ENNReal.ofReal_pos.mpr ha).ne'
  have hμeq := eq_dirac_of_compl_null z hμnull
  rw [hμeq] at hμ
  exact barycenter_dirac hμ.2.1

abbrev E := Fin 3 → ℝ
def p (t : ℝ) : E := ![t,t^2,0]
def up : E := ![0,0,1]
def down : E := ![0,0,-1]
def S : Set E := p '' Icc (0:ℝ) 1 ∪ {up,down}
noncomputable def K : Set E := closedConvexHull ℝ S

lemma p_continuous : Continuous p := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [p] <;> fun_prop

lemma S_box : S ⊆ Icc (-1:E) 1 := by
  rintro v (⟨t,ht,rfl⟩|hv)
  · constructor <;> intro i <;> fin_cases i <;> dsimp [p] <;> nlinarith [ht.1,ht.2]
  · rcases hv with rfl|rfl
    all_goals constructor <;> intro i <;> fin_cases i <;> norm_num [up,down]

lemma K_compact : IsCompact K :=
  (isCompact_Icc : IsCompact (Icc (-1:E) 1)).of_isClosed_subset isClosed_closedConvexHull
    (closedConvexHull_min S_box (convex_Icc (-1:E) 1) isClosed_Icc)

lemma p_mem_K {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : p t∈K :=
  subset_closedConvexHull (Or.inl ⟨t,ht,rfl⟩)
lemma up_mem_K : up∈K := subset_closedConvexHull (Or.inr (by simp))
lemma down_mem_K : down∈K := subset_closedConvexHull (Or.inr (by simp))

lemma K_parabola {v : E} (hv : v∈K) : (v 0)^2 ≤ v 1 := by
  have hS : S ⊆ {v : E | (v 0)^2 ≤ v 1} := by
    rintro v (⟨t,ht,rfl⟩|hv)
    · change t^2≤t^2
      exact le_rfl
    · rcases hv with rfl|rfl <;> norm_num [up,down]
  have hc : Convex ℝ {v : E | (v 0)^2 ≤ v 1} := by
    intro x hx y hy a b ha hb hab
    change (a*x 0+b*y 0)^2 ≤ a*x 1+b*y 1
    have he : a*(x 0)^2+b*(y 0)^2-(a*x 0+b*y 0)^2 = a*b*(x 0-y 0)^2 := by
      have hb' : b=1-a := by linarith
      rw [hb']
      ring
    have hn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0-y 0))
    have hx' := mul_le_mul_of_nonneg_left hx ha
    have hy' := mul_le_mul_of_nonneg_left hy hb
    nlinarith
  exact closedConvexHull_min hS hc (isClosed_le (by fun_prop) (by fun_prop)) hv

noncomputable def ell (t : ℝ) : E →L[ℝ] ℝ :=
  (2*t) • ContinuousLinearMap.proj (0:Fin 3)-ContinuousLinearMap.proj (1:Fin 3)
lemma ell_apply (t : ℝ) (v : E) : ell t v=2*t*v 0-v 1 := rfl

lemma supporting_bound (L : E →L[ℝ] ℝ) (M : ℝ) (hS : ∀ v∈S, L v≤M) {v : E} (hv : v∈K) : L v≤M :=
  closedConvexHull_min hS ((convex_Iic M).linear_preimage L.toLinearMap)
    (isClosed_le L.continuous continuous_const) hv

lemma tilted_bound (c t : ℝ) (hc : c∈Icc (-1:ℝ) 1) {v : E} (hv : v∈K) :
    ell t v+c*t^2*v 2 ≤ t^2 := by
  let L : E →L[ℝ] ℝ := ell t+(c*t^2) • ContinuousLinearMap.proj (2:Fin 3)
  change L v≤t^2
  apply supporting_bound L _ _ hv
  rintro w (⟨u,hu,rfl⟩|hw)
  · change 2*t*u-u^2+c*t^2*0≤t^2
    nlinarith [sq_nonneg (u-t)]
  · rcases hw with rfl|rfl
    · change 2*t*0-0+c*t^2*1≤t^2
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg t)]
    · change 2*t*0-0+c*t^2*(-1)≤t^2
      nlinarith [mul_nonneg (by linarith [hc.1] : 0≤c+1) (sq_nonneg t)]

lemma ell_bound (t : ℝ) {v : E} (hv : v∈K) : ell t v≤t^2 := by
  simpa using tilted_bound 0 t (by norm_num) hv

lemma ell_unique {t : ℝ} (ht : 0<t) {v : E} (hv : v∈K) (he : ell t v=t^2) : v=p t := by
  have hy := K_parabola hv
  have he' := he
  rw [ell_apply] at he'
  have hx0 : v 0=t := by nlinarith [sq_nonneg (v 0-t)]
  have hx1 : v 1=t^2 := by rw [hx0] at he'; nlinarith
  have hp := tilted_bound 1 t (by norm_num) hv
  have hm := tilted_bound (-1) t (by norm_num) hv
  have hz : t^2*v 2=0 := by rw [he] at hp hm; nlinarith
  have hx2 : v 2=0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 ht.ne')
  funext i
  fin_cases i <;> assumption

lemma p_extreme {t : ℝ} (ht : 0<t) (ht1 : t≤1) : p t∈K.extremePoints ℝ := by
  have hmem := p_mem_K ⟨ht.le,ht1⟩
  have heval : ell t (p t)=t^2 := by rw [ell_apply]; dsimp [p]; ring
  have he : IsExposed ℝ K {p t} := by
    intro hne
    refine ⟨ell t,?_⟩
    ext v
    constructor
    · intro hv
      rcases hv with rfl
      exact ⟨hmem,fun w hw => (ell_bound t hw).trans_eq heval.symm⟩
    · intro hv
      apply mem_singleton_iff.mpr
      apply ell_unique ht hv.1
      exact le_antisymm (ell_bound t hv.1) (by simpa only [heval] using hv.2 (p t) hmem)
  exact he.isExtreme.mem_extremePoints

lemma zero_not_extreme : (0:E) ∉ K.extremePoints ℝ := by
  intro hz
  have hs : (0:E) ∈ openSegment ℝ up down := by
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    fin_cases i <;> norm_num [up,down]
  have he : up=(0:E) := (mem_extremePoints_iff_left.mp hz).2 up up_mem_K down down_mem_K hs
  have h := congrArg (fun v : E => v 2) he
  change (1:ℝ)=0 at h
  norm_num at h

lemma K_ext_notClosed : ¬ IsClosed (K.extremePoints ℝ) := by
  intro hc
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [Nat.cast_add,Nat.cast_one] using h1.div_atTop hN
  have hp0 : p 0=(0:E) := by funext i; fin_cases i <;> norm_num [p]
  have hp := p_continuous.continuousAt.tendsto.comp ht
  rw [hp0] at hp
  have hext : ∀ n : ℕ, p (1/((n:ℝ)+1)) ∈ K.extremePoints ℝ := by
    intro n
    apply p_extreme (by positivity)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact zero_not_extreme (hc.mem_of_tendsto hp (Filter.Eventually.of_forall hext))

lemma whole : ¬ (type_of% @OMA.S_mo_447679.main) := by
  intro hmain
  obtain ⟨F,iAdd,iMod,iTop,iG,iSMul,iT2,iLC,iMeas,iBorel,Δ,hΔ,f,hMaps,hh⟩ :=
    hmain E K K_compact convex_closedConvexHull
  letI := iAdd
  letI := iMod
  letI := iTop
  letI := iG
  letI := iSMul
  letI := iT2
  letI := iLC
  letI := iMeas
  letI := iBorel
  obtain ⟨⟨e,he⟩⟩ := hh
  have hExt : IsCompact (Δ.extremePoints ℝ) :=
    hΔ.1.of_isClosed_subset (extremes_closed hΔ) extremePoints_subset
  letI : CompactSpace (Δ.extremePoints ℝ) := isCompact_iff_compactSpace.mp hExt
  have hR : IsCompact (range (fun x : Δ.extremePoints ℝ => (e x).val)) :=
    isCompact_range (continuous_subtype_val.comp e.continuous)
  have hRange : range (fun x : Δ.extremePoints ℝ => (e x).val) = K.extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (e z).property
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩,?_⟩
      simp
  rw [hRange] at hR
  exact K_ext_notClosed hR.isClosed

end D7Choquet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447679.main) := D7Choquet.whole
