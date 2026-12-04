import OMAStatements.S_mo_301908
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AtomicVelocities
open OMA.S_mo_301908 Set Filter Function
open scoped Manifold ContDiff Topology BigOperators

private theorem interpolate (d n : ℕ) (M : Type) [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M] [SecondCountableTopology M]
    (p : Fin n → M) (hp : Injective p)
    (ℓ : (i : Fin n) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (p i) →L[ℝ] ℝ) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ f ∧
      HasCompactSupport f ∧ ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) f (p i) = ℓ i := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let others (i : Fin n) := p '' ({i}ᶜ : Set (Fin n))
  have omitOthers (i : Fin n) : (others i)ᶜ ∈ 𝓝 (p i) := by
    apply ((Set.toFinite ({i}ᶜ : Set (Fin n))).image p).isClosed.isOpen_compl.mem_nhds
    rintro ⟨j,hj,he⟩
    exact hj (hp he)
  have chooseB (i : Fin n) : ∃ B : SmoothBumpFunction I (p i), tsupport B ⊆ (others i)ᶜ := by
    obtain ⟨B,_,h⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (p i)).mem_iff.mp (omitOthers i)
    exact ⟨B,h⟩
  choose B hB using chooseB
  let loc (i : Fin n) (x : M) := ℓ i (extChartAt I (p i) x)
  let term (i : Fin n) (x : M) := B i x * loc i x
  have sm (i : Fin n) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (term i) := by
    apply (B i).contMDiff_smul
    let g : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ℓ i
    exact g.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  refine ⟨fun x => ∑ i, term i x, contMDiff_finsetSum (fun i _ => sm i), ?_, ?_⟩
  · have H (i : Fin n) : HasCompactSupport (term i) := (B i).hasCompactSupport.mul_right
    have eq : (fun x => ∑ i, term i x) = ∑ i, term i := by
      funext x; simp only [Finset.sum_apply]
    rw [eq]; exact HasCompactSupport.finset_sum (fun i _ => H i)
  · intro i
    have near (j : Fin n) (hj : j ≠ i) : (B j : M → ℝ) =ᶠ[𝓝 (p i)] 0 := by
      apply notMem_tsupport_iff_eventuallyEq.mp
      exact fun hm => hB j hm ⟨i,Ne.symm hj,rfl⟩
    have allNear : ∀ᶠ x in 𝓝 (p i), ∀ j : Fin n, j ≠ i → B j x = 0 := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall (fun _ h => (h hj).elim)
      · filter_upwards [near j hj] with x hx; exact fun _ => hx
    have heq : (fun x => ∑ j, term j x) =ᶠ[𝓝 (p i)] loc i := by
      filter_upwards [allNear,(B i).eventuallyEq_one] with x hx hi
      rw [Finset.sum_eq_single i]
      · simp [term,show B i x = 1 from hi]
      · intro j _ hj; simp [term,hx j hj]
      · simp
    rw [heq.mfderiv_eq]
    let g : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ℓ i
    change mfderiv I 𝓘(ℝ,ℝ) (g ∘ extChartAt I (p i)) (p i) = _
    rw [mfderiv_comp _ (g.contDiff.contMDiff.mdifferentiableAt (n := 1) (by simp)) (mdifferentiableAt_extChartAt (I := I) (mem_chart_source _ _)),
      mfderiv_extChartAt_self]
    rw [mfderiv_eq_fderiv, g.hasFDerivAt.fderiv]; rfl

private theorem massCost {M : Type} [MetricSpace M] {n : ℕ} (x y : Fin n → M)
    (a b : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (sep : ∀ i j, i ≠ j → δ ≤ dist (x i) (y j))
    (P : Fin n → Fin n → ℝ) (hp : Plan a b P) :
    δ^2 * (∑ i, |a i-b i|) ≤ 2*cost x y P := by
  classical
  obtain ⟨hn,hr,hc⟩ := hp
  let off (i j : Fin n) := if i=j then 0 else P i j
  have offrow (i : Fin n) : ∑ j, off i j = a i-P i i := by
    rw [← hr i, eq_sub_iff_add_eq]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [off, if_pos rfl, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj; simp [Ne.symm (Finset.ne_of_mem_erase hj)]
  have offcol (i : Fin n) : ∑ j, off j i = b i-P i i := by
    rw [← hc i, eq_sub_iff_add_eq]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [off, if_pos rfl, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj; simp [Finset.ne_of_mem_erase hj]
  have pos (i j) : 0 ≤ off i j := by dsimp [off]; split <;> simp [*, hn]
  have step (i) : |a i-b i| ≤ (∑ j, off i j)+(∑ j, off j i) := by
    have r := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => pos i j)
    have c := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => pos j i)
    rw [offrow] at r; rw [offcol] at c
    rw [offrow,offcol,abs_le]; constructor <;> linarith
  have lower : δ^2 * (∑ i, ∑ j, off i j) ≤ cost x y P := by
    simp only [Finset.mul_sum,cost]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    by_cases eq : i=j
    · simp [off,eq,mul_nonneg (hn _ _) (sq_nonneg _)]
    · simp only [off,if_neg eq]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [dist_nonneg (x := x i) (y := y j)]) (sep i j eq)) (hn _ _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun i j => off j i)] at hs
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg δ)]

private theorem diagonal {M : Type} [MetricSpace M] {n : ℕ} (x y : Fin n → M)
    (a : Fin n → ℝ) (ha : ProbabilityWeights a)
    (near : ∀ i j, dist (x i) (y i) ≤ dist (x i) (y j)) :
    ∃ P, Plan a a P ∧ cost x y P = ∑ i, a i * dist (x i) (y i)^2 ∧
      ∀ Q, Plan a a Q → cost x y P ≤ cost x y Q := by
  classical
  let P (i j : Fin n) := if i=j then a i else 0
  have hc : cost x y P = ∑ i, a i * dist (x i) (y i)^2 := by simp [cost,P,ite_mul]
  refine ⟨P,⟨?_,?_,?_⟩,hc,?_⟩
  · intro i j; dsimp [P]; split
    · exact (ha.1 i).le
    · exact le_rfl
  · intro i; simp [P]
  · intro i; simp [P]
  · intro Q hQ; rw [hc]; apply Finset.sum_le_sum; intro i _
    rw [← hQ.2.1 i,Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (near i j) _) (hQ.1 _ _)

private lemma clockRigidity (f c : unitInterval → ℝ) (hc : Continuous c) (mc : Monotone c)
    {B : Set unitInterval} (conv : B.OrdConnected) {C : ℝ}
    (estimate : ∀ s ∈ B, ∀ t ∈ B, s ≤ t → |f s-f t| ≤ C*(c t-c s)^2)
    {s t : unitInterval} (hs : s ∈ B) (ht : t ∈ B) (hst : s ≤ t) : f s = f t := by
  have refineBound (k : ℕ) : ∀ u ∈ B, ∀ v ∈ B, u ≤ v →
      |f u-f v| ≤ (1/2:ℝ)^k * (C*(c v-c u)^2) := by
    induction k with
    | zero => simpa using estimate
    | succ k ih =>
      intro u hu v hv huv
      have mono := mc huv
      obtain ⟨w,hw,hwc⟩ := intermediate_value_Icc huv hc.continuousOn
        (show (c u+c v)/2 ∈ Icc (c u) (c v) from ⟨by linarith, by linarith⟩)
      have hwB := conv.out hu hv hw
      have l := ih u hu w hwB hw.1
      have r := ih w hwB v hv hw.2
      rw [hwc] at l r
      have triangle := abs_sub_le (f u) (f w) (f v)
      rw [pow_succ]
      linarith
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : (1/2:ℝ)<1)).mul_const (C*(c t-c s)^2)
  have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := |f s-f t|)) lim
    (fun k => refineBound k s hs t ht hst)
  exact sub_eq_zero.mp (by simpa using h)

private lemma productPlan {n : ℕ} (a b : Fin n → ℝ) (ha : ProbabilityWeights a)
    (hb : ProbabilityWeights b) : Plan a b (fun i j => a i*b j) := by
  refine ⟨fun i j => mul_nonneg (ha.1 i).le (hb.1 j).le,?_,?_⟩
  · intro i; rw [← Finset.mul_sum,hb.2,mul_one]
  · intro j; rw [← Finset.sum_mul,ha.2,one_mul]

private theorem constantWeights (M : Type) [MetricSpace M] (n : ℕ)
    (x : unitInterval → Fin n → M) (a : unitInterval → Fin n → ℝ) (c : unitInterval → ℝ)
    (cx : ∀ i, Continuous (fun t => x t i)) (distinct : ∀ t, Injective (x t))
    (weights : ∀ t, ProbabilityWeights (a t)) (hc : Continuous c) (mc : Monotone c)
    (lengthBound : ∀ s t, s ≤ t →
      sqTransportCost (x s) (x t) (a s) (a t) ≤ (c t-c s)^2) :
    ∀ s t, a s = a t := by
  classical
  intro s t
  funext i
  suffices loc : IsLocallyConstant (fun w => a w i) from loc.apply_eq_of_preconnectedSpace s t
  rw [IsLocallyConstant.iff_eventually_eq]
  intro o
  let D (k : Fin n × Fin n) := if k.1=k.2 then (1:ℝ) else dist (x o k.1) (x o k.2)
  have pos (k) : 0<D k := by
    unfold D; split
    · norm_num
    · exact dist_pos.mpr (fun h => ‹_ ≠ _› (distinct o h))
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k,hk⟩ := Finite.exists_min D
  let δ := D k/3
  have pd : 0 < δ := by dsimp [δ]; positivity [pos k]
  have near : ∀ᶠ w in 𝓝 o, ∀ j, dist (x w j) (x o j) < δ := by
    apply Filter.eventually_all.mpr
    intro j
    exact (cx j).continuousAt (Metric.ball_mem_nhds _ pd)
  obtain ⟨r,pr,hr⟩ := Metric.mem_nhds_iff.mp near
  let B := Metric.ball o r
  have ord : B.OrdConnected := by
    constructor
    intro u hu v hv w hw
    change |(u:ℝ)-(o:ℝ)| < r at hu
    change |(v:ℝ)-(o:ℝ)| < r at hv
    change |(w:ℝ)-(o:ℝ)| < r
    rw [abs_lt] at hu hv ⊢
    have h₁ : (u:ℝ) ≤ w := hw.1
    have h₂ : (w:ℝ) ≤ v := hw.2
    constructor <;> linarith
  have bound (u) (hu : u ∈ B) (v) (hv : v ∈ B) (huv : u ≤ v) :
      |a u i-a v i| ≤ (2/δ^2)*(c v-c u)^2 := by
    have sep (j l : Fin n) (hjl : j ≠ l) : δ ≤ dist (x u j) (x v l) := by
      have gap := hk (j,l)
      change D k ≤ (if j=l then (1:ℝ) else dist (x o j) (x o l)) at gap
      rw [if_neg hjl] at gap
      have a₁ := hr hu j
      have a₂ := hr hv l
      change dist (x u j) (x o j) < δ at a₁
      change dist (x v l) (x o l) < δ at a₂
      have tri := dist_triangle (x o j) (x u j) (x o l)
      rw [dist_comm (x o j) (x u j)] at tri
      have tri' := dist_triangle (x u j) (x v l) (x o l)
      change D k/3 ≤ _; change _ < D k/3 at a₁ a₂
      linarith only [gap,a₁,a₂,tri,tri']
    have lower : δ^2*|a u i-a v i|/2 ≤ sqTransportCost (x u) (x v) (a u) (a v) := by
      apply le_csInf
      · exact ⟨_,_,productPlan _ _ (weights u) (weights v),rfl⟩
      · rintro _ ⟨P,hP,rfl⟩
        have total := massCost (x u) (x v) (a u) (a v) δ pd sep P hP
        have one := Finset.single_le_sum (f := fun j => |a u j-a v j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg δ)]
    have h := lower.trans (lengthBound u v huv)
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos pd)]
    linarith
  filter_upwards [Metric.ball_mem_nhds o pr] with w hw
  have ho : o ∈ B := Metric.mem_ball_self pr
  rcases le_total w o with le | le
  · exact clockRigidity _ c hc mc ord bound hw ho le
  · exact (clockRigidity _ c hc mc ord bound ho hw le).symm

theorem result : type_of% @OMA.S_mo_301908.main := by
  refine ⟨interpolate,?_,?_,constantWeights,?_⟩
  · intro M _ n x y a b ha _
    exact ⟨massCost x y a b, diagonal x y a ha⟩
  · intro d n M _ _ _ _ _ g p hp
    apply Set.eq_univ_of_forall
    intro v
    exact subset_closure (interpolate d n M p hp (fun i => g.inner (p i) (v i)))
  · intro n d a ha g ξ
    apply Finset.sum_congr rfl; intro i _
    simp [real_inner_smul_left,← mul_assoc, (ha.1 i).ne']
end AtomicVelocities

theorem OMA.solution : type_of% @OMA.S_mo_301908.main := AtomicVelocities.result
