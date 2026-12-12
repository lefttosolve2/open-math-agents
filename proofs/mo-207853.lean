import OMAStatements.S_mo_207853
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open OMA.S_mo_207853 Real LinearPMap
namespace Proof_S_mo_207853

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bound (T : H →ₗ.[ℝ] H) (v : H) :
    v ∈ T.adjoint.domain ↔ ∃ C : ℝ, ∀ u : T.domain, |inner ℝ v (T u)| ≤ C * ‖(u : H)‖ := by
  rw [T.mem_adjoint_domain_iff]
  constructor
  · intro h
    let B : T.domain →L[ℝ] ℝ := ⟨_,h⟩
    refine ⟨‖B‖,fun u => ?_⟩
    exact (Real.norm_eq_abs _).ge.trans (B.le_opNorm u)
  · rintro ⟨C,h⟩
    exact (((innerₛₗ ℝ v).comp T.toFun).mkContinuous C
      (fun u => (Real.norm_eq_abs _).le.trans (h u))).continuous

private lemma anyDomain (T : H →ₗ.[ℝ] H) : DomainRule T := by
  have shift (v w z : H) (hw : Weak T v w) : Weak T v z ↔ z - w ∈ T.domainᗮ := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro hz u hu
      rw [inner_sub_left,sub_eq_zero]
      exact (hz ⟨u,hu⟩).trans (hw ⟨u,hu⟩).symm
    · intro hz u
      have e := hz u u.property
      rw [inner_sub_left,sub_eq_zero] at e
      exact e.trans (hw u)
  refine ⟨?_,shift,?_⟩
  · intro v
    rw [← bound]
    constructor
    · exact T.mem_adjoint_domain_of_exists v
    · intro h
      obtain ⟨F,hF,_⟩ := exists_extension_norm_eq T.domain (T.adjointDomainMkCLM ⟨v,h⟩)
      exact ⟨(InnerProductSpace.toDual ℝ H).symm F,fun u =>
        InnerProductSpace.toDual_symm_apply.trans (hF u)⟩
  · constructor
    · intro uniq
      rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      have e : Weak T 0 0 := by intro u; simp
      exact uniq 0 z 0 ((shift 0 0 z e).mpr (by simpa only [sub_zero] using hz)) e
    · intro hd v w z hw hz
      exact hd.eq_of_inner_left ℝ fun u hu => (hw ⟨u,hu⟩).trans (hz ⟨u,hu⟩).symm

private lemma graphRule (T : H →ₗ.[ℝ] H) (hT : Dense (T.domain : Set H)) : Graph T := by
  refine ⟨bound T,?_,?_⟩
  · intro v F
    constructor
    · intro h
      have he (u : T.domain) :
          inner ℝ ((InnerProductSpace.toDual ℝ H).symm F) (u : H) = inner ℝ v (T u) :=
        InnerProductSpace.toDual_symm_apply.trans (h u)
      exact ⟨T.mem_adjoint_domain_of_exists v ⟨_,he⟩,adjoint_apply_eq hT _ he⟩
    · rintro ⟨h,he⟩ u
      rw [← InnerProductSpace.toDual_symm_apply,← he]
      exact adjoint_isFormalAdjoint hT _ _
  · rw [LinearPMap.isSelfAdjoint_def]
    constructor
    · intro h
      exact ⟨by simpa only [h] using adjoint_isFormalAdjoint hT,congrArg LinearPMap.domain h⟩
    · rintro ⟨hs,hd⟩
      apply le_antisymm _ (hs.le_adjoint hT)
      refine ⟨hd.le,?_⟩
      intro x y h
      exact adjoint_apply_eq hT x fun u => by rw [hs y u,h]


private lemma testRule (T : H →ₗ.[ℝ] H) (hT : Dense (T.domain : Set H))
    (j : H →ₗ[ℝ] E) (hj : Function.Injective j)
    (A G : T.domain →ₗ[ℝ] T.domain) (ha : ∀ u, T u = (A u : H))
    (hg : ∀ v : H, ∀ u : T.domain, inner ℝ v (u : H) = inner ℝ (j v) (j (G u)))
    (hs : ∀ u w : T.domain, inner ℝ (j (A u)) (j w) = inner ℝ (j u) (j (A w))) :
    OnTests T j A G := by
  constructor
  · intro v w
    constructor
    · rintro ⟨h,rfl⟩ u
      rw [← hg,← hg,← ha]
      exact adjoint_isFormalAdjoint hT _ _
    · intro h
      have hw (u : T.domain) : inner ℝ w (u : H) = inner ℝ v (T u) := by
        rw [ha,hg,hg]
        exact h u
      exact ⟨T.mem_adjoint_domain_of_exists v ⟨w,hw⟩, adjoint_apply_eq hT _ hw⟩
  · constructor
    · intro he u
      let d := A (G u) - G (A u)
      have eq (w : T.domain) : inner ℝ (j w) (j d) = 0 := by
        have e := he w u
        rw [ha, ha, hg, hg, hs] at e
        simp only [d,Submodule.coe_sub,_root_.map_sub,inner_sub_right,sub_eq_zero]
        exact e
      have hz := inner_self_eq_zero.mp (eq d)
      exact sub_eq_zero.mp (show d = 0 from
        Subtype.ext (hj (hz.trans (map_zero j).symm)))
    · intro h w u
      rw [ha,ha,hg,hg,hs,h]

private lemma waveDefect (x y : ℝ) :
    defect wave (fun _ y => cos y) (fun x y => cos x * cos y) x y +
    defect wave (fun _ y => sin y) (fun x y => cos x * sin y) x y = 2 * sin x ^ 2 := by
  unfold defect energy wave X dx dy
  simp (disch := fun_prop)
  linear_combination 2 * sin x ^ 2 * (Real.sin_sq_add_cos_sq y)

set_option maxHeartbeats 1000000 in
private lemma lapDefect (x y : ℝ) :
    defect lap (fun _ y => cos y) (fun x y => -(sin x * sin y)) x y +
    defect lap (fun _ y => sin y) (fun x y => sin x * cos y) x y =
      4 * sin x ^ 2 - 3 * cos x ^ 2 := by
  unfold defect energy lap X dx dy
  simp (disch := fun_prop)
  linear_combination (4 * sin x ^ 2 - 3 * cos x ^ 2) * (Real.sin_sq_add_cos_sq y)

private lemma flat : FlatExamples := by
  unfold FlatExamples
  dsimp only [total]
  constructor
  · simp_rw [waveDefect]
    rw [show (fun x : ℝ => ∫ _y in (0:ℝ)..2*π, 2 * sin x ^ 2) =
        (fun x => (4*π) * sin x ^ 2) by
          funext x; rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero,Real.sin_two_pi,zero_mul,sub_zero]
    positivity
  · simp_rw [lapDefect]
    rw [show (fun x : ℝ => ∫ _y in (0:ℝ)..2*π, 4 * sin x ^ 2 - 3 * cos x ^ 2) =
        (fun x => (8*π) * sin x ^ 2 - (6*π) * cos x ^ 2) by
          funext x; rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_sin_sq,integral_cos_sq]
    · simp only [Real.sin_zero,Real.sin_two_pi,zero_mul,mul_zero,sub_zero]
      nlinarith [Real.pi_pos]
    all_goals apply Continuous.intervalIntegrable; fun_prop


private noncomputable def avg (f : Test) : ℝ :=
  ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f x y

private lemma add (f g : Test) (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    avg (fun x y => f x y + g x y) = avg f + avg g := by
  have h (x : ℝ) : (∫ y in (0:ℝ)..2*π, f x y + g x y) =
      (∫ y in (0:ℝ)..2*π, f x y) + ∫ y in (0:ℝ)..2*π, g x y :=
    intervalIntegral.integral_add ((hf.uncurry_left x).intervalIntegrable _ _)
      ((hg.uncurry_left x).intervalIntegrable _ _)
  unfold avg
  simp_rw [h]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf 0 (2*π)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hg 0 (2*π)).intervalIntegrable _ _)

private lemma energyDiff (L : Test → Test) (f g : Test)
    (h : Continuous (energy (L f) g).uncurry)
    (k : Continuous (energy f (L g)).uncurry) :
    avg (defect L f g) = pair (L f) g - pair f (L g) := by
  rw [eq_sub_iff_add_eq]
  change avg (defect L f g) + avg (energy f (L g)) = avg (energy (L f) g)
  rw [← add (defect L f g) (energy f (L g)) (h.sub k) k]
  simp [defect]

private lemma asymm (L : Test → Test) (f g u v : Test)
    (h : 0 < total L f g u v)
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (hu : SmoothPeriodic u) (hv : SmoothPeriodic v)
    (a : Continuous (energy (L f) g).uncurry) (b : Continuous (energy f (L g)).uncurry)
    (c : Continuous (energy (L u) v).uncurry) (d : Continuous (energy u (L v)).uncurry) :
    Fails L := by
  change 0 < avg (fun x y => defect L f g x y + defect L u v x y) at h
  rw [add (defect L f g) (defect L u v) (a.sub b) (c.sub d),energyDiff _ _ _ a b,energyDiff _ _ _ c d] at h
  by_cases e : pair (L f) g = pair f (L g)
  · refine ⟨u,v,hu,hv,?_⟩
    intro e'
    simp [e,e'] at h
  · exact ⟨f,g,hf,hg,e⟩

set_option maxHeartbeats 1900000 in
private lemma examples : Fails wave ∧ Fails lap := by
  have h := flat
  unfold FlatExamples at h
  dsimp only at h
  constructor
  · refine asymm _ _ _ _ _ h.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | unfold SmoothPeriodic
        exact ⟨by unfold Function.uncurry; fun_prop,by intro x y; simp [sin_add_two_pi,cos_add_two_pi]⟩
      | unfold Function.uncurry energy wave X dx dy
        simp (disch := fun_prop)
        fun_prop
  · refine asymm _ _ _ _ _ h.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | unfold SmoothPeriodic
        exact ⟨by unfold Function.uncurry; fun_prop,by intro x y; simp [sin_add_two_pi,cos_add_two_pi]⟩
      | unfold Function.uncurry energy lap X dx dy
        simp (disch := fun_prop)
        fun_prop

end Proof_S_mo_207853
open Proof_S_mo_207853

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  refine ⟨?_,flat,examples⟩
  intro H _ _ _ T
  refine ⟨anyDomain T,?_⟩
  intro hT
  exact ⟨graphRule T hT,fun _ _ _ j hj A G => testRule T hT j hj A G⟩
