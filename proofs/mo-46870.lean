import OMAStatements.S_mo_46870
import Mathlib

namespace OMA.P46870

lemma partB {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (hc : T.IsClosable) (A C : E →L[ℂ] E)
    (h : OMA.S_mo_46870.CommutesUpTo T A C) : OMA.S_mo_46870.CommutesUpTo T.closure A C := by
  intro u
  have hu : ((u : E), T.closure u) ∈ T.closure.graph := T.closure.mem_graph u
  rw [← hc.graph_closure_eq_closure_graph] at hu
  let Φ : E × E → E × E := fun x => (A x.1, A x.2 + C x.1)
  have hΦc : Continuous Φ := by fun_prop
  have hmaps : Set.MapsTo Φ (T.graph : Set (E × E)) (T.graph : Set (E × E)) := by
    rintro ⟨x, y⟩ hxy
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hxy ⊢
    obtain ⟨w, hw1, hw2⟩ := hxy
    obtain ⟨v, hv1, hv2⟩ := h w
    refine ⟨v, ?_, ?_⟩
    · simp only [Φ, hv1, hw1]
    · simp only [Φ, hv2, hw1, hw2]
  have h' : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hu
  have key : Φ ((u : E), T.closure u) ∈ T.closure.graph := by
    rw [← hc.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact map_mem_closure hΦc h' hmaps
  rw [LinearPMap.mem_graph_iff] at key
  obtain ⟨v, hv1, hv2⟩ := key
  exact ⟨v, hv1, hv2⟩

lemma norm_shift_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (hsym : ∀ u v : T.domain, inner ℂ (T u) (v : E) = inner ℂ (u : E) (T v))
    (u : T.domain) :
    ‖OMA.S_mo_46870.shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  unfold OMA.S_mo_46870.shift
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  have him : (inner ℂ (T u) (u : E)).im = 0 := by
    have h1 := hsym u u
    have h2 : inner ℂ (u : E) (T u) = (starRingEnd ℂ) (inner ℂ (T u) (u : E)) :=
      (inner_conj_symm _ _).symm
    rw [h2] at h1
    exact Complex.conj_eq_iff_im.mp h1.symm
  have hre : RCLike.re (Complex.I * inner ℂ (T u) (u : E)) = 0 := by
    change (Complex.I * inner ℂ (T u) (u : E)).re = 0
    simp [Complex.mul_re, him]
  rw [hre]; ring

end OMA.P46870

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hc hsym hdense
  refine ⟨?_, fun A C h => OMA.P46870.partB T hc A C h⟩
  let D := T.domain
  let shiftL : D →ₗ[ℂ] E := T.toFun + Complex.I • D.subtype
  have hshiftL : ∀ u, shiftL u = OMA.S_mo_46870.shift T u := fun u => rfl
  have hns := OMA.P46870.norm_shift_sq T hsym
  have hbound : ∀ u : D, ‖D.subtype u‖ ≤ 1 * ‖shiftL u‖ := by
    intro u
    rw [one_mul, hshiftL]
    have h1 := hns u
    have h2 : ‖(u : E)‖ ^ 2 ≤ ‖OMA.S_mo_46870.shift T u‖ ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg ‖T u‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hd : DenseRange shiftL := by
    have : (shiftL : D → E) = OMA.S_mo_46870.shift T := funext hshiftL
    rw [this]; exact hdense
  let R : E →L[ℂ] E := (D.subtype).extendOfNorm shiftL
  have hR : ∀ u : D, R (OMA.S_mo_46870.shift T u) = (u : E) := by
    intro u
    rw [← hshiftL]
    exact LinearMap.extendOfNorm_eq hd ⟨1, hbound⟩ u
  refine ⟨R, hR, ?_⟩
  set B := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} with hB
  have hcomp : IsCompactOperator R ↔ IsCompact (closure (R '' Metric.ball 0 1)) :=
    isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) one_pos
  rw [hcomp]
  have hBS : B ⊆ R '' Metric.ball 0 1 := by
    rintro x ⟨u, rfl, hu⟩
    refine ⟨OMA.S_mo_46870.shift T u, ?_, hR u⟩
    rw [mem_ball_zero_iff]
    have : ‖OMA.S_mo_46870.shift T u‖ ^ 2 < 1 ^ 2 := by rw [hns u, one_pow]; exact hu
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have hSB : R '' Metric.ball 0 1 ⊆ closure B := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ closure (Metric.ball (0 : E) 1 ∩ Set.range (OMA.S_mo_46870.shift T)) :=
      Dense.open_subset_closure_inter hdense Metric.isOpen_ball hy
    refine map_mem_closure R.continuous hy' ?_
    rintro z ⟨hz, ⟨u, rfl⟩⟩
    refine ⟨u, (hR u).symm, ?_⟩
    rw [← hns u]
    rw [mem_ball_zero_iff] at hz
    have := pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    simpa using this
  have hcl : closure (R '' Metric.ball 0 1) = closure B :=
    le_antisymm (closure_minimal hSB isClosed_closure) (closure_mono hBS)
  rw [hcl]
  constructor
  · intro h; exact totallyBounded_closure.mp h.totallyBounded
  · intro h; exact (totallyBounded_closure.mpr h).isCompact_of_isClosed isClosed_closure
