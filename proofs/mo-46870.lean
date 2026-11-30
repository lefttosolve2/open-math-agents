import OMAStatements.S_mo_46870
import Mathlib

/-!
# Proof for mo-46870 (MathOverflow 46870)

AI-assisted (Claude). Credit: @timlantin.

Symmetry of `T` kills the cross term, so `‖T u + i u‖² = ‖u‖² + ‖T u‖²`. Hence the plus shift is
injective and its inverse on the (dense) range is a contraction, which extends by density to a
bounded `R` with `‖R y‖ ≤ ‖y‖`. The graph-norm ball `S` is `R` applied to the open unit ball of the
range, so `S ⊆ R '' ball 0 1 ⊆ closure S`, and compactness of `R` is total boundedness of `S`.
For the commutator: `(x, y) ↦ (A x, A y + C x)` is continuous and maps the graph of `T` into
itself, hence maps the closed graph (the graph of the closure of `T`) into itself.
-/

namespace OMA.P46870

open scoped InnerProductSpace
open OMA.S_mo_46870

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The plus shift as a linear map. -/
def shiftL (T : E →ₗ.[ℂ] E) : T.domain →ₗ[ℂ] E :=
  T.toFun + (Complex.I : ℂ) • T.domain.subtype

theorem shiftL_apply (T : E →ₗ.[ℂ] E) (u : T.domain) : shiftL T u = shift T u := rfl

theorem norm_shift_sq (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain) :
    ‖shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  have h1 : (starRingEnd ℂ) ⟪T u, (u : E)⟫_ℂ = ⟪T u, (u : E)⟫_ℂ := by
    rw [inner_conj_symm]; exact (hs u u).symm
  have him : (⟪T u, (u : E)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp h1
  have h2 := @norm_add_sq ℂ E _ _ _ (T u) (Complex.I • (u : E))
  rw [inner_smul_right, norm_smul, Complex.norm_I, one_mul] at h2
  have h3 : RCLike.re (Complex.I * ⟪T u, (u : E)⟫_ℂ) = 0 := by
    simp [him]
  rw [h3] at h2
  unfold shift
  rw [h2]; ring

theorem norm_le_norm_shift (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain) :
    ‖(u : E)‖ ≤ ‖shift T u‖ := by
  have h := norm_shift_sq T hs u
  nlinarith [norm_nonneg (u : E), norm_nonneg (shift T u), sq_nonneg ‖T u‖]

theorem shiftL_inj (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) :
    Function.Injective (shiftL T) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h := norm_le_norm_shift T hs u
  rw [← shiftL_apply, hu, norm_zero] at h
  exact Subtype.ext (norm_le_zero_iff.mp h)

/-- Inverse of the shift on its range, as a linear map into `E`. -/
noncomputable def invL (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) :
    LinearMap.range (shiftL T) →ₗ[ℂ] E :=
  T.domain.subtype ∘ₗ (LinearEquiv.ofInjective (shiftL T) (shiftL_inj T hs)).symm.toLinearMap

theorem invL_shift (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain)
    (h : shiftL T u ∈ LinearMap.range (shiftL T)) :
    invL T hs ⟨shiftL T u, h⟩ = (u : E) := by
  have e : (⟨shiftL T u, h⟩ : LinearMap.range (shiftL T)) =
      LinearEquiv.ofInjective (shiftL T) (shiftL_inj T hs) u := Subtype.ext rfl
  rw [e]
  simp [invL]

theorem invL_bound (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (y : LinearMap.range (shiftL T)) : ‖invL T hs y‖ ≤ 1 * ‖y‖ := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
  rw [invL_shift T hs u hy, one_mul]
  exact norm_le_norm_shift T hs u

theorem resolvent_exists [CompleteSpace E] (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hd : DenseRange (shift T)) :
    ∃ R : E →L[ℂ] E, (∀ u : T.domain, R (shift T u) = (u : E)) ∧ ∀ y, ‖R y‖ ≤ ‖y‖ := by
  set M := LinearMap.range (shiftL T) with hM
  set f : M →L[ℂ] E := (invL T hs).mkContinuous 1 (invL_bound T hs) with hf
  have hrange : Set.range (M.subtypeL : M → E) = Set.range (shift T) := by
    ext y
    constructor
    · rintro ⟨⟨_, u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨shiftL T u, u, rfl⟩, rfl⟩
  have hde : DenseRange (M.subtypeL : M → E) := by
    unfold DenseRange
    rw [hrange]
    exact hd
  have hui : IsUniformInducing (M.subtypeL : M → E) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hR : ∀ u : T.domain, f.extend M.subtypeL (shift T u) = (u : E) := by
    intro u
    have h := ContinuousLinearMap.extend_eq f hde hui ⟨shiftL T u, u, rfl⟩
    have h' : f ⟨shiftL T u, u, rfl⟩ = (u : E) := invL_shift T hs u _
    rw [h'] at h
    exact h
  refine ⟨f.extend M.subtypeL, hR, fun y => ?_⟩
  refine hd.induction_on (p := fun y => ‖f.extend M.subtypeL y‖ ≤ ‖y‖) y
    (isClosed_le (by fun_prop) (by fun_prop)) (fun u => ?_)
  show ‖f.extend M.subtypeL (shift T u)‖ ≤ ‖shift T u‖
  rw [hR]
  exact norm_le_norm_shift T hs u

theorem commutes_closure (T : E →ₗ.[ℂ] E) (hcl : T.IsClosable) (A C : E →L[ℂ] E)
    (h : CommutesUpTo T A C) : CommutesUpTo T.closure A C := by
  intro u
  set Φ : E × E →L[ℂ] E × E :=
    (A.comp (ContinuousLinearMap.fst ℂ E E)).prod
      (A.comp (ContinuousLinearMap.snd ℂ E E) + C.comp (ContinuousLinearMap.fst ℂ E E)) with hΦ
  have hu : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
    have h0 : ((u : E), T.closure u) ∈ T.graph.topologicalClosure := by
      rw [hcl.graph_closure_eq_closure_graph]
      exact T.closure.mem_graph u
    exact h0
  have hmaps : Set.MapsTo Φ (T.graph : Set (E × E)) (T.graph : Set (E × E)) := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff T).mp hxy
    obtain ⟨v, hv1, hv2⟩ := h w
    simp only at hw1 hw2
    subst hw1 hw2
    refine (LinearPMap.mem_graph_iff T).mpr ⟨v, ?_, ?_⟩
    · simpa [hΦ] using hv1
    · simpa [hΦ] using hv2
  have h1 : Φ ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) :=
    map_mem_closure Φ.continuous hu hmaps
  have h2 : Φ ((u : E), T.closure u) ∈ T.closure.graph := by
    rw [← hcl.graph_closure_eq_closure_graph]
    exact h1
  obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).mp h2
  exact ⟨v, by simpa [hΦ] using hv1, by simpa [hΦ] using hv2⟩

end OMA.P46870

open scoped InnerProductSpace in
open OMA.S_mo_46870 OMA.P46870 in
theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hcl hs hd
  refine ⟨?_, fun A C h => commutes_closure T hcl A C h⟩
  obtain ⟨R, hR, hRn⟩ := resolvent_exists T hs hd
  refine ⟨R, hR, ?_⟩
  set S : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} with hS
  have hlt : ∀ u : T.domain, ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1 ↔ ‖shift T u‖ < 1 := by
    intro u
    rw [← norm_shift_sq T hs u]
    constructor
    · intro h; nlinarith [norm_nonneg (shift T u)]
    · intro h; nlinarith [norm_nonneg (shift T u)]
  constructor
  · intro hc
    obtain ⟨K, hK, hsub⟩ := hc.image_ball_subset_compact 1
    refine hK.totallyBounded.subset (subset_trans ?_ hsub)
    rintro x ⟨u, rfl, hu⟩
    exact ⟨shift T u, by simpa using (hlt u).mp hu, hR u⟩
  · intro htb
    refine ⟨closure S, htb.closure.isCompact_of_isClosed isClosed_closure,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) ?_⟩
    intro y hy
    have h1 : y ∈ closure (Metric.ball (0 : E) 1 ∩ Set.range (shift T)) :=
      Dense.open_subset_closure_inter hd Metric.isOpen_ball hy
    have h2 : R y ∈ closure (R '' (Metric.ball (0 : E) 1 ∩ Set.range (shift T))) :=
      image_closure_subset_closure_image R.continuous (Set.mem_image_of_mem R h1)
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨hb, u, rfl⟩, rfl⟩
    exact ⟨u, (hR u).symm, (hlt u).mpr (by simpa using hb)⟩
