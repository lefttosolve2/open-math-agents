import OMAStatements.S_mo_322332
import Mathlib

/-!
# Planar arcs in graph and radial patches

A line in the base of a graph patch lifts to an embedded planar arc. For a
positive radial patch, one coordinate recovers the scale and a second
recovers the line parameter. These two cases were identified in the desk
notes by isaiahadams7 and csjune. Outside them, the remaining conditions
separate the existence of a nonconstant planar path from arc extraction.
-/

namespace OMA.R_mo_322332_R1

open Set Metric Topology
open scoped InnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere := sphere (0 : Space) 1

private def coordinates (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

private theorem continuous_coordinates {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => coordinates (x t) (y t) (z t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using hx
  · simpa using hy
  · simpa using hz

private def square (r : ℝ) : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc 0 r

private theorem line_in_square {r : ℝ} (hr : 0 < r) :
    MapsTo (fun t : unitInterval => (r * (t : ℝ), 0)) univ (square r) := by
  intro t _
  exact ⟨⟨mul_nonneg hr.le t.2.1, by simpa using mul_le_mul_of_nonneg_left t.2.2 hr.le⟩,
    ⟨le_rfl, hr.le⟩⟩

private theorem continuous_along_line {r : ℝ} (hr : 0 < r) {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (square r)) : Continuous (fun t : unitInterval => h (r * (t : ℝ), 0)) :=
  hh.comp_continuous (by fun_prop) fun t => line_in_square hr (mem_univ t)

/-- A local height graph over a square in an orthonormal coordinate plane. -/
private def HasGraphPatch (s : Set Space) : Prop :=
  ∃ (p : Space) (b : OrthonormalBasis (Fin 3) ℝ Space) (r : ℝ) (h : ℝ × ℝ → ℝ),
    0 < r ∧ ContinuousOn h (square r) ∧
      ∀ q ∈ square r, p + b.repr.symm (coordinates q.1 q.2 (h q)) ∈ s

/-- A positive radial graph on a square of projective direction coordinates. -/
private def HasRadialPatch (s : Set Space) : Prop :=
  ∃ (p : Space) (b : OrthonormalBasis (Fin 3) ℝ Space) (r : ℝ) (h : ℝ × ℝ → ℝ),
    0 < r ∧ ContinuousOn h (square r) ∧ (∀ q ∈ square r, 0 < h q) ∧
      ∀ q ∈ square r,
        p + b.repr.symm (coordinates (h q) (h q * q.1) (h q * q.2)) ∈ s

private def HasPlanarArc (s : Set Space) : Prop :=
  ∃ γ : unitInterval → Space, IsEmbedding γ ∧ range γ ⊆ s ∧
    ∃ (v : Space) (c : ℝ), v ≠ 0 ∧ ∀ t, inner ℝ v (γ t) = c

private theorem arc_of_coordinate_path {s : Set Space} {q : unitInterval → Space}
    (p : Space) (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3)
    (hq : Continuous q) (hinj : Function.Injective q)
    (hmem : ∀ t, p + b.repr.symm (q t) ∈ s) (hzero : ∀ t, q t i = 0) :
    HasPlanarArc s := by
  let γ : unitInterval → Space := fun t => p + b.repr.symm (q t)
  have hcont : Continuous γ := continuous_const.add (b.repr.symm.continuous.comp hq)
  have hinj' : Function.Injective γ := by
    intro t u h
    exact hinj (b.repr.symm.injective (add_left_cancel h))
  refine ⟨γ, (hcont.isClosedEmbedding hinj').isEmbedding, range_subset_iff.mpr hmem,
    b i, inner ℝ (b i) p, ?_, ?_⟩
  · intro h
    have := b.norm_eq_one i
    rw [h, norm_zero] at this
    norm_num at this
  · intro t
    rw [← b.repr_apply_apply, ← b.repr_apply_apply]
    simp [γ, hzero]

private theorem arc_of_graph {s : Set Space} (hpatch : HasGraphPatch s) : HasPlanarArc s := by
  obtain ⟨p, b, r, h, hr, hc, hs⟩ := hpatch
  let q (t : unitInterval) := coordinates (r * (t : ℝ)) 0 (h (r * (t : ℝ), 0))
  refine arc_of_coordinate_path p b 1
    (continuous_coordinates (by fun_prop) continuous_const (continuous_along_line hr hc))
    (q := q) ?_ (fun t => hs _ (line_in_square hr (mem_univ t))) (fun _ => rfl)
  intro t u he
  have h₀ : r * (t : ℝ) = r * (u : ℝ) := congrArg (fun x : Space => x 0) he
  exact Subtype.ext (mul_left_cancel₀ hr.ne' h₀)

private theorem arc_of_radial {s : Set Space} (hpatch : HasRadialPatch s) : HasPlanarArc s := by
  obtain ⟨p, b, r, h, hr, hc, hp, hs⟩ := hpatch
  let a (t : unitInterval) := h (r * (t : ℝ), 0)
  let q (t : unitInterval) := coordinates (a t) (a t * (r * (t : ℝ))) 0
  have ha : Continuous a := continuous_along_line hr hc
  refine arc_of_coordinate_path p b 2
    (continuous_coordinates ha (ha.mul (by fun_prop)) continuous_const) (q := q)
    ?_ ?_ (fun _ => rfl)
  · intro t u he
    have h₀ : a t = a u := congrArg (fun x : Space => x 0) he
    have h₁ : a t * (r * (t : ℝ)) = a u * (r * (u : ℝ)) :=
      congrArg (fun x : Space => x 1) he
    have hn : a t ≠ 0 := (hp _ (line_in_square hr (mem_univ t))).ne'
    rw [← h₀] at h₁
    exact Subtype.ext (mul_left_cancel₀ hr.ne' (mul_left_cancel₀ hn h₁))
  · intro t
    simpa only [q, a, mul_zero] using hs _ (line_in_square hr (mem_univ t))

/-- An embedded sphere with neither patch has a nonconstant path in one plane section. -/
def H1 : Prop :=
  ∀ f : Sphere → Space, IsEmbedding f → ¬ HasGraphPatch (range f) → ¬ HasRadialPatch (range f) →
    ∃ γ : unitInterval → Space, Continuous γ ∧ γ 0 ≠ γ 1 ∧ range γ ⊆ range f ∧
      ∃ (v : Space) (c : ℝ), v ≠ 0 ∧ ∀ t, inner ℝ v (γ t) = c

/-- The image of a path with distinct endpoints contains an embedded arc. -/
def H2 : Prop :=
  ∀ γ : unitInterval → Space, Continuous γ → γ 0 ≠ γ 1 →
    ∃ a : unitInterval → Space, IsEmbedding a ∧ range a ⊆ range γ

theorem main : H1 → H2 → type_of% @OMA.S_mo_322332.main := by
  intro hpath harc f hf
  change HasPlanarArc (range f)
  by_cases hg : HasGraphPatch (range f)
  · exact arc_of_graph hg
  by_cases hr : HasRadialPatch (range f)
  · exact arc_of_radial hr
  obtain ⟨γ, hc, hne, hγ, v, c, hv, hplane⟩ := hpath f hf hg hr
  obtain ⟨a, ha, hsub⟩ := harc γ hc hne
  refine ⟨a, ha, hsub.trans hγ, v, c, hv, ?_⟩
  intro t
  obtain ⟨u, hu⟩ := hsub (mem_range_self t)
  rw [← hu]
  exact hplane u

end OMA.R_mo_322332_R1
