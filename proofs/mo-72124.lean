import OMAStatements.S_mo_72124
import Mathlib

namespace OMA.P72124

open OMA.S_mo_72124

/-- Two paths in the plane with the same endpoints are homotopic relative to the endpoints,
through the straight-line homotopy. -/
theorem homotopicRel_plane (f g : C(unitInterval, Plane)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f.HomotopicRel g {0, 1} := by
  refine ⟨{ toHomotopy := ContinuousMap.Homotopy.affine f g, prop' := ?_ }⟩
  intro t x hx
  rcases hx with rfl | rfl
  · simp [h0]
  · simp [h1]

/-- The closed Hamiltonian cycle whose lift to the lattice is closed. -/
def walkA : List Lattice :=
  [(1,0),(2,0),(3,0),(3,1),(3,2),(3,3),(2,3),(2,2),(2,1),(1,1),(1,2),(1,3),(0,3),(0,2),(0,1),(0,0)]

/-- The row snake, whose lift ends at `(0,4)`. -/
def walkB : List Lattice :=
  [(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,4)]

theorem hamA : Hamiltonian 4 walkA := by decide

theorem hamB : Hamiltonian 4 walkB := by decide

theorem project_zero :
    (project 4).comp (ContinuousMap.const unitInterval (0 : Plane)) = ContinuousMap.const _ 0 := by
  ext x <;> simp [project]

theorem realizeA : (realize 4 walkA).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  have e : endpoint 0 walkA = 0 := by decide
  have key : (trace 0 walkA).toContinuousMap.HomotopicRel
      (ContinuousMap.const _ (0 : Plane)) {0, 1} := by
    apply homotopicRel_plane
    · exact (trace 0 walkA).source.trans (by simp [point])
    · exact (trace 0 walkA).target.trans (by rw [e]; simp [point])
  have h2 := key.comp_continuousMap (project 4)
  rw [project_zero] at h2
  exact h2

theorem realizeB : (realize 4 walkB).HomotopicRel (meridian 4) {0, 1} := by
  have e : endpoint 0 walkB = (0, 4) := by decide
  have key : (trace 0 walkB).toContinuousMap.HomotopicRel
      (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))).toContinuousMap {0, 1} := by
    apply homotopicRel_plane
    · exact ((trace 0 walkB).source.trans (by simp [point])).trans
        (Path.source (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ)))).symm
    · exact ((trace 0 walkB).target.trans (by rw [e]; simp [point])).trans
        (Path.target (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ)))).symm
  exact key.comp_continuousMap (project 4)

theorem meridian_nontrivial :
    ¬ (meridian 4).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  intro h
  have h2 := h.comp_continuousMap
    (ContinuousMap.snd : C(AddCircle ((4 : ℕ) : ℝ) × AddCircle ((4 : ℕ) : ℝ),
      AddCircle ((4 : ℕ) : ℝ)))
  have : Fact ((0 : ℝ) < ((4 : ℕ) : ℝ)) := ⟨by norm_num⟩
  have cov := AddCircle.isCoveringMap_coe ((4 : ℕ) : ℝ)
  have h3 : (ContinuousMap.snd.comp
      (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))).toContinuousMap).HomotopicRel
      (ContinuousMap.const unitInterval (0 : ℝ)) {0, 1} := by
    rw [cov.homotopicRel_iff_comp ⟨0, by simp, by simp⟩]
    exact h2
  obtain ⟨F⟩ := h3
  have h4 := F.fst_eq_snd (x := 1) (by simp)
  simp at h4

end OMA.P72124

theorem OMA.solution : type_of% @OMA.S_mo_72124.main := by
  exact ⟨4, by norm_num, OMA.P72124.walkA, OMA.P72124.walkB, OMA.P72124.hamA, OMA.P72124.hamB,
    OMA.P72124.realizeA, OMA.P72124.realizeB, OMA.P72124.meridian_nontrivial⟩
