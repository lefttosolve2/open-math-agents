import OMAStatements.S_mo_509623
import Mathlib

/-!
The cells cut from the input polygon by a finite family of affine scores cover
it. Distinct linear parts ensure their interiors are disjoint. A strict score
winner inside the input certifies nonempty interior. An upper bound on vertex
distances with an attaining pair certifies the diameter. The hypotheses supply feasible balanced
score diagrams and a polynomial-time exact program finding their vertex lists.
-/

namespace OMA.R_mo_509623_R1

open OMA.S_mo_509623 Set Metric

private noncomputable def score {n : ℕ} (a : Fin n → Plane) (b : Fin n → ℝ) (i : Fin n) (x : Plane) : ℝ :=
  inner ℝ (a i) x + b i

private def cell {n : ℕ} (v : List Plane) (a : Fin n → Plane) (b : Fin n → ℝ)
    (i : Fin n) : Set Plane :=
  {x ∈ hull v | ∀ j : Fin n, score a b i x ≤ score a b j x}

private theorem mem_interior_cell {n : ℕ} {v : List Plane} {a : Fin n → Plane}
    {b : Fin n → ℝ} {i : Fin n} {x : Plane} (hx : x ∈ interior (hull v))
    (hwin : ∀ j ≠ i, score a b i x < score a b j x) : x ∈ interior (cell v a b i) := by
  let W : Set Plane := interior (hull v) ∩
    ⋂ j : {j : Fin n // j ≠ i}, {y | score a b i y < score a b j y}
  have hscore (j : Fin n) : Continuous (score a b j) :=
    (continuous_const.inner continuous_id).add continuous_const
  have hopen : IsOpen W := isOpen_interior.inter (isOpen_iInter_of_finite fun j =>
    isOpen_lt (hscore i) (hscore j))
  have hsub : W ⊆ cell v a b i := by
    intro y hy
    refine ⟨interior_subset hy.1, fun j => ?_⟩
    by_cases hji : j = i
    · rw [hji]
    · exact (show score a b i y < score a b j y from mem_iInter.mp hy.2 ⟨j, hji⟩).le
  exact interior_maximal hsub hopen ⟨hx, mem_iInter.mpr fun j => hwin j j.2⟩

private theorem cells_cover {n : ℕ} (hn : 0 < n) (v : List Plane)
    (a : Fin n → Plane) (b : Fin n → ℝ) : (⋃ i, cell v a b i) = hull v := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.1
  · intro hx
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => score a b i x) hne
    exact mem_iUnion.mpr ⟨i, hx, fun j => hi j (Finset.mem_univ _)⟩

private theorem cells_interiors_disjoint {n : ℕ} (v : List Plane) {a : Fin n → Plane}
    (b : Fin n → ℝ) (ha : Function.Injective a) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (interior (cell v a b i)) (interior (cell v a b j)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hxi' := interior_subset hxi
  have hxj' := interior_subset hxj
  have hx : score a b i x = score a b j x := le_antisymm (hxi'.2 j) (hxj'.2 i)
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxi)
  let d := a i - a j
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h))
  let t := r / (2 * (‖d‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : t * ‖d‖ < r := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg d]
  let y := x + t • d
  have hxy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + t • d - x‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact hsmall
  have hy := (interior_subset (hrball hxy)).2 j
  have hpos : 0 < t * inner ℝ d d := mul_pos ht (real_inner_self_pos.mpr hd)
  change score a b i (x + t • d) ≤ score a b j (x + t • d) at hy
  simp only [score, inner_add_right, real_inner_smul_right] at hy
  simp only [score] at hx
  rw [show inner ℝ d d = inner ℝ (a i) d - inner ℝ (a j) d by
    change inner ℝ (a i - a j) d = _
    exact inner_sub_left _ _ _] at hpos
  linarith

private def DiameterCertificate (pieces : List Plane) (d : ℝ) : Prop :=
  (∀ p ∈ pieces, ∀ q ∈ pieces, dist p q ≤ d) ∧
    ∃ p ∈ pieces, ∃ q ∈ pieces, dist p q = d

private theorem diam_of_certificate {w : List Plane} {d : ℝ} (h : DiameterCertificate w d) :
    Metric.diam (hull w) = d := by
  obtain ⟨hbound, p, hp, q, hq, he⟩ := h
  rw [hull, convexHull_diam]
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (he ▸ dist_nonneg) hbound
  · rw [← he]
    have hbounded : Bornology.IsBounded {x | x ∈ w} := by
      classical
      have heq : (↑w.toFinset : Set Plane) = {x | x ∈ w} := by
        ext x
        exact List.mem_toFinset
      rw [← heq]
      exact w.toFinset.finite_toSet.isBounded
    exact Metric.dist_le_diam_of_mem hbounded hp hq

private def Feasible {n : ℕ} (v : List Plane) (pieces : Fin n → List Plane) : Prop :=
  ∃ (a : Fin n → Plane) (b : Fin n → ℝ) (d : ℝ), Function.Injective a ∧
    ∀ i, hull (pieces i) = cell v a b i ∧
      (∃ x ∈ interior (hull v), ∀ j ≠ i, score a b i x < score a b j x) ∧
      DiameterCertificate (pieces i) d

private theorem partition_of_feasible {n : ℕ} {v : List Plane} {pieces : Fin n → List Plane}
    (hn : 0 < n) (h : Feasible v pieces) : EqualDiameterPartition v n pieces := by
  obtain ⟨a, b, d, ha, hc⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [fun i => (hc i).1] using cells_cover hn v a b
  · intro i
    rw [(hc i).1]
    obtain ⟨x, hx, hwin⟩ := (hc i).2.1
    exact ⟨x, mem_interior_cell hx hwin⟩
  · intro i j hij
    rw [(hc i).1, (hc j).1]
    exact cells_interiors_disjoint v b ha hij
  · intro i j
    rw [diam_of_certificate (hc i).2.2, diam_of_certificate (hc j).2.2]

/-- Find equal-diameter cells of an affine score diagram, with finite vertex lists
and a maximizing pair of vertices in each cell. -/
def H1 : Prop :=
  ∀ (v : List Plane) (n : ℕ), IsInputPolygon v → 0 < n →
    ∃ pieces : Fin n → List Plane, Feasible v pieces

/-- Give a fixed polynomial-time exact machine for finding vertex lists with
a feasible affine score certificate whenever the input admits one. -/
def H2 : Prop :=
  ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
    IsInputPolygon v → 0 < n → (∃ pieces : Fin n → List Plane, Feasible v pieces) →
    ∃ pieces : Fin n → List Plane, Feasible v pieces ∧
      ComputesWithin program ((n : ℝ) :: vertices v)
        ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_509623.main := by
  intro hgeo halg
  obtain ⟨program, C, k, hp⟩ := halg
  refine ⟨program, C, k, fun v n hv hn => ?_⟩
  obtain ⟨pieces, hpieces, hrun⟩ := hp v n hv hn (hgeo v n hv hn)
  exact ⟨pieces, partition_of_feasible hn hpieces, hrun⟩

end OMA.R_mo_509623_R1
