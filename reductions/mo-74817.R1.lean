import OMAStatements.S_mo_74817

-- Reduction mo-74817.R1 of Polygon illumination with perturbed reflections
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_74817_R1

open Set
open OMA.S_mo_74817
open scoped RealInnerProductSpace

/-- A source that sees the closure directly works for every reflection law. -/
theorem illuminable_of_visibility {n : ℕ} [NeZero n] (P : Room n)
    (c : Fin n → ℝ) {s : Point} (hs : s ∈ P.inside)
    (hvis : ∀ z ∈ closure P.inside, openSegment ℝ s z ⊆ P.inside) : Illuminable P c := by
  refine ⟨s, hs, fun z hz => ?_⟩
  by_cases h : z = s
  · exact Or.inl h
  · exact Or.inr ⟨0, z, ⟨⟨Ne.symm h, hvis z hz⟩, rfl⟩⟩

/-- In particular, convex rooms need only direct rays, even at vertices. -/
theorem illuminable_of_convex {n : ℕ} [NeZero n] (P : Room n)
    (c : Fin n → ℝ) (hconv : Convex ℝ P.inside) : Illuminable P c := by
  obtain ⟨s, hs⟩ := P.connected_inside.nonempty
  exact illuminable_of_visibility P c hs (fun z hz => by
    simpa only [P.isOpen_inside.interior_eq] using
      hconv.openSegment_interior_closure_subset_interior
        (by simpa only [P.isOpen_inside.interior_eq] using hs) hz)

private theorem cut_leg {U : Set Point} {p q : Point} (h : Leg U p q)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : Leg U p (AffineMap.lineMap p q t) := by
  refine ⟨?_, ?_⟩
  · intro he
    have hzero : AffineMap.lineMap p q t - p = 0 := sub_eq_zero.mpr he.symm
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right] at hzero
    exact h.1 (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.1.ne')).symm
  · intro z hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hut : u * t ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hu.1 ht.1, (mul_le_of_le_one_right hu.1.le ht.2.le).trans_lt hu.2⟩
    rw [AffineMap.lineMap_lineMap_right]
    exact h.2 (lineMap_mem_openSegment ℝ p q hut)

private theorem incidence_smul (v tangent : Point) {t : ℝ} (ht : 0 < t) :
    incidence (t • v) tangent = incidence v tangent := by
  unfold incidence
  rw [real_inner_smul_left, abs_mul, abs_of_pos ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    mul_assoc, mul_div_mul_left _ _ ht.ne']

/-- Shortening an outgoing leg preserves the angle and its tangential sign. -/
theorem reflects_cut {n : ℕ} [NeZero n] {P : Room n} {c : Fin n → ℝ}
    {a p q : Point} (h : Reflects P c a p q) {t : ℝ} (ht : 0 < t) :
    Reflects P c a p (AffineMap.lineMap p q t) := by
  obtain ⟨i, u, hu, hp, hsign, hangle⟩ := h
  refine ⟨i, u, hu, hp, ?_, ?_⟩
  · simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left]
    rw [mul_left_comm]
    exact mul_nonneg ht.le hsign
  · simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, incidence_smul _ _ ht]
    exact hangle

private theorem ray_of_legs {n : ℕ} [NeZero n] {P : Room n} {c : Fin n → ℝ}
    (k : ℕ) (v : ℕ → Point)
    (hl : ∀ j ≤ k, Leg P.inside (v j) (v (j + 1)))
    (hr : ∀ j < k, Reflects P c (v j) (v (j + 1)) (v (j + 2))) :
    Ray P c k (v 0) (v 1) (v (k + 1)) := by
  induction k generalizing v with
  | zero => exact ⟨hl 0 le_rfl, rfl⟩
  | succ k ih =>
    refine ⟨hl 0 (Nat.zero_le _), v 2, hr 0 (Nat.zero_lt_succ _), ?_⟩
    exact ih (fun j => v (j + 1)) (fun j hj => hl (j + 1) (Nat.succ_le_succ hj))
      (fun j hj => hr (j + 1) (Nat.succ_lt_succ hj))

/-- A point strictly inside the final leg of a legal itinerary is itself reached. -/
theorem ray_of_final_segment {n : ℕ} [NeZero n] {P : Room n} {c : Fin n → ℝ}
    (k : ℕ) (v : ℕ → Point) {z : Point}
    (hl : ∀ j ≤ k, Leg P.inside (v j) (v (j + 1)))
    (hr : ∀ j < k, Reflects P c (v j) (v (j + 1)) (v (j + 2)))
    (hz : z ∈ openSegment ℝ (v k) (v (k + 1))) : ∃ b, Ray P c k (v 0) b z := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let w (i : ℕ) := if i = k + 1 then AffineMap.lineMap (v k) (v (k + 1)) t else v i
  have hbefore (i : ℕ) (hi : i < k + 1) : w i = v i := if_neg hi.ne
  have hlast : w (k + 1) = AffineMap.lineMap (v k) (v (k + 1)) t := if_pos rfl
  have hlegs (j : ℕ) (hj : j ≤ k) : Leg P.inside (w j) (w (j + 1)) := by
    rw [hbefore j (by omega)]
    rcases eq_or_lt_of_le hj with rfl | hj'
    · rw [hlast]
      exact cut_leg (hl j le_rfl) ht
    · rw [hbefore (j + 1) (by omega)]
      exact hl j hj
  have hreflect (j : ℕ) (hj : j < k) : Reflects P c (w j) (w (j + 1)) (w (j + 2)) := by
    rw [hbefore j (by omega), hbefore (j + 1) (by omega)]
    by_cases h : j + 2 = k + 1
    · rw [h, hlast]
      simpa only [show k = j + 1 by omega, ← Nat.add_assoc] using reflects_cut (hr j hj) ht.1
    · rw [hbefore (j + 2) (by omega)]
      exact hr j hj
  refine ⟨w 1, ?_⟩
  simpa only [hbefore 0 (Nat.zero_lt_succ _), hlast] using ray_of_legs k w hlegs hreflect

/-- In a room with an empty visibility kernel, find a common source and indices.
The reflected task is to sweep the interior shadows by final legs ending at the
wall, and to reach shadowed open-edge points. No vertex targeting is required. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P : Room n,
    (¬ ∃ s ∈ P.inside, ∀ z ∈ closure P.inside, openSegment ℝ s z ⊆ P.inside) →
    ∀ ε : ℝ, 0 < ε → ∃ (c : Fin n → ℝ) (s : Point),
      (∀ i, 0 ≤ c i ∧ |c i - 1| < ε) ∧ s ∈ P.inside ∧
      (∀ z ∈ P.inside, ¬ openSegment ℝ s z ⊆ P.inside →
        ∃ (k : ℕ) (v : ℕ → Point), v 0 = s ∧ v (k + 1) ∈ frontier P.inside ∧
          (∀ j ≤ k, Leg P.inside (v j) (v (j + 1))) ∧
          (∀ j < k, Reflects P c (v j) (v (j + 1)) (v (j + 2))) ∧
          z ∈ openSegment ℝ (v k) (v (k + 1))) ∧
      (∀ (i : Fin n) (t : ℝ), t ∈ Ioo 0 1 →
        ¬ openSegment ℝ s (edge P.vertex i t) ⊆ P.inside →
        ∃ k b, Ray P c k s b (edge P.vertex i t))

/-- Vertex targeting for a source and indices that already illuminate the
interior and all open edges. Only the finitely many vertices are left. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (P : Room n) (c : Fin n → ℝ) (s : Point),
    (∀ i, 0 ≤ c i) → s ∈ P.inside →
    (∀ z ∈ P.inside, z = s ∨ ∃ k b, Ray P c k s b z) →
    (∀ (i : Fin n) (t : ℝ), t ∈ Ioo 0 1 → ∃ k b, Ray P c k s b (edge P.vertex i t)) →
    ∀ i : Fin n, ¬ openSegment ℝ s (P.vertex i) ⊆ P.inside →
      ∃ k b, Ray P c k s b (P.vertex i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_74817.main := by
  intro hsweep hvertex n _ hn P ε hε
  by_cases hkernel : ∃ s ∈ P.inside, ∀ z ∈ closure P.inside,
    openSegment ℝ s z ⊆ P.inside
  · obtain ⟨s, hs, hv⟩ := hkernel
    exact ⟨fun _ => 1, fun _ => ⟨by norm_num, by simpa using hε⟩,
      illuminable_of_visibility P _ hs hv⟩
  obtain ⟨c, s, hc, hs, hint, hedge⟩ := hsweep n hn P hkernel ε hε
  have hreach_inside (z : Point) (hz : z ∈ P.inside) : z = s ∨ ∃ k b, Ray P c k s b z := by
    by_cases h : z = s
    · exact Or.inl h
    by_cases hv : openSegment ℝ s z ⊆ P.inside
    · exact Or.inr ⟨0, z, ⟨⟨Ne.symm h, hv⟩, rfl⟩⟩
    obtain ⟨k, v, hzero, _, hl, hr, hseg⟩ := hint z hz hv
    obtain ⟨b, hb⟩ := ray_of_final_segment k v hl hr hseg
    exact Or.inr ⟨k, b, hzero ▸ hb⟩
  have hboundary (i : Fin n) {t : ℝ} (ht : t ∈ Ico 0 1) :
      edge P.vertex i t ∈ frontier P.inside := by
    rw [P.boundary]
    exact ⟨i, t, ht, rfl⟩
  have hne_boundary {z : Point} (hz : z ∈ frontier P.inside) : s ≠ z := by
    intro h
    have hnot : z ∉ P.inside := by
      simpa only [frontier, P.isOpen_inside.interior_eq] using hz.2
    exact hnot (h ▸ hs)
  have hreach_edge (i : Fin n) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      ∃ k b, Ray P c k s b (edge P.vertex i t) := by
    by_cases hv : openSegment ℝ s (edge P.vertex i t) ⊆ P.inside
    · exact ⟨0, edge P.vertex i t, ⟨⟨hne_boundary (hboundary i ⟨ht.1.le, ht.2⟩), hv⟩, rfl⟩⟩
    · exact hedge i t ht hv
  refine ⟨c, hc, s, hs, fun z hz => ?_⟩
  by_cases hz' : z ∈ P.inside
  · exact hreach_inside z hz'
  have hf : z ∈ frontier P.inside := by
    simpa only [frontier, P.isOpen_inside.interior_eq] using (show z ∈ closure P.inside \ P.inside from ⟨hz, hz'⟩)
  rw [P.boundary] at hf
  obtain ⟨i, t, ht, rfl⟩ := hf
  apply Or.inr
  rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
  · subst t
    have he : edge P.vertex i 0 = P.vertex i := AffineMap.lineMap_apply_zero _ _
    by_cases hv : openSegment ℝ s (P.vertex i) ⊆ P.inside
    · rw [he]
      exact ⟨0, P.vertex i, ⟨⟨by rw [← he]; exact hne_boundary (hboundary i ht), hv⟩, rfl⟩⟩
    · rw [he]
      exact hvertex n hn P c s (fun j => (hc j).1) hs hreach_inside hreach_edge i hv
  · exact hreach_edge i t ⟨ht₀, ht.2⟩

end OMA.R_mo_74817_R1
