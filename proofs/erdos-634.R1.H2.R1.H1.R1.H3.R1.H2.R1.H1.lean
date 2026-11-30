import OMAReductions.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Proof of `OMA.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1` (Beeson, `lemma:notallsupported`)

In any tiling of a triangle `T` by `p > 3` congruent triangles, no line segment `XY` can
contain an edge of every tile.

Proof outline (following Beeson, arXiv:1812.07014, Lemma `lemma:notallsupported`):
1. Place the line `XY` as the x-axis `fy = 0` in orthonormal coordinates `(fx, fy)`.
2. Every tile has a base `[a_i, b_i]` on `fy = 0` and lies strictly in `I+` (`fy w_i > 0`)
   or `I-` (`fy w_i < 0`). Disjoint interiors force the open bases `(a_i, b_i)` in `I+`
   (resp. `I-`) to be pairwise disjoint, and convexity of `T` forces their union to be a
   single contiguous interval `[xL, xR]` with no gaps (and identical endpoints for `I+`, `I-`
   when both are nonempty).
3. At any interior base junction `b_i = a_j = v` in `I+` (or `I-`), no other tile in `I+`
   contains `(v, 0)`, so `T_i ∪ T_j` covers a small upper half-disk around `(v, 0)` with
   disjoint interiors. This forces the inner rays of `T_i` and `T_j` at `(v, 0)` to coincide,
   so `cos θ_i + cos θ_j = 0`, hence `θ_i = θ_j = π/2` and both tiles have vertical inner legs.
4. No tile can have two right angles, so `|I+| ≤ 2` and `|I-| ≤ 2`. Since `p > 3`, we must have
   `|I+| = 2` and `|I-| = 2`, giving 4 distinct strict extreme points `(xL, 0)`, `(xR, 0)`,
   `(v+, h+)`, `(v-, -h-)` of `T`, contradicting that a triangle has only 3 vertices.
-/

namespace OMA.E634Leaf4

open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Tr := Affine.Triangle ℝ Plane

noncomputable def mkPt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  simp [mkPt, EuclideanSpace.equiv]

@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  simp [mkPt, EuclideanSpace.equiv]

theorem plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

theorem inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

theorem dist_sq_plane (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp

/-- Orthonormal frame with origin `X` and `e1` along `Y - X`. -/
structure Frame (X Y : Plane) (hXY : X ≠ Y) where
  d : ℝ
  hd : 0 < d
  e1 : Plane
  e2 : Plane
  he1_def : e1 = d⁻¹ • (Y - X)
  he1_sq : e1 0 ^ 2 + e1 1 ^ 2 = 1
  he2_0 : e2 0 = -(e1 1)
  he2_1 : e2 1 = e1 0

noncomputable def mkFrame {X Y : Plane} (hXY : X ≠ Y) : Frame X Y hXY :=
  let d := dist X Y
  have hd : 0 < d := dist_pos.mpr hXY
  let e1 : Plane := d⁻¹ • (Y - X)
  have hnorm : ‖e1‖ = 1 := by
    simp only [e1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd]
    rw [← dist_eq_norm, dist_comm]
    exact inv_mul_cancel₀ hd.ne'
  have he1_sq : e1 0 ^ 2 + e1 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, hnorm]; norm_num
  { d := d
    hd := hd
    e1 := e1
    e2 := mkPt (-(e1 1)) (e1 0)
    he1_def := rfl
    he1_sq := he1_sq
    he2_0 := mkPt_zero _ _
    he2_1 := mkPt_one _ _ }

namespace Frame
variable {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY)

noncomputable def fx (p : Plane) : ℝ := ⟪p - X, F.e1⟫
noncomputable def fy (p : Plane) : ℝ := ⟪p - X, F.e2⟫
noncomputable def pt (x y : ℝ) : Plane := X + x • F.e1 + y • F.e2

theorem he11 : ⟪F.e1, F.e1⟫ = 1 := by
  rw [inner_plane]; linarith [F.he1_sq]

theorem he22 : ⟪F.e2, F.e2⟫ = 1 := by
  rw [inner_plane, F.he2_0, F.he2_1]; linarith [F.he1_sq]

theorem he12 : ⟪F.e1, F.e2⟫ = 0 := by
  rw [inner_plane, F.he2_0, F.he2_1]; ring

theorem he21 : ⟪F.e2, F.e1⟫ = 0 := by
  rw [real_inner_comm]; exact F.he12

@[simp] theorem fx_pt (x y : ℝ) : F.fx (F.pt x y) = x := by
  unfold fx pt
  have hsub : X + x • F.e1 + y • F.e2 - X = x • F.e1 + y • F.e2 := by abel
  rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, F.he11, F.he21]
  simp

@[simp] theorem fy_pt (x y : ℝ) : F.fy (F.pt x y) = y := by
  unfold fy pt
  have hsub : X + x • F.e1 + y • F.e2 - X = x • F.e1 + y • F.e2 := by abel
  rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, F.he12, F.he22]
  simp

theorem pt_fx_fy (p : Plane) : F.pt (F.fx p) (F.fy p) = p := by
  apply plane_ext
  · simp only [pt, fx, fy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane,
      PiLp.sub_apply, F.he2_0, F.he2_1]
    have hsq := F.he1_sq
    linear_combination (p 0 - X 0) * hsq
  · simp only [pt, fx, fy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane,
      PiLp.sub_apply, F.he2_0, F.he2_1]
    have hsq := F.he1_sq
    linear_combination (p 1 - X 1) * hsq

theorem pt_inj {x1 y1 x2 y2 : ℝ} (h : F.pt x1 y1 = F.pt x2 y2) : x1 = x2 ∧ y1 = y2 :=
  ⟨by simpa using congrArg F.fx h, by simpa using congrArg F.fy h⟩

theorem fx_comb3 {c0 c1 c2 : ℝ} (hc : c0 + c1 + c2 = 1) (p0 p1 p2 : Plane) :
    F.fx (c0 • p0 + c1 • p1 + c2 • p2) = c0 * F.fx p0 + c1 * F.fx p1 + c2 * F.fx p2 := by
  unfold fx
  have hX : c0 • p0 + c1 • p1 + c2 • p2 - X =
      c0 • (p0 - X) + c1 • (p1 - X) + c2 • (p2 - X) := by
    apply plane_ext <;> simp <;> linear_combination X _ * hc
  rw [hX, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp

theorem fy_comb3 {c0 c1 c2 : ℝ} (hc : c0 + c1 + c2 = 1) (p0 p1 p2 : Plane) :
    F.fy (c0 • p0 + c1 • p1 + c2 • p2) = c0 * F.fy p0 + c1 * F.fy p1 + c2 * F.fy p2 := by
  unfold fy
  have hX : c0 • p0 + c1 • p1 + c2 • p2 - X =
      c0 • (p0 - X) + c1 • (p1 - X) + c2 • (p2 - X) := by
    apply plane_ext <;> simp <;> linear_combination X _ * hc
  rw [hX, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp

theorem fy_X : F.fy X = 0 := by simp [fy]

theorem fy_Y : F.fy Y = 0 := by
  unfold fy
  have hY : Y - X = F.d • F.e1 := by
    rw [F.he1_def, smul_smul, mul_inv_cancel₀ F.hd.ne', one_smul]
  rw [hY, inner_smul_left, F.he12]; simp

theorem fy_eq_zero_of_mem_segment {p : Plane} (hp : p ∈ segment ℝ X Y) : F.fy p = 0 := by
  rw [segment_eq_image] at hp
  obtain ⟨t, -, rfl⟩ := hp
  dsimp only
  have hcomb : (1 - t) • X + t • Y = (1 - t) • X + t • Y + (0 : ℝ) • X := by simp
  rw [hcomb, F.fy_comb3 (by ring), F.fy_X, F.fy_Y]
  ring

theorem inner_sub_eq (p q r : Plane) :
    ⟪p - q, r - q⟫ = (F.fx p - F.fx q) * (F.fx r - F.fx q) + (F.fy p - F.fy q) * (F.fy r - F.fy q) := by
  have hpq : p - q = (F.fx p - F.fx q) • F.e1 + (F.fy p - F.fy q) • F.e2 := by
    conv_lhs => rw [← F.pt_fx_fy p, ← F.pt_fx_fy q]
    simp only [pt, sub_smul]; abel
  have hrq : r - q = (F.fx r - F.fx q) • F.e1 + (F.fy r - F.fy q) • F.e2 := by
    conv_lhs => rw [← F.pt_fx_fy r, ← F.pt_fx_fy q]
    simp only [pt, sub_smul]; abel
  rw [hpq, hrq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    F.he11, F.he22, F.he12, F.he21]
  simp

theorem dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (F.fx p - F.fx q) ^ 2 + (F.fy p - F.fy q) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, F.inner_sub_eq]
  ring

theorem continuous_pt : Continuous (fun z : ℝ × ℝ => F.pt z.1 z.2) := by
  unfold pt
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

end Frame

/-! ## Simplex coordinates and congruence of angles -/

noncomputable def basisOf (s : Tr) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem basisOf_coe (s : Tr) : ⇑(basisOf s) = s.points := rfl

theorem closedInterior_eq_hull (s : Tr) : s.closedInterior = convexHull ℝ (Set.range s.points) := by
  simp

theorem mem_closedInterior_iff (s : Tr) (p : Plane) :
    p ∈ s.closedInterior ↔
      ∃ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) ∧ (∑ k, c k = 1) ∧ ∑ k, c k • s.points k = p := by
  rw [closedInterior_eq_hull]
  constructor
  · intro hp
    let S : Set Plane :=
      {q | ∃ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) ∧ (∑ k, c k = 1) ∧ ∑ k, c k • s.points k = q}
    have hsub : Set.range s.points ⊆ S := by
      rintro q ⟨k, rfl⟩
      refine ⟨fun j => if j = k then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num,
        by simp, by simp⟩
    have hconv : Convex ℝ S := by
      rintro x ⟨cx, hcx0, hcx1, hcx⟩ y ⟨cy, hcy0, hcy1, hcy⟩ a b ha hb hab
      refine ⟨fun k => a * cx k + b * cy k, fun k => by positivity [hcx0 k, hcy0 k], ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcx1, hcy1]; linarith
      · simp_rw [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hcx, hcy]
    exact convexHull_min hsub hconv hp
  · rintro ⟨c, hc0, hcsum, hceq⟩
    have hconv : Convex ℝ (convexHull ℝ (Set.range s.points)) := convex_convexHull ℝ _
    have hmem : ∀ k : Fin 3, s.points k ∈ convexHull ℝ (Set.range s.points) :=
      fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
    rw [← hceq, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hcsum
    by_cases h01 : c 0 + c 1 = 0
    · have hc00 : c 0 = 0 := by linarith [hc0 0, hc0 1]
      have hc10 : c 1 = 0 := by linarith [hc0 0, hc0 1]
      have hc21 : c 2 = 1 := by linarith
      rw [hc00, hc10, hc21, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      exact hmem 2
    · have h01pos : 0 < c 0 + c 1 := lt_of_le_of_ne (by linarith [hc0 0, hc0 1]) (Ne.symm h01)
      have hq : (c 0 / (c 0 + c 1)) • s.points 0 + (c 1 / (c 0 + c 1)) • s.points 1 ∈
          convexHull ℝ (Set.range s.points) :=
        hconv (hmem 0) (hmem 1) (div_nonneg (hc0 0) h01pos.le) (div_nonneg (hc0 1) h01pos.le)
          (by field_simp)
      have hcomb := hconv hq (hmem 2) h01pos.le (hc0 2) (by linarith)
      have heq : (c 0 + c 1) • ((c 0 / (c 0 + c 1)) • s.points 0 +
          (c 1 / (c 0 + c 1)) • s.points 1) + c 2 • s.points 2 =
          c 0 • s.points 0 + c 1 • s.points 1 + c 2 • s.points 2 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01, mul_div_cancel₀ _ h01]
      rwa [heq] at hcomb

theorem mem_interior_closedInterior_iff (s : Tr) (p : Plane) :
    p ∈ interior s.closedInterior ↔
      ∃ c : Fin 3 → ℝ, (∀ k, 0 < c k) ∧ (∑ k, c k = 1) ∧ ∑ k, c k • s.points k = p := by
  rw [closedInterior_eq_hull, ← basisOf_coe s, AffineBasis.interior_convexHull]
  constructor
  · intro h
    refine ⟨fun k => (basisOf s).coord k p, h, (basisOf s).sum_coord_apply_eq_one p, ?_⟩
    have hcomb := (basisOf s).affineCombination_coord_eq_self p
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ((basisOf s).sum_coord_apply_eq_one p)] at hcomb
    simpa [basisOf_coe] using hcomb
  · rintro ⟨c, hc0, hcsum, hceq⟩ k
    have hcomb : Finset.univ.affineCombination ℝ (basisOf s) c = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hcsum]
      simpa [basisOf_coe] using hceq
    rw [← hcomb, AffineBasis.coord_apply_combination_of_mem _ (Finset.mem_univ k) hcsum]
    exact hc0 k

theorem mem_closedInterior_of_three (s : Tr) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {ci cj cl : ℝ} (hci : 0 ≤ ci) (hcj : 0 ≤ cj) (hcl : 0 ≤ cl) (hsum : ci + cj + cl = 1) :
    ci • s.points i + cj • s.points j + cl • s.points l ∈ s.closedInterior := by
  rw [mem_closedInterior_iff]
  let c : Fin 3 → ℝ := fun k => if k = i then ci else if k = j then cj else cl
  have hall : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by
    intro k; fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;> simp_all
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k; dsimp only [c]; split_ifs <;> assumption
  · have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
      ext k; simp [hall k]
    rw [h3, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton]
    simp [c, hij.symm, hil.symm, hjl.symm]; linarith
  · have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
      ext k; simp [hall k]
    rw [h3, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton]
    simp [c, hij.symm, hil.symm, hjl.symm]; abel

theorem mem_interior_of_three (s : Tr) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {ci cj cl : ℝ} (hci : 0 < ci) (hcj : 0 < cj) (hcl : 0 < cl) (hsum : ci + cj + cl = 1) :
    ci • s.points i + cj • s.points j + cl • s.points l ∈ interior s.closedInterior := by
  rw [mem_interior_closedInterior_iff]
  let c : Fin 3 → ℝ := fun k => if k = i then ci else if k = j then cj else cl
  have hall : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by
    intro k; fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;> simp_all
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k; dsimp only [c]; split_ifs <;> assumption
  · have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
      ext k; simp [hall k]
    rw [h3, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton]
    simp [c, hij.symm, hil.symm, hjl.symm]; linarith
  · have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
      ext k; simp [hall k]
    rw [h3, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton]
    simp [c, hij.symm, hil.symm, hjl.symm]; abel

theorem exists_three_of_mem_closedInterior (s : Tr) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {p : Plane} (hp : p ∈ s.closedInterior) :
    ∃ ci cj cl : ℝ, 0 ≤ ci ∧ 0 ≤ cj ∧ 0 ≤ cl ∧ ci + cj + cl = 1 ∧
      ci • s.points i + cj • s.points j + cl • s.points l = p := by
  rw [mem_closedInterior_iff] at hp
  obtain ⟨c, hc0, hcsum, hceq⟩ := hp
  have hall : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by
    intro k; fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;> simp_all
  have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    ext k; simp [hall k]
  rw [h3, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]), Finset.sum_singleton] at hcsum hceq
  exact ⟨c i, c j, c l, hc0 i, hc0 j, hc0 l, by linarith, by rw [← hceq]; abel⟩

theorem cos_angle_eq_law_cos (A B C : Plane) :
    Real.cos (EuclideanGeometry.angle A B C) =
      (dist A B ^ 2 + dist C B ^ 2 - dist A C ^ 2) / (2 * dist A B * dist C B) := by
  by_cases hAB : A = B
  · subst hAB; simp [EuclideanGeometry.angle]
  by_cases hCB : C = B
  · subst hCB; simp [EuclideanGeometry.angle]
  have h1 : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  have h2 : dist C B ≠ 0 := dist_ne_zero.mpr hCB
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hlaw : dist A C ^ 2 = dist A B ^ 2 + dist C B ^ 2 - 2 * ⟪A -ᵥ B, C -ᵥ B⟫ := by
    have hAC : A -ᵥ C = (A -ᵥ B) - (C -ᵥ B) := by simp [vsub_eq_sub]
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, dist_eq_norm_vsub, hAC, norm_sub_sq_real]
    ring
  rw [hlaw, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub]
  field_simp
  ring

theorem cos_angle_congruent (f : Plane ≃ᵢ Plane) (A B C : Plane) :
    Real.cos (EuclideanGeometry.angle (f A) (f B) (f C)) =
      Real.cos (EuclideanGeometry.angle A B C) := by
  rw [cos_angle_eq_law_cos, cos_angle_eq_law_cos, f.dist_eq, f.dist_eq, f.dist_eq]

theorem tri_angle_pos (M : Tr) (k : Fin 3) :
    0 < EuclideanGeometry.angle (M.points (k + 1)) (M.points k) (M.points (k + 2)) := by
  have hge := EuclideanGeometry.angle_nonneg (M.points (k + 1)) (M.points k) (M.points (k + 2))
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hsb := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
    obtain ⟨-, r, hr, hvec⟩ := hsb
    have hcomb : (r - 1) • M.points k + (-r) • M.points (k + 1) + (1 : ℝ) • M.points (k + 2) = 0 := by
      simp only [vsub_eq_sub] at hvec
      have h1 : M.points (k + 2) - M.points k = r • (M.points (k + 1) - M.points k) := hvec
      rw [smul_sub] at h1
      rw [sub_smul, neg_smul, one_smul]
      linear_combination (norm := module) h1
    let w : Fin 3 → ℝ := fun i =>
      if i = k then r - 1 else if i = k + 1 then -r else 1
    have h1 : k ≠ k + 1 := by fin_cases k <;> decide
    have h2 : k ≠ k + 2 := by fin_cases k <;> decide
    have h3 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    have hall : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by
      intro i; fin_cases k <;> fin_cases i <;> simp
    have hu3 : (Finset.univ : Finset (Fin 3)) = {k, k + 1, k + 2} := by
      ext i; simp [hall i]
    have hwsum : ∑ i : Fin 3, w i = 0 := by
      rw [hu3, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
      simp [w, h1.symm, h2.symm, h3.symm]
    have hwpts : ∑ i : Fin 3, w i • M.points i = 0 := by
      rw [hu3, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
      simp only [w, ite_true, if_neg h1.symm, if_neg h2.symm, if_neg h3.symm]
      rw [← add_assoc]; exact hcomb
    have hzero := affineIndependent_iff.mp M.independent Finset.univ w hwsum hwpts (k + 2) (Finset.mem_univ _)
    simp [w, h2.symm, h3.symm] at hzero
  · exact hpos

theorem tri_angle_sum (M : Tr) :
    EuclideanGeometry.angle (M.points 1) (M.points 0) (M.points 2) +
    EuclideanGeometry.angle (M.points 2) (M.points 1) (M.points 0) +
    EuclideanGeometry.angle (M.points 0) (M.points 2) (M.points 1) = Real.pi := by
  have h10 : M.points 1 ≠ M.points 0 := fun h => by
    have := M.independent.injective h; exact absurd this (by decide)
  have key := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (V := Plane)
    (p₁ := M.points 0) (p₂ := M.points 1) (M.points 2) h10
  rw [EuclideanGeometry.angle_comm (V := Plane) (M.points 1) (M.points 0) (M.points 2),
      EuclideanGeometry.angle_comm (V := Plane) (M.points 2) (M.points 1) (M.points 0),
      EuclideanGeometry.angle_comm (V := Plane) (M.points 0) (M.points 2) (M.points 1)]
  linarith [key]

theorem tri_cos_sum_zero_eq_zero (M : Tr) {k1 k2 : Fin 3}
    (h : Real.cos (EuclideanGeometry.angle (M.points (k1 + 1)) (M.points k1) (M.points (k1 + 2))) +
         Real.cos (EuclideanGeometry.angle (M.points (k2 + 1)) (M.points k2) (M.points (k2 + 2))) = 0) :
    Real.cos (EuclideanGeometry.angle (M.points (k1 + 1)) (M.points k1) (M.points (k1 + 2))) = 0 ∧
    k1 = k2 := by
  set θ : Fin 3 → ℝ := fun k =>
    EuclideanGeometry.angle (M.points (k + 1)) (M.points k) (M.points (k + 2))
  have hpos : ∀ k, 0 < θ k := fun k => tri_angle_pos M k
  have hle : ∀ k, θ k ≤ Real.pi := fun k => EuclideanGeometry.angle_le_pi _ _ _
  have hsum : θ 0 + θ 1 + θ 2 = Real.pi := tri_angle_sum M
  have hcos : Real.cos (θ k1) = Real.cos (Real.pi - θ k2) := by
    rw [Real.cos_pi_sub]; linarith
  have heq : θ k1 = Real.pi - θ k2 :=
    Real.injOn_cos ⟨(hpos k1).le, hle k1⟩ ⟨by linarith [hle k2], by linarith [hpos k2]⟩ hcos
  have hk : k1 = k2 := by
    by_contra hne
    fin_cases k1 <;> fin_cases k2 <;> simp_all <;> linarith [hpos 0, hpos 1, hpos 2]
  subst hk
  have hpi2 : θ k1 = Real.pi / 2 := by linarith
  exact ⟨by change Real.cos (θ k1) = 0; rw [hpi2, Real.cos_pi_div_two], rfl⟩

theorem tri_not_two_right (M : Tr) {k1 k2 : Fin 3} (hne : k1 ≠ k2)
    (h1 : Real.cos (EuclideanGeometry.angle (M.points (k1 + 1)) (M.points k1) (M.points (k1 + 2))) = 0)
    (h2 : Real.cos (EuclideanGeometry.angle (M.points (k2 + 1)) (M.points k2) (M.points (k2 + 2))) = 0) :
    False := by
  have := (tri_cos_sum_zero_eq_zero M (k1 := k1) (k2 := k2) (by linarith)).2
  exact hne this

theorem cos_angle_of_perm (M s : Tr) (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3))
    (hf : ∀ k, f (s.points k) = M.points (σ k))
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Real.cos (EuclideanGeometry.angle (s.points j) (s.points i) (s.points l)) =
      Real.cos (EuclideanGeometry.angle (M.points (σ i + 1)) (M.points (σ i)) (M.points (σ i + 2))) := by
  rw [← cos_angle_congruent f, hf j, hf i, hf l]
  have h1 : σ j ≠ σ i := fun e => hij (σ.injective e).symm
  have h2 : σ l ≠ σ i := fun e => hil (σ.injective e).symm
  have h3 : σ j ≠ σ l := fun e => hjl (σ.injective e)
  have hcases : (σ j = σ i + 1 ∧ σ l = σ i + 2) ∨ (σ j = σ i + 2 ∧ σ l = σ i + 1) := by
    generalize σ i = a at h1 h2; generalize σ j = b at h1 h3; generalize σ l = c at h2 h3
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, EuclideanGeometry.angle_comm]

/-! ## Strict extreme points of a triangle -/

theorem strict_max_mem_vertices (T : Tr) (L : Plane → ℝ)
    (hL : ∀ {c0 c1 c2 : ℝ}, c0 + c1 + c2 = 1 → ∀ p0 p1 p2,
      L (c0 • p0 + c1 • p1 + c2 • p2) = c0 * L p0 + c1 * L p1 + c2 * L p2)
    {q : Plane} (hq : q ∈ T.closedInterior) (hmax : ∀ z ∈ T.closedInterior, z ≠ q → L z < L q) :
    q ∈ ({T.points 0, T.points 1, T.points 2} : Finset Plane) := by
  obtain ⟨c0, c1, c2, h0, h1, h2, hsum, hcomb⟩ :=
    exists_three_of_mem_closedInterior T (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hq
  have hp : ∀ k : Fin 3, T.points k ∈ T.closedInterior := fun k => by
    rw [mem_closedInterior_iff]
    refine ⟨fun j => if j = k then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num,
      by simp, by simp⟩
  have hle : ∀ k : Fin 3, L (T.points k) ≤ L q := fun k => by
    by_cases he : T.points k = q
    · rw [he]
    · exact (hmax _ (hp k) he).le
  have hLq : L q = c0 * L (T.points 0) + c1 * L (T.points 1) + c2 * L (T.points 2) := by
    rw [← hcomb, hL hsum]
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have hlt0 : L (T.points 0) < L q := hmax _ (hp 0) (Ne.symm hnot.1)
  have hlt1 : L (T.points 1) < L q := hmax _ (hp 1) (Ne.symm hnot.2.1)
  have hlt2 : L (T.points 2) < L q := hmax _ (hp 2) (Ne.symm hnot.2.2)
  have hstrict : c0 * L (T.points 0) + c1 * L (T.points 1) + c2 * L (T.points 2) <
      (c0 + c1 + c2) * L q := by
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · have h2' : 0 < c2 := by linarith
        nlinarith
      · nlinarith
    · nlinarith
  rw [hsum, one_mul] at hstrict
  linarith

/-! ## Supported tile representation in frame coordinates -/

structure TileData {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY) (s : Tr) where
  iL : Fin 3
  iR : Fin 3
  iW : Fin 3
  hLR : iL ≠ iR
  hLW : iL ≠ iW
  hRW : iR ≠ iW
  a : ℝ
  b : ℝ
  wx : ℝ
  wy : ℝ
  hab : a < b
  hwy : wy ≠ 0
  hpL : s.points iL = F.pt a 0
  hpR : s.points iR = F.pt b 0
  hpW : s.points iW = F.pt wx wy

noncomputable def mkTileData {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY) (s : Tr)
    (k : Fin 3) (hsub : segment ℝ (s.points k) (s.points (k + 1)) ⊆ segment ℝ X Y) :
    TileData F s := by
  have hk1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k ≠ k + 2 := by fin_cases k <;> decide
  have hk12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hfy0 : F.fy (s.points k) = 0 := F.fy_eq_zero_of_mem_segment (hsub (left_mem_segment ℝ _ _))
  have hfy1 : F.fy (s.points (k + 1)) = 0 := F.fy_eq_zero_of_mem_segment (hsub (right_mem_segment ℝ _ _))
  have hfxne : F.fx (s.points k) ≠ F.fx (s.points (k + 1)) := by
    intro hfx
    have hpt : s.points k = s.points (k + 1) := by
      rw [← F.pt_fx_fy (s.points k), ← F.pt_fx_fy (s.points (k + 1)), hfx, hfy0, hfy1]
    exact hk1 (s.independent.injective hpt)
  have hfy2 : F.fy (s.points (k + 2)) ≠ 0 := by
    intro h0
    set x0 := F.fx (s.points k)
    set x1 := F.fx (s.points (k + 1))
    set x2 := F.fx (s.points (k + 2))
    set t := (x2 - x0) / (x1 - x0)
    have hdx : x1 - x0 ≠ 0 := sub_ne_zero.mpr hfxne.symm
    have hpt2 : (1 - t) • s.points k + t • s.points (k + 1) = s.points (k + 2) := by
      have hcomb : (1 - t) • s.points k + t • s.points (k + 1) =
          (1 - t) • s.points k + t • s.points (k + 1) + (0 : ℝ) • s.points k := by simp
      rw [← F.pt_fx_fy ((1 - t) • s.points k + t • s.points (k + 1)), ← F.pt_fx_fy (s.points (k + 2))]
      congr 1
      · rw [hcomb, F.fx_comb3 (by ring)]
        change (1 - t) * x0 + t * x1 + 0 * x0 = x2
        simp only [t]; field_simp [hdx]; ring
      · rw [hcomb, F.fy_comb3 (by ring), hfy0, hfy1, h0]; ring
    let w : Fin 3 → ℝ := fun i => if i = k then 1 - t else if i = k + 1 then t else -1
    have hall : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by
      intro i; fin_cases k <;> fin_cases i <;> simp
    have hu3 : (Finset.univ : Finset (Fin 3)) = {k, k + 1, k + 2} := by
      ext i; simp [hall i]
    have hwsum : ∑ i : Fin 3, w i = 0 := by
      rw [hu3, Finset.sum_insert (by simp [hk1, hk2]), Finset.sum_insert (by simp [hk12]), Finset.sum_singleton]
      simp [w, hk1.symm, hk2.symm, hk12.symm]; ring
    have hwpts : ∑ i : Fin 3, w i • s.points i = 0 := by
      rw [hu3, Finset.sum_insert (by simp [hk1, hk2]), Finset.sum_insert (by simp [hk12]), Finset.sum_singleton]
      simp only [w, ite_true, if_neg hk1.symm, if_neg hk2.symm, if_neg hk12.symm, neg_smul, one_smul]
      rw [← add_assoc, hpt2]; abel
    have hzero := affineIndependent_iff.mp s.independent Finset.univ w hwsum hwpts (k + 2) (Finset.mem_univ _)
    simp [w, hk2.symm, hk12.symm] at hzero
  by_cases hlt : F.fx (s.points k) < F.fx (s.points (k + 1))
  · exact
      { iL := k, iR := k + 1, iW := k + 2
        hLR := hk1, hLW := hk2, hRW := hk12
        a := F.fx (s.points k), b := F.fx (s.points (k + 1))
        wx := F.fx (s.points (k + 2)), wy := F.fy (s.points (k + 2))
        hab := hlt, hwy := hfy2
        hpL := by rw [← hfy0, F.pt_fx_fy]
        hpR := by rw [← hfy1, F.pt_fx_fy]
        hpW := (F.pt_fx_fy _).symm }
  · have hgt : F.fx (s.points (k + 1)) < F.fx (s.points k) :=
      lt_of_le_of_ne (not_lt.mp hlt) hfxne.symm
    exact
      { iL := k + 1, iR := k, iW := k + 2
        hLR := hk1.symm, hLW := hk12, hRW := hk2
        a := F.fx (s.points (k + 1)), b := F.fx (s.points k)
        wx := F.fx (s.points (k + 2)), wy := F.fy (s.points (k + 2))
        hab := hgt, hwy := hfy2
        hpL := by rw [← hfy1, F.pt_fx_fy]
        hpR := by rw [← hfy0, F.pt_fx_fy]
        hpW := (F.pt_fx_fy _).symm }

namespace TileData
variable {X Y : Plane} {hXY : X ≠ Y} {F : Frame X Y hXY} {s : Tr} (td : TileData F s)

theorem mem_closed_of_coords {x y : ℝ}
    (hW : 0 ≤ y / td.wy)
    (hL : 0 ≤ ((td.b - x) - (y / td.wy) * (td.b - td.wx)) / (td.b - td.a))
    (hR : 0 ≤ ((x - td.a) - (y / td.wy) * (td.wx - td.a)) / (td.b - td.a)) :
    F.pt x y ∈ s.closedInterior := by
  have hba : td.b - td.a ≠ 0 := sub_ne_zero.mpr td.hab.ne'
  set cW := y / td.wy
  set cL := ((td.b - x) - cW * (td.b - td.wx)) / (td.b - td.a)
  set cR := ((x - td.a) - cW * (td.wx - td.a)) / (td.b - td.a)
  have hsum : cL + cR + cW = 1 := by simp only [cL, cR]; field_simp; ring
  have hpt : cL • s.points td.iL + cR • s.points td.iR + cW • s.points td.iW = F.pt x y := by
    rw [← F.pt_fx_fy (cL • s.points td.iL + cR • s.points td.iR + cW • s.points td.iW)]
    congr 1
    · rw [F.fx_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fx_pt, F.fx_pt, F.fx_pt]
      simp only [cL, cR]; field_simp; ring
    · rw [F.fy_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fy_pt, F.fy_pt, F.fy_pt]
      simp only [cW]; field_simp [td.hwy]; ring
  rw [← hpt]
  exact mem_closedInterior_of_three s td.hLR td.hLW td.hRW hL hR hW hsum

theorem mem_interior_of_coords {x y : ℝ}
    (hW : 0 < y / td.wy)
    (hL : 0 < ((td.b - x) - (y / td.wy) * (td.b - td.wx)) / (td.b - td.a))
    (hR : 0 < ((x - td.a) - (y / td.wy) * (td.wx - td.a)) / (td.b - td.a)) :
    F.pt x y ∈ interior s.closedInterior := by
  have hba : td.b - td.a ≠ 0 := sub_ne_zero.mpr td.hab.ne'
  set cW := y / td.wy
  set cL := ((td.b - x) - cW * (td.b - td.wx)) / (td.b - td.a)
  set cR := ((x - td.a) - cW * (td.wx - td.a)) / (td.b - td.a)
  have hsum : cL + cR + cW = 1 := by simp only [cL, cR]; field_simp; ring
  have hpt : cL • s.points td.iL + cR • s.points td.iR + cW • s.points td.iW = F.pt x y := by
    rw [← F.pt_fx_fy (cL • s.points td.iL + cR • s.points td.iR + cW • s.points td.iW)]
    congr 1
    · rw [F.fx_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fx_pt, F.fx_pt, F.fx_pt]
      simp only [cL, cR]; field_simp; ring
    · rw [F.fy_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fy_pt, F.fy_pt, F.fy_pt]
      simp only [cW]; field_simp [td.hwy]; ring
  rw [← hpt]
  exact mem_interior_of_three s td.hLR td.hLW td.hRW hL hR hW hsum

theorem coords_of_mem {p : Plane} (hp : p ∈ s.closedInterior) :
    ∃ cL cR cW : ℝ, 0 ≤ cL ∧ 0 ≤ cR ∧ 0 ≤ cW ∧ cL + cR + cW = 1 ∧
      F.fx p = cL * td.a + cR * td.b + cW * td.wx ∧ F.fy p = cW * td.wy := by
  obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hcomb⟩ :=
    exists_three_of_mem_closedInterior s td.hLR td.hLW td.hRW hp
  refine ⟨cL, cR, cW, hL, hR, hW, hsum, ?_, ?_⟩
  · rw [← hcomb, F.fx_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fx_pt, F.fx_pt, F.fx_pt]
  · rw [← hcomb, F.fy_comb3 hsum, td.hpL, td.hpR, td.hpW, F.fy_pt, F.fy_pt, F.fy_pt]; ring

theorem fy_nonneg_of_pos (hpos : 0 < td.wy) {p : Plane} (hp : p ∈ s.closedInterior) :
    0 ≤ F.fy p := by
  obtain ⟨-, -, cW, -, -, hW, -, -, hfy⟩ := td.coords_of_mem hp
  rw [hfy]; positivity

theorem fy_nonpos_of_neg (hneg : td.wy < 0) {p : Plane} (hp : p ∈ s.closedInterior) :
    F.fy p ≤ 0 := by
  obtain ⟨-, -, cW, -, -, hW, -, -, hfy⟩ := td.coords_of_mem hp
  rw [hfy]; nlinarith

theorem mem_base_of_fy_zero {p : Plane} (hp : p ∈ s.closedInterior) (hy : F.fy p = 0) :
    td.a ≤ F.fx p ∧ F.fx p ≤ td.b := by
  obtain ⟨cL, cR, cW, hL, hR, -, hsum, hfx, hfy⟩ := td.coords_of_mem hp
  have hcW : cW = 0 := (mul_eq_zero.mp (hfy.symm.trans hy)).resolve_right td.hwy
  rw [hcW] at hsum hfx
  have hsum' : cL + cR = 1 := by linarith
  have hfx' : F.fx p = cL * td.a + cR * td.b := by linarith
  have hba := td.hab.le
  constructor
  · have h1 : F.fx p - td.a = cR * (td.b - td.a) := by linear_combination hfx' + td.a * hsum'
    linarith [mul_nonneg hR (sub_nonneg.mpr hba)]
  · have h2 : td.b - F.fx p = cL * (td.b - td.a) := by linear_combination -hfx' - td.b * hsum'
    linarith [mul_nonneg hL (sub_nonneg.mpr hba)]

theorem slope_le_of_pos (hpos : 0 < td.wy) {x y : ℝ} (hy : 0 < y)
    (hp : F.pt x y ∈ s.closedInterior) :
    (x - td.b) / y ≤ (td.wx - td.b) / td.wy := by
  obtain ⟨cL, cR, cW, hL, -, hW, hsum, hfx, hfy⟩ := td.coords_of_mem hp
  rw [F.fx_pt] at hfx; rw [F.fy_pt] at hfy
  have hcW : cW = y / td.wy := by rw [eq_div_iff hpos.ne']; linarith
  have h1 : x - td.b = cL * (td.a - td.b) + cW * (td.wx - td.b) := by
    have : cR = 1 - cL - cW := by linarith
    rw [hfx, this]; ring
  have h2 : x - td.b ≤ cW * (td.wx - td.b) := by nlinarith [td.hab]
  rw [hcW] at h2
  rw [div_le_div_iff₀ hy hpos]
  have h3 : (x - td.b) * td.wy ≤ y * (td.wx - td.b) := by
    have := mul_le_mul_of_nonneg_right h2 hpos.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

theorem slope_ge_of_pos (hpos : 0 < td.wy) {x y : ℝ} (hy : 0 < y)
    (hp : F.pt x y ∈ s.closedInterior) :
    (td.wx - td.a) / td.wy ≤ (x - td.a) / y := by
  obtain ⟨cL, cR, cW, -, hR, hW, hsum, hfx, hfy⟩ := td.coords_of_mem hp
  rw [F.fx_pt] at hfx; rw [F.fy_pt] at hfy
  have hcW : cW = y / td.wy := by rw [eq_div_iff hpos.ne']; linarith
  have h1 : x - td.a = cR * (td.b - td.a) + cW * (td.wx - td.a) := by
    have : cL = 1 - cR - cW := by linarith
    rw [hfx, this]; ring
  have h2 : cW * (td.wx - td.a) ≤ x - td.a := by nlinarith [td.hab]
  rw [hcW] at h2
  rw [div_le_div_iff₀ hpos hy]
  have h3 : y * (td.wx - td.a) ≤ (x - td.a) * td.wy := by
    have := mul_le_mul_of_nonneg_right h2 hpos.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

theorem cos_angle_R (hpos : 0 < td.wy) :
    Real.cos (EuclideanGeometry.angle (s.points td.iL) (s.points td.iR) (s.points td.iW)) =
      -((td.wx - td.b) / td.wy) / Real.sqrt (((td.wx - td.b) / td.wy) ^ 2 + 1) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hba : 0 < td.b - td.a := sub_pos.mpr td.hab
  have hinn : ⟪s.points td.iL -ᵥ s.points td.iR, s.points td.iW -ᵥ s.points td.iR⟫ =
      -(td.b - td.a) * (td.wx - td.b) := by
    simp only [vsub_eq_sub, F.inner_sub_eq, td.hpL, td.hpR, td.hpW, F.fx_pt, F.fy_pt]
    ring
  have hn1 : ‖s.points td.iL -ᵥ s.points td.iR‖ = td.b - td.a := by
    rw [← dist_eq_norm_vsub]
    have hsq : dist (s.points td.iL) (s.points td.iR) ^ 2 = (td.b - td.a) ^ 2 := by
      rw [F.dist_sq_eq, td.hpL, td.hpR, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt]; ring
    nlinarith [dist_nonneg (x := s.points td.iL) (y := s.points td.iR)]
  have hn2 : ‖s.points td.iW -ᵥ s.points td.iR‖ =
      td.wy * Real.sqrt (((td.wx - td.b) / td.wy) ^ 2 + 1) := by
    rw [← dist_eq_norm_vsub]
    have hsq : dist (s.points td.iW) (s.points td.iR) ^ 2 =
        (td.wy * Real.sqrt (((td.wx - td.b) / td.wy) ^ 2 + 1)) ^ 2 := by
      rw [F.dist_sq_eq, td.hpW, td.hpR, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt, mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hpos.ne']; ring
    have hrhs : 0 ≤ td.wy * Real.sqrt (((td.wx - td.b) / td.wy) ^ 2 + 1) := by positivity
    nlinarith [dist_nonneg (x := s.points td.iW) (y := s.points td.iR)]
  rw [hinn, hn1, hn2]
  have hsqp : Real.sqrt (((td.wx - td.b) / td.wy) ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hba.ne', hpos.ne', hsqp]

theorem cos_angle_L (hpos : 0 < td.wy) :
    Real.cos (EuclideanGeometry.angle (s.points td.iR) (s.points td.iL) (s.points td.iW)) =
      ((td.wx - td.a) / td.wy) / Real.sqrt (((td.wx - td.a) / td.wy) ^ 2 + 1) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hba : 0 < td.b - td.a := sub_pos.mpr td.hab
  have hinn : ⟪s.points td.iR -ᵥ s.points td.iL, s.points td.iW -ᵥ s.points td.iL⟫ =
      (td.b - td.a) * (td.wx - td.a) := by
    simp only [vsub_eq_sub, F.inner_sub_eq, td.hpL, td.hpR, td.hpW, F.fx_pt, F.fy_pt]
    ring
  have hn1 : ‖s.points td.iR -ᵥ s.points td.iL‖ = td.b - td.a := by
    rw [← dist_eq_norm_vsub]
    have hsq : dist (s.points td.iR) (s.points td.iL) ^ 2 = (td.b - td.a) ^ 2 := by
      rw [F.dist_sq_eq, td.hpL, td.hpR, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt]; ring
    nlinarith [dist_nonneg (x := s.points td.iR) (y := s.points td.iL)]
  have hn2 : ‖s.points td.iW -ᵥ s.points td.iL‖ =
      td.wy * Real.sqrt (((td.wx - td.a) / td.wy) ^ 2 + 1) := by
    rw [← dist_eq_norm_vsub]
    have hsq : dist (s.points td.iW) (s.points td.iL) ^ 2 =
        (td.wy * Real.sqrt (((td.wx - td.a) / td.wy) ^ 2 + 1)) ^ 2 := by
      rw [F.dist_sq_eq, td.hpW, td.hpL, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt, mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hpos.ne']; ring
    have hrhs : 0 ≤ td.wy * Real.sqrt (((td.wx - td.a) / td.wy) ^ 2 + 1) := by positivity
    nlinarith [dist_nonneg (x := s.points td.iW) (y := s.points td.iL)]
  rw [hinn, hn1, hn2]
  have hsqp : Real.sqrt (((td.wx - td.a) / td.wy) ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hba.ne', hpos.ne', hsqp]

end TileData

/-! ## Flipping the vertical axis (symmetry between upper and lower halves) -/

noncomputable def Frame.flip {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY) :
    Frame Y X hXY.symm where
  d := F.d
  hd := F.hd
  e1 := -F.e1
  e2 := -F.e2
  he1_def := by rw [F.he1_def, ← smul_neg, neg_sub]
  he1_sq := by simp [F.he1_sq]
  he2_0 := by simp [F.he2_0]
  he2_1 := by simp [F.he2_1]

theorem Frame.fy_flip {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY) (p : Plane) :
    F.flip.fy p = -F.fy p := by
  unfold Frame.fy Frame.flip
  have hY : Y - X = F.d • F.e1 := by
    rw [F.he1_def, smul_smul, mul_inv_cancel₀ F.hd.ne', one_smul]
  have hsub : p - Y = (p - X) - F.d • F.e1 := by rw [← hY]; abel
  rw [hsub, inner_neg_right, inner_sub_left, inner_smul_left, F.he12]
  simp

theorem Frame.fx_flip {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY) (p : Plane) :
    F.flip.fx p = F.d - F.fx p := by
  unfold Frame.fx Frame.flip
  have hY : Y - X = F.d • F.e1 := by
    rw [F.he1_def, smul_smul, mul_inv_cancel₀ F.hd.ne', one_smul]
  have hsub : p - Y = (p - X) - F.d • F.e1 := by rw [← hY]; abel
  rw [hsub, inner_neg_right, inner_sub_left, inner_smul_left, F.he11]
  simp

/-! ## Core half-plane analysis (applied to `F` for `I+` and `F.flip` for `I-`) -/

section HalfPlane
variable {p : ℕ} {T M : Tr} {Ts : Fin p → Tr}
  (hc : ∀ i, ∃ (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)), ∀ k, f ((Ts i).points k) = M.points (σ k))
  (hd : Pairwise (fun i j => Disjoint (interior (Ts i).closedInterior) (interior (Ts j).closedInterior)))
  (hu : ⋃ i, (Ts i).closedInterior = T.closedInterior)
  {X Y : Plane} {hXY : X ≠ Y} (F : Frame X Y hXY)
  (td : ∀ i : Fin p, TileData F (Ts i))

include hd in
theorem open_base_disjoint {i j : Fin p} (hij : i ≠ j)
    (hi : 0 < (td i).wy) (hj : 0 < (td j).wy)
    {x : ℝ} (hxi1 : (td i).a < x) (hxi2 : x < (td i).b)
    (hxj1 : (td j).a < x) (hxj2 : x < (td j).b) : False := by
  have hba_i : 0 < (td i).b - (td i).a := sub_pos.mpr (td i).hab
  have hba_j : 0 < (td j).b - (td j).a := sub_pos.mpr (td j).hab
  set δ := min (min ((td i).b - x) (x - (td i).a)) (min ((td j).b - x) (x - (td j).a))
  have hδ : 0 < δ := by positivity
  set B := max (max (|(td i).b - (td i).wx| / (td i).wy) (|(td i).wx - (td i).a| / (td i).wy))
               (max (|(td j).b - (td j).wx| / (td j).wy) (|(td j).wx - (td j).a| / (td j).wy)) + 1
  have hB : 0 < B := by positivity
  set y := δ / (2 * B)
  have hy : 0 < y := by positivity
  have h1 : y / (td i).wy * ((td i).b - (td i).wx) < (td i).b - x := by
    have hle : (td i).b - (td i).wx ≤ |(td i).b - (td i).wx| := le_abs_self _
    have hle2 : |(td i).b - (td i).wx| / (td i).wy ≤ B := by
      have : |(td i).b - (td i).wx| / (td i).wy ≤
          max (max (|(td i).b - (td i).wx| / (td i).wy) (|(td i).wx - (td i).a| / (td i).wy))
              (max (|(td j).b - (td j).wx| / (td j).wy) (|(td j).wx - (td j).a| / (td j).wy)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hle3 : δ ≤ (td i).b - x := le_trans (min_le_left _ _) (min_le_left _ _)
    calc y / (td i).wy * ((td i).b - (td i).wx)
        ≤ y * (|(td i).b - (td i).wx| / (td i).wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy.le) hi.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy.le
      _ = δ / 2 := by simp only [y]; field_simp [hB.ne']
      _ < δ := by linarith
      _ ≤ (td i).b - x := hle3
  have h2 : y / (td i).wy * ((td i).wx - (td i).a) < x - (td i).a := by
    have hle : (td i).wx - (td i).a ≤ |(td i).wx - (td i).a| := le_abs_self _
    have hle2 : |(td i).wx - (td i).a| / (td i).wy ≤ B := by
      have : |(td i).wx - (td i).a| / (td i).wy ≤
          max (max (|(td i).b - (td i).wx| / (td i).wy) (|(td i).wx - (td i).a| / (td i).wy))
              (max (|(td j).b - (td j).wx| / (td j).wy) (|(td j).wx - (td j).a| / (td j).wy)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hle3 : δ ≤ x - (td i).a := le_trans (min_le_left _ _) (min_le_right _ _)
    calc y / (td i).wy * ((td i).wx - (td i).a)
        ≤ y * (|(td i).wx - (td i).a| / (td i).wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy.le) hi.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy.le
      _ = δ / 2 := by simp only [y]; field_simp [hB.ne']
      _ < δ := by linarith
      _ ≤ x - (td i).a := hle3
  have h3 : y / (td j).wy * ((td j).b - (td j).wx) < (td j).b - x := by
    have hle : (td j).b - (td j).wx ≤ |(td j).b - (td j).wx| := le_abs_self _
    have hle2 : |(td j).b - (td j).wx| / (td j).wy ≤ B := by
      have : |(td j).b - (td j).wx| / (td j).wy ≤
          max (max (|(td i).b - (td i).wx| / (td i).wy) (|(td i).wx - (td i).a| / (td i).wy))
              (max (|(td j).b - (td j).wx| / (td j).wy) (|(td j).wx - (td j).a| / (td j).wy)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hle3 : δ ≤ (td j).b - x := le_trans (min_le_right _ _) (min_le_left _ _)
    calc y / (td j).wy * ((td j).b - (td j).wx)
        ≤ y * (|(td j).b - (td j).wx| / (td j).wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy.le) hj.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy.le
      _ = δ / 2 := by simp only [y]; field_simp [hB.ne']
      _ < δ := by linarith
      _ ≤ (td j).b - x := hle3
  have h4 : y / (td j).wy * ((td j).wx - (td j).a) < x - (td j).a := by
    have hle : (td j).wx - (td j).a ≤ |(td j).wx - (td j).a| := le_abs_self _
    have hle2 : |(td j).wx - (td j).a| / (td j).wy ≤ B := by
      have : |(td j).wx - (td j).a| / (td j).wy ≤
          max (max (|(td i).b - (td i).wx| / (td i).wy) (|(td i).wx - (td i).a| / (td i).wy))
              (max (|(td j).b - (td j).wx| / (td j).wy) (|(td j).wx - (td j).a| / (td j).wy)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hle3 : δ ≤ x - (td j).a := le_trans (min_le_right _ _) (min_le_right _ _)
    calc y / (td j).wy * ((td j).wx - (td j).a)
        ≤ y * (|(td j).wx - (td j).a| / (td j).wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy.le) hj.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy.le
      _ = δ / 2 := by simp only [y]; field_simp [hB.ne']
      _ < δ := by linarith
      _ ≤ x - (td j).a := hle3
  have hmi : F.pt x y ∈ interior (Ts i).closedInterior :=
    (td i).mem_interior_of_coords (div_pos hy hi) (div_pos (by linarith) hba_i) (div_pos (by linarith) hba_i)
  have hmj : F.pt x y ∈ interior (Ts j).closedInterior :=
    (td j).mem_interior_of_coords (div_pos hy hj) (div_pos (by linarith) hba_j) (div_pos (by linarith) hba_j)
  exact Set.disjoint_left.mp (hd hij) hmi hmj

include hd in
theorem base_disjoint_order {i j : Fin p} (hij : i ≠ j)
    (hi : 0 < (td i).wy) (hj : 0 < (td j).wy) :
    (td i).b ≤ (td j).a ∨ (td j).b ≤ (td i).a := by
  by_contra h
  push_neg at h
  set m := (max (td i).a (td j).a + min (td i).b (td j).b) / 2 with hm_def
  have hlt : max (td i).a (td j).a < min (td i).b (td j).b := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨(td i).hab, h.1⟩, ⟨h.2, (td j).hab⟩⟩
  exact open_base_disjoint hd F td hij hi hj (x := m)
    (by linarith [hm_def, le_max_left (td i).a (td j).a])
    (by linarith [hm_def, min_le_left (td i).b (td j).b])
    (by linarith [hm_def, le_max_right (td i).a (td j).a])
    (by linarith [hm_def, min_le_right (td i).b (td j).b])

theorem upper_half_disk_in_T {x1 x2 wx wy : ℝ} (h1 : F.pt x1 0 ∈ T.closedInterior)
    (h2 : F.pt x2 0 ∈ T.closedInterior) (hW : F.pt wx wy ∈ T.closedInterior)
    (hwy : 0 < wy) {v : ℝ} (hv1 : x1 < v) (hv2 : v < x2) :
    ∃ r > 0, ∀ x y : ℝ, |x - v| < r → 0 < y → y < r → F.pt x y ∈ T.closedInterior := by
  have h12 : 0 < x2 - x1 := by linarith
  set δ := min (v - x1) (x2 - v)
  have hδ : 0 < δ := by positivity
  set B := max |x2 - wx| |wx - x1| / wy + 2
  have hB : 0 < B := by positivity
  set r := min (δ / (2 * B)) (wy / 2)
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun x y hx hy0 hyr => ?_⟩
  have hTconv : Convex ℝ T.closedInterior := by
    rw [closedInterior_eq_hull]; exact convex_convexHull ℝ _
  set cW := y / wy
  set c1 := ((x2 - x) - cW * (x2 - wx)) / (x2 - x1)
  set c2 := ((x - x1) - cW * (wx - x1)) / (x2 - x1)
  have hcW0 : 0 ≤ cW := by positivity
  have hcW1 : cW ≤ 1 / 2 := by
    have : y ≤ wy / 2 := le_trans hyr.le (min_le_right _ _)
    rw [div_le_div_iff₀ hwy (by norm_num : (0 : ℝ) < 2)]; linarith
  have hxv : |x - v| ≤ δ / (2 * B) := le_trans hx.le (min_le_left _ _)
  have hyb : y ≤ δ / (2 * B) := le_trans hyr.le (min_le_left _ _)
  have hB1 : 1 ≤ B := by
    have : 0 ≤ max |x2 - wx| |wx - x1| / wy := by positivity
    linarith
  have hbound1 : cW * (x2 - wx) ≤ δ / 2 := by
    have hle : x2 - wx ≤ max |x2 - wx| |wx - x1| := le_trans (le_abs_self _) (le_max_left _ _)
    have hle2 : max |x2 - wx| |wx - x1| / wy ≤ B := by linarith
    calc cW * (x2 - wx)
        ≤ y * (max |x2 - wx| |wx - x1| / wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy0.le) hwy.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy0.le
      _ ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_right hyb hB.le
      _ = δ / 2 := by field_simp [hB.ne']
  have hbound2 : cW * (wx - x1) ≤ δ / 2 := by
    have hle : wx - x1 ≤ max |x2 - wx| |wx - x1| := le_trans (le_abs_self _) (le_max_right _ _)
    have hle2 : max |x2 - wx| |wx - x1| / wy ≤ B := by linarith
    calc cW * (wx - x1)
        ≤ y * (max |x2 - wx| |wx - x1| / wy) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hy0.le) hwy.le
      _ ≤ y * B := mul_le_mul_of_nonneg_left hle2 hy0.le
      _ ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_right hyb hB.le
      _ = δ / 2 := by field_simp [hB.ne']
  have hx2x : δ / 2 ≤ x2 - x := by
    have h1' : δ ≤ x2 - v := min_le_right _ _
    have h2' : x - v ≤ δ / 2 := by
      calc x - v ≤ |x - v| := le_abs_self _
        _ ≤ δ / (2 * B) := hxv
        _ ≤ δ / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hxx1 : δ / 2 ≤ x - x1 := by
    have h1' : δ ≤ v - x1 := min_le_left _ _
    have h2' : v - x ≤ δ / 2 := by
      calc v - x ≤ |x - v| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ δ / (2 * B) := hxv
        _ ≤ δ / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hc10 : 0 ≤ c1 := div_nonneg (by linarith) h12.le
  have hc20 : 0 ≤ c2 := div_nonneg (by linarith) h12.le
  have hsum : c1 + c2 + cW = 1 := by simp only [c1, c2]; field_simp [h12.ne']; ring
  have hpt : F.pt x y = c1 • F.pt x1 0 + c2 • F.pt x2 0 + cW • F.pt wx wy := by
    rw [← F.pt_fx_fy (c1 • F.pt x1 0 + c2 • F.pt x2 0 + cW • F.pt wx wy)]
    congr 1
    · rw [F.fx_comb3 hsum, F.fx_pt, F.fx_pt, F.fx_pt]; simp only [c1, c2]; field_simp [h12.ne']; ring
    · rw [F.fy_comb3 hsum, F.fy_pt, F.fy_pt, F.fy_pt]; simp only [cW]; field_simp [hwy.ne']; ring
  rw [hpt]
  have h12sum : 0 < c1 + c2 := by linarith
  have hmid : (c1 / (c1 + c2)) • F.pt x1 0 + (c2 / (c1 + c2)) • F.pt x2 0 ∈ T.closedInterior :=
    hTconv h1 h2 (div_nonneg hc10 h12sum.le) (div_nonneg hc20 h12sum.le) (by field_simp [h12sum.ne'])
  have hfull := hTconv hmid hW h12sum.le hcW0 (by linarith)
  have heq : (c1 + c2) • ((c1 / (c1 + c2)) • F.pt x1 0 + (c2 / (c1 + c2)) • F.pt x2 0) +
      cW • F.pt wx wy = c1 • F.pt x1 0 + c2 • F.pt x2 0 + cW • F.pt wx wy := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12sum.ne', mul_div_cancel₀ _ h12sum.ne']
  rwa [heq] at hfull

include hu in
theorem covered_between_pos {x1 x2 wx wy : ℝ}
    (h1 : F.pt x1 0 ∈ T.closedInterior) (h2 : F.pt x2 0 ∈ T.closedInterior)
    (hW : F.pt wx wy ∈ T.closedInterior) (hwy : 0 < wy)
    {v : ℝ} (hv1 : x1 < v) (hv2 : v < x2) :
    ∃ k : Fin p, 0 < (td k).wy ∧ (td k).a ≤ v ∧ v ≤ (td k).b := by
  obtain ⟨r, hr, hdisk⟩ := upper_half_disk_in_T F h1 h2 hW hwy hv1 hv2
  have hcov : ∀ n : ℕ, ∃ k : Fin p, F.pt v (r / (n + 2 : ℝ)) ∈ (Ts k).closedInterior := by
    intro n
    have hn0 : (0 : ℝ) < r / (n + 2 : ℝ) := by positivity
    have hnr : r / (n + 2 : ℝ) < r := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
    have hmem := hdisk v (r / (n + 2 : ℝ)) (by simp [hr]) hn0 hnr
    rw [← hu, Set.mem_iUnion] at hmem
    exact hmem
  choose f hf using hcov
  have hinf : ∃ k : Fin p, (f ⁻¹' {k}).Infinite := by
    by_contra hfin
    push_neg at hfin
    have huni : (Set.univ : Set ℕ) = ⋃ k : Fin p, f ⁻¹' {k} := by
      ext n; simp
    have hfinU : (Set.univ : Set ℕ).Finite := by
      rw [huni]; exact Set.finite_iUnion hfin
    exact Set.infinite_univ hfinU
  obtain ⟨k, hkinf⟩ := hinf
  have hky : 0 < (td k).wy := by
    obtain ⟨n, hn⟩ := hkinf.nonempty
    have hmem := hf n
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hn
    rw [hn] at hmem
    rcases lt_or_gt_of_ne (td k).hwy with hneg | hpos
    · have := (td k).fy_nonpos_of_neg hneg hmem
      rw [F.fy_pt] at this
      have : (0 : ℝ) < r / (n + 2 : ℝ) := by positivity
      linarith
    · exact hpos
  have hvmem : F.pt v 0 ∈ (Ts k).closedInterior := by
    have hclosed : IsClosed (Ts k).closedInterior := by
      rw [closedInterior_eq_hull]
      exact ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
    obtain ⟨n, hn, hge⟩ := hkinf.exists_gt N
    refine ⟨F.pt v (r / (n + 2 : ℝ)), ?_, ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff] at hn
      rw [← hn]; exact hf n
    · have hsq : dist (F.pt v 0) (F.pt v (r / (n + 2 : ℝ))) ^ 2 = (r / (n + 2 : ℝ)) ^ 2 := by
        rw [F.dist_sq_eq, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt]; ring
      have hpos' : 0 < r / (n + 2 : ℝ) := by positivity
      have hdeq : dist (F.pt v 0) (F.pt v (r / (n + 2 : ℝ))) = r / (n + 2 : ℝ) := by
        nlinarith [dist_nonneg (x := F.pt v 0) (y := F.pt v (r / (n + 2 : ℝ)))]
      rw [hdeq, div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
      have hN' : r < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hng : (N : ℝ) < (n : ℝ) := by exact_mod_cast hge
      nlinarith
  have hbase := (td k).mem_base_of_fy_zero hvmem (F.fy_pt v 0)
  rw [F.fx_pt] at hbase
  exact ⟨k, hky, hbase.1, hbase.2⟩

include hc hd hu in
theorem junction_vertical {i j : Fin p} (hij : i ≠ j)
    (hi : 0 < (td i).wy) (hj : 0 < (td j).wy)
    (hv : (td i).b = (td j).a) :
    (td i).wx = (td i).b ∧ (td j).wx = (td j).a ∧
    Real.cos (EuclideanGeometry.angle ((Ts i).points (td i).iL) ((Ts i).points (td i).iR) ((Ts i).points (td i).iW)) = 0 ∧
    Real.cos (EuclideanGeometry.angle ((Ts j).points (td j).iR) ((Ts j).points (td j).iL) ((Ts j).points (td j).iW)) = 0 := by
  set v := (td i).b
  have hva : (td i).a < v := (td i).hab
  have hvb : v < (td j).b := by rw [hv]; exact (td j).hab
  have h1 : F.pt (td i).a 0 ∈ T.closedInterior := by
    rw [← hu]; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [← (td i).hpL]
    exact (mem_closedInterior_iff (Ts i) _).mpr ⟨fun l => if l = (td i).iL then 1 else 0,
      fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
  have h2 : F.pt (td j).b 0 ∈ T.closedInterior := by
    rw [← hu]; refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [← (td j).hpR]
    exact (mem_closedInterior_iff (Ts j) _).mpr ⟨fun l => if l = (td j).iR then 1 else 0,
      fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
  have hW : F.pt (td i).wx (td i).wy ∈ T.closedInterior := by
    rw [← hu]; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [← (td i).hpW]
    exact (mem_closedInterior_iff (Ts i) _).mpr ⟨fun l => if l = (td i).iW then 1 else 0,
      fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
  obtain ⟨r0, hr0, hdisk⟩ := upper_half_disk_in_T F h1 h2 hW hi hva hvb
  -- No other tile k ∉ {i, j} with wy > 0 can contain F.pt v 0
  have hnotV : ∀ k : Fin p, k ≠ i → k ≠ j → 0 < (td k).wy → F.pt v 0 ∉ (Ts k).closedInterior := by
    intro k hki hkj hkpos hmem
    have hb := (td k).mem_base_of_fy_zero hmem (F.fy_pt v 0)
    rw [F.fx_pt] at hb
    rcases base_disjoint_order hd F td hki hkpos hi with hle | hge
    · have : (td k).b ≤ (td i).a := hle
      linarith [td i |>.hab]
    · rcases base_disjoint_order hd F td hkj hkpos hj with hle' | hge'
      · have : (td k).b ≤ v := by rw [hv]; exact hle'
        linarith [td k |>.hab]
      · linarith [td j |>.hab]
  -- Hence there is r > 0 so that the upper half-disk around (v, 0) is covered by Ts i ∪ Ts j
  have hclosed_other : IsClosed (⋃ k ∈ (Finset.univ.filter (fun k : Fin p => k ≠ i ∧ k ≠ j ∧ 0 < (td k).wy)),
      (Ts k).closedInterior) :=
    (Finset.finite_toSet _).isClosed_biUnion fun k _ => by
      rw [closedInterior_eq_hull]
      exact ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  have hV_not_other : F.pt v 0 ∉ ⋃ k ∈ (Finset.univ.filter (fun k : Fin p => k ≠ i ∧ k ≠ j ∧ 0 < (td k).wy)),
      (Ts k).closedInterior := by
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨k, ⟨hki, hkj, hkpos⟩, hmem⟩
    exact hnotV k hki hkj hkpos hmem
  have hopen := Metric.isOpen_iff.mp hclosed_other.isOpen_compl (F.pt v 0) hV_not_other
  obtain ⟨ε, hε, hball⟩ := hopen
  set r := min r0 (ε / 2)
  have hr : 0 < r := by positivity
  have hcov2 : ∀ x y : ℝ, |x - v| < r → 0 < y → y < r →
      F.pt x y ∈ (Ts i).closedInterior ∨ F.pt x y ∈ (Ts j).closedInterior := by
    intro x y hx hy0 hyr
    have hT := hdisk x y (lt_of_lt_of_le hx (min_le_left _ _)) hy0 (lt_of_lt_of_le hyr (min_le_left _ _))
    rw [← hu, Set.mem_iUnion] at hT
    obtain ⟨k, hk⟩ := hT
    by_cases hki : k = i
    · left; rwa [← hki]
    by_cases hkj : k = j
    · right; rwa [← hkj]
    exfalso
    have hkpos : 0 < (td k).wy := by
      rcases lt_or_gt_of_ne (td k).hwy with hneg | hpos
      · have := (td k).fy_nonpos_of_neg hneg hk
        rw [F.fy_pt] at this; linarith
      · exact hpos
    have hdist : dist (F.pt x y) (F.pt v 0) < ε := by
      have hsq : dist (F.pt x y) (F.pt v 0) ^ 2 < ε ^ 2 := by
        rw [F.dist_sq_eq, F.fx_pt, F.fx_pt, F.fy_pt, F.fy_pt, sub_zero]
        have hxr : |x - v| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
        have hyr' : y < ε / 2 := lt_of_lt_of_le hyr (min_le_right _ _)
        have hx2 : (x - v) ^ 2 < (ε / 2) ^ 2 := by nlinarith [sq_abs (x - v), abs_nonneg (x - v)]
        nlinarith
      nlinarith [dist_nonneg (x := F.pt x y) (y := F.pt v 0)]
    have hnot := hball hdist
    apply hnot
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, ⟨hki, hkj, hkpos⟩, hk⟩
  -- Compare slopes s1 = (wx_i - v)/wy_i and s2 = (wx_j - v)/wy_j
  set s1 := ((td i).wx - v) / (td i).wy
  set s2 := ((td j).wx - v) / (td j).wy
  have hs_eq : s1 = s2 := by
    rcases lt_trichotomy s1 s2 with hlt | heq | hgt
    · -- Gap between s1 and s2: pick slope m = (s1 + s2)/2
      exfalso
      set m := (s1 + s2) / 2 with hm_def
      set y := r / (2 * (|m| + 1))
      have hy0 : 0 < y := by positivity
      have hyr : y < r := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (|m| + 1))]
        have : 0 ≤ |m| := abs_nonneg m
        nlinarith
      have hxr : |v + m * y - v| < r := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hy0]
        simp only [y]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (|m| + 1))]
        have : 0 ≤ |m| := abs_nonneg m
        nlinarith
      rcases hcov2 (v + m * y) y hxr hy0 hyr with hmi | hmj
      · have hle := (td i).slope_le_of_pos hi hy0 hmi
        have : (v + m * y - v) / y = m := by field_simp [hy0.ne']; ring
        change (v + m * y - v) / y ≤ s1 at hle
        rw [this] at hle; linarith [hm_def]
      · have hge := (td j).slope_ge_of_pos hj hy0 hmj
        have : (v + m * y - v) / y = m := by field_simp [hy0.ne']; ring
        rw [← hv] at hge
        change s2 ≤ (v + m * y - v) / y at hge
        rw [this] at hge; linarith [hm_def]
    · exact heq
    · -- Overlap between s2 < s1: pick slope m = (s1 + s2)/2 in both interiors!
      exfalso
      set m := (s1 + s2) / 2 with hm_def
      have hba_i : 0 < v - (td i).a := sub_pos.mpr (td i).hab
      have hba_j : 0 < (td j).b - v := by rw [hv]; exact sub_pos.mpr (td j).hab
      set C := max (|m| + |s1| + 1) (|m| + |s2| + 1)
      have hC : 0 < C := by positivity
      set y := min (min ((td i).wy / 2) ((td j).wy / 2))
                   (min ((v - (td i).a) / (2 * C)) (((td j).b - v) / (2 * C)))
      have hy0 : 0 < y := by positivity
      have hmi : F.pt (v + m * y) y ∈ interior (Ts i).closedInterior := by
        apply (td i).mem_interior_of_coords (div_pos hy0 hi)
        · apply div_pos _ hba_i
          have h1 : (v - (v + m * y)) - y / (td i).wy * (v - (td i).wx) = y * (s1 - m) := by
            simp only [s1]; field_simp [hi.ne']; ring
          change 0 < (v - (v + m * y)) - y / (td i).wy * (v - (td i).wx)
          rw [h1]; nlinarith [hm_def]
        · apply div_pos _ hba_i
          have h1 : (v + m * y - (td i).a) - y / (td i).wy * ((td i).wx - (td i).a) =
              (v - (td i).a) * (1 - y / (td i).wy) + y * (m - s1) := by
            simp only [s1]; field_simp [hi.ne']; ring
          rw [h1]
          have hyi : y / (td i).wy ≤ 1 / 2 := by
            have : y ≤ (td i).wy / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
            rw [div_le_div_iff₀ hi (by norm_num : (0 : ℝ) < 2)]; linarith
          have hstrict : y * (s1 - m) < (v - (td i).a) / 2 := by
            have hlt1 : s1 - m < C := by
              have : s1 - m ≤ |m| + |s1| := by linarith [le_abs_self s1, neg_le_abs m]
              have : |m| + |s1| + 1 ≤ C := le_max_left _ _
              linarith
            have hle2 : y ≤ (v - (td i).a) / (2 * C) :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            calc y * (s1 - m) < y * C := mul_lt_mul_of_pos_left hlt1 hy0
              _ ≤ ((v - (td i).a) / (2 * C)) * C := mul_le_mul_of_nonneg_right hle2 hC.le
              _ = (v - (td i).a) / 2 := by field_simp [hC.ne']
          nlinarith
      have hmj : F.pt (v + m * y) y ∈ interior (Ts j).closedInterior := by
        apply (td j).mem_interior_of_coords (div_pos hy0 hj)
        · apply div_pos _ (by rw [← hv]; exact hba_j)
          have h1 : ((td j).b - (v + m * y)) - y / (td j).wy * ((td j).b - (td j).wx) =
              ((td j).b - v) * (1 - y / (td j).wy) + y * (s2 - m) := by
            simp only [s2]; field_simp [hj.ne']; ring
          rw [h1]
          have hyj : y / (td j).wy ≤ 1 / 2 := by
            have : y ≤ (td j).wy / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
            rw [div_le_div_iff₀ hj (by norm_num : (0 : ℝ) < 2)]; linarith
          have hstrict : y * (m - s2) < ((td j).b - v) / 2 := by
            have hlt1 : m - s2 < C := by
              have : m - s2 ≤ |m| + |s2| := by linarith [le_abs_self m, neg_le_abs s2]
              have : |m| + |s2| + 1 ≤ C := le_max_right _ _
              linarith
            have hle2 : y ≤ ((td j).b - v) / (2 * C) :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            calc y * (m - s2) < y * C := mul_lt_mul_of_pos_left hlt1 hy0
              _ ≤ (((td j).b - v) / (2 * C)) * C := mul_le_mul_of_nonneg_right hle2 hC.le
              _ = ((td j).b - v) / 2 := by field_simp [hC.ne']
          nlinarith
        · apply div_pos _ (by rw [← hv]; exact hba_j)
          have h1 : (v + m * y - v) - y / (td j).wy * ((td j).wx - v) = y * (m - s2) := by
            simp only [s2]; field_simp [hj.ne']; ring
          rw [← hv]
          rw [h1]; nlinarith [hm_def]
      exact Set.disjoint_left.mp (hd hij) hmi hmj
  -- Now cos(angle_i at R) + cos(angle_j at L) = 0, so both are 0 and s1 = s2 = 0!
  have hcos_i := (td i).cos_angle_R hi
  have hcos_j := (td j).cos_angle_L hj
  have hsum_cos : Real.cos (EuclideanGeometry.angle ((Ts i).points (td i).iL) ((Ts i).points (td i).iR) ((Ts i).points (td i).iW)) +
      Real.cos (EuclideanGeometry.angle ((Ts j).points (td j).iR) ((Ts j).points (td j).iL) ((Ts j).points (td j).iW)) = 0 := by
    rw [hcos_i, hcos_j, ← hv]
    change -s1 / Real.sqrt (s1 ^ 2 + 1) + s2 / Real.sqrt (s2 ^ 2 + 1) = 0
    rw [hs_eq]; ring
  obtain ⟨fi, σi, hfi⟩ := hc i
  obtain ⟨fj, σj, hfj⟩ := hc j
  have hciM := cos_angle_of_perm M (Ts i) fi σi hfi (td i).hLR.symm (td i).hRW (td i).hLW
  have hcjM := cos_angle_of_perm M (Ts j) fj σj hfj (td j).hLR (td j).hLW (td j).hRW
  rw [hciM, hcjM] at hsum_cos
  have hzero := (tri_cos_sum_zero_eq_zero M hsum_cos).1
  rw [← hciM] at hzero
  have hzero_j : Real.cos (EuclideanGeometry.angle ((Ts j).points (td j).iR) ((Ts j).points (td j).iL) ((Ts j).points (td j).iW)) = 0 := by
    rw [hcjM, ← (tri_cos_sum_zero_eq_zero M hsum_cos).2, ← hciM, hzero]
  have hs10 : s1 = 0 := by
    rw [hcos_i] at hzero
    change -s1 / Real.sqrt (s1 ^ 2 + 1) = 0 at hzero
    have hsqp : Real.sqrt (s1 ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have := (div_eq_zero_iff.mp hzero).resolve_right hsqp
    linarith
  have hs20 : s2 = 0 := hs_eq.symm.trans hs10
  have hwi : (td i).wx = (td i).b := by
    have := (div_eq_zero_iff.mp hs10).resolve_right hi.ne'
    linarith
  have hwj : (td j).wx = (td j).a := by
    have := (div_eq_zero_iff.mp hs20).resolve_right hj.ne'
    linarith
  exact ⟨hwi, hwj, hzero, hzero_j⟩

include hc hd hu in
theorem card_pos_le_two :
    (Finset.univ.filter (fun i : Fin p => 0 < (td i).wy)).card ≤ 2 := by
  set S := Finset.univ.filter (fun i : Fin p => 0 < (td i).wy)
  by_contra hgt
  push_neg at hgt
  have hS3 : 3 ≤ S.card := hgt
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0S, hi0min⟩ := S.exists_min_image (fun i => (td i).a) hSne
  obtain ⟨iMax, hiMaxS, hiMax⟩ := S.exists_max_image (fun i => (td i).b) hSne
  have hi0pos : 0 < (td i0).wy := (Finset.mem_filter.mp hi0S).2
  -- S' = S \ {i0} has card ≥ 2
  set S' := S.erase i0
  have hS'2 : 2 ≤ S'.card := by rw [Finset.card_erase_of_mem hi0S]; omega
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS'ge : ∀ k ∈ S', (td i0).b ≤ (td k).a := by
    intro k hk
    have hkne : k ≠ i0 := (Finset.mem_erase.mp hk).1
    have hkS : k ∈ S := (Finset.mem_erase.mp hk).2
    have hkpos : 0 < (td k).wy := (Finset.mem_filter.mp hkS).2
    have hamin : (td i0).a ≤ (td k).a := hi0min k hkS
    rcases base_disjoint_order hd F td hkne.symm hi0pos hkpos with hle | hge
    · exact hle
    · linarith [(td k).hab]
  obtain ⟨i1, hi1S', hi1min⟩ := S'.exists_min_image (fun i => (td i).a) hS'ne
  have hi1ne0 : i1 ≠ i0 := (Finset.mem_erase.mp hi1S').1
  have hi1S : i1 ∈ S := (Finset.mem_erase.mp hi1S').2
  have hi1pos : 0 < (td i1).wy := (Finset.mem_filter.mp hi1S).2
  -- Show (td i0).b = (td i1).a
  have hb0a1 : (td i0).b = (td i1).a := by
    apply le_antisymm (hS'ge i1 hi1S')
    by_contra hlt
    push_neg at hlt
    set m := ((td i0).b + (td i1).a) / 2 with hm_def
    have h1T : F.pt (td i0).a 0 ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
      rw [← (td i0).hpL]
      exact (mem_closedInterior_iff (Ts i0) _).mpr ⟨fun l => if l = (td i0).iL then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    have h2T : F.pt (td i1).b 0 ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
      rw [← (td i1).hpR]
      exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iR then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    have hWT : F.pt (td i0).wx (td i0).wy ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
      rw [← (td i0).hpW]
      exact (mem_closedInterior_iff (Ts i0) _).mpr ⟨fun l => if l = (td i0).iW then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F td h1T h2T hWT hi0pos
      (v := m) (by linarith [hm_def, (td i0).hab]) (by linarith [hm_def, (td i1).hab])
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkpos⟩
    by_cases hki0 : k = i0
    · subst hki0; linarith [hm_def]
    · have hkS' : k ∈ S' := Finset.mem_erase.mpr ⟨hki0, hkS⟩
      have := hi1min k hkS'
      linarith [hm_def]
  -- S'' = S' \ {i1} is nonempty
  set S'' := S'.erase i1
  have hS''ne : S''.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi1S']; omega)
  have hS''ge : ∀ k ∈ S'', (td i1).b ≤ (td k).a := by
    intro k hk
    have hkne1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hkS' : k ∈ S' := (Finset.mem_erase.mp hk).2
    have hkS : k ∈ S := (Finset.mem_erase.mp hkS').2
    have hkpos : 0 < (td k).wy := (Finset.mem_filter.mp hkS).2
    have hamin : (td i1).a ≤ (td k).a := hi1min k hkS'
    rcases base_disjoint_order hd F td hkne1.symm hi1pos hkpos with hle | hge
    · exact hle
    · linarith [(td k).hab]
  obtain ⟨i2, hi2S'', hi2min⟩ := S''.exists_min_image (fun i => (td i).a) hS''ne
  have hi2ne1 : i2 ≠ i1 := (Finset.mem_erase.mp hi2S'').1
  have hi2S' : i2 ∈ S' := (Finset.mem_erase.mp hi2S'').2
  have hi2S : i2 ∈ S := (Finset.mem_erase.mp hi2S').2
  have hi2pos : 0 < (td i2).wy := (Finset.mem_filter.mp hi2S).2
  -- Show (td i1).b = (td i2).a
  have hb1a2 : (td i1).b = (td i2).a := by
    apply le_antisymm (hS''ge i2 hi2S'')
    by_contra hlt
    push_neg at hlt
    set m := ((td i1).b + (td i2).a) / 2 with hm_def
    have h1T : F.pt (td i1).a 0 ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
      rw [← (td i1).hpL]
      exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iL then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    have h2T : F.pt (td i2).b 0 ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i2, ?_⟩
      rw [← (td i2).hpR]
      exact (mem_closedInterior_iff (Ts i2) _).mpr ⟨fun l => if l = (td i2).iR then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    have hWT : F.pt (td i1).wx (td i1).wy ∈ T.closedInterior := by
      rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
      rw [← (td i1).hpW]
      exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iW then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F td h1T h2T hWT hi1pos
      (v := m) (by linarith [hm_def, (td i1).hab]) (by linarith [hm_def, (td i2).hab])
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkpos⟩
    by_cases hki0 : k = i0
    · subst hki0; linarith [hm_def, (td i1).hab]
    · have hkS' : k ∈ S' := Finset.mem_erase.mpr ⟨hki0, hkS⟩
      by_cases hki1 : k = i1
      · subst hki1; linarith [hm_def]
      · have hkS'' : k ∈ S'' := Finset.mem_erase.mpr ⟨hki1, hkS'⟩
        have := hi2min k hkS''
        linarith [hm_def]
  -- Apply junction_vertical to (i0, i1) and (i1, i2): tile i1 has TWO right angles!
  have hj1 := junction_vertical hc hd hu F td hi1ne0.symm hi0pos hi1pos hb0a1
  have hj2 := junction_vertical hc hd hu F td hi2ne1.symm hi1pos hi2pos hb1a2
  obtain ⟨f1, σ1, hf1⟩ := hc i1
  have hcosL := cos_angle_of_perm M (Ts i1) f1 σ1 hf1 (td i1).hLR (td i1).hLW (td i1).hRW
  have hcosR := cos_angle_of_perm M (Ts i1) f1 σ1 hf1 (td i1).hLR.symm (td i1).hRW (td i1).hLW
  rw [hcosL] at hj1
  rw [hcosR] at hj2
  exact tri_not_two_right M (fun e => (td i1).hLR (σ1.injective e)) hj1.2.2.2 hj2.2.2.1

include hc hd hu in
theorem two_pos_structure (hcard : (Finset.univ.filter (fun i : Fin p => 0 < (td i).wy)).card = 2) :
    ∃ i1 i2 : Fin p, i1 ≠ i2 ∧ 0 < (td i1).wy ∧ 0 < (td i2).wy ∧
      (∀ i : Fin p, 0 < (td i).wy ↔ i = i1 ∨ i = i2) ∧
      (td i1).b = (td i2).a ∧ (td i1).wx = (td i1).b ∧ (td i2).wx = (td i1).b ∧
      (td i1).wy = (td i2).wy := by
  set S := Finset.univ.filter (fun i : Fin p => 0 < (td i).wy)
  obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hcard
  have huS : u ∈ S := by rw [hSuv]; simp
  have hvS : v ∈ S := by rw [hSuv]; simp
  have hupos : 0 < (td u).wy := (Finset.mem_filter.mp huS).2
  have hvpos : 0 < (td v).wy := (Finset.mem_filter.mp hvS).2
  have hpair : ∀ i1 i2 : Fin p, i1 ≠ i2 → S = {i1, i2} → 0 < (td i1).wy → 0 < (td i2).wy →
      (td i1).b ≤ (td i2).a →
      ∃ j1 j2 : Fin p, j1 ≠ j2 ∧ 0 < (td j1).wy ∧ 0 < (td j2).wy ∧
        (∀ i : Fin p, 0 < (td i).wy ↔ i = j1 ∨ i = j2) ∧
        (td j1).b = (td j2).a ∧ (td j1).wx = (td j1).b ∧ (td j2).wx = (td j1).b ∧
        (td j1).wy = (td j2).wy := by
    intro i1 i2 hne hS h1pos h2pos hle
    have hmemS : ∀ i : Fin p, 0 < (td i).wy ↔ i = i1 ∨ i = i2 := by
      intro i
      have : i ∈ S ↔ i ∈ ({i1, i2} : Finset (Fin p)) := by rw [hS]
      simpa [S] using this
    have hb1a2 : (td i1).b = (td i2).a := by
      apply le_antisymm hle
      by_contra hlt
      push_neg at hlt
      set m := ((td i1).b + (td i2).a) / 2 with hm_def
      have h1T : F.pt (td i1).a 0 ∈ T.closedInterior := by
        rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
        rw [← (td i1).hpL]
        exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iL then 1 else 0,
          fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
      have h2T : F.pt (td i2).b 0 ∈ T.closedInterior := by
        rw [← hu]; refine Set.mem_iUnion.mpr ⟨i2, ?_⟩
        rw [← (td i2).hpR]
        exact (mem_closedInterior_iff (Ts i2) _).mpr ⟨fun l => if l = (td i2).iR then 1 else 0,
          fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
      have hWT : F.pt (td i1).wx (td i1).wy ∈ T.closedInterior := by
        rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
        rw [← (td i1).hpW]
        exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iW then 1 else 0,
          fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
      obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F td h1T h2T hWT h1pos
        (v := m) (by linarith [hm_def, (td i1).hab]) (by linarith [hm_def, (td i2).hab])
      rcases (hmemS k).mp hkpos with hk' | hk' <;> (rw [hk'] at hka hkb; linarith [hm_def])
    obtain ⟨hw1, hw2, -, -⟩ := junction_vertical hc hd hu F td hne h1pos h2pos hb1a2
    rw [← hb1a2] at hw2
    -- Show (td i1).wy = (td i2).wy by convexity of T
    have hyeq : (td i1).wy = (td i2).wy := by
      rcases lt_trichotomy (td i1).wy (td i2).wy with hlt | heq | hgt
      · exfalso
        -- Pick q = (1-t) * (a1, 0) + t * (b1, wy2) with t in (wy1/wy2, 1)
        set t := ((td i1).wy / (td i2).wy + 1) / 2 with ht_def
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by
          have : (td i1).wy / (td i2).wy < 1 := (div_lt_one h2pos).mpr hlt
          linarith [ht_def]
        have hty : (td i1).wy < t * (td i2).wy := by
          have : (td i1).wy / (td i2).wy < t := by
            have : (td i1).wy / (td i2).wy < 1 := (div_lt_one h2pos).mpr hlt
            linarith [ht_def]
          rwa [div_lt_iff₀ h2pos] at this
        have hA : F.pt (td i1).a 0 ∈ T.closedInterior := by
          rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
          rw [← (td i1).hpL]
          exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iL then 1 else 0,
            fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
        have hW2 : F.pt (td i1).b (td i2).wy ∈ T.closedInterior := by
          rw [← hu]; refine Set.mem_iUnion.mpr ⟨i2, ?_⟩
          rw [← hw2, ← (td i2).hpW]
          exact (mem_closedInterior_iff (Ts i2) _).mpr ⟨fun l => if l = (td i2).iW then 1 else 0,
            fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
        have hqT : (1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy ∈ T.closedInterior := by
          rw [closedInterior_eq_hull] at hA hW2 ⊢
          exact (convex_convexHull ℝ _) hA hW2 (by linarith) ht0.le (by ring)
        have hqfx : F.fx ((1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy) =
            (1 - t) * (td i1).a + t * (td i1).b := by
          have hc3 : (1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy =
              (1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy + (0 : ℝ) • F.pt 0 0 := by simp
          rw [hc3, F.fx_comb3 (by ring), F.fx_pt, F.fx_pt]; ring
        have hqfy : F.fy ((1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy) =
            t * (td i2).wy := by
          have hc3 : (1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy =
              (1 - t) • F.pt (td i1).a 0 + t • F.pt (td i1).b (td i2).wy + (0 : ℝ) • F.pt 0 0 := by simp
          rw [hc3, F.fy_comb3 (by ring), F.fy_pt, F.fy_pt]; ring
        rw [← hu, Set.mem_iUnion] at hqT
        obtain ⟨k, hk⟩ := hqT
        have hkpos : 0 < (td k).wy := by
          rcases lt_or_gt_of_ne (td k).hwy with hneg | hpos
          · have := (td k).fy_nonpos_of_neg hneg hk
            rw [hqfy] at this; nlinarith
          · exact hpos
        rcases (hmemS k).mp hkpos with hk' | hk'
        · rw [hk'] at hk
          obtain ⟨cL, cR, cW, hL, hR, hW, hsum, -, hfy⟩ := (td i1).coords_of_mem hk
          rw [hqfy] at hfy; nlinarith
        · rw [hk'] at hk
          obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td i2).coords_of_mem hk
          rw [hqfx, ← hb1a2, hw2] at hfx
          have h1 : (td i1).b ≤ cL * (td i1).b + cR * (td i2).b + cW * (td i1).b := by
            have hlt : (td i1).b < (td i2).b := by rw [hb1a2]; exact (td i2).hab
            have hdiff : cL * (td i1).b + cR * (td i2).b + cW * (td i1).b - (td i1).b =
                cR * ((td i2).b - (td i1).b) := by linear_combination (td i1).b * hsum
            linarith [mul_nonneg hR (sub_nonneg.mpr hlt.le)]
          have h2 : (1 - t) * (td i1).a + t * (td i1).b < (td i1).b := by nlinarith [(td i1).hab]
          linarith
      · exact heq
      · exfalso
        set t := ((td i2).wy / (td i1).wy + 1) / 2 with ht_def
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by
          have : (td i2).wy / (td i1).wy < 1 := (div_lt_one h1pos).mpr hgt
          linarith [ht_def]
        have hty : (td i2).wy < t * (td i1).wy := by
          have : (td i2).wy / (td i1).wy < t := by
            have : (td i2).wy / (td i1).wy < 1 := (div_lt_one h1pos).mpr hgt
            linarith [ht_def]
          rwa [div_lt_iff₀ h1pos] at this
        have hB : F.pt (td i2).b 0 ∈ T.closedInterior := by
          rw [← hu]; refine Set.mem_iUnion.mpr ⟨i2, ?_⟩
          rw [← (td i2).hpR]
          exact (mem_closedInterior_iff (Ts i2) _).mpr ⟨fun l => if l = (td i2).iR then 1 else 0,
            fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
        have hW1 : F.pt (td i1).b (td i1).wy ∈ T.closedInterior := by
          rw [← hu]; refine Set.mem_iUnion.mpr ⟨i1, ?_⟩
          rw [← hw1, ← (td i1).hpW]
          exact (mem_closedInterior_iff (Ts i1) _).mpr ⟨fun l => if l = (td i1).iW then 1 else 0,
            fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
        have hqT : (1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy ∈ T.closedInterior := by
          rw [closedInterior_eq_hull] at hB hW1 ⊢
          exact (convex_convexHull ℝ _) hB hW1 (by linarith) ht0.le (by ring)
        have hqfx : F.fx ((1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy) =
            (1 - t) * (td i2).b + t * (td i1).b := by
          have hc3 : (1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy =
              (1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy + (0 : ℝ) • F.pt 0 0 := by simp
          rw [hc3, F.fx_comb3 (by ring), F.fx_pt, F.fx_pt]; ring
        have hqfy : F.fy ((1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy) =
            t * (td i1).wy := by
          have hc3 : (1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy =
              (1 - t) • F.pt (td i2).b 0 + t • F.pt (td i1).b (td i1).wy + (0 : ℝ) • F.pt 0 0 := by simp
          rw [hc3, F.fy_comb3 (by ring), F.fy_pt, F.fy_pt]; ring
        rw [← hu, Set.mem_iUnion] at hqT
        obtain ⟨k, hk⟩ := hqT
        have hkpos : 0 < (td k).wy := by
          rcases lt_or_gt_of_ne (td k).hwy with hneg | hpos
          · have := (td k).fy_nonpos_of_neg hneg hk
            rw [hqfy] at this; nlinarith
          · exact hpos
        rcases (hmemS k).mp hkpos with hk' | hk'
        · rw [hk'] at hk
          obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td i1).coords_of_mem hk
          rw [hqfx, hw1] at hfx
          have h1 : cL * (td i1).a + cR * (td i1).b + cW * (td i1).b ≤ (td i1).b := by
            have hdiff : (td i1).b - (cL * (td i1).a + cR * (td i1).b + cW * (td i1).b) =
                cL * ((td i1).b - (td i1).a) := by linear_combination -(td i1).b * hsum
            linarith [mul_nonneg hL (sub_nonneg.mpr (td i1).hab.le)]
          have h2 : (td i1).b < (1 - t) * (td i2).b + t * (td i1).b := by
            have := (td i2).hab; rw [← hb1a2] at this; nlinarith
          linarith
        · rw [hk'] at hk
          obtain ⟨cL, cR, cW, hL, hR, hW, hsum, -, hfy⟩ := (td i2).coords_of_mem hk
          rw [hqfy] at hfy; nlinarith
    exact ⟨i1, i2, hne, h1pos, h2pos, hmemS, hb1a2, hw1, hw2, hyeq⟩
  rcases base_disjoint_order hd F td huv hupos hvpos with hle | hge
  · exact hpair u v huv hSuv hupos hvpos hle
  · exact hpair v u huv.symm (by rw [hSuv, Finset.pair_comm]) hvpos hupos hge

end HalfPlane

/-! ## Main theorem -/

theorem notallsupported : OMA.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro p T M Ts hp3 hc hd hu X Y hall
  have h0 : 0 < p := by omega
  let t0 : Fin p := ⟨0, h0⟩
  obtain ⟨k0, hk0⟩ := hall t0
  have hXY : X ≠ Y := by
    intro hXY
    subst hXY
    have hpt1 : (Ts t0).points k0 ∈ segment ℝ X X := hk0 (left_mem_segment ℝ _ _)
    have hpt2 : (Ts t0).points (k0 + 1) ∈ segment ℝ X X := hk0 (right_mem_segment ℝ _ _)
    rw [segment_same] at hpt1 hpt2
    have heq : (Ts t0).points k0 = (Ts t0).points (k0 + 1) := hpt1.trans hpt2.symm
    have := (Ts t0).independent.injective heq
    fin_cases k0 <;> exact absurd this (by decide)
  let F := mkFrame hXY
  choose kpos hkpos using hall
  let td : ∀ i : Fin p, TileData F (Ts i) := fun i => mkTileData F (Ts i) (kpos i) (hkpos i)
  let td' : ∀ i : Fin p, TileData F.flip (Ts i) := fun i =>
    mkTileData F.flip (Ts i) (kpos i) (Set.Subset.trans (hkpos i) (by rw [segment_symm]))
  have hwy_flip : ∀ i : Fin p, (td' i).wy = -(td i).wy := by
    intro i
    dsimp only [td, td', mkTileData]
    split_ifs <;> exact F.fy_flip _
  -- Partition Fin p into I+ (wy > 0) and I- (wy < 0, i.e. td'.wy > 0)
  set Spos := Finset.univ.filter (fun i : Fin p => 0 < (td i).wy)
  set Sneg := Finset.univ.filter (fun i : Fin p => 0 < (td' i).wy)
  have hlePos : Spos.card ≤ 2 := card_pos_le_two hc hd hu F td
  have hleNeg : Sneg.card ≤ 2 := card_pos_le_two hc hd hu F.flip td'
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : 0 < (td i).wy := (Finset.mem_filter.mp hi1).2
    have h2 : 0 < (td' i).wy := (Finset.mem_filter.mp hi2).2
    rw [hwy_flip] at h2; linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext i
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hwy_flip]
    rcases lt_or_gt_of_ne (td i).hwy with hlt | hgt
    · exact iff_of_true (Or.inr (by linarith)) trivial
    · exact iff_of_true (Or.inl hgt) trivial
  have hcard_sum : Spos.card + Sneg.card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcPos : Spos.card = 2 := by omega
  have hcNeg : Sneg.card = 2 := by omega
  -- Extract the exact 2-tile structure on both sides
  obtain ⟨i1, i2, h12, h1pos, h2pos, hmemPos, hb1a2, hw1x, hw2x, hyeqPos⟩ :=
    two_pos_structure hc hd hu F td hcPos
  obtain ⟨j1, j2, hj12, hj1pos, hj2pos, hmemNeg, hb1a2', hw1x', hw2x', hyeqNeg⟩ :=
    two_pos_structure hc hd hu F.flip td' hcNeg
  -- Convert j1, j2 back into F coordinates (note F.fx_flip reverses x: F.fx p = F.d - F.flip.fx p!)
  have hmemNeg_F : ∀ i : Fin p, (td i).wy < 0 ↔ i = j1 ∨ i = j2 := by
    intro i
    have := hmemNeg i
    rw [hwy_flip] at this
    constructor <;> intro h <;> [exact this.mp (by linarith); exact by linarith [this.mpr h]]
  have hj1_neg : (td j1).wy < 0 := (hmemNeg_F j1).mpr (Or.inl rfl)
  have hj2_neg : (td j2).wy < 0 := (hmemNeg_F j2).mpr (Or.inr rfl)
  -- Express j1, j2 base and apex in F coordinates
  have hflip_pts : ∀ i : Fin p, (td i).a = F.d - (td' i).b ∧ (td i).b = F.d - (td' i).a ∧
      (td i).wx = F.d - (td' i).wx := by
    intro i
    have hwx : (td i).wx = F.d - (td' i).wx := by
      have h1 : (td' i).wx = F.flip.fx ((Ts i).points (kpos i + 2)) := by
        dsimp [td', mkTileData]; split_ifs <;> rfl
      have h2 : (td i).wx = F.fx ((Ts i).points (kpos i + 2)) := by
        dsimp [td, mkTileData]; split_ifs <;> rfl
      rw [h1, F.fx_flip, ← h2]; ring
    have hset : ({(td i).a, (td i).b} : Set ℝ) = {F.d - (td' i).b, F.d - (td' i).a} := by
      have h1 : ({(td i).a, (td i).b} : Set ℝ) =
          {F.fx ((Ts i).points (kpos i)), F.fx ((Ts i).points (kpos i + 1))} := by
        dsimp [td, mkTileData]; split_ifs
        · rfl
        · exact Set.pair_comm _ _
      have h2 : ({(td' i).a, (td' i).b} : Set ℝ) =
          {F.flip.fx ((Ts i).points (kpos i)), F.flip.fx ((Ts i).points (kpos i + 1))} := by
        dsimp [td', mkTileData]; split_ifs
        · rfl
        · exact Set.pair_comm _ _
      rw [h1]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h3 : F.d - (td' i).b = F.fx ((Ts i).points (kpos i)) ∨
          F.d - (td' i).b = F.fx ((Ts i).points (kpos i + 1)) := by
        have hm : (td' i).b ∈ ({(td' i).a, (td' i).b} : Set ℝ) := by simp
        rw [h2] at hm
        rcases hm with e | e <;> [left; right] <;> (rw [e, F.fx_flip]; ring)
      have h4 : F.d - (td' i).a = F.fx ((Ts i).points (kpos i)) ∨
          F.d - (td' i).a = F.fx ((Ts i).points (kpos i + 1)) := by
        have hm : (td' i).a ∈ ({(td' i).a, (td' i).b} : Set ℝ) := by simp
        rw [h2] at hm
        rcases hm with e | e <;> [left; right] <;> (rw [e, F.fx_flip]; ring)
      have hne' : F.d - (td' i).b ≠ F.d - (td' i).a := by linarith [(td' i).hab]
      rcases h3 with e3 | e3 <;> rcases h4 with e4 | e4
      · exfalso; exact hne' (e3.trans e4.symm)
      · rw [e3, e4]
      · rw [e3, e4]; exact or_comm
      · exfalso; exact hne' (e3.trans e4.symm)
    have hlt1 := (td i).hab
    have hlt2 : F.d - (td' i).b < F.d - (td' i).a := by linarith [(td' i).hab]
    have ha_mem : (td i).a ∈ ({F.d - (td' i).b, F.d - (td' i).a} : Set ℝ) := by
      rw [← hset]; simp
    have hb_mem : (td i).b ∈ ({F.d - (td' i).b, F.d - (td' i).a} : Set ℝ) := by
      rw [← hset]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with ea | ea <;> rcases hb_mem with eb | eb
    · linarith
    · exact ⟨ea, eb, hwx⟩
    · linarith
    · linarith
  -- In F coordinates, j2 is on the LEFT of j1!
  set xL := (td i1).a
  set vP := (td i1).b
  set xR := (td i2).b
  set hP := (td i1).wy
  set xL' := (td j2).a
  set vN := (td j2).b
  set xR' := (td j1).b
  set hN := (td' j1).wy -- > 0, so (td j1).wy = (td j2).wy = -hN
  have h1_lt_vP : xL < vP := (td i1).hab
  have hvP_lt_2 : vP < xR := by rw [hb1a2]; exact (td i2).hab
  have h1'_lt_vN : xL' < vN := (td j2).hab
  have hvN_lt_2' : vN < xR' := by
    have h1 := (hflip_pts j1).1
    have h2 := (hflip_pts j2).2.1
    have h3 : (td j2).b = (td j1).a := by rw [h2, h1, hb1a2']
    change (td j2).b < xR'
    rw [h3]; exact (td j1).hab
  have hj_join : (td j2).b = (td j1).a := by
    rw [(hflip_pts j2).2.1, (hflip_pts j1).1, hb1a2']
  have hj1_wx : (td j1).wx = vN := by
    rw [(hflip_pts j1).2.2, hw1x', hb1a2', ← (hflip_pts j2).2.1]
  have hj2_wx : (td j2).wx = vN := by
    rw [(hflip_pts j2).2.2, hw2x', hb1a2', ← (hflip_pts j2).2.1]
  have hj1_wy : (td j1).wy = -hN := by linarith [hwy_flip j1]
  have hj2_wy : (td j2).wy = -hN := by linarith [hwy_flip j2, hyeqNeg]
  -- Show xL = xL' and xR = xR'
  have hptT : ∀ (i : Fin p), F.pt (td i).a 0 ∈ T.closedInterior ∧
      F.pt (td i).b 0 ∈ T.closedInterior ∧ F.pt (td i).wx (td i).wy ∈ T.closedInterior := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [← hu]; refine Set.mem_iUnion.mpr ⟨i, ?_⟩; rw [← (td i).hpL]
      exact (mem_closedInterior_iff (Ts i) _).mpr ⟨fun l => if l = (td i).iL then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    · rw [← hu]; refine Set.mem_iUnion.mpr ⟨i, ?_⟩; rw [← (td i).hpR]
      exact (mem_closedInterior_iff (Ts i) _).mpr ⟨fun l => if l = (td i).iR then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    · rw [← hu]; refine Set.mem_iUnion.mpr ⟨i, ?_⟩; rw [← (td i).hpW]
      exact (mem_closedInterior_iff (Ts i) _).mpr ⟨fun l => if l = (td i).iW then 1 else 0,
        fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
  have hxL_eq : xL = xL' := by
    rcases lt_trichotomy xL xL' with hlt | heq | hgt
    · exfalso
      -- In F.flip: F.flip.fx (pt xL 0) = d - xL > d - xL' = (td' j2).b, so gap in I-
      set m := (xL + min xL' xR) / 2 with hm_def
      have h1F : F.flip.pt (F.d - xR') 0 ∈ T.closedInterior := by
        have : F.flip.pt (F.d - xR') 0 = F.pt xR' 0 := by
          rw [← F.pt_fx_fy (F.flip.pt (F.d - xR') 0)]
          have h1 := F.fx_flip (F.flip.pt (F.d - xR') 0)
          have h2 := F.fy_flip (F.flip.pt (F.d - xR') 0)
          rw [F.flip.fx_pt] at h1; rw [F.flip.fy_pt] at h2
          congr 1 <;> linarith
        rw [this]; exact (hptT j1).2.1
      have h2F : F.flip.pt (F.d - xL) 0 ∈ T.closedInterior := by
        have : F.flip.pt (F.d - xL) 0 = F.pt xL 0 := by
          rw [← F.pt_fx_fy (F.flip.pt (F.d - xL) 0)]
          have h1 := F.fx_flip (F.flip.pt (F.d - xL) 0)
          have h2 := F.fy_flip (F.flip.pt (F.d - xL) 0)
          rw [F.flip.fx_pt] at h1; rw [F.flip.fy_pt] at h2
          congr 1 <;> linarith
        rw [this]; exact (hptT i1).1
      have hWF : F.flip.pt (td' j1).wx (td' j1).wy ∈ T.closedInterior := by
        rw [← hu]; refine Set.mem_iUnion.mpr ⟨j1, ?_⟩; rw [← (td' j1).hpW]
        exact (mem_closedInterior_iff (Ts j1) _).mpr ⟨fun l => if l = (td' j1).iW then 1 else 0,
          fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
      obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F.flip td' h1F h2F hWF hj1pos
        (v := F.d - m) (by linarith [hm_def, min_le_left xL' xR, h1'_lt_vN, hvN_lt_2'])
        (by linarith [hm_def, lt_min hlt (lt_trans h1_lt_vP hvP_lt_2)])
      rcases (hmemNeg k).mp hkpos with hk' | hk'
      · rw [hk'] at hka hkb
        have := (hflip_pts j1).1; have := (hflip_pts j1).2.1
        linarith [hm_def, min_le_left xL' xR, h1'_lt_vN, hj_join]
      · rw [hk'] at hka hkb
        have := (hflip_pts j2).1; have := (hflip_pts j2).2.1
        linarith [hm_def, min_le_left xL' xR]
    · exact heq
    · exfalso
      set m := (xL' + min xL xR') / 2 with hm_def
      obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F td (hptT j2).1 (hptT i2).2.1 (hptT i1).2.2 h1pos
        (v := m) (by linarith [hm_def, lt_min hgt (lt_trans h1'_lt_vN hvN_lt_2')])
        (by linarith [hm_def, min_le_left xL xR', h1_lt_vP, hvP_lt_2])
      rcases (hmemPos k).mp hkpos with hk' | hk'
      · rw [hk'] at hka hkb; linarith [hm_def, min_le_left xL xR']
      · rw [hk'] at hka hkb; linarith [hm_def, min_le_left xL xR', hb1a2, h1_lt_vP]
  have hxR_eq : xR = xR' := by
    rcases lt_trichotomy xR xR' with hlt | heq | hgt
    · exfalso
      set m := (max xR xL' + xR') / 2 with hm_def
      obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F td (hptT i1).1 (hptT j1).2.1 (hptT i1).2.2 h1pos
        (v := m) (by linarith [hm_def, le_max_left xR xL', h1_lt_vP, hvP_lt_2])
        (by linarith [hm_def, max_lt hlt (lt_trans h1'_lt_vN hvN_lt_2')])
      rcases (hmemPos k).mp hkpos with hk' | hk'
      · rw [hk'] at hka hkb; linarith [hm_def, le_max_left xR xL', hvP_lt_2]
      · rw [hk'] at hka hkb; linarith [hm_def, le_max_left xR xL']
    · exact heq
    · exfalso
      set m := (max xR' xL + xR) / 2 with hm_def
      have h1F : F.flip.pt (F.d - xR) 0 ∈ T.closedInterior := by
        have : F.flip.pt (F.d - xR) 0 = F.pt xR 0 := by
          rw [← F.pt_fx_fy (F.flip.pt (F.d - xR) 0)]
          have h1 := F.fx_flip (F.flip.pt (F.d - xR) 0)
          have h2 := F.fy_flip (F.flip.pt (F.d - xR) 0)
          rw [F.flip.fx_pt] at h1; rw [F.flip.fy_pt] at h2
          congr 1 <;> linarith
        rw [this]; exact (hptT i2).2.1
      have h2F : F.flip.pt (F.d - xL') 0 ∈ T.closedInterior := by
        have : F.flip.pt (F.d - xL') 0 = F.pt xL' 0 := by
          rw [← F.pt_fx_fy (F.flip.pt (F.d - xL') 0)]
          have h1 := F.fx_flip (F.flip.pt (F.d - xL') 0)
          have h2 := F.fy_flip (F.flip.pt (F.d - xL') 0)
          rw [F.flip.fx_pt] at h1; rw [F.flip.fy_pt] at h2
          congr 1 <;> linarith
        rw [this]; exact (hptT j2).1
      have hWF : F.flip.pt (td' j1).wx (td' j1).wy ∈ T.closedInterior := by
        rw [← hu]; refine Set.mem_iUnion.mpr ⟨j1, ?_⟩; rw [← (td' j1).hpW]
        exact (mem_closedInterior_iff (Ts j1) _).mpr ⟨fun l => if l = (td' j1).iW then 1 else 0,
          fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
      obtain ⟨k, hkpos, hka, hkb⟩ := covered_between_pos hu F.flip td' h1F h2F hWF hj1pos
        (v := F.d - m) (by linarith [hm_def, max_lt hgt (lt_trans h1_lt_vP hvP_lt_2)])
        (by linarith [hm_def, le_max_left xR' xL, h1'_lt_vN, hvN_lt_2'])
      rcases (hmemNeg k).mp hkpos with hk' | hk'
      · rw [hk'] at hka hkb
        have := (hflip_pts j1).1; have := (hflip_pts j1).2.1
        linarith [hm_def, le_max_left xR' xL]
      · rw [hk'] at hka hkb
        have := (hflip_pts j2).1; have := (hflip_pts j2).2.1
        linarith [hm_def, le_max_left xR' xL, hvN_lt_2']
  -- Now exhibit the 4 distinct strict extreme points of T:
  -- W+ = (vP, hP), W- = (vN, -hN), A1 = (xL, 0), A2 = (xR, 0)
  set WP := F.pt vP hP
  set WN := F.pt vN (-hN)
  set A1 := F.pt xL 0
  set A2 := F.pt xR 0
  have hEvery : ∀ z ∈ T.closedInterior,
      z ∈ (Ts i1).closedInterior ∨ z ∈ (Ts i2).closedInterior ∨
      z ∈ (Ts j1).closedInterior ∨ z ∈ (Ts j2).closedInterior := by
    intro z hz
    rw [← hu, Set.mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    rcases lt_or_gt_of_ne (td k).hwy with hneg | hpos
    · rcases (hmemNeg_F k).mp hneg with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr hk))
    · rcases (hmemPos k).mp hpos with rfl | rfl
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
  have hWP_mem : WP ∈ ({T.points 0, T.points 1, T.points 2} : Finset Plane) := by
    apply strict_max_mem_vertices T F.fy (fun hc3 p0 p1 p2 => F.fy_comb3 hc3 p0 p1 p2)
    · show F.pt vP hP ∈ T.closedInterior; rw [← hw1x]; exact (hptT i1).2.2
    · intro z hz hne
      rw [F.fy_pt]
      rcases hEvery z hz with h | h | h | h
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td i1).coords_of_mem h
        by_cases hcW1 : cW = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hR0 : cR = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcW1, hL0, hR0, hw1x]
          show F.pt (0 * (td i1).a + 0 * vP + 1 * vP) (1 * hP) = F.pt vP hP
          congr 1 <;> ring
        · have hcWlt : cW < 1 := lt_of_le_of_ne (by linarith) hcW1
          rw [hfy]; exact mul_lt_of_lt_one_left h1pos hcWlt
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td i2).coords_of_mem h
        by_cases hcW1 : cW = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hR0 : cR = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcW1, hL0, hR0, hw2x, ← hyeqPos]
          show F.pt (0 * (td i2).a + 0 * (td i2).b + 1 * vP) (1 * hP) = F.pt vP hP
          congr 1 <;> ring
        · have hcWlt : cW < 1 := lt_of_le_of_ne (by linarith) hcW1
          rw [hfy, ← hyeqPos]; exact mul_lt_of_lt_one_left h1pos hcWlt
      · linarith [(td j1).fy_nonpos_of_neg hj1_neg h]
      · linarith [(td j2).fy_nonpos_of_neg hj2_neg h]
  have hWN_mem : WN ∈ ({T.points 0, T.points 1, T.points 2} : Finset Plane) := by
    apply strict_max_mem_vertices T (fun p => -F.fy p)
      (fun hc3 p0 p1 p2 => by rw [F.fy_comb3 hc3]; ring)
    · show F.pt vN (-hN) ∈ T.closedInterior; rw [← hj1_wx, ← hj1_wy]; exact (hptT j1).2.2
    · intro z hz hne
      rw [F.fy_pt, neg_neg]
      rcases hEvery z hz with h | h | h | h
      · linarith [(td i1).fy_nonneg_of_pos h1pos h]
      · linarith [(td i2).fy_nonneg_of_pos h2pos h]
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td j1).coords_of_mem h
        rw [hj1_wy] at hfy
        by_cases hcW1 : cW = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hR0 : cR = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcW1, hL0, hR0, hj1_wx]
          show F.pt (0 * (td j1).a + 0 * (td j1).b + 1 * vN) (1 * -hN) = F.pt vN (-hN)
          congr 1 <;> ring
        · have hcWlt : cW < 1 := lt_of_le_of_ne (by linarith) hcW1
          rw [hfy]; linarith [mul_lt_of_lt_one_left hj1pos hcWlt]
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td j2).coords_of_mem h
        rw [hj2_wy] at hfy
        by_cases hcW1 : cW = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hR0 : cR = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcW1, hL0, hR0, hj2_wx]
          show F.pt (0 * (td j2).a + 0 * (td j2).b + 1 * vN) (1 * -hN) = F.pt vN (-hN)
          congr 1 <;> ring
        · have hcWlt : cW < 1 := lt_of_le_of_ne (by linarith) hcW1
          rw [hfy]; linarith [mul_lt_of_lt_one_left hj1pos hcWlt]
  have hA1_mem : A1 ∈ ({T.points 0, T.points 1, T.points 2} : Finset Plane) := by
    apply strict_max_mem_vertices T (fun p => -F.fx p)
      (fun hc3 p0 p1 p2 => by rw [F.fx_comb3 hc3]; ring)
    · exact (hptT i1).1
    · intro z hz hne
      rw [F.fx_pt]
      rcases hEvery z hz with h | h | h | h
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td i1).coords_of_mem h
        rw [hw1x] at hfx
        by_cases hcL1 : cL = 1
        · exfalso; apply hne
          have hR0 : cR = 0 := by linarith
          have hW0 : cW = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcL1, hR0, hW0]
          show F.pt (1 * xL + 0 * vP + 0 * vP) (0 * hP) = F.pt xL 0
          congr 1 <;> ring
        · have hcLlt : cL < 1 := lt_of_le_of_ne (by linarith) hcL1
          have hpos' : 0 < (cR + cW) * (vP - xL) := mul_pos (by linarith) (by linarith)
          have hdiff : F.fx z - xL = (cR + cW) * (vP - xL) := by
            rw [hfx]; linear_combination xL * hsum
          linarith
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td i2).coords_of_mem h
        rw [← hb1a2, hw2x] at hfx
        have hge : vP ≤ F.fx z := by
          have : F.fx z - vP = cR * (xR - vP) := by rw [hfx]; linear_combination vP * hsum
          linarith [mul_nonneg hR (sub_nonneg.mpr hvP_lt_2.le)]
        linarith
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td j1).coords_of_mem h
        rw [← hj_join, hj1_wx] at hfx
        have hge : vN ≤ F.fx z := by
          have : F.fx z - vN = cR * (xR' - vN) := by rw [hfx]; linear_combination vN * hsum
          linarith [mul_nonneg hR (sub_nonneg.mpr hvN_lt_2'.le)]
        linarith [hxL_eq, h1'_lt_vN]
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td j2).coords_of_mem h
        rw [hj2_wx] at hfx
        by_cases hcL1 : cL = 1
        · exfalso; apply hne
          have hR0 : cR = 0 := by linarith
          have hW0 : cW = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcL1, hR0, hW0]
          show F.pt (1 * xL' + 0 * vN + 0 * vN) (0 * (td j2).wy) = F.pt xL 0
          congr 1
          · linarith [hxL_eq]
          · ring
        · have hcLlt : cL < 1 := lt_of_le_of_ne (by linarith) hcL1
          have hpos' : 0 < (cR + cW) * (vN - xL') := mul_pos (by linarith) (by linarith)
          have hdiff : F.fx z - xL' = (cR + cW) * (vN - xL') := by
            rw [hfx]; linear_combination xL' * hsum
          linarith [hxL_eq]
  have hA2_mem : A2 ∈ ({T.points 0, T.points 1, T.points 2} : Finset Plane) := by
    apply strict_max_mem_vertices T F.fx (fun hc3 p0 p1 p2 => F.fx_comb3 hc3 p0 p1 p2)
    · exact (hptT i2).2.1
    · intro z hz hne
      rw [F.fx_pt]
      rcases hEvery z hz with h | h | h | h
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td i1).coords_of_mem h
        rw [hw1x] at hfx
        have hle : F.fx z ≤ vP := by
          have : vP - F.fx z = cL * (vP - xL) := by rw [hfx]; linear_combination -vP * hsum
          linarith [mul_nonneg hL (sub_nonneg.mpr h1_lt_vP.le)]
        linarith
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td i2).coords_of_mem h
        rw [← hb1a2, hw2x] at hfx
        by_cases hcR1 : cR = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hW0 : cW = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcR1, hL0, hW0]
          show F.pt (0 * vP + 1 * xR + 0 * vP) (0 * (td i2).wy) = F.pt xR 0
          congr 1 <;> ring
        · have hcRlt : cR < 1 := lt_of_le_of_ne (by linarith) hcR1
          have hpos' : 0 < (cL + cW) * (xR - vP) := mul_pos (by linarith) (by linarith)
          have hdiff : xR - F.fx z = (cL + cW) * (xR - vP) := by
            rw [hfx]; linear_combination -xR * hsum
          linarith
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, hfy⟩ := (td j1).coords_of_mem h
        rw [← hj_join, hj1_wx] at hfx
        by_cases hcR1 : cR = 1
        · exfalso; apply hne
          have hL0 : cL = 0 := by linarith
          have hW0 : cW = 0 := by linarith
          rw [← F.pt_fx_fy z, hfx, hfy, hcR1, hL0, hW0]
          show F.pt (0 * vN + 1 * xR' + 0 * vN) (0 * (td j1).wy) = F.pt xR 0
          congr 1
          · linarith [hxR_eq]
          · ring
        · have hcRlt : cR < 1 := lt_of_le_of_ne (by linarith) hcR1
          have hpos' : 0 < (cL + cW) * (xR' - vN) := mul_pos (by linarith) (by linarith)
          have hdiff : xR' - F.fx z = (cL + cW) * (xR' - vN) := by
            rw [hfx]; linear_combination -xR' * hsum
          linarith [hxR_eq]
      · obtain ⟨cL, cR, cW, hL, hR, hW, hsum, hfx, -⟩ := (td j2).coords_of_mem h
        rw [hj2_wx] at hfx
        have hle : F.fx z ≤ vN := by
          have : vN - F.fx z = cL * (vN - xL') := by rw [hfx]; linear_combination -vN * hsum
          linarith [mul_nonneg hL (sub_nonneg.mpr h1'_lt_vN.le)]
        linarith [hxR_eq, hvN_lt_2']
  -- The 4 points WP, WN, A1, A2 are pairwise distinct, contradicting card ≤ 3!
  have h1 : WP ≠ WN := fun e => by have := (F.pt_inj e).2; linarith
  have h2 : WP ≠ A1 := fun e => by have := (F.pt_inj e).2; linarith
  have h3 : WP ≠ A2 := fun e => by have := (F.pt_inj e).2; linarith
  have h4 : WN ≠ A1 := fun e => by have := (F.pt_inj e).2; linarith
  have h5 : WN ≠ A2 := fun e => by have := (F.pt_inj e).2; linarith
  have h6 : A1 ≠ A2 := fun e => by have := (F.pt_inj e).1; linarith
  have hsub4 : ({WP, WN, A1, A2} : Finset Plane) ⊆ {T.points 0, T.points 1, T.points 2} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({WP, WN, A1, A2} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
        Finset.card_insert_of_notMem (by simp [h4, h5]),
        Finset.card_pair h6]
  have hcard3 : ({T.points 0, T.points 1, T.points 2} : Finset Plane).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le (T.points 1) ({T.points 2} : Finset Plane)
      simp at this; omega)
  have hle43 := Finset.card_le_card hsub4
  omega

end OMA.E634Leaf4

theorem OMA.solution : OMA.R_erdos_634_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.E634Leaf4.notallsupported
