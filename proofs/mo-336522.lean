import OMAStatements.S_mo_336522

namespace OMA.S_mo_336522
open scoped RealInnerProductSpace

lemma inner_eq (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma E3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma cross0 (a b : E3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross, cross_apply]
lemma cross1 (a b : E3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross, cross_apply]
lemma cross2 (a b : E3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross, cross_apply]

noncomputable def S : Finset E3 :=
  {!₂[3,1,1], !₂[1,3,1], !₂[1,1,3], !₂[3,-1,-1], !₂[1,-3,-1], !₂[1,-1,-3],
   !₂[-3,1,-1], !₂[-1,3,-1], !₂[-1,1,-3], !₂[-3,-1,1], !₂[-1,-3,1], !₂[-1,-1,3]}

def P : Set E3 := convexHull ℝ (S : Set E3)

lemma S_forall (p : E3 → Prop)
    (h : p !₂[3,1,1] ∧ p !₂[1,3,1] ∧ p !₂[1,1,3] ∧ p !₂[3,-1,-1] ∧ p !₂[1,-3,-1] ∧ p !₂[1,-1,-3] ∧
      p !₂[-3,1,-1] ∧ p !₂[-1,3,-1] ∧ p !₂[-1,1,-3] ∧ p !₂[-3,-1,1] ∧ p !₂[-1,-3,1] ∧ p !₂[-1,-1,3]) :
    ∀ s ∈ S, p s := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

lemma isLinear_inner (r : E3) : IsLinearMap ℝ (fun x : E3 => ⟪x, r⟫) :=
  ⟨fun x y => inner_add_left x y r, fun c x => real_inner_smul_left x r c⟩

lemma P_le (r : E3) (b : ℝ) (h : ∀ s ∈ S, ⟪s, r⟫ ≤ b) : ∀ x ∈ P, ⟪x, r⟫ ≤ b := by
  intro x hx
  have : P ⊆ {x | ⟪x, r⟫ ≤ b} :=
    convexHull_min (fun s hs => h s hs) (convex_halfSpace_le (isLinear_inner r) b)
  exact this hx

lemma S_sub_P : (S : Set E3) ⊆ P := subset_convexHull ℝ _

lemma P_convex : Convex ℝ P := convex_convexHull ℝ _


noncomputable def Rr (r v : E3) : E3 :=
  (-(1/2:ℝ)) • v + (1/2:ℝ) • cross r v + ((1/2:ℝ) * ⟪r, v⟫) • r

lemma Rr_eq (r v : E3) : Rr r v = !₂[
    -(1/2) * v 0 + (1/2) * (r 1 * v 2 - r 2 * v 1) + (1/2) * (r 0 * v 0 + r 1 * v 1 + r 2 * v 2) * r 0,
    -(1/2) * v 1 + (1/2) * (r 2 * v 0 - r 0 * v 2) + (1/2) * (r 0 * v 0 + r 1 * v 1 + r 2 * v 2) * r 1,
    -(1/2) * v 2 + (1/2) * (r 0 * v 1 - r 1 * v 0) + (1/2) * (r 0 * v 0 + r 1 * v 1 + r 2 * v 2) * r 2] := by
  apply E3_ext <;> simp [Rr, cross0, cross1, cross2, inner_eq] <;> ring

def corners : Set E3 := {!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1],
  !₂[-1,-1,-1], !₂[-1,1,1], !₂[1,-1,1], !₂[1,1,-1]}

lemma Rr_linear (r : E3) : IsLinearMap ℝ (Rr r) := by
  constructor
  · intro x y; rw [Rr_eq, Rr_eq, Rr_eq]; apply E3_ext <;> simp <;> ring
  · intro c x; rw [Rr_eq, Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc0 (v : E3) : Rr !₂[1,1,1] v = !₂[v 2, v 0, v 1] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc0_S : ∀ s ∈ S, Rr !₂[1,1,1] s ∈ S := S_forall _ (by simp only [Rc0]; simp [S])

lemma Rc1 (v : E3) : Rr !₂[1,-1,-1] v = !₂[-v 2, -v 0, v 1] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc1_S : ∀ s ∈ S, Rr !₂[1,-1,-1] s ∈ S := S_forall _ (by simp only [Rc1]; simp [S])

lemma Rc2 (v : E3) : Rr !₂[-1,1,-1] v = !₂[v 2, -v 0, -v 1] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc2_S : ∀ s ∈ S, Rr !₂[-1,1,-1] s ∈ S := S_forall _ (by simp only [Rc2]; simp [S])

lemma Rc3 (v : E3) : Rr !₂[-1,-1,1] v = !₂[-v 2, v 0, -v 1] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc3_S : ∀ s ∈ S, Rr !₂[-1,-1,1] s ∈ S := S_forall _ (by simp only [Rc3]; simp [S])

lemma Rc4 (v : E3) : Rr !₂[-1,-1,-1] v = !₂[v 1, v 2, v 0] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc4_S : ∀ s ∈ S, Rr !₂[-1,-1,-1] s ∈ S := S_forall _ (by simp only [Rc4]; simp [S])

lemma Rc5 (v : E3) : Rr !₂[-1,1,1] v = !₂[-v 1, v 2, -v 0] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc5_S : ∀ s ∈ S, Rr !₂[-1,1,1] s ∈ S := S_forall _ (by simp only [Rc5]; simp [S])

lemma Rc6 (v : E3) : Rr !₂[1,-1,1] v = !₂[-v 1, -v 2, v 0] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc6_S : ∀ s ∈ S, Rr !₂[1,-1,1] s ∈ S := S_forall _ (by simp only [Rc6]; simp [S])

lemma Rc7 (v : E3) : Rr !₂[1,1,-1] v = !₂[v 1, -v 2, -v 0] := by
  rw [Rr_eq]; apply E3_ext <;> simp <;> ring

lemma Rc7_S : ∀ s ∈ S, Rr !₂[1,1,-1] s ∈ S := S_forall _ (by simp only [Rc7]; simp [S])

lemma corner_props (r : E3) (hr : r ∈ corners) :
    (∀ s ∈ S, Rr r s ∈ S) ∧ (∀ v, Rr r (Rr r (Rr r v)) = v) ∧ (∀ v, ⟪Rr r v, r⟫ = ⟪v, r⟫) ∧
    (∀ v, ‖Rr r v‖ = ‖v‖) ∧ ‖r‖ ^ 2 = 3 := by
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨Rc0_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc0]; apply E3_ext <;> simp
    · simp only [Rc0, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc0]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc1_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc1]; apply E3_ext <;> simp
    · simp only [Rc1, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc1]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc2_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc2]; apply E3_ext <;> simp
    · simp only [Rc2, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc2]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc3_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc3]; apply E3_ext <;> simp
    · simp only [Rc3, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc3]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc4_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc4]; apply E3_ext <;> simp
    · simp only [Rc4, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc4]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc5_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc5]; apply E3_ext <;> simp
    · simp only [Rc5, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc5]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc6_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc6]; apply E3_ext <;> simp
    · simp only [Rc6, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc6]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num
  · refine ⟨Rc7_S, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Rc7]; apply E3_ext <;> simp
    · simp only [Rc7, inner_eq]; simp; ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Rc7]; simp; ring
    · rw [norm_sq_eq]; simp; norm_num


lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma rot_eq (r v : E3) : rotAxis ((√3/3) • r) (2 * Real.pi / 3) v = Rr r v := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Rr_eq]
  unfold rotAxis
  rw [cos_two_pi_div_three, sin_two_pi_div_three]
  apply E3_ext <;> simp [cross0, cross1, cross2, inner_eq]
  · linear_combination ((r 1 * v 2 - r 2 * v 1) + (r 0*v 0+r 1*v 1+r 2*v 2) * r 0)/6 * h3
  · linear_combination ((r 2 * v 0 - r 0 * v 2) + (r 0*v 0+r 1*v 1+r 2*v 2) * r 1)/6 * h3
  · linear_combination ((r 0 * v 1 - r 1 * v 0) + (r 0*v 0+r 1*v 1+r 2*v 2) * r 2)/6 * h3

lemma P_maps (r : E3) (hr : r ∈ corners) : ∀ x ∈ P, Rr r x ∈ P := by
  have : P ⊆ Rr r ⁻¹' P :=
    convexHull_min (fun s hs => S_sub_P ((corner_props r hr).1 s hs))
      (P_convex.is_linear_preimage (Rr_linear r))
  exact fun x hx => this hx

lemma face_pres (r : E3) (hr : r ∈ corners) (l : ℝ) :
    Rr r '' face P (l • r) = face P (l • r) := by
  obtain ⟨_, h3, hin, _, _⟩ := corner_props r hr
  have hsub : ∀ x ∈ face P (l • r), Rr r x ∈ face P (l • r) := by
    intro x hx
    refine ⟨P_maps r hr x hx.1, fun y hy => ?_⟩
    rw [real_inner_smul_right, real_inner_smul_right, hin]
    have := hx.2 y hy
    rwa [real_inner_smul_right, real_inner_smul_right] at this
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
  · intro y hy
    exact ⟨Rr r (Rr r y), hsub _ (hsub _ hy), h3 y⟩

lemma Rr_isometry (r : E3) (hr : r ∈ corners) : Isometry (Rr r) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← (Rr_linear r).map_sub, (corner_props r hr).2.2.2.1]

lemma rot_face (cen : Set E3 → E3) (hcen : IsCentreRule cen) (hpoly : IsConvexPolyhedron P)
    (r : E3) (hr : r ∈ corners) (hu : IsFaceNormal P ((√3/3) • r)) :
    rotAbout (cen (face P ((√3/3) • r))) ((√3/3) • r) (2 * Real.pi / 3) '' face P ((√3/3) • r)
      = face P ((√3/3) • r) := by
  have hfix := hcen P _ hpoly hu (Rr r) (Rr_isometry r hr) (face_pres r hr _)
  have : rotAbout (cen (face P ((√3/3) • r))) ((√3/3) • r) (2 * Real.pi / 3) = Rr r := by
    funext x
    unfold rotAbout
    rw [rot_eq, (Rr_linear r).map_sub, hfix]
    abel
  rw [this, face_pres r hr]

lemma real_key (r0 r1 r2 s0 s1 s2 w0 w1 w2 : ℝ) (hr : w0*r0+w1*r1+w2*r2 = 0)
    (hs : w0*s0+w1*s1+w2*s2 = 0) :
    ((r1*s2 - r2*s1)^2+(r2*s0 - r0*s2)^2+(r0*s1 - r1*s0)^2) * w0
      = (w0*(r1*s2 - r2*s1)+w1*(r2*s0 - r0*s2)+w2*(r0*s1 - r1*s0)) * (r1*s2 - r2*s1) ∧
    ((r1*s2 - r2*s1)^2+(r2*s0 - r0*s2)^2+(r0*s1 - r1*s0)^2) * w1
      = (w0*(r1*s2 - r2*s1)+w1*(r2*s0 - r0*s2)+w2*(r0*s1 - r1*s0)) * (r2*s0 - r0*s2) ∧
    ((r1*s2 - r2*s1)^2+(r2*s0 - r0*s2)^2+(r0*s1 - r1*s0)^2) * w2
      = (w0*(r1*s2 - r2*s1)+w1*(r2*s0 - r0*s2)+w2*(r0*s1 - r1*s0)) * (r0*s1 - r1*s0) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((r2*s0 - r0*s2)*r2 - (r0*s1 - r1*s0)*r1) * hs
      - ((r2*s0 - r0*s2)*s2 - (r0*s1 - r1*s0)*s1) * hr
  · linear_combination ((r0*s1 - r1*s0)*r0 - (r1*s2 - r2*s1)*r2) * hs
      - ((r0*s1 - r1*s0)*s0 - (r1*s2 - r2*s1)*s2) * hr
  · linear_combination ((r1*s2 - r2*s1)*r1 - (r2*s0 - r0*s2)*r0) * hs
      - ((r1*s2 - r2*s1)*s1 - (r2*s0 - r0*s2)*s0) * hr

lemma coll_planes (r s : E3) (b c : ℝ) (h : cross r s ≠ 0) :
    Collinear ℝ {x : E3 | ⟪x, r⟫ = b ∧ ⟪x, s⟫ = c} := by
  rcases Set.eq_empty_or_nonempty {x : E3 | ⟪x, r⟫ = b ∧ ⟪x, s⟫ = c} with he | ⟨p0, hp0⟩
  · rw [he]; exact collinear_empty ℝ E3
  rw [collinear_iff_of_mem hp0]
  refine ⟨cross r s, fun p hp => ?_⟩
  have hN : ‖cross r s‖ ^ 2 ≠ 0 := by positivity
  rw [norm_sq_eq, cross0, cross1, cross2] at hN
  have hr : (p 0 - p0 0)*r 0+(p 1 - p0 1)*r 1+(p 2 - p0 2)*r 2 = 0 := by
    have := hp.1; have := hp0.1; rw [inner_eq] at *; linarith
  have hs : (p 0 - p0 0)*s 0+(p 1 - p0 1)*s 1+(p 2 - p0 2)*s 2 = 0 := by
    have := hp.2; have := hp0.2; rw [inner_eq] at *; linarith
  obtain ⟨k0, k1, k2⟩ := real_key _ _ _ _ _ _ _ _ _ hr hs
  set N := (r 1 * s 2 - r 2 * s 1) ^ 2 + (r 2 * s 0 - r 0 * s 2) ^ 2 + (r 0 * s 1 - r 1 * s 0) ^ 2
  set X := (p 0 - p0 0)*(r 1*s 2 - r 2*s 1)+(p 1 - p0 1)*(r 2*s 0 - r 0*s 2)
    +(p 2 - p0 2)*(r 0*s 1 - r 1*s 0)
  refine ⟨X / N, ?_⟩
  apply E3_ext <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    cross0, cross1, cross2]
  · calc p 0 = (N * (p 0 - p0 0)) / N + p0 0 := by field_simp; ring
      _ = X / N * (r 1 * s 2 - r 2 * s 1) + p0 0 := by rw [k0]; ring
  · calc p 1 = (N * (p 1 - p0 1)) / N + p0 1 := by field_simp; ring
      _ = X / N * (r 2 * s 0 - r 0 * s 2) + p0 1 := by rw [k1]; ring
  · calc p 2 = (N * (p 2 - p0 2)) / N + p0 2 := by field_simp; ring
      _ = X / N * (r 0 * s 1 - r 1 * s 0) + p0 2 := by rw [k2]; ring

lemma cone_lemma (r1 r2 r3 : E3) (b1 b2 b3 : ℝ) (h1 : ∀ x ∈ P, ⟪x, r1⟫ ≤ b1)
    (h2 : ∀ x ∈ P, ⟪x, r2⟫ ≤ b2) (h3 : ∀ x ∈ P, ⟪x, r3⟫ ≤ b3) (v : E3) (hv : v ∈ P)
    (hv1 : ⟪v, r1⟫ = b1) (hv2 : ⟪v, r2⟫ = b2) (hv3 : ⟪v, r3⟫ = b3)
    (c12 : Collinear ℝ {x : E3 | ⟪x, r1⟫ = b1 ∧ ⟪x, r2⟫ = b2})
    (c13 : Collinear ℝ {x : E3 | ⟪x, r1⟫ = b1 ∧ ⟪x, r3⟫ = b3})
    (c23 : Collinear ℝ {x : E3 | ⟪x, r2⟫ = b2 ∧ ⟪x, r3⟫ = b3})
    (u : E3) (l1 l2 l3 : ℝ) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hu : u = l1 • r1 + l2 • r2 + l3 • r3) (hnc : ¬ Collinear ℝ (face P u)) :
    u = l1 • r1 ∨ u = l2 • r2 ∨ u = l3 • r3 := by
  have key : ∀ x ∈ face P u, l1 * (b1 - ⟪x, r1⟫) = 0 ∧ l2 * (b2 - ⟪x, r2⟫) = 0 ∧
      l3 * (b3 - ⟪x, r3⟫) = 0 := by
    intro x hx
    have hxv := hx.2 v hv
    rw [hu] at hxv
    simp only [inner_add_right, real_inner_smul_right] at hxv
    have p1 := mul_nonneg hl1 (sub_nonneg.2 (h1 x hx.1))
    have p2 := mul_nonneg hl2 (sub_nonneg.2 (h2 x hx.1))
    have p3 := mul_nonneg hl3 (sub_nonneg.2 (h3 x hx.1))
    rw [hv1, hv2, hv3] at hxv
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have sub : ∀ (ri rj : E3) (bi bj li lj : ℝ), li ≠ 0 → lj ≠ 0 →
      (∀ x ∈ face P u, li * (bi - ⟪x, ri⟫) = 0 ∧ lj * (bj - ⟪x, rj⟫) = 0) →
      face P u ⊆ {x : E3 | ⟪x, ri⟫ = bi ∧ ⟪x, rj⟫ = bj} := by
    intro ri rj bi bj li lj hi hj hk x hx
    obtain ⟨e1, e2⟩ := hk x hx
    rcases mul_eq_zero.1 e1 with e | e
    · exact absurd e hi
    rcases mul_eq_zero.1 e2 with e' | e'
    · exact absurd e' hj
    exact ⟨by linarith, by linarith⟩
  by_cases z1 : l1 = 0 <;> by_cases z2 : l2 = 0 <;> by_cases z3 : l3 = 0
  · left; rw [hu, z1, z2, z3]; simp
  · right; right; rw [hu, z1, z2]; simp
  · right; left; rw [hu, z1, z3]; simp
  · exact absurd (c23.subset (sub r2 r3 b2 b3 l2 l3 z2 z3
      (fun x hx => ⟨(key x hx).2.1, (key x hx).2.2⟩))) hnc
  · left; rw [hu, z2, z3]; simp
  · exact absurd (c13.subset (sub r1 r3 b1 b3 l1 l3 z1 z3
      (fun x hx => ⟨(key x hx).1, (key x hx).2.2⟩))) hnc
  · exact absurd (c12.subset (sub r1 r2 b1 b2 l1 l2 z1 z2
      (fun x hx => ⟨(key x hx).1, (key x hx).2.1⟩))) hnc
  · exact absurd (c12.subset (sub r1 r2 b1 b2 l1 l2 z1 z2
      (fun x hx => ⟨(key x hx).1, (key x hx).2.1⟩))) hnc

lemma unit_scale (r : E3) (hr : r ∈ corners) (u : E3) {l : ℝ} (hl : 0 ≤ l) (hu : u = l • r)
    (hn : ‖u‖ = 1) : u = (√3/3) • r := by
  have h3 := (corner_props r hr).2.2.2.2
  have hn2 : ‖u‖ ^ 2 = 1 := by rw [hn]; norm_num
  rw [hu, norm_smul, mul_pow, h3, Real.norm_eq_abs, sq_abs] at hn2
  have hs : (√3/3) ^ 2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have : l = √3/3 := by
    exact (sq_eq_sq₀ hl (by positivity : (0:ℝ) ≤ √3/3)).1 (by rw [hs]; linarith)
  rw [hu, this]

lemma cross_ne (r s : E3) (h : cross r s 0 ≠ 0 ∨ cross r s 1 ≠ 0 ∨ cross r s 2 ≠ 0) :
    cross r s ≠ 0 := by
  intro e; rw [e] at h; simp at h
lemma hP0 : ∀ x ∈ P, ⟪x, !₂[1,1,1]⟫ ≤ 5 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP1 : ∀ x ∈ P, ⟪x, !₂[1,-1,-1]⟫ ≤ 5 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP2 : ∀ x ∈ P, ⟪x, !₂[-1,1,-1]⟫ ≤ 5 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP3 : ∀ x ∈ P, ⟪x, !₂[-1,-1,1]⟫ ≤ 5 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP4 : ∀ x ∈ P, ⟪x, !₂[-1,-1,-1]⟫ ≤ 3 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP5 : ∀ x ∈ P, ⟪x, !₂[-1,1,1]⟫ ≤ 3 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP6 : ∀ x ∈ P, ⟪x, !₂[1,-1,1]⟫ ≤ 3 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma hP7 : ∀ x ∈ P, ⟪x, !₂[1,1,-1]⟫ ≤ 3 :=
  P_le _ _ (S_forall _ (by simp [inner_eq]; norm_num))

lemma fan (a b c : ℝ) :
    (0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*b ∧ 0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*b + (1/2:ℝ)*c) ∨
    (0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*b + (-1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*b + (-1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*c ∧ 0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*b + (1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*b ∧ 0 ≤ (1/2:ℝ)*b + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*c) ∨
    (0 ≤ (1/2:ℝ)*b + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*b + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*b + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*b ∧ 0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*c) ∨
    (0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*c ∧ 0 ≤ (-1/2:ℝ)*b + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*b) ∨
    (0 ≤ (1/2:ℝ)*b + (1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (1/2:ℝ)*c ∧ 0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*b) ∨
    (0 ≤ (-1/2:ℝ)*a + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*b + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*b) ∨
    (0 ≤ (-1/2:ℝ)*b + (-1/2:ℝ)*c ∧ 0 ≤ (1/2:ℝ)*a + (-1/2:ℝ)*c ∧ 0 ≤ (-1/2:ℝ)*a + (1/2:ℝ)*b) := by
  rcases le_total 0 (a+b) with h1|h1 <;> rcases le_total 0 (a-b) with h2|h2 <;>
  rcases le_total 0 (a+c) with h3|h3 <;> rcases le_total 0 (a-c) with h4|h4 <;>
  rcases le_total 0 (b+c) with h5|h5 <;> rcases le_total 0 (b-c) with h6|h6 <;>
  first
  | (refine Or.inl ⟨?_,?_,?_⟩ <;> linarith)
  | (refine Or.inr (Or.inl ⟨?_,?_,?_⟩) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩))))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)))))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩))))))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)))))))))) <;> linarith)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨?_,?_,?_⟩))))))))))) <;> linarith)

lemma cone0 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1 ∧ 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 1 + (1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[1,-1,1] !₂[1,1,-1] !₂[1,1,1] _ _ _ hP6 hP7 hP0 !₂[3,1,1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone1 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[1,-1,1] !₂[1,1,-1] !₂[1,-1,-1] _ _ _ hP6 hP7 hP1 !₂[3,-1,-1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone2 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[-1,1,1] !₂[-1,1,-1] _ _ _ hP4 hP5 hP2 !₂[-3,1,-1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone3 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 1 + (1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[-1,1,1] !₂[-1,-1,1] _ _ _ hP4 hP5 hP3 !₂[-3,-1,1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone4 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 1 ∧ 0 ≤ (1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,1,1] !₂[1,1,-1] !₂[1,1,1] _ _ _ hP5 hP7 hP0 !₂[1,3,1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone5 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (1/2:ℝ)*u 1 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,1,1] !₂[1,1,-1] !₂[-1,1,-1] _ _ _ hP5 hP7 hP2 !₂[-1,3,-1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone6 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 1 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[1,-1,1] !₂[1,-1,-1] _ _ _ hP4 hP6 hP1 !₂[1,-3,-1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone7 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 2) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[1,-1,1] !₂[-1,-1,1] _ _ _ hP4 hP6 hP3 !₂[-1,-3,1]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone8 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 2 ∧ 0 ≤ (-1/2:ℝ)*u 1 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 1) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,1,1] !₂[1,-1,1] !₂[1,1,1] _ _ _ hP5 hP6 hP0 !₂[1,1,3]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone9 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (1/2:ℝ)*u 1 + (1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (1/2:ℝ)*u 2 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,1,1] !₂[1,-1,1] !₂[-1,-1,1] _ _ _ hP5 hP6 hP3 !₂[-1,-1,3]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone10 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 1) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[1,1,-1] !₂[1,-1,-1] _ _ _ hP4 hP7 hP1 !₂[1,-1,-3]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma cone11 (u : E3) (hu : IsFaceNormal P u) (h : 0 ≤ (-1/2:ℝ)*u 1 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (1/2:ℝ)*u 0 + (-1/2:ℝ)*u 2 ∧ 0 ≤ (-1/2:ℝ)*u 0 + (1/2:ℝ)*u 1) :
    ∃ r ∈ corners, u = (√3/3) • r := by
  rcases cone_lemma !₂[-1,-1,-1] !₂[1,1,-1] !₂[-1,1,-1] _ _ _ hP4 hP7 hP2 !₂[-1,1,-3]
      (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
      (by simp [inner_eq] <;> norm_num)
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num)))
      (coll_planes _ _ _ _ (cross_ne _ _ (by simp [cross0, cross1, cross2] <;> norm_num))) u _ _ _ h.1 h.2.1 h.2.2
      (by apply E3_ext <;> simp <;> ring) hu.2 with e|e|e
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.1 e hu.1⟩
  · exact ⟨_, by simp [corners], unit_scale _ (by simp [corners]) _ h.2.2 e hu.1⟩

lemma classify (u : E3) (hu : IsFaceNormal P u) : ∃ r ∈ corners, u = (√3/3) • r := by
  rcases fan (u 0) (u 1) (u 2) with h|h|h|h|h|h|h|h|h|h|h|h
  exacts [cone0 u hu h, cone1 u hu h, cone2 u hu h, cone3 u hu h, cone4 u hu h, cone5 u hu h, cone6 u hu h, cone7 u hu h, cone8 u hu h, cone9 u hu h, cone10 u hu h, cone11 u hu h]

lemma not_coll (p q w : E3) (h : (q 0 - p 0)*(w 1 - p 1) - (q 1 - p 1)*(w 0 - p 0) ≠ 0) :
    ¬ Collinear ℝ ({p, q, w} : Set E3) := by
  intro hc
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨t1, e1⟩ := hv q (by simp)
  obtain ⟨t2, e2⟩ := hv w (by simp)
  apply h; rw [e1, e2]; simp; ring

lemma mem_face (r : E3) (b : ℝ) (hb : ∀ x ∈ P, ⟪x, r⟫ ≤ b) (s : E3) (hs : s ∈ P) (hsr : ⟪s, r⟫ = b)
    (c : ℝ) (hc : 0 < c) : s ∈ face P (c • r) := by
  refine ⟨hs, fun y hy => ?_⟩
  rw [real_inner_smul_right, real_inner_smul_right, hsr]
  exact mul_le_mul_of_nonneg_left (hb y hy) hc.le

lemma hex_normal (r : E3) (hr : r ∈ corners) (hb : ∀ x ∈ P, ⟪x, r⟫ ≤ 3) (p q w : E3)
    (hp : p ∈ P) (hq : q ∈ P) (hw : w ∈ P) (hp' : ⟪p, r⟫ = 3) (hq' : ⟪q, r⟫ = 3) (hw' : ⟪w, r⟫ = 3)
    (h : (q 0 - p 0)*(w 1 - p 1) - (q 1 - p 1)*(w 0 - p 0) ≠ 0) :
    IsFaceNormal P ((√3/3) • r) := by
  refine ⟨?_, fun hc => not_coll p q w h (hc.subset ?_)⟩
  · have h3 := (corner_props r hr).2.2.2.2
    have : ‖(√3/3) • r‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, h3, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hn := norm_nonneg ((√3/3) • r)
    nlinarith
  · have hc3 : (0:ℝ) < √3/3 := by positivity
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_face r 3 hb _ hp hp' _ hc3
    · exact mem_face r 3 hb _ hq hq' _ hc3
    · exact mem_face r 3 hb _ hw hw' _ hc3

lemma extreme_crit (w : E3) (m : ℝ) (hw : w ∈ P) (hb : ∀ x ∈ P, ⟪x, w⟫ ≤ m) (hm : ⟪w, w⟫ = m)
    (hk : ∀ x ∈ P, ⟪x, w⟫ = m → x = w) : w ∈ P.extremePoints ℝ := by
  rw [← hm] at hb hk
  rw [mem_extremePoints]
  refine ⟨hw, fun x1 h1 x2 h2 hseg => ?_⟩
  obtain ⟨a, b, ha, hb', hab, e⟩ := hseg
  have i1 := hb x1 h1
  have i2 := hb x2 h2
  have hc : ⟪a • x1 + b • x2, w⟫ = a * ⟪x1, w⟫ + b * ⟪x2, w⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [e] at hc
  have hs : a * (⟪w, w⟫ - ⟪x1, w⟫) + b * (⟪w, w⟫ - ⟪x2, w⟫) = 0 := by
    linear_combination ⟪w, w⟫ * hab + hc
  have p1 := mul_nonneg ha.le (sub_nonneg.2 i1)
  have p2 := mul_nonneg hb'.le (sub_nonneg.2 i2)
  have z1 : a * (⟪w, w⟫ - ⟪x1, w⟫) = 0 := by linarith
  have z2 : b * (⟪w, w⟫ - ⟪x2, w⟫) = 0 := by linarith
  have q1 : ⟪x1, w⟫ = ⟪w, w⟫ := by
    rcases mul_eq_zero.1 z1 with h | h
    · exact absurd h ha.ne'
    · linarith
  have q2 : ⟪x2, w⟫ = ⟪w, w⟫ := by
    rcases mul_eq_zero.1 z2 with h | h
    · exact absurd h hb'.ne'
    · linarith
  exact ⟨hk x1 h1 q1, hk x2 h2 q2⟩

lemma hexN4 : IsFaceNormal P ((√3/3) • !₂[-1,-1,-1]) :=
  hex_normal _ (by simp [corners]) hP4 !₂[1,-3,-1] !₂[1,-1,-3] !₂[-3,1,-1] (S_sub_P (by simp [S])) (S_sub_P (by simp [S]))
    (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
    (by simp <;> norm_num)

lemma hexN5 : IsFaceNormal P ((√3/3) • !₂[-1,1,1]) :=
  hex_normal _ (by simp [corners]) hP5 !₂[1,3,1] !₂[1,1,3] !₂[-3,1,-1] (S_sub_P (by simp [S])) (S_sub_P (by simp [S]))
    (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
    (by simp <;> norm_num)

lemma hexN6 : IsFaceNormal P ((√3/3) • !₂[1,-1,1]) :=
  hex_normal _ (by simp [corners]) hP6 !₂[3,1,1] !₂[1,1,3] !₂[3,-1,-1] (S_sub_P (by simp [S])) (S_sub_P (by simp [S]))
    (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
    (by simp <;> norm_num)

lemma hexN7 : IsFaceNormal P ((√3/3) • !₂[1,1,-1]) :=
  hex_normal _ (by simp [corners]) hP7 !₂[3,1,1] !₂[1,3,1] !₂[3,-1,-1] (S_sub_P (by simp [S])) (S_sub_P (by simp [S]))
    (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num) (by simp [inner_eq] <;> norm_num)
    (by simp <;> norm_num)

lemma vertex_in_hex : ∀ s ∈ S, ∃ r ∈ corners, IsFaceNormal P ((√3/3) • r) ∧ s ∈ face P ((√3/3) • r) :=
  S_forall _ ⟨⟨!₂[1,-1,1], by simp [corners], hexN6, mem_face _ _ hP6 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,1,1], by simp [corners], hexN5, mem_face _ _ hP5 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,1,1], by simp [corners], hexN5, mem_face _ _ hP5 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[1,-1,1], by simp [corners], hexN6, mem_face _ _ hP6 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,1,1], by simp [corners], hexN5, mem_face _ _ hP5 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,-1,-1], by simp [corners], hexN4, mem_face _ _ hP4 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩,
    ⟨!₂[-1,1,1], by simp [corners], hexN5, mem_face _ _ hP5 _ (S_sub_P (by simp [S])) (by simp [inner_eq] <;> norm_num) _ (by positivity)⟩⟩

lemma ext0 : !₂[3,1,1] ∈ P.extremePoints ℝ := by
  apply extreme_crit _ 11 (S_sub_P (by simp [S])) (P_le _ _ (S_forall _ (by simp only [inner_eq]; simp <;> norm_num)))
    (by simp only [inner_eq]; simp <;> norm_num)
  intro x hx hxw
  have e0 := P_le !₂[(7/2:ℝ),(1:ℝ),(1:ℝ)] (25/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e1 := P_le !₂[(5/2:ℝ),(1:ℝ),(1:ℝ)] (19/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e2 := P_le !₂[(3:ℝ),(3/2:ℝ),(1:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e3 := P_le !₂[(3:ℝ),(1/2:ℝ),(1:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e4 := P_le !₂[(3:ℝ),(1:ℝ),(3/2:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e5 := P_le !₂[(3:ℝ),(1:ℝ),(1/2:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  simp [inner_eq] at hxw e0 e1 e2 e3 e4 e5
  apply E3_ext <;> simp <;> linarith

lemma ext1 : !₂[1,3,1] ∈ P.extremePoints ℝ := by
  apply extreme_crit _ 11 (S_sub_P (by simp [S])) (P_le _ _ (S_forall _ (by simp only [inner_eq]; simp <;> norm_num)))
    (by simp only [inner_eq]; simp <;> norm_num)
  intro x hx hxw
  have e0 := P_le !₂[(3/2:ℝ),(3:ℝ),(1:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e1 := P_le !₂[(1/2:ℝ),(3:ℝ),(1:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e2 := P_le !₂[(1:ℝ),(7/2:ℝ),(1:ℝ)] (25/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e3 := P_le !₂[(1:ℝ),(5/2:ℝ),(1:ℝ)] (19/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e4 := P_le !₂[(1:ℝ),(3:ℝ),(3/2:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e5 := P_le !₂[(1:ℝ),(3:ℝ),(1/2:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  simp [inner_eq] at hxw e0 e1 e2 e3 e4 e5
  apply E3_ext <;> simp <;> linarith

lemma ext2 : !₂[3,-1,-1] ∈ P.extremePoints ℝ := by
  apply extreme_crit _ 11 (S_sub_P (by simp [S])) (P_le _ _ (S_forall _ (by simp only [inner_eq]; simp <;> norm_num)))
    (by simp only [inner_eq]; simp <;> norm_num)
  intro x hx hxw
  have e0 := P_le !₂[(7/2:ℝ),(-1:ℝ),(-1:ℝ)] (25/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e1 := P_le !₂[(5/2:ℝ),(-1:ℝ),(-1:ℝ)] (19/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e2 := P_le !₂[(3:ℝ),(-1/2:ℝ),(-1:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e3 := P_le !₂[(3:ℝ),(-3/2:ℝ),(-1:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e4 := P_le !₂[(3:ℝ),(-1:ℝ),(-1/2:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e5 := P_le !₂[(3:ℝ),(-1:ℝ),(-3/2:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  simp [inner_eq] at hxw e0 e1 e2 e3 e4 e5
  apply E3_ext <;> simp <;> linarith

lemma ext3 : !₂[-1,3,-1] ∈ P.extremePoints ℝ := by
  apply extreme_crit _ 11 (S_sub_P (by simp [S])) (P_le _ _ (S_forall _ (by simp only [inner_eq]; simp <;> norm_num)))
    (by simp only [inner_eq]; simp <;> norm_num)
  intro x hx hxw
  have e0 := P_le !₂[(-1/2:ℝ),(3:ℝ),(-1:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e1 := P_le !₂[(-3/2:ℝ),(3:ℝ),(-1:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e2 := P_le !₂[(-1:ℝ),(7/2:ℝ),(-1:ℝ)] (25/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e3 := P_le !₂[(-1:ℝ),(5/2:ℝ),(-1:ℝ)] (19/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e4 := P_le !₂[(-1:ℝ),(3:ℝ),(-1/2:ℝ)] (21/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  have e5 := P_le !₂[(-1:ℝ),(3:ℝ),(-3/2:ℝ)] (23/2:ℝ) (S_forall _ (by simp [inner_eq] <;> norm_num)) x hx
  simp [inner_eq] at hxw e0 e1 e2 e3 e4 e5
  apply E3_ext <;> simp <;> linarith

lemma mid (p q : E3) (hp : p ∈ P) (hq : q ∈ P) : (1/2:ℝ) • p + (1/2:ℝ) • q ∈ P :=
  P_convex hp hq (by norm_num) (by norm_num) (by norm_num)

lemma seg (A B : E3) (hA : A ∈ P) (hB : B ∈ P) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    ((1+t)/2) • A + ((1-t)/2) • B ∈ P :=
  P_convex hA hB (by linarith) (by linarith) (by ring)

lemma vmid (p q m : E3) (hp : p ∈ S) (hq : q ∈ S) (hm : (1/2:ℝ) • p + (1/2:ℝ) • q = m) : m ∈ P := by
  rw [← hm]; exact mid p q (S_sub_P hp) (S_sub_P hq)

lemma interior_P : (interior P).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) ?_)⟩
  intro x hx
  have hn : ‖x‖ < 1 := by simpa using hx
  have hsq := norm_sq_eq x
  have hn2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have a0 : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have b0 : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have a1 : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have b1 : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have a2 : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0)]
  have b2 : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0)]
  have A0 : (!₂[3,0,0] : E3) ∈ P := vmid !₂[3,1,1] !₂[3,-1,-1] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have B0 : (!₂[-3,0,0] : E3) ∈ P := vmid !₂[-3,1,-1] !₂[-3,-1,1] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have A1 : (!₂[0,3,0] : E3) ∈ P := vmid !₂[1,3,1] !₂[-1,3,-1] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have B1 : (!₂[0,-3,0] : E3) ∈ P := vmid !₂[-1,-3,1] !₂[1,-3,-1] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have A2 : (!₂[0,0,3] : E3) ∈ P := vmid !₂[1,1,3] !₂[-1,-1,3] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have B2 : (!₂[0,0,-3] : E3) ∈ P := vmid !₂[1,-1,-3] !₂[-1,1,-3] _ (by simp [S]) (by simp [S])
    (by apply E3_ext <;> simp <;> norm_num)
  have y0 := seg _ _ A0 B0 (x 0) a0 b0
  have y1 := seg _ _ A1 B1 (x 1) a1 b1
  have y2 := seg _ _ A2 B2 (x 2) a2 b2
  have y12 := mid _ _ y1 y2
  have := P_convex y0 y12 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  convert this using 1
  apply E3_ext <;> simp <;> ring

lemma hpoly : IsConvexPolyhedron P := ⟨S, rfl, interior_P⟩

lemma not_delta : ¬ IsDeltahedron P := by
  intro hD
  obtain ⟨a, b, c, hF, -, -⟩ := hD _ hexN7
  have hc3 : (0:ℝ) < √3/3 := by positivity
  have key : ∀ w ∈ S, w ∈ P.extremePoints ℝ → ⟪w, !₂[1,1,-1]⟫ = 3 → w = a ∨ w = b ∨ w = c := by
    intro w hw he hw3
    have hf : w ∈ face P ((√3/3) • !₂[1,1,-1]) := mem_face _ _ hP7 _ (S_sub_P hw) hw3 _ hc3
    have : w ∈ (face P ((√3/3) • !₂[1,1,-1])).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (fun y hy => hy.1) ⟨hf, he⟩
    rw [hF] at this
    have := extremePoints_convexHull_subset this
    simpa using this
  have h1 := key _ (by simp [S]) ext0 (by simp only [inner_eq]; simp <;> norm_num)
  have h2 := key _ (by simp [S]) ext1 (by simp only [inner_eq]; simp <;> norm_num)
  have h3 := key _ (by simp [S]) ext2 (by simp only [inner_eq]; simp <;> norm_num)
  have h4 := key _ (by simp [S]) ext3 (by simp only [inner_eq]; simp <;> norm_num)
  have ne : ∀ p q : E3, p 0 ≠ q 0 ∨ p 1 ≠ q 1 → p ≠ q := by
    rintro p q (h|h) rfl <;> exact h rfl
  have d12 : (!₂[3,1,1] : E3) ≠ !₂[1,3,1] := ne _ _ (by simp)
  have d13 : (!₂[3,1,1] : E3) ≠ !₂[3,-1,-1] := ne _ _ (by simp <;> norm_num)
  have d14 : (!₂[3,1,1] : E3) ≠ !₂[-1,3,-1] := ne _ _ (by simp <;> norm_num)
  have d23 : (!₂[1,3,1] : E3) ≠ !₂[3,-1,-1] := ne _ _ (by simp <;> norm_num)
  have d24 : (!₂[1,3,1] : E3) ≠ !₂[-1,3,-1] := ne _ _ (by simp <;> norm_num)
  have d34 : (!₂[3,-1,-1] : E3) ≠ !₂[-1,3,-1] := ne _ _ (by simp <;> norm_num)
  rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> rcases h3 with h3|h3|h3 <;>
    rcases h4 with h4|h4|h4 <;>
    first
    | exact d12 (h1.trans h2.symm) | exact d13 (h1.trans h3.symm) | exact d14 (h1.trans h4.symm)
    | exact d23 (h2.trans h3.symm) | exact d24 (h2.trans h4.symm) | exact d34 (h3.trans h4.symm)

lemma twist_eq (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) P = P := by
  unfold twist
  apply Set.Subset.antisymm
  · apply convexHull_min _ P_convex
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨u, hu, hy⟩ := hy
    obtain ⟨r, hr, rfl⟩ := classify u hu
    rw [rot_face cen hcen hpoly r hr hu] at hy
    exact hy.1
  · show convexHull ℝ (S : Set E3) ⊆ _
    apply convexHull_mono
    intro s hs
    obtain ⟨r, hr, hfn, hsf⟩ := vertex_in_hex s hs
    simp only [Set.mem_iUnion]
    exact ⟨_, hfn, by rw [rot_face cen hcen hpoly r hr hfn]; exact hsf⟩

theorem final_result : ∃ P₀ : Set E3, IsConvexPolyhedron P₀ ∧ ¬ IsDeltahedron P₀ ∧
      ∀ cen : Set E3 → E3, IsCentreRule cen →
        ∃ k : ℕ, 1 ≤ k ∧ IsSimilar P₀ ((twist cen (2 * Real.pi / 3))^[k] P₀) := by
  refine ⟨P, hpoly, not_delta, fun cen hcen => ⟨1, le_rfl, ?_⟩⟩
  rw [Function.iterate_one, twist_eq cen hcen]
  refine ⟨1, one_pos, AffineIsometryEquiv.refl ℝ E3, by simp, by simp⟩

end OMA.S_mo_336522

theorem OMA.solution : type_of% @OMA.S_mo_336522.main := OMA.S_mo_336522.final_result
