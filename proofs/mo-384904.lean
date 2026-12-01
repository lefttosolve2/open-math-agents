import OMAStatements.S_mo_384904

-- Problem: mo-384904 (statement written in this run, statements/mo-384904.lean)
-- Credit: @julianibarz

open Set

namespace WidthBisection

abbrev Plane := EuclideanSpace ℝ (Fin 2)

open OMA.S_mo_384904

lemma least_width_empty : leastWidth ∅ = 0 := by
  rw [leastWidth]
  have hs : (Metric.sphere (0 : Plane) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  have h : directionalWidth (∅ : Set Plane) = fun _ => 0 := by
    funext u
    simp [directionalWidth]
  have himage : (fun _ : Plane => (0 : ℝ)) '' Metric.sphere 0 1 = {0} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_singleton _
    · rintro rfl
      obtain ⟨u, hu⟩ := hs
      exact ⟨u, hu, rfl⟩
  rw [h, himage]
  simp

lemma extrema (K : Set Plane) (hc : IsCompact K) (hn : K.Nonempty) (u : Plane) :
    ∃ a ∈ K, ∃ b ∈ K,
      (∀ z ∈ K, inner ℝ u a ≤ inner ℝ u z ∧ inner ℝ u z ≤ inner ℝ u b) ∧
      directionalWidth K u = inner ℝ u b - inner ℝ u a := by
  let f := fun x : Plane => inner ℝ u x
  have hf : Continuous f := continuous_const.inner continuous_id
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hLower : IsLeast (f '' K) (f a) :=
    ⟨⟨a, ha, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin hz⟩
  have hUpper : IsGreatest (f '' K) (f b) :=
    ⟨⟨b, hb, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  exact ⟨a, ha, b, hb, fun z hz => ⟨hmin hz, hmax hz⟩,
    congrArg₂ (· - ·) hUpper.csSup_eq hLower.csInf_eq⟩

lemma least_le_direction (K : Set Plane) (hc : IsCompact K) (hn : K.Nonempty)
    (u : Plane) (hu : u ∈ Metric.sphere (0 : Plane) 1) :
    leastWidth K ≤ directionalWidth K u := by
  unfold leastWidth
  refine csInf_le ?_ (mem_image_of_mem _ hu)
  refine ⟨0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha, b, hb, hab, hw⟩ := extrema K hc hn v
  rw [hw, sub_nonneg]
  exact (hab a ha).2

end WidthBisection

open Set

namespace Reuleaux384904

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def corner (i : Fin 3) : Plane :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]] i

noncomputable def edge (a b : Fin 3) : Plane := corner b - corner a

lemma coord_inner (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma coord_norm (x : Plane) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, coord_inner]
  ring

lemma sqrt_three_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

@[simp] lemma c00 : (corner 0) 0 = 0 := rfl
@[simp] lemma c01 : (corner 0) 1 = 0 := rfl
@[simp] lemma c10 : (corner 1) 0 = 1 := rfl
@[simp] lemma c11 : (corner 1) 1 = 0 := rfl
@[simp] lemma c20 : (corner 2) 0 = 1/2 := rfl
@[simp] lemma c21 : (corner 2) 1 = Real.sqrt 3/2 := rfl

lemma enum_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  exact h i

lemma edge_coord (a b : Fin 3) (j : Fin 2) : (edge a b) j = corner b j - corner a j := rfl

lemma edge_norm (a b : Fin 3) (hab : a ≠ b) : ‖edge a b‖ = 1 := by
  have hn := norm_nonneg (edge a b)
  have h := coord_norm (edge a b)
  simp only [edge_coord] at h
  rcases enum_three a with rfl | rfl | rfl <;> rcases enum_three b with rfl | rfl | rfl <;>
    try contradiction
  all_goals
    simp only [c00, c01, c10, c11, c20, c21] at h
    nlinarith only [h, hn, sqrt_three_sq]

-- Express the inner product using projections onto the two unit edges at a corner.
lemma edge_inner (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Plane) :
    inner ℝ x y =
      (2 / 3 : ℝ) * ((2 * inner ℝ (edge a b) x - inner ℝ (edge a c) x) * inner ℝ (edge a b) y +
        (2 * inner ℝ (edge a c) x - inner ℝ (edge a b) x) * inner ℝ (edge a c) y) := by
  simp only [coord_inner, edge_coord]
  rcases enum_three a with rfl | rfl | rfl <;> rcases enum_three b with rfl | rfl | rfl <;>
    rcases enum_three c with rfl | rfl | rfl <;> try contradiction
  all_goals
    simp only [c00, c01, c10, c11, c20, c21]
    ring_nf
    rw [sqrt_three_sq]
    ring

lemma edge_sq (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Plane) :
    ‖x‖^2 = (4 / 3 : ℝ) * ((inner ℝ (edge a b) x)^2 +
      (inner ℝ (edge a c) x)^2 - inner ℝ (edge a b) x * inner ℝ (edge a c) x) := by
  rw [← real_inner_self_eq_norm_sq, edge_inner a b c hab hac hbc x x]
  ring

noncomputable def body : Set Plane := ⋂ i, Metric.closedBall (corner i) 1

lemma body_convex : Convex ℝ body :=
  convex_iInter fun i => convex_closedBall (corner i) 1

lemma body_compact : IsCompact body := by
  apply (isCompact_closedBall (corner 0) 1).of_isClosed_subset
  · exact isClosed_iInter fun _ => Metric.isClosed_closedBall
  · exact iInter_subset _ 0

lemma mem_body {x : Plane} : x ∈ body ↔ ∀ i, ‖x - corner i‖ ≤ 1 := by
  simp only [body, mem_iInter, Metric.mem_closedBall, dist_eq_norm]

lemma corner_mem_body (a : Fin 3) : corner a ∈ body := by
  rw [mem_body]
  intro b
  by_cases h : b = a
  · simp [h]
  · exact (edge_norm b a h).le

lemma edge_lower {x : Plane} (hx : x ∈ body) {a b : Fin 3} (hab : a ≠ b) :
    ‖x - corner a‖ ^ 2 / 2 ≤ inner ℝ (edge a b) (x - corner a) := by
  have hsub : x - corner b = (x - corner a) - edge a b := by
    simp only [edge]
    abel
  have hb := (mem_body.mp hx) b
  rw [hsub] at hb
  have hnorm := norm_sub_sq_real (x - corner a) (edge a b)
  rw [edge_norm a b hab, real_inner_comm (edge a b) (x - corner a)] at hnorm
  nlinarith only [hnorm, hb, norm_nonneg ((x - corner a) - edge a b)]

lemma dot_upper {u z : Plane} (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 1) :
    inner ℝ u z ≤ 1 := by
  exact (real_inner_le_norm u z).trans (by simpa [hu] using hz)

lemma unit_eq_of_dot {u z : Plane} (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 1)
    (h : inner ℝ u z = 1) : u = z := by
  have hh := norm_sub_sq_real u z
  rw [hu, h] at hh
  have hn : ‖u - z‖ = 0 := by
    nlinarith only [hh, hz, norm_nonneg z, norm_nonneg (u-z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma third_corner (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, a ≠ c ∧ b ≠ c ∧ ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
  have h : ∀ a b : Fin 3, a ≠ b →
      ∃ c : Fin 3, a ≠ c ∧ b ≠ c ∧ ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by decide
  exact h a b hab

-- The disks of radius two thirds about the corners cover the Reuleaux triangle.
lemma cover_corners (x : Plane) (hx : x ∈ body) : ∃ a, ‖x - corner a‖ < 2 / 3 := by
  obtain ⟨a, ha⟩ := Finite.exists_min (fun i : Fin 3 => ‖x - corner i‖)
  obtain ⟨b, hab⟩ : ∃ b : Fin 3, a ≠ b := by
    by_cases h : a = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, h⟩
  obtain ⟨c, hac, hbc, _⟩ := third_corner a b hab
  let z := x - corner a
  have bounds (i : Fin 3) (hi : a ≠ i) :
      0 ≤ inner ℝ (edge a i) z ∧ inner ℝ (edge a i) z ≤ 1 / 2 := by
    have hsub : x - corner i = z - edge a i := by
      simp only [z, edge]
      abel
    have hi' := ha i
    change ‖z‖ ≤ ‖x - corner i‖ at hi'
    rw [hsub] at hi'
    have hsq := norm_sub_sq_real z (edge a i)
    rw [edge_norm a i hi, real_inner_comm (edge a i) z] at hsq
    exact ⟨(by positivity : 0 ≤ ‖x - corner a‖^2 / 2).trans (edge_lower hx hi),
      by nlinarith only [hi', hsq, norm_nonneg z, norm_nonneg (z - edge a i)]⟩
  obtain ⟨hp, hp'⟩ := bounds b hab
  obtain ⟨hq, hq'⟩ := bounds c hac
  have he := edge_sq a b c hab hac hbc z
  refine ⟨a, ?_⟩
  change ‖z‖ < 2 / 3
  rcases le_total (inner ℝ (edge a b) z) (inner ℝ (edge a c) z) with hpq | hqp
  · have hs : (inner ℝ (edge a c) z)^2 ≤ (1/2 : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ 1/2 + inner ℝ (edge a c) z by linarith)]
    nlinarith only [he, hp, hq, hs, mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hpq),
      norm_nonneg z]
  · have hs : (inner ℝ (edge a b) z)^2 ≤ (1/2 : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 1/2 + inner ℝ (edge a b) z by linarith)]
    nlinarith only [he, hp, hq, hs, mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hqp),
      norm_nonneg z]


lemma order_three (f : Fin 3 → ℝ) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a ≤ f b ∧ f b ≤ f c := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨1, 0, 2, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩

lemma other_eq (a b c i : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    i = a ∨ i = b ∨ i = c := by
  have h : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i = a ∨ i = b ∨ i = c := by decide
  exact h a b c i hab hac hbc

-- The two edge projections identify the corner and its opposite support point.
lemma support_positive (u : Plane) (hu : ‖u‖ = 1)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 ≤ inner ℝ (edge a b) u)
    (hord : inner ℝ (edge a b) u ≤ inner ℝ (edge a c) u)
    (hdom : inner ℝ (edge a c) u ≤ 2 * inner ℝ (edge a b) u) :
    corner a + u ∈ body ∧
      (∀ x ∈ body, inner ℝ u (corner a) ≤ inner ℝ u x ∧
        inner ℝ u x ≤ inner ℝ u (corner a) + 1) ∧
      (∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) → x = corner a) ∧
      (∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) + 1 → x = corner a + u) := by
  let p := inner ℝ (edge a b) u
  let q := inner ℝ (edge a c) u
  have hnorm := edge_sq a b c hab hac hbc u
  rw [hu] at hnorm
  change (1 : ℝ)^2 = (4 / 3 : ℝ) * (p^2 + q^2 - p*q) at hnorm
  change 0 ≤ p at hpos
  change p ≤ q at hord
  change q ≤ 2*p at hdom
  have hq0 : 0 ≤ q := hpos.trans hord
  have hp1 : (1/2 : ℝ) ≤ p := by
    have hmul : q * (q-p) ≤ (2*p)*p :=
      mul_le_mul hdom (by linarith) (by linarith) (by positivity)
    nlinarith only [hnorm, hmul, hpos, mul_nonneg (sub_nonneg.mpr (show 0 ≤ p from hpos))
      (sub_nonneg.mpr (show 0 ≤ p from hpos))]
  have hX : corner a + u ∈ body := by
    rw [mem_body]
    intro i
    rcases other_eq a b c i hab hac hbc with hi | hi | hi
    · rw [hi]
      simpa using hu.le
    · rw [hi, show corner a + u - corner b = u - edge a b by simp only [edge]; abel]
      have hh := norm_sub_sq_real u (edge a b)
      rw [hu, edge_norm a b hab, real_inner_comm (edge a b) u] at hh
      change (1/2 : ℝ) ≤ inner ℝ (edge a b) u at hp1
      nlinarith only [hh, hp1, norm_nonneg (u - edge a b)]
    · rw [hi, show corner a + u - corner c = u - edge a c by simp only [edge]; abel]
      have hh := norm_sub_sq_real u (edge a c)
      rw [hu, edge_norm a c hac, real_inner_comm (edge a c) u] at hh
      have hq1 : (1/2 : ℝ) ≤ inner ℝ (edge a c) u := hp1.trans hord
      nlinarith only [hh, hq1, norm_nonneg (u - edge a c)]
  have hlower (x : Plane) (hx : x ∈ body) :
      (2/3 : ℝ) * (p+q) * (‖x - corner a‖^2 / 2) ≤
        inner ℝ u x - inner ℝ u (corner a) := by
    rw [← inner_sub_right, edge_inner a b c hab hac hbc u (x - corner a)]
    have hp' : 0 ≤ 2*p-q := by linarith
    have hq' : 0 ≤ 2*q-p := by linarith
    have h1 := mul_le_mul_of_nonneg_left (edge_lower hx hab) hp'
    have h2 := mul_le_mul_of_nonneg_left (edge_lower hx hac) hq'
    change (2/3 : ℝ) * (p+q) * (‖x - corner a‖^2 / 2) ≤
      (2/3 : ℝ) * ((2*p-q) * inner ℝ (edge a b) (x-corner a) +
        (2*q-p) * inner ℝ (edge a c) (x-corner a))
    nlinarith only [h1, h2]
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro x hx
    have hL := hlower x hx
    have hU := dot_upper hu (mem_body.mp hx a)
    rw [inner_sub_right] at hU
    have hN : 0 ≤ (2/3 : ℝ) * (p+q) * (‖x-corner a‖^2/2) := by positivity
    constructor <;> linarith
  · intro x hx hEq
    have hL := hlower x hx
    rw [hEq, sub_self] at hL
    have hpq : 0 < (2/3 : ℝ) * (p+q) := by linarith
    have hN : ‖x - corner a‖ ^ 2 = 0 := by
      have := nonpos_of_mul_nonpos_right hL hpq
      nlinarith only [this, sq_nonneg ‖x-corner a‖]
    have hZ : ‖x - corner a‖ = 0 := by simpa using hN
    exact sub_eq_zero.mp (norm_eq_zero.mp hZ)
  · intro x hx he
    have hEq : inner ℝ u (x - corner a) = 1 := by rw [inner_sub_right]; linarith
    have h := unit_eq_of_dot hu (mem_body.mp hx a) hEq
    rw [h]
    abel

lemma edge_proj (u : Plane) (a b : Fin 3) :
    inner ℝ (edge a b) u = inner ℝ u (corner b) - inner ℝ u (corner a) := by
  rw [real_inner_comm u (edge a b)]
  exact inner_sub_right _ _ _

-- Sorting the corner projections gives a choice of orientation by the larger gap.
lemma support_body (u : Plane) (hu : ‖u‖ = 1) :
    ∃ a : Fin 3,
      (corner a + u ∈ body ∧
        (∀ x ∈ body, inner ℝ u (corner a) ≤ inner ℝ u x ∧
          inner ℝ u x ≤ inner ℝ u (corner a) + 1) ∧
        (∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) → x = corner a) ∧
        (∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) + 1 → x = corner a + u)) ∨
      (corner a + (-u) ∈ body ∧
        (∀ x ∈ body, inner ℝ (-u) (corner a) ≤ inner ℝ (-u) x ∧
          inner ℝ (-u) x ≤ inner ℝ (-u) (corner a) + 1) ∧
        (∀ x ∈ body, inner ℝ (-u) x = inner ℝ (-u) (corner a) → x = corner a) ∧
        (∀ x ∈ body, inner ℝ (-u) x = inner ℝ (-u) (corner a) + 1 → x = corner a + (-u))) := by
  obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := order_three (fun i => inner ℝ u (corner i))
  by_cases h : inner ℝ u (corner c) - inner ℝ u (corner b) ≤
      inner ℝ u (corner b) - inner ℝ u (corner a)
  · refine ⟨a, Or.inl (support_positive u hu a b c hab hac hbc ?_ ?_ ?_)⟩ <;>
      simp only [edge_proj] <;> linarith
  · refine ⟨c, Or.inr (support_positive (-u) (by simpa using hu) c b a hbc.symm hac.symm hab.symm ?_ ?_ ?_)⟩ <;>
      simp only [edge_proj, inner_neg_left] <;> linarith

end Reuleaux384904

namespace Reuleaux384904

open WidthBisection OMA.S_mo_384904
open scoped InnerProductSpace

lemma support_width (u : Plane) (hu : ‖u‖ = 1) :
    directionalWidth body u = 1 := by
  obtain ⟨x, hx, y, hy, hxy, hW⟩ := extrema body body_compact ⟨corner 0, corner_mem_body 0⟩ u
  obtain ⟨a, hs | hs⟩ := support_body u hu
  · have hval : inner ℝ u (corner a + u) = inner ℝ u (corner a) + 1 := by
      simp [inner_add_right, hu]
    have h1 := (hxy (corner a) (corner_mem_body a)).1
    have h2 := (hxy (corner a + u) hs.1).2
    have h3 := (hs.2.1 x hx).1
    have h4 := (hs.2.1 y hy).2
    rw [hW]
    linarith
  · have hval : inner ℝ u (corner a + (-u)) = inner ℝ u (corner a) - 1 := by
      simp [inner_add_right, inner_neg_right, hu, sub_eq_add_neg]
    have h1 := (hxy (corner a + (-u)) hs.1).1
    have h2 := (hxy (corner a) (corner_mem_body a)).2
    have h3 := (hs.2.1 x hx).2
    have h4 := (hs.2.1 y hy).1
    simp only [inner_neg_left] at h3 h4
    rw [hW]
    linarith

lemma body_least_width : leastWidth body = 1 := by
  have hs : (Metric.sphere (0 : Plane) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  have he : directionalWidth body '' Metric.sphere 0 1 = {1} := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [support_width u (by simpa [Metric.mem_sphere, dist_eq_norm] using hu)]
      exact mem_singleton _
    · rintro rfl
      obtain ⟨u, hu⟩ := hs
      exact ⟨u, hu, support_width u (by simpa [Metric.mem_sphere, dist_eq_norm] using hu)⟩
  rw [leastWidth, he]
  simp

lemma interior_of_width {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S)
    (hw : (1/2 : ℝ) ≤ leastWidth S) : (interior S).Nonempty := by
  have hn : S.Nonempty := by
    by_contra! h
    rw [h, least_width_empty] at hw
    norm_num at hw
  obtain ⟨p, hp⟩ := hn
  apply hv.interior_nonempty_iff_affineSpan_eq_top.mpr
  by_contra hA
  let A := affineSpan ℝ S
  have hpA : p ∈ A := subset_affineSpan ℝ S hp
  have hdir : A.direction ≠ ⊤ := by
    intro he
    apply hA
    apply top_unique
    intro x _
    have hx : x -ᵥ p ∈ A.direction := by rw [he]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx hpA
  have horth : A.directionᗮ ≠ ⊥ := fun h => hdir (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v, hvA, hv0⟩ := (Submodule.ne_bot_iff _).mp horth
  let u : Plane := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hus : u ∈ Metric.sphere (0 : Plane) 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hconst (x : Plane) (hx : x ∈ S) : inner ℝ u x = inner ℝ u p := by
    have hsub : x - p ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) hpA
    have h := Submodule.inner_right_of_mem_orthogonal hsub hvA
    have h' : inner ℝ u (x-p) = 0 := by
      simp [u, real_inner_smul_left, real_inner_comm (x-p) v, h]
    rwa [inner_sub_right, sub_eq_zero] at h'
  obtain ⟨a, ha, b, hb, _, he⟩ := extrema S hc ⟨p, hp⟩ u
  have h := least_le_direction S hc ⟨p, hp⟩ u hus
  rw [he, hconst a ha, hconst b hb, sub_self] at h
  linarith

lemma has_separator {P Q : Set Plane} (hp : IsCompact P) (hq : IsCompact Q)
    (hpv : Convex ℝ P) (hqv : Convex ℝ Q)
    (hpw : (1/2 : ℝ) ≤ leastWidth P) (hqw : (1/2 : ℝ) ≤ leastWidth Q)
    (hd : Disjoint (interior P) (interior Q)) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ∃ t : ℝ,
      (∀ x ∈ P, inner ℝ u x ≤ t) ∧ (∀ x ∈ Q, t ≤ inner ℝ u x) := by
  have hPi := interior_of_width hp hpv hpw
  have hQi := interior_of_width hq hqv hqw
  have hQcl : closure (interior Q) = Q := by
    rw [hqv.closure_interior_eq_closure_of_nonempty_interior hQi, hq.isClosed.closure_eq]
  have hd' : Disjoint (interior P) Q := by
    rw [← hQcl, disjoint_left]
    intro x hx hx'
    rw [mem_closure_iff] at hx'
    obtain ⟨z, hz, hz'⟩ := hx' (interior P) isOpen_interior hx
    exact disjoint_left.mp hd hz hz'
  obtain ⟨f, r, hf0, hfp, hfq⟩ := geometric_hahn_banach_of_nonempty_interior
    hpv hqv hd' hPi (hQi.mono interior_subset)
  let v := (InnerProductSpace.toDual ℝ Plane).symm f
  have hvf (x : Plane) : inner ℝ v x = f x := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun g : StrongDual ℝ Plane => g x) ((InnerProductSpace.toDual ℝ Plane).apply_symm_apply f)
  have hv0 : v ≠ 0 := by
    intro hv
    apply hf0
    ext x
    rw [← hvf x, hv, inner_zero_left]
    rfl
  let s : ℝ := ‖v‖⁻¹
  have hs : 0 ≤ s := by positivity
  refine ⟨s • v, norm_smul_inv_norm hv0, s*r, ?_, ?_⟩
  · intro x hx
    rw [real_inner_smul_left, hvf]
    exact mul_le_mul_of_nonneg_left (hfp x hx) hs
  · intro x hx
    rw [real_inner_smul_left, hvf]
    exact mul_le_mul_of_nonneg_left (hfq x hx) hs

structure Anchored (P Q : Set Plane) (a : Fin 3) (u : Plane) : Prop where
  unit : ‖u‖ = 1
  anchor : corner a ∈ P
  opposite : corner a + u ∈ Q
  left : ∀ x ∈ P, inner ℝ u (x - corner a) ≤ 1 / 2
  right : ∀ x ∈ Q, 1 / 2 ≤ inner ℝ u (x - corner a)

-- The two half-width lower bounds force equality in the supporting strip.
lemma from_support {P Q : Set Plane} {u : Plane} {a : Fin 3} {t : ℝ}
    (hu : ‖u‖ = 1) (hnP : P.Nonempty) (hnQ : Q.Nonempty)
    (hcP : IsCompact P) (hcQ : IsCompact Q)
    (hsP : P ⊆ body) (hsQ : Q ⊆ body)
    (hwP : (1/2 : ℝ) ≤ leastWidth P) (hwQ : (1/2 : ℝ) ≤ leastWidth Q)
    (hP : ∀ x ∈ P, inner ℝ u x ≤ t) (hQ : ∀ x ∈ Q, t ≤ inner ℝ u x)
    (hB : ∀ x ∈ body, inner ℝ u (corner a) ≤ inner ℝ u x ∧
      inner ℝ u x ≤ inner ℝ u (corner a) + 1)
    (hL : ∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) → x = corner a)
    (hR : ∀ x ∈ body, inner ℝ u x = inner ℝ u (corner a) + 1 → x = corner a + u) :
    Anchored P Q a u := by
  have hus : u ∈ Metric.sphere (0 : Plane) 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  obtain ⟨p, hp, p', hp', _, hpW⟩ := extrema P hcP hnP u
  obtain ⟨q, hq, q', hq', _, hqW⟩ := extrema Q hcQ hnQ u
  have hpD := hwP.trans (least_le_direction P hcP hnP u hus)
  have hqD := hwQ.trans (least_le_direction Q hcQ hnQ u hus)
  rw [hpW] at hpD
  rw [hqW] at hqD
  have hpB := (hB p (hsP hp)).1
  have hqB := (hB q' (hsQ hq')).2
  have hpT := hP p' hp'
  have hqT := hQ q hq
  have ht : t = inner ℝ u (corner a) + 1/2 := by linarith
  have hpa : p = corner a := hL p (hsP hp) (by linarith)
  have hqa : q' = corner a + u := hR q' (hsQ hq') (by linarith)
  refine ⟨hu, hpa ▸ hp, hqa ▸ hq', ?_, ?_⟩
  · intro x hx
    rw [inner_sub_right]
    linarith [hP x hx]
  · intro x hx
    rw [inner_sub_right]
    linarith [hQ x hx]

lemma anchored_pair {P Q : Set Plane} (hp : IsCompact P) (hq : IsCompact Q)
    (hpv : Convex ℝ P) (hqv : Convex ℝ Q)
    (hps : P ⊆ body) (hqs : Q ⊆ body)
    (hpw : (1/2 : ℝ) ≤ leastWidth P) (hqw : (1/2 : ℝ) ≤ leastWidth Q)
    (hd : Disjoint (interior P) (interior Q)) :
    ∃ a u, Anchored P Q a u ∨ Anchored Q P a u := by
  obtain ⟨u, hu, t, htP, htQ⟩ := has_separator hp hq hpv hqv hpw hqw hd
  have hPn := (interior_of_width hp hpv hpw).mono interior_subset
  have hQn := (interior_of_width hq hqv hqw).mono interior_subset
  obtain ⟨a, hs | hs⟩ := support_body u hu
  · exact ⟨a, u, Or.inl (from_support hu hPn hQn hp hq hps hqs hpw hqw htP htQ
      hs.2.1 hs.2.2.1 hs.2.2.2)⟩
  · have h1 (x : Plane) (hx : x ∈ Q) : inner ℝ (-u) x ≤ -t := by
      rw [inner_neg_left]; linarith [htQ x hx]
    have h2 (x : Plane) (hx : x ∈ P) : -t ≤ inner ℝ (-u) x := by
      rw [inner_neg_left]; linarith [htP x hx]
    exact ⟨a, -u, Or.inr (from_support (by simpa using hu) hQn hPn hq hp hqs hps hqw hpw
      h1 h2 hs.2.1 hs.2.2.1 hs.2.2.2)⟩

end Reuleaux384904

namespace Reuleaux384904

open WidthBisection

-- A second corner on the anchor side forces the third corner on the opposite side.
lemma anchored_other {P Q : Set Plane} {a b : Fin 3} {u : Plane}
    (h : Anchored P Q a u) (hQ : Q ⊆ body) (hab : a ≠ b) (hb : corner b ∈ P) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ corner a + u = corner c := by
  obtain ⟨c, hac, hbc, _⟩ := third_corner a b hab
  have lower (i : Fin 3) (hi : a ≠ i) : (1/2 : ℝ) ≤ inner ℝ (edge a i) u := by
    have hnorm := norm_sub_sq_real u (edge a i)
    rw [h.unit, edge_norm a i hi, real_inner_comm (edge a i) u] at hnorm
    have hs := (mem_body.mp (hQ h.opposite)) i
    rw [show corner a + u - corner i = u - edge a i by simp only [edge]; abel] at hs
    have hs' : ‖u-edge a i‖^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1 + ‖u-edge a i‖ by positivity)]
    linarith
  have hb' : inner ℝ (edge a b) u = 1/2 := by
    apply le_antisymm _ (lower b hab)
    rw [real_inner_comm u (edge a b)]
    exact h.left _ hb
  have hc' := lower c hac
  have he := edge_sq a b c hab hac hbc u
  rw [h.unit, hb'] at he
  have hupper := dot_upper h.unit (edge_norm a c hac).le
  rw [← real_inner_comm u (edge a c)] at hupper
  have hEq : inner ℝ (edge a c) u = 1 := by
    by_contra! hne
    have hlt := lt_of_le_of_ne hupper hne
    have hm := mul_pos (sub_pos.mpr hlt)
      (show 0 < inner ℝ (edge a c) u + 1/2 by linarith)
    nlinarith only [he, hm]
  rw [real_inner_comm u (edge a c)] at hEq
  have hu := unit_eq_of_dot h.unit (edge_norm a c hac).le hEq
  refine ⟨c, hac, hbc, ?_⟩
  rw [hu]
  simp only [edge]
  abel

lemma anchored_excludes_anchor {P Q : Set Plane} {a : Fin 3} {u : Plane}
    (h : Anchored P Q a u) : corner a ∉ Q := by
  intro ha
  have hh := h.right _ ha
  simp only [sub_self, inner_zero_right] at hh
  norm_num at hh

lemma anchored_excludes_opposite {P Q : Set Plane} {a : Fin 3} {u : Plane}
    (h : Anchored P Q a u) : corner a + u ∉ P := by
  intro hp
  have hh := h.left _ hp
  rw [show corner a + u - corner a = u by abel, real_inner_self_eq_norm_sq, h.unit] at hh
  norm_num at hh

lemma shared_direct {P Q : Set Plane} {a d : Fin 3} {u : Plane}
    (h : Anchored P Q a u) (hQ : Q ⊆ body) (hdP : corner d ∈ P) (hdQ : corner d ∈ Q) :
    ∃ b c, d ≠ b ∧ d ≠ c ∧ b ≠ c ∧
      corner b ∈ P ∧ corner b ∉ Q ∧ corner c ∈ Q ∧ corner c ∉ P := by
  have had : a ≠ d := fun he => anchored_excludes_anchor h (he ▸ hdQ)
  obtain ⟨c, hac, hdc, he⟩ := anchored_other h hQ had hdP
  exact ⟨a, c, had.symm, hdc, hac, h.anchor, anchored_excludes_anchor h,
    he ▸ h.opposite, he ▸ anchored_excludes_opposite h⟩

lemma four_indices (i j : Fin 4) (hij : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  have h : ∀ i j : Fin 4, i ≠ j →
      ∃ k l : Fin 4, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide
  exact h i j hij

lemma no_four (P : Fin 4 → Set Plane) (hsub : ∀ i, P i ⊆ body)
    (hcv : ∀ i, Convex ℝ (P i))
    (hsep : ∀ i j, i ≠ j → ∃ a u, Anchored (P i) (P j) a u ∨ Anchored (P j) (P i) a u)
    (hcover : ∀ a, ∃ i, corner a ∈ P i) : False := by
  classical
  have share (i j : Fin 4) (hij : i ≠ j) (a : Fin 3) (hi : corner a ∈ P i)
      (hj : corner a ∈ P j) : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        corner b ∈ P i ∧ corner b ∉ P j ∧ corner c ∈ P j ∧ corner c ∉ P i := by
    obtain ⟨d, u, hs | hs⟩ := hsep i j hij
    · exact shared_direct hs (hsub j) hi hj
    · obtain ⟨c, b, hac, hab, hcb, hjc, hic, hib, hjb⟩ := shared_direct hs (hsub i) hj hi
      exact ⟨b, c, hab, hac, hcb.symm, hib, hjb, hjc, hic⟩
  have no_two (i j : Fin 4) (hij : i ≠ j) (a b : Fin 3) (hab : a ≠ b)
      (hai : corner a ∈ P i) (haj : corner a ∈ P j)
      (hbi : corner b ∈ P i) (hbj : corner b ∈ P j) : False := by
    obtain ⟨c, d, hac, had, hcd, _, hjc, _, hid⟩ := share i j hij a hai haj
    rcases other_eq a c d b hac had hcd with he | he | he
    · exact hab he.symm
    · exact hjc (he ▸ hbj)
    · exact hid (he ▸ hbi)
  have no_three (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (a : Fin 3) (hi : corner a ∈ P i) (hj : corner a ∈ P j) (hk : corner a ∈ P k) : False := by
    obtain ⟨b, c, hab, hac, hbc, hib, hjb, hjc, hic⟩ := share i j hij a hi hj
    obtain ⟨b', c', hab', hac', hbc', hib', hkb', hkc', hic'⟩ := share i k hik a hi hk
    have hbb : b' = b := by
      rcases other_eq a b c b' hab hac hbc with he | he | he
      · exact (hab' he.symm).elim
      · exact he
      · exact (hic (he ▸ hib')).elim
    have hcc : c' = c := by
      rcases other_eq a b c c' hab hac hbc with he | he | he
      · exact (hac' he.symm).elim
      · exact (hbc' (hbb.trans he.symm)).elim
      · exact he
    exact no_two j k hjk a c hac hj hk hjc (hcc ▸ hkc')
  -- If every piece contains a corner, a shared corner forces too many incidences.
  have empty_row : ∃ k : Fin 4, ∀ a, corner a ∉ P k := by
    by_contra! h
    choose f hf using h
    obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin 4, i ≠ j ∧ f i = f j := by
      by_contra! hn
      have hinj : Function.Injective f := by
        intro i j heq
        by_contra hne
        exact hn i j hne heq
      have hcard := Fintype.card_le_of_injective f hinj
      simp at hcard
    let a := f i
    have hai : corner a ∈ P i := hf i
    have haj : corner a ∈ P j := by simpa [a, he] using hf j
    obtain ⟨b, c, hab, hac, hbc, hbi, hbj, hcj, hci⟩ := share i j hij a hai haj
    obtain ⟨k, l, hik, hjk, hil, hjl, hkl⟩ := four_indices i j hij
    have both (m : Fin 4) (him : i ≠ m) (hjm : j ≠ m) :
        corner b ∈ P m ∧ corner c ∈ P m := by
      have hma : corner a ∉ P m := fun hm => no_three i j m hij him hjm a hai haj hm
      rcases other_eq a b c (f m) hab hac hbc with hfa | hfb | hfc
      · exact (hma (hfa ▸ hf m)).elim
      · have hmb : corner b ∈ P m := hfb ▸ hf m
        obtain ⟨_, d, _, hbd, _, _, _, hmd, _⟩ := share i m him b hbi hmb
        rcases other_eq a b c d hab hac hbc with hd | hd | hd
        · exact (hma (hd ▸ hmd)).elim
        · exact (hbd hd.symm).elim
        · exact ⟨hmb, hd ▸ hmd⟩
      · have hmc : corner c ∈ P m := hfc ▸ hf m
        obtain ⟨_, d, _, hcd, _, _, _, hmd, _⟩ := share j m hjm c hcj hmc
        rcases other_eq a b c d hab hac hbc with hd | hd | hd
        · exact (hma (hd ▸ hmd)).elim
        · exact ⟨hd ▸ hmd, hmc⟩
        · exact (hcd hd.symm).elim
    exact no_three i k l hik hil hkl b hbi (both k hik hjk).1 (both l hil hjl).1
  obtain ⟨k, hk⟩ := empty_row
  have across (a : Fin 3) : ∃ u : Plane, ‖u‖ = 1 ∧ corner a + u ∈ P k ∧
      ∀ x ∈ P k, 1/2 ≤ inner ℝ u (x - corner a) := by
    obtain ⟨j, hj⟩ := hcover a
    have hjk : j ≠ k := fun he => hk a (he ▸ hj)
    obtain ⟨b, u, h | h⟩ := hsep j k hjk
    · have hb : b = a := by
        by_contra hba
        obtain ⟨c, _, _, hc⟩ := anchored_other h (hsub k) hba hj
        exact hk c (hc ▸ h.opposite)
      subst b
      exact ⟨u, h.unit, h.opposite, h.right⟩
    · exact (hk b h.anchor).elim
  -- Average the opposite support points of the corner-free piece.
  choose u hu hy hh using across
  let y := fun a : Fin 3 => corner a + u a
  let z := (1/2 : ℝ) • y 0 + (1/2 : ℝ) • y 1
  let p := (2/3 : ℝ) • z + (1/3 : ℝ) • y 2
  have hz : z ∈ P k := hcv k (hy 0) (hy 1) (by norm_num) (by norm_num) (by norm_num)
  have hp : p ∈ P k := hcv k hz (hy 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := cover_corners p (hsub k hp)
  have h1 := real_inner_le_norm (u a) (p - corner a)
  rw [hu a, one_mul] at h1
  have hD : inner ℝ (u a) (y a - corner a) = 1 := by
    rw [show y a-corner a = u a by dsimp only [y]; abel, real_inner_self_eq_norm_sq, hu a]
    norm_num
  have h0 := hh a (y 0) (hy 0)
  have h2 := hh a (y 1) (hy 1)
  have h3 := hh a (y 2) (hy 2)
  have hEval : inner ℝ (u a) (p - corner a) =
      (inner ℝ (u a) (y 0 - corner a) + inner ℝ (u a) (y 1 - corner a) +
        inner ℝ (u a) (y 2 - corner a)) / 3 := by
    simp only [p, z, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [hEval] at h1
  rcases enum_three a with rfl | rfl | rfl <;> linarith only [h1, ha, hD, h0, h2, h3]

end Reuleaux384904

open Reuleaux384904 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384904.main) := by
  intro h
  obtain ⟨P, hP, hUnion, hPair, hWidth⟩ := h body body_compact body_convex body_least_width
  have hsub (i : Fin 4) : P i ⊆ body := by
    rw [← hUnion]
    exact Set.subset_iUnion P i
  refine no_four P hsub (fun i => (hP i).2) ?_ ?_
  · intro i j hij
    exact anchored_pair (hP i).1 (hP j).1 (hP i).2 (hP j).2
      (hsub i) (hsub j) (hWidth i) (hWidth j) (hPair hij)
  · intro a
    have ha := corner_mem_body a
    rw [← hUnion, Set.mem_iUnion] at ha
    exact ha
