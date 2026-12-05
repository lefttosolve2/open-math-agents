import OMAStatements.S_mo_275129

-- Problem: Tiling of polygons in $\mathbb{R}^2$ by squares
-- Upstream: formal-conjectures statements/mo-275129.lean:0 (declaration OMA.S_mo_275129.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace M275129

open OMA.S_mo_275129
open Classical

noncomputable section

/-- The alternating ℚ-bilinear corner form. -/
def g (a b : ℝ →ₗ[ℚ] ℝ) (x y : ℝ) : ℝ := a x * b y - b x * a y

/-- Each rectangle's term is the alternating sum of g over its four corners. -/
theorem corner_identity (a b : ℝ →ₗ[ℚ] ℝ) (c : Rect) :
    a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)
      = g a b c.r c.t - g a b c.r c.b - g a b c.l c.t + g a b c.l c.b := by
  simp only [g, map_sub]
  ring

/-- A square's term vanishes. -/
theorem square_term_eq_zero (a b : ℝ →ₗ[ℚ] ℝ) (c : Rect)
    (hc : c.r - c.l = c.t - c.b) :
    a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b) = 0 := by
  rw [← hc]
  ring

/-- The integer corner-count kernel: for a family F, K F x y counts rectangles
of F with corners at (x, y), signed (+ for (l,b) and (r,t), − for (l,t) and (r,b)). -/
def K (F : Finset Rect) (x y : ℝ) : ℤ :=
  ∑ c ∈ F, ((if c.l = x then (1 : ℤ) else 0) - (if c.r = x then (1 : ℤ) else 0)) *
    ((if c.b = y then (1 : ℤ) else 0) - (if c.t = y then (1 : ℤ) else 0))

/-- Collapsing a double sum against point masses at p ∈ X and q ∈ Y. -/
theorem collapse (a b : ℝ →ₗ[ℚ] ℝ) (X Y : Finset ℝ) (p : ℝ) (hp : p ∈ X)
    (q : ℝ) (hq : q ∈ Y) :
    ∑ x ∈ X, ∑ y ∈ Y, g a b x y * ((if p = x then (1 : ℝ) else 0) * (if q = y then (1 : ℝ) else 0))
      = g a b p q := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro y _ hyq
      simp [Ne.symm hyq]
    · intro h
      exact absurd hq h
  · intro x _ hxp
    apply Finset.sum_eq_zero
    intro y _
    simp [Ne.symm hxp]
  · intro h
    exact absurd hp h

/-- One rectangle's corner expansion as a double sum over the grid. -/
theorem corner_as_grid (a b : ℝ →ₗ[ℚ] ℝ) (X Y : Finset ℝ) (c : Rect)
    (hl : c.l ∈ X) (hr : c.r ∈ X) (hb : c.b ∈ Y) (ht : c.t ∈ Y) :
    ∑ x ∈ X, ∑ y ∈ Y, g a b x y *
        (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
         ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0)))
      = g a b c.r c.t - g a b c.r c.b - g a b c.l c.t + g a b c.l c.b := by
  have expand : ∀ x ∈ X, ∀ y ∈ Y,
      g a b x y * (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
        ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0)))
      = g a b x y * ((if c.l = x then (1 : ℝ) else 0) * (if c.b = y then (1 : ℝ) else 0))
        - g a b x y * ((if c.l = x then (1 : ℝ) else 0) * (if c.t = y then (1 : ℝ) else 0))
        - g a b x y * ((if c.r = x then (1 : ℝ) else 0) * (if c.b = y then (1 : ℝ) else 0))
        + g a b x y * ((if c.r = x then (1 : ℝ) else 0) * (if c.t = y then (1 : ℝ) else 0)) := by
    intro x _ y _
    ring
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => expand x hx y hy))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [collapse a b X Y c.l hl c.b hb, collapse a b X Y c.l hl c.t ht,
    collapse a b X Y c.r hr c.b hb, collapse a b X Y c.r hr c.t ht]
  ring

/-- The next grid coordinate strictly above x in X, or x + 1 if there is none.
With the half-open convention (l, r], this point samples the cell right of x. -/
def nxt (X : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (X.filter (x < ·)).Nonempty then (X.filter (x < ·)).min' h else x + 1

theorem nxt_gt (X : Finset ℝ) (x : ℝ) : x < nxt X x := by
  unfold nxt
  split_ifs with h
  · have := Finset.min'_mem (X.filter (x < ·)) h
    simp only [Finset.mem_filter] at this
    exact this.2
  · linarith

theorem nxt_le_of_mem {X : Finset ℝ} {x z : ℝ} (hz : z ∈ X) (h : x < z) : nxt X x ≤ z := by
  unfold nxt
  split_ifs with hh
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, h⟩)
  · exfalso
    exact hh ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩

/-- Interval indicator (x-side), valued in ℤ. -/
def indX (c : Rect) (z : ℝ) : ℤ := if c.l < z ∧ z ≤ c.r then 1 else 0

/-- Interval indicator (y-side), valued in ℤ. -/
def indY (c : Rect) (z : ℝ) : ℤ := if c.b < z ∧ z ≤ c.t then 1 else 0

theorem indX_nxt {X : Finset ℝ} {x : ℝ} (c : Rect) (hl : c.l ∈ X) (hr : c.r ∈ X) :
    indX c (nxt X x) = if c.l ≤ x ∧ x < c.r then 1 else 0 := by
  have hiff : (c.l < nxt X x ∧ nxt X x ≤ c.r) ↔ (c.l ≤ x ∧ x < c.r) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        exact absurd h.1 (not_lt.mpr (nxt_le_of_mem hl hcon))
      · exact lt_of_lt_of_le (nxt_gt X x) h.2
    · intro h
      refine ⟨lt_of_le_of_lt h.1 (nxt_gt X x), nxt_le_of_mem hr h.2⟩
  unfold indX
  exact if_congr hiff rfl rfl

theorem indX_diff {X : Finset ℝ} {x : ℝ} (c : Rect) (hl : c.l ∈ X) (hr : c.r ∈ X) :
    indX c (nxt X x) - indX c x
      = (if c.l = x then (1 : ℤ) else 0) - (if c.r = x then (1 : ℤ) else 0) := by
  rw [indX_nxt c hl hr]
  unfold indX
  rcases lt_trichotomy x c.l with hxl | rfl | hlx
  · have hxr : x < c.r := lt_trans hxl c.lr
    simp [not_le.mpr hxl, not_lt.mpr hxl.le, ne_of_gt hxl, ne_of_gt hxr]
  · simp [c.lr, ne_of_gt c.lr]
  · rcases lt_trichotomy x c.r with hxr | rfl | hrx
    · simp [hlx.le, hxr, hlx, hxr.le, ne_of_lt hlx, ne_of_gt hxr]
    · simp [hlx.le, hlx, ne_of_lt hlx]
    · simp [not_lt.mpr hrx.le, not_le.mpr hrx, ne_of_lt hlx, ne_of_lt hrx]

theorem indY_nxt {Y : Finset ℝ} {y : ℝ} (c : Rect) (hb : c.b ∈ Y) (ht : c.t ∈ Y) :
    indY c (nxt Y y) = if c.b ≤ y ∧ y < c.t then 1 else 0 := by
  have hiff : (c.b < nxt Y y ∧ nxt Y y ≤ c.t) ↔ (c.b ≤ y ∧ y < c.t) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        exact absurd h.1 (not_lt.mpr (nxt_le_of_mem hb hcon))
      · exact lt_of_lt_of_le (nxt_gt Y y) h.2
    · intro h
      refine ⟨lt_of_le_of_lt h.1 (nxt_gt Y y), nxt_le_of_mem ht h.2⟩
  unfold indY
  exact if_congr hiff rfl rfl

theorem indY_diff {Y : Finset ℝ} {y : ℝ} (c : Rect) (hb : c.b ∈ Y) (ht : c.t ∈ Y) :
    indY c (nxt Y y) - indY c y
      = (if c.b = y then (1 : ℤ) else 0) - (if c.t = y then (1 : ℤ) else 0) := by
  rw [indY_nxt c hb ht]
  unfold indY
  rcases lt_trichotomy y c.b with hyb | rfl | hby
  · have hyt : y < c.t := lt_trans hyb c.bt
    simp [not_le.mpr hyb, not_lt.mpr hyb.le, ne_of_gt hyb, ne_of_gt hyt]
  · simp [c.bt, ne_of_gt c.bt]
  · rcases lt_trichotomy y c.t with hyt | rfl | hty
    · simp [hby.le, hyt, hby, hyt.le, ne_of_lt hby, ne_of_gt hyt]
    · simp [hby.le, hby, ne_of_lt hby]
    · simp [not_lt.mpr hty.le, not_le.mpr hty, ne_of_lt hby, ne_of_lt hty]

/-- cover, cast to ℤ, as a sum of indicators. -/
theorem cover_as_sum (F : Finset Rect) (x' y' : ℝ) :
    (cover F x' y' : ℤ) = ∑ c ∈ F, (if c.contains x' y' then (1 : ℤ) else 0) := by
  unfold cover
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.contains x' y' <;> simp [h]

/-- The contains indicator factors as indX * indY. -/
theorem contains_factor (c : Rect) (x' y' : ℝ) :
    (if c.contains x' y' then (1 : ℤ) else 0) = indX c x' * indY c y' := by
  unfold indX indY Rect.contains
  by_cases h1 : (c.l < x' ∧ x' ≤ c.r) <;> by_cases h2 : (c.b < y' ∧ y' ≤ c.t) <;>
    simp [h1, h2]

/-- The kernel K is determined by the coverage function: it equals the
alternating sum of cover at the four sample points around (x, y). -/
theorem K_eq_cover_diff {X Y : Finset ℝ} (F : Finset Rect) {x y : ℝ}
    (hF : ∀ c ∈ F, c.l ∈ X ∧ c.r ∈ X ∧ c.b ∈ Y ∧ c.t ∈ Y) :
    K F x y = (cover F (nxt X x) (nxt Y y) : ℤ) - (cover F x (nxt Y y) : ℤ)
      - (cover F (nxt X x) y : ℤ) + (cover F x y : ℤ) := by
  unfold K
  rw [cover_as_sum, cover_as_sum, cover_as_sum, cover_as_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hl, hr, hb, ht⟩ := hF c hc
  rw [contains_factor, contains_factor, contains_factor, contains_factor,
    ← indX_diff c hl hr, ← indY_diff c hb ht]
  ring

/-- Φ(F) as a grid sum of g weighted by K. -/
theorem phi_eq_grid (a b : ℝ →ₗ[ℚ] ℝ) (X Y : Finset ℝ) (F : Finset Rect)
    (hF : ∀ c ∈ F, c.l ∈ X ∧ c.r ∈ X ∧ c.b ∈ Y ∧ c.t ∈ Y) :
    ∑ c ∈ F, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b))
      = ∑ x ∈ X, ∑ y ∈ Y, g a b x y * (K F x y : ℝ) := by
  have key : ∀ c : Rect, ∀ x y : ℝ,
      ((((if c.l = x then (1 : ℤ) else 0) - (if c.r = x then (1 : ℤ) else 0)) *
        ((if c.b = y then (1 : ℤ) else 0) - (if c.t = y then (1 : ℤ) else 0)) : ℤ) : ℝ)
      = ((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
        ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0)) := by
    intro c x y
    split_ifs <;> norm_num
  have step1 : ∀ x ∈ X, ∀ y ∈ Y, g a b x y * (K F x y : ℝ)
      = ∑ c ∈ F, g a b x y * (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
          ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0))) := by
    intro x _ y _
    unfold K
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [key]
  symm
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => step1 x hx y hy))]
  calc ∑ x ∈ X, ∑ y ∈ Y, ∑ c ∈ F, g a b x y *
        (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
         ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0)))
      = ∑ x ∈ X, ∑ c ∈ F, ∑ y ∈ Y, g a b x y *
        (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
         ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0))) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ c ∈ F, ∑ x ∈ X, ∑ y ∈ Y, g a b x y *
        (((if c.l = x then (1 : ℝ) else 0) - (if c.r = x then (1 : ℝ) else 0)) *
         ((if c.b = y then (1 : ℝ) else 0) - (if c.t = y then (1 : ℝ) else 0))) :=
        Finset.sum_comm
    _ = ∑ c ∈ F, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)) := by
        apply Finset.sum_congr rfl
        intro c hc
        obtain ⟨hl, hr, hb, ht⟩ := hF c hc
        rw [corner_as_grid a b X Y c hl hr hb ht, ← corner_identity]

/-- The full statement, in the shape of the target. -/
theorem solution_proof (R S : Finset Rect)
    (hcover : ∀ x y, cover R x y = cover S x y)
    (hsq : ∀ c ∈ S, c.r - c.l = c.t - c.b) (a b : ℝ →ₗ[ℚ] ℝ) :
    ∑ c ∈ R, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)) = 0 := by
  set X : Finset ℝ := (R ∪ S).image Rect.l ∪ (R ∪ S).image Rect.r
  set Y : Finset ℝ := (R ∪ S).image Rect.b ∪ (R ∪ S).image Rect.t
  have hR : ∀ c ∈ R, c.l ∈ X ∧ c.r ∈ X ∧ c.b ∈ Y ∧ c.t ∈ Y := by
    intro c hc
    have hcRS : c ∈ R ∪ S := Finset.mem_union_left S hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
  have hS : ∀ c ∈ S, c.l ∈ X ∧ c.r ∈ X ∧ c.b ∈ Y ∧ c.t ∈ Y := by
    intro c hc
    have hcRS : c ∈ R ∪ S := Finset.mem_union_right R hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcRS, rfl⟩)
  have hK : ∀ x ∈ X, ∀ y ∈ Y, K R x y = K S x y := by
    intro x _ y _
    rw [K_eq_cover_diff R hR, K_eq_cover_diff S hS,
      hcover (nxt X x) (nxt Y y), hcover x (nxt Y y), hcover (nxt X x) y, hcover x y]
  calc ∑ c ∈ R, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b))
      = ∑ x ∈ X, ∑ y ∈ Y, g a b x y * (K R x y : ℝ) := phi_eq_grid a b X Y R hR
    _ = ∑ x ∈ X, ∑ y ∈ Y, g a b x y * (K S x y : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        rw [hK x hx y hy]
    _ = ∑ c ∈ S, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)) :=
        (phi_eq_grid a b X Y S hS).symm
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        exact square_term_eq_zero a b c (hsq c hc)

end

end M275129

theorem OMA.solution : type_of% @OMA.S_mo_275129.main :=
  M275129.solution_proof
