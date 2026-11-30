import OMAStatements.S_mo_270352
import Mathlib

namespace OMA_mo_270352

open Polynomial

/-- 2D vector operations on `ℝ × ℝ`. -/
private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
private def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
private def normSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
private def sub2 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)

private lemma normSq_pos_iff {u : ℝ × ℝ} : 0 < normSq u ↔ u ≠ (0, 0) := by
  unfold normSq
  constructor
  · intro h heq
    rw [heq] at h; norm_num at h
  · intro h
    by_contra hle
    push_neg at hle
    have h1 : u.1 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact h (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma sub2_ne_zero {a b : ℝ × ℝ} (h : a ≠ b) : sub2 a b ≠ (0, 0) := by
  intro heq
  apply h
  have h1 : a.1 - b.1 = 0 := congrArg Prod.fst heq
  have h2 : a.2 - b.2 = 0 := congrArg Prod.snd heq
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- Squared perpendicular distance from `p` to the line through `a` and `b`. -/
private noncomputable def distSqLine (p a b : ℝ × ℝ) : ℝ :=
  cross2 (sub2 b a) (sub2 p a) ^ 2 / normSq (sub2 b a)

/-- Three points are collinear iff `cross2 (b - a) (c - a) = 0`. -/
private def Collinear2 (a b c : ℝ × ℝ) : Prop :=
  cross2 (sub2 b a) (sub2 c a) = 0

private lemma collinear_iff_line_eq {a b c : ℝ × ℝ} (hab : a.1 ≠ b.1) :
    Collinear2 a b c ↔
      let m := (b.2 - a.2) / (b.1 - a.1)
      let k := a.2 - m * a.1
      m * c.1 + k = c.2 := by
  unfold Collinear2 cross2 sub2
  dsimp only
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor
  · intro h
    field_simp [hne]
    linarith
  · intro h
    field_simp [hne] at h
    linarith

private lemma distSqLine_pos {p a b : ℝ × ℝ} (hab : a ≠ b) (hnc : ¬ Collinear2 a b p) :
    0 < distSqLine p a b := by
  unfold distSqLine
  apply div_pos
  · exact sq_pos_of_ne_zero hnc
  · exact normSq_pos_iff.mpr (sub2_ne_zero hab.symm)

private lemma distSqLine_eq_of_collinear {p a b a' b' : ℝ × ℝ}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha' : Collinear2 a b a') (hb' : Collinear2 a b b') :
    distSqLine p a b = distSqLine p a' b' := by
  unfold distSqLine
  have hba : normSq (sub2 b a) ≠ 0 := ne_of_gt (normSq_pos_iff.mpr (sub2_ne_zero hab.symm))
  have hba' : normSq (sub2 b' a') ≠ 0 := ne_of_gt (normSq_pos_iff.mpr (sub2_ne_zero hab'.symm))
  rw [div_eq_div_iff hba hba']
  simp only [Collinear2, cross2, sub2, normSq] at ha' hb' ⊢
  -- Express `b' - a'` as `t • (b - a)` using `cross2 (b - a) (b' - a') = 0`.
  have hpar : (b.1 - a.1) * (b'.2 - a'.2) - (b.2 - a.2) * (b'.1 - a'.1) = 0 := by linarith
  -- Algebraically, `(cross(b-a, p-a))^2 * ‖b'-a'‖^2 = (cross(b'-a', p-a'))^2 * ‖b-a‖^2`
  -- whenever `cross(b-a, a'-a) = 0` and `cross(b-a, b'-a') = 0`.
  by_cases hx : b.1 - a.1 ≠ 0
  · set t := (b'.1 - a'.1) / (b.1 - a.1)
    have ht1 : b'.1 - a'.1 = t * (b.1 - a.1) := (div_mul_cancel₀ _ hx).symm
    have ht2 : b'.2 - a'.2 = t * (b.2 - a.2) := by
      have : (b.1 - a.1) * (b'.2 - a'.2) = (b.1 - a.1) * (t * (b.2 - a.2)) := by
        rw [← mul_assoc, mul_comm (b.1 - a.1) t, ← ht1]; linarith
      exact mul_left_cancel₀ hx this
    set s := (a'.1 - a.1) / (b.1 - a.1)
    have hs1 : a'.1 - a.1 = s * (b.1 - a.1) := (div_mul_cancel₀ _ hx).symm
    have hs2 : a'.2 - a.2 = s * (b.2 - a.2) := by
      have : (b.1 - a.1) * (a'.2 - a.2) = (b.1 - a.1) * (s * (b.2 - a.2)) := by
        rw [← mul_assoc, mul_comm (b.1 - a.1) s, ← hs1]; linarith
      exact mul_left_cancel₀ hx this
    have hp1 : p.1 - a'.1 = (p.1 - a.1) - s * (b.1 - a.1) := by linarith
    have hp2 : p.2 - a'.2 = (p.2 - a.2) - s * (b.2 - a.2) := by linarith
    have hcr : (b'.1 - a'.1) * (p.2 - a'.2) - (b'.2 - a'.2) * (p.1 - a'.1) =
        t * ((b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)) := by
      rw [ht1, ht2, hp1, hp2]; ring
    have hns : (b'.1 - a'.1) ^ 2 + (b'.2 - a'.2) ^ 2 =
        t ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
      rw [ht1, ht2]; ring
    rw [hcr, hns]; ring
  · push_neg at hx
    have hy : b.2 - a.2 ≠ 0 := by
      intro hy0
      exact hab (Prod.ext (by linarith) (by linarith))
    set t := (b'.2 - a'.2) / (b.2 - a.2)
    have ht2 : b'.2 - a'.2 = t * (b.2 - a.2) := (div_mul_cancel₀ _ hy).symm
    have ht1 : b'.1 - a'.1 = 0 := by
      have : (b.2 - a.2) * (b'.1 - a'.1) = 0 := by rw [hx] at hpar; linarith
      exact (mul_eq_zero.mp this).resolve_left hy
    have hs1 : a'.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (a'.1 - a.1) = 0 := by rw [hx] at ha'; linarith
      exact (mul_eq_zero.mp this).resolve_left hy
    have hp1 : p.1 - a'.1 = p.1 - a.1 := by linarith
    rw [hx, ht1, ht2, hp1]; ring

/-- Kelly's lemma: if `q` and `r` lie on the same side of the foot of `p` on line `a b`,
with `q` strictly closer to the foot than `r`, then `distSqLine q p r < distSqLine p a b`. -/
private lemma kelly_step {p q r : ℝ × ℝ} (hqr : q ≠ r) (hnc : ¬ Collinear2 q r p)
    (hside : 0 ≤ dot2 (sub2 q p) (sub2 r q)) :
    distSqLine q p r < distSqLine p q r := by
  have hpr : p ≠ r := by
    intro h; subst h; apply hnc; unfold Collinear2 cross2 sub2; ring
  have hcross : cross2 (sub2 r p) (sub2 q p) ^ 2 = cross2 (sub2 r q) (sub2 p q) ^ 2 := by
    unfold cross2 sub2; ring
  have hcross_pos : 0 < cross2 (sub2 r q) (sub2 p q) ^ 2 := sq_pos_of_ne_zero hnc
  have hnq_pos : 0 < normSq (sub2 r q) := normSq_pos_iff.mpr (sub2_ne_zero hqr.symm)
  have hnp_pos : 0 < normSq (sub2 r p) := normSq_pos_iff.mpr (sub2_ne_zero hpr.symm)
  -- `normSq (r - p) = normSq (r - q) + normSq (q - p) + 2 * dot (q - p) (r - q)`
  have hpyth : normSq (sub2 r p) =
      normSq (sub2 r q) + normSq (sub2 q p) + 2 * dot2 (sub2 q p) (sub2 r q) := by
    unfold normSq dot2 sub2; ring
  have hqp_pos : 0 < normSq (sub2 q p) := by
    apply normSq_pos_iff.mpr (sub2_ne_zero _)
    intro h; subst h; apply hnc; unfold Collinear2 cross2 sub2; ring
  have hlt_norm : normSq (sub2 r q) < normSq (sub2 r p) := by linarith
  unfold distSqLine
  rw [hcross]
  exact div_lt_div_of_pos_left hcross_pos hnq_pos hlt_norm

/-- Base case `d = 1`: Sylvester-Gallai theorem for a finite set of points with distinct x-coords. -/
private lemma sylvester_gallai (S : Finset (ℝ × ℝ))
    (hcard : 2 ≤ S.card)
    (hdistx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (hord : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧ Collinear2 a b c) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ p ∈ S, Collinear2 a b p := by
  classical
  by_contra hnot
  -- Collect all non-collinear triples `(p, a, b)` in `S × S × S` with `a ≠ b` and `¬ Collinear2 a b p`.
  let T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (S ×ˢ (S ×ˢ S)).filter (fun t => t.2.1 ≠ t.2.2 ∧ ¬ Collinear2 t.2.1 t.2.2 t.1)
  have hTne : T.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hnotall : ¬ ∀ p ∈ S, Collinear2 a b p := fun hall => hnot ⟨a, ha, b, hb, hab, hall⟩
    push_neg at hnotall
    obtain ⟨p, hp, hnc⟩ := hnotall
    exact ⟨(p, a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨ha, hb⟩⟩, hab, hnc⟩⟩
  -- Pick `(p, a, b) ∈ T` minimizing `distSqLine p a b`.
  obtain ⟨⟨p, a, b⟩, hmem, hmin⟩ := T.exists_min_image (fun t => distSqLine t.1 t.2.1 t.2.2) hTne
  have hpS : p ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have haS : a ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2).1
  have hbS : b ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2).2
  have hab : a ≠ b := (Finset.mem_filter.mp hmem).2.1
  have hnc : ¬ Collinear2 a b p := (Finset.mem_filter.mp hmem).2.2
  -- By `hord`, there is a third point `c ∈ S` on line `a b`.
  obtain ⟨c, hcS, hca, hcb, hcolc⟩ := hord a haS b hbS hab
  -- Project `a, b, c` onto the line direction `u = b - a` relative to `p`:
  -- `t(x) = dot2 (x - p) (b - a)`.
  let u : ℝ × ℝ := sub2 b a
  let proj (x : ℝ × ℝ) : ℝ := dot2 (sub2 x p) u
  -- Among `{a, b, c}`, at least two have the same sign of `proj` (both `≥ 0` or both `≤ 0`).
  -- And since `a, b, c` are distinct on line `a b`, their `proj` values are pairwise distinct!
  have proj_inj : ∀ x y : ℝ × ℝ, Collinear2 a b x → Collinear2 a b y → x ≠ y → proj x ≠ proj y := by
    intro x y hx hy hxy hpeq
    -- `y - x` is parallel to `u = b - a`, and `dot2 (y - x) u = proj y - proj x = 0`.
    have hdot0 : dot2 (sub2 y x) u = 0 := by
      have : dot2 (sub2 y x) u = proj y - proj x := by unfold proj dot2 sub2 u; ring
      linarith
    have hcross0 : cross2 u (sub2 y x) = 0 := by
      simp only [Collinear2, cross2, sub2, u] at hx hy ⊢; linarith
    have hsq : normSq u * normSq (sub2 y x) = dot2 (sub2 y x) u ^ 2 + cross2 u (sub2 y x) ^ 2 := by
      unfold normSq dot2 cross2; ring
    rw [hdot0, hcross0] at hsq
    have hu_pos : 0 < normSq u := normSq_pos_iff.mpr (sub2_ne_zero hab.symm)
    have hyx_pos : 0 < normSq (sub2 y x) := normSq_pos_iff.mpr (sub2_ne_zero hxy.symm)
    have hprod_pos : 0 < normSq u * normSq (sub2 y x) := mul_pos hu_pos hyx_pos
    linarith
  have hcola : Collinear2 a b a := by unfold Collinear2 cross2 sub2; ring
  have hcolb : Collinear2 a b b := by unfold Collinear2 cross2 sub2; ring
  -- Helper: given `q, r ∈ S` on line `a b` with `q ≠ r` and `0 ≤ dot2 (q - p) (r - q)`, derive `False`.
  have contra_pair : ∀ q r : ℝ × ℝ, q ∈ S → r ∈ S → q ≠ r →
      Collinear2 a b q → Collinear2 a b r →
      0 ≤ dot2 (sub2 q p) (sub2 r q) → False := by
    intro q r hqS hrS hqr hcolq hcolr hside
    have hnc_qr : ¬ Collinear2 q r p := by
      intro hcolp
      have h1 : distSqLine p q r = 0 := by unfold distSqLine; rw [hcolp]; simp
      have h2 := distSqLine_eq_of_collinear (p := p) hab hqr hcolq hcolr
      have hpos := distSqLine_pos hab hnc
      linarith
    have hlt := kelly_step hqr hnc_qr hside
    have heq := distSqLine_eq_of_collinear (p := p) hab hqr hcolq hcolr
    have hpr : p ≠ r := by
      intro h; subst h; exact hnc_qr (by unfold Collinear2 cross2 sub2; ring)
    have hnc_pr : ¬ Collinear2 p r q := by
      intro hcol
      apply hnc_qr
      unfold Collinear2 cross2 sub2 at hcol ⊢; linarith
    have hmem' : (q, p, r) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqS, Finset.mem_product.mpr ⟨hpS, hrS⟩⟩, hpr, hnc_pr⟩
    have hle := hmin (q, p, r) hmem'
    linarith
  -- Helper: if `0 ≤ proj q < proj r` (or `proj r < proj q ≤ 0`) for `q, r` on line `a b`,
  -- then `0 ≤ dot2 (q - p) (r - q)`.
  have side_from_proj : ∀ q r : ℝ × ℝ, Collinear2 a b q → Collinear2 a b r →
      (0 ≤ proj q ∧ proj q < proj r ∨ proj r < proj q ∧ proj q ≤ 0) →
      0 ≤ dot2 (sub2 q p) (sub2 r q) := by
    intro q r hcolq hcolr hord_proj
    -- Since `q, r` lie on line `a b`, `r - q = λ • u` where `λ = (proj r - proj q) / normSq u`!
    have hpar : cross2 u (sub2 r q) = 0 := by
      simp only [Collinear2, cross2, sub2, u] at hcolq hcolr ⊢; linarith
    have hu_pos : 0 < normSq u := normSq_pos_iff.mpr (sub2_ne_zero hab.symm)
    -- Identity: `normSq u * dot2 (q - p) (r - q) = proj q * (proj r - proj q)` when `cross2 u (r - q) = 0`!
    -- Wait: `(q - p) · (r - q)`: write `r - q = ((dot (r-q) u) / normSq u) • u`!
    have hid : normSq u * dot2 (sub2 q p) (sub2 r q) =
        proj q * (proj r - proj q) := by
      have h1 : normSq u * (r.1 - q.1) = (proj r - proj q) * u.1 := by
        simp only [normSq, proj, dot2, cross2, sub2, u] at hpar ⊢
        linear_combination -(b.2 - a.2) * hpar
      have h2 : normSq u * (r.2 - q.2) = (proj r - proj q) * u.2 := by
        simp only [normSq, proj, dot2, cross2, sub2, u] at hpar ⊢
        linear_combination (b.1 - a.1) * hpar
      unfold dot2 proj sub2
      calc normSq u * ((q.1 - p.1) * (r.1 - q.1) + (q.2 - p.2) * (r.2 - q.2))
          = (q.1 - p.1) * (normSq u * (r.1 - q.1)) + (q.2 - p.2) * (normSq u * (r.2 - q.2)) := by ring
        _ = (q.1 - p.1) * ((proj r - proj q) * u.1) + (q.2 - p.2) * ((proj r - proj q) * u.2) := by rw [h1, h2]
        _ = ((q.1 - p.1) * u.1 + (q.2 - p.2) * u.2) * (proj r - proj q) := by ring
    have hprod_nn : 0 ≤ proj q * (proj r - proj q) := by
      rcases hord_proj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonneg h1 (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith)
    exact nonneg_of_mul_nonneg_right (by rw [hid]; exact hprod_nn) hu_pos
  -- Now case-split on the signs of `proj a`, `proj b`, `proj c`!
  have hab_p : proj a ≠ proj b := proj_inj a b hcola hcolb hab
  have hac_p : proj a ≠ proj c := proj_inj a c hcola hcolc hca.symm
  have hbc_p : proj b ≠ proj c := proj_inj b c hcolb hcolc hcb.symm
  by_cases ha0 : 0 ≤ proj a
  · by_cases hb0 : 0 ≤ proj b
    · rcases lt_or_gt_of_ne hab_p with hlt | hgt
      · exact contra_pair a b haS hbS hab hcola hcolb (side_from_proj a b hcola hcolb (Or.inl ⟨ha0, hlt⟩))
      · exact contra_pair b a hbS haS hab.symm hcolb hcola (side_from_proj b a hcolb hcola (Or.inl ⟨hb0, hgt⟩))
    · by_cases hc0 : 0 ≤ proj c
      · rcases lt_or_gt_of_ne hac_p with hlt | hgt
        · exact contra_pair a c haS hcS hca.symm hcola hcolc (side_from_proj a c hcola hcolc (Or.inl ⟨ha0, hlt⟩))
        · exact contra_pair c a hcS haS hca hcolc hcola (side_from_proj c a hcolc hcola (Or.inl ⟨hc0, hgt⟩))
      · push_neg at hb0 hc0
        rcases lt_or_gt_of_ne hbc_p with hlt | hgt
        · exact contra_pair c b hcS hbS hcb hcolc hcolb (side_from_proj c b hcolc hcolb (Or.inr ⟨hlt, le_of_lt hc0⟩))
        · exact contra_pair b c hbS hcS hcb.symm hcolb hcolc (side_from_proj b c hcolb hcolc (Or.inr ⟨hgt, le_of_lt hb0⟩))
  · push_neg at ha0
    by_cases hb0 : 0 ≤ proj b
    · by_cases hc0 : 0 ≤ proj c
      · rcases lt_or_gt_of_ne hbc_p with hlt | hgt
        · exact contra_pair b c hbS hcS hcb.symm hcolb hcolc (side_from_proj b c hcolb hcolc (Or.inl ⟨hb0, hlt⟩))
        · exact contra_pair c b hcS hbS hcb hcolc hcolb (side_from_proj c b hcolc hcolb (Or.inl ⟨hc0, hgt⟩))
      · push_neg at hc0
        rcases lt_or_gt_of_ne hac_p with hlt | hgt
        · exact contra_pair c a hcS haS hca hcolc hcola (side_from_proj c a hcolc hcola (Or.inr ⟨hlt, le_of_lt hc0⟩))
        · exact contra_pair a c haS hcS hca.symm hcola hcolc (side_from_proj a c hcola hcolc (Or.inr ⟨hgt, le_of_lt ha0⟩))
    · push_neg at hb0
      rcases lt_or_gt_of_ne hab_p with hlt | hgt
      · exact contra_pair b a hbS haS hab.symm hcolb hcola (side_from_proj b a hcolb hcola (Or.inr ⟨hlt, le_of_lt hb0⟩))
      · exact contra_pair a b haS hbS hab hcola hcolb (side_from_proj a b hcola hcolb (Or.inr ⟨hgt, le_of_lt ha0⟩))

end OMA_mo_270352

theorem OMA.solution : type_of% @OMA.S_mo_270352.main := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro S hcard hdistx hhyp
    -- Apply Sylvester-Gallai (`d = 1`)
    have hord : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧ OMA_mo_270352.Collinear2 a b c := by
      intro a ha b hb hab
      have hax : a.1 ≠ b.1 := fun h => hab (hdistx a ha b hb h)
      let m : ℝ := (b.2 - a.2) / (b.1 - a.1)
      let k : ℝ := a.2 - m * a.1
      let P : Polynomial ℝ := Polynomial.C m * Polynomial.X + Polynomial.C k
      have hdeg : P.natDegree ≤ 1 := by
        calc P.natDegree
            ≤ max (Polynomial.C m * Polynomial.X).natDegree (Polynomial.C k).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max ((Polynomial.C m).natDegree + Polynomial.X.natDegree) 0 := by
              gcongr; exact Polynomial.natDegree_mul_le; simp
          _ ≤ 1 := by simp
      have hPa : P.eval a.1 = a.2 := by simp [P, m, k]
      have hPb : P.eval b.1 = b.2 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, m, k]
        have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hax.symm
        field_simp [hne]; ring
      obtain ⟨c, hcS, hcT, hPc⟩ := hhyp {a, b} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (Finset.card_pair hab) P hdeg (by intro p hp; simp at hp; rcases hp with rfl | rfl; exact hPa; exact hPb)
      have hca : c ≠ a := fun h => hcT (by simp [h])
      have hcb : c ≠ b := fun h => hcT (by simp [h])
      refine ⟨c, hcS, hca, hcb, (OMA_mo_270352.collinear_iff_line_eq hax).mpr ?_⟩
      simpa [P, m, k] using hPc
    obtain ⟨a, ha, b, hb, hab, hall⟩ := OMA_mo_270352.sylvester_gallai S hcard hdistx hord
    have hax : a.1 ≠ b.1 := fun h => hab (hdistx a ha b hb h)
    let m : ℝ := (b.2 - a.2) / (b.1 - a.1)
    let k : ℝ := a.2 - m * a.1
    refine ⟨Polynomial.C m * Polynomial.X + Polynomial.C k, ?_, ?_⟩
    · calc (Polynomial.C m * Polynomial.X + Polynomial.C k).natDegree
          ≤ max (Polynomial.C m * Polynomial.X).natDegree (Polynomial.C k).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max ((Polynomial.C m).natDegree + Polynomial.X.natDegree) 0 := by
            gcongr; exact Polynomial.natDegree_mul_le; simp
        _ ≤ 1 := by simp
    · intro p hp
      have := (OMA_mo_270352.collinear_iff_line_eq hax).mp (hall p hp)
      simpa [m, k] using this
  | succ d hd ih =>
    intro S hcard hdistx hhyp
    -- Pick any point `p0 ∈ S` and project `S \ {p0}` via divided differences!
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0⟩ := hSne
    let S0 : Finset (ℝ × ℝ) := S.erase p0
    let π : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (p.2 - p0.2) / (p.1 - p0.1))
    let S' : Finset (ℝ × ℝ) := S0.image π
    have hπ_inj : Set.InjOn π S0 := by
      intro p hp q hq hpq
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      have hx : (π p).1 = (π q).1 := congrArg Prod.fst hpq
      exact hdistx p hpS q hqS hx
    have hcard' : d + 1 ≤ S'.card := by
      rw [Finset.card_image_of_injOn hπ_inj, Finset.card_erase_of_mem hp0]
      omega
    have hdistx' : ∀ p ∈ S', ∀ q ∈ S', p.1 = q.1 → p = q := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨p1, hp1, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨q1, hq1, rfl⟩
      have h1 : p1 = q1 := hdistx p1 (Finset.mem_of_mem_erase hp1) q1 (Finset.mem_of_mem_erase hq1) hpq
      rw [h1]
    have hhyp' : ∀ T' : Finset (ℝ × ℝ), T' ⊆ S' → T'.card = d + 1 →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ d → (∀ p ∈ T', Q.eval p.1 = p.2) →
          ∃ q' ∈ S', q' ∉ T' ∧ Q.eval q'.1 = q'.2 := by
      intro T' hT'S' hT'card Q hQdeg hQT'
      -- Lift `T'` back to `T0 ⊆ S0`, then `T = insert p0 T0 ⊆ S` of card `d + 2`.
      let T0 : Finset (ℝ × ℝ) := S0.filter (fun p => π p ∈ T')
      have hT0_img : T0.image π = T' := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, T0]
        constructor
        · rintro ⟨p, ⟨_, hpT'⟩, rfl⟩; exact hpT'
        · intro hx
          rcases Finset.mem_image.mp (hT'S' hx) with ⟨p, hpS0, rfl⟩
          exact ⟨p, ⟨hpS0, hx⟩, rfl⟩
      have hT0_card : T0.card = d + 1 := by
        have h1 : (T0.image π).card = T0.card :=
          Finset.card_image_of_injOn (hπ_inj.mono (fun x hx => (Finset.mem_filter.mp hx).1))
        rw [← h1, hT0_img, hT'card]
      have hp0_not_T0 : p0 ∉ T0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      let T : Finset (ℝ × ℝ) := insert p0 T0
      have hTS : T ⊆ S := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpT0
        · exact hp0
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hpT0).1
      have hTcard : T.card = d + 1 + 1 := by
        rw [Finset.card_insert_of_notMem hp0_not_T0, hT0_card]
      -- Construct `P(X) = C p0.2 + (X - C p0.1) * Q` of degree `≤ d + 1`.
      let P : Polynomial ℝ := Polynomial.C p0.2 + (Polynomial.X - Polynomial.C p0.1) * Q
      have hPdeg : P.natDegree ≤ d + 1 := by
        have hlin : (Polynomial.X - Polynomial.C p0.1 : Polynomial ℝ).natDegree ≤ 1 := by
          calc (Polynomial.X - Polynomial.C p0.1).natDegree
              ≤ max Polynomial.X.natDegree (Polynomial.C p0.1).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by simp
        calc P.natDegree
            ≤ max (Polynomial.C p0.2).natDegree ((Polynomial.X - Polynomial.C p0.1) * Q).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 0 ((Polynomial.X - Polynomial.C p0.1).natDegree + Q.natDegree) := by
              gcongr; simp; exact Polynomial.natDegree_mul_le
          _ ≤ d + 1 := by omega
      have hPT : ∀ p ∈ T, P.eval p.1 = p.2 := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpT0
        · simp [P]
        · have hpS0 : p ∈ S0 := (Finset.mem_filter.mp hpT0).1
          have hpne : p ≠ p0 := (Finset.mem_erase.mp hpS0).1
          have hpx : p.1 - p0.1 ≠ 0 :=
            sub_ne_zero.mpr (fun h => hpne (hdistx p (Finset.mem_of_mem_erase hpS0) p0 hp0 h))
          have hQp : Q.eval p.1 = (p.2 - p0.2) / (p.1 - p0.1) :=
            hQT' (π p) (Finset.mem_filter.mp hpT0).2
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_X, hQp]
          rw [mul_div_cancel₀ _ hpx]; ring
      obtain ⟨q, hqS, hqT, hPq⟩ := hhyp T hTS hTcard P hPdeg hPT
      have hqp0 : q ≠ p0 := fun h => hqT (Finset.mem_insert.mpr (Or.inl h))
      have hqS0 : q ∈ S0 := Finset.mem_erase.mpr ⟨hqp0, hqS⟩
      have hq'not : π q ∉ T' := fun h =>
        hqT (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqS0, h⟩)))
      have hqx : q.1 - p0.1 ≠ 0 := sub_ne_zero.mpr (fun h => hqp0 (hdistx q hqS p0 hp0 h))
      refine ⟨π q, Finset.mem_image.mpr ⟨q, hqS0, rfl⟩, hq'not, ?_⟩
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X] at hPq
      change Q.eval q.1 = (q.2 - p0.2) / (q.1 - p0.1)
      rw [eq_div_iff hqx]
      linarith
    obtain ⟨Q, hQdeg, hQS'⟩ := ih S' hcard' hdistx' hhyp'
    let P : Polynomial ℝ := Polynomial.C p0.2 + (Polynomial.X - Polynomial.C p0.1) * Q
    have hPdeg : P.natDegree ≤ d + 1 := by
      have hlin : (Polynomial.X - Polynomial.C p0.1 : Polynomial ℝ).natDegree ≤ 1 := by
        calc (Polynomial.X - Polynomial.C p0.1).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C p0.1).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by simp
      calc P.natDegree
          ≤ max (Polynomial.C p0.2).natDegree ((Polynomial.X - Polynomial.C p0.1) * Q).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.X - Polynomial.C p0.1).natDegree + Q.natDegree) := by
            gcongr; simp; exact Polynomial.natDegree_mul_le
        _ ≤ d + 1 := by omega
    refine ⟨P, hPdeg, fun p hp => ?_⟩
    by_cases hpp0 : p = p0
    · subst hpp0; simp [P]
    · have hpS0 : p ∈ S0 := Finset.mem_erase.mpr ⟨hpp0, hp⟩
      have hpx : p.1 - p0.1 ≠ 0 := sub_ne_zero.mpr (fun h => hpp0 (hdistx p hp p0 hp0 h))
      have hQp : Q.eval p.1 = (p.2 - p0.2) / (p.1 - p0.1) :=
        hQS' (π p) (Finset.mem_image.mpr ⟨p, hpS0, rfl⟩)
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, hQp]
      rw [mul_div_cancel₀ _ hpx]; ring
