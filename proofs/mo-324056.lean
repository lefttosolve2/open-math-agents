import OMAStatements.S_mo_324056

namespace OMA.P_mo_324056

open OMA.S_mo_324056

section OrderedFieldGeom

variable {F : Type} [Field F] [LinearOrder F] [IsOrderedRing F]

private lemma one_add_sq_pos (t : F) : 0 < 1 + t * t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t)

private lemma normSq_nonneg (p : F × F) : 0 ≤ normSq p :=
  add_nonneg (mul_self_nonneg p.1) (mul_self_nonneg p.2)

private lemma distSq_nonneg (p q : F × F) : 0 ≤ distSq p q :=
  normSq_nonneg (p.1 - q.1, p.2 - q.2)

private lemma le_of_sq_le_sq {a b : F} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : 0 < a - b := sub_pos.mpr hlt
  have h2 : 0 < a + b := add_pos_of_pos_of_nonneg (lt_of_le_of_lt hb hlt) hb
  have hprod : 0 < (a - b) * (a + b) := mul_pos h1 h2
  have hdiff : (a - b) * (a + b) = a * a - b * b := by ring
  rw [hdiff] at hprod
  exact not_lt_of_ge (sub_nonpos.mpr h) hprod

private lemma lt_of_sq_lt_sq {a b : F} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_contra hle
  push Not at hle
  have h1 : 0 ≤ a - b := sub_nonneg.mpr hle
  have h2 : 0 ≤ a + b := add_nonneg (le_trans hb hle) hb
  have hprod : 0 ≤ (a - b) * (a + b) := mul_nonneg h1 h2
  have hdiff : (a - b) * (a + b) = a * a - b * b := by ring
  rw [hdiff] at hprod
  exact not_le_of_gt (sub_neg.mpr h) hprod

private lemma cauchy_schwarz_2d (w z : F × F) {r₀ R : F}
    (hr₀ : 0 ≤ r₀) (hR : 0 ≤ R) (hw : normSq w = r₀ * r₀) (hz : normSq z = R * R) :
    w.1 * z.1 + w.2 * z.2 ≤ r₀ * R := by
  apply le_of_sq_le_sq (mul_nonneg hr₀ hR)
  have hid :
      (r₀ * R) * (r₀ * R) - (w.1 * z.1 + w.2 * z.2) * (w.1 * z.1 + w.2 * z.2) =
        (w.1 * z.2 - w.2 * z.1) * (w.1 * z.2 - w.2 * z.1) := by
    have h1 : (r₀ * R) * (r₀ * R) = (r₀ * r₀) * (R * R) := by ring
    rw [h1, ← hw, ← hz]
    unfold normSq
    ring
  have hnn : 0 ≤ (w.1 * z.2 - w.2 * z.1) * (w.1 * z.2 - w.2 * z.1) := mul_self_nonneg _
  rw [← hid] at hnn
  exact sub_nonneg.mp hnn

private lemma reverse_triangle_sq (w z : F × F) {r₀ R : F}
    (hr₀ : 0 ≤ r₀) (hR : 0 ≤ R) (hw : normSq w = r₀ * r₀) (hz : normSq z = R * R) :
    (r₀ - R) * (r₀ - R) ≤ distSq w z := by
  have hcs := cauchy_schwarz_2d w z hr₀ hR hw hz
  have hdiff :
      distSq w z - (r₀ - R) * (r₀ - R) = 2 * (r₀ * R - (w.1 * z.1 + w.2 * z.2)) := by
    have h1 : distSq w z = normSq w + normSq z - 2 * (w.1 * z.1 + w.2 * z.2) := by
      unfold distSq normSq
      ring
    rw [h1, hw, hz]
    ring
  have hnn : 0 ≤ distSq w z - (r₀ - R) * (r₀ - R) := by
    rw [hdiff]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hcs)
  exact sub_nonneg.mp hnn

private lemma triangle_sq (u w z : F × F) {r₁ r₂ : F}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h1 : distSq u w = r₁ * r₁) (h2 : distSq w z = r₂ * r₂) :
    distSq u z ≤ (r₁ + r₂) * (r₁ + r₂) := by
  let a : F × F := (u.1 - w.1, u.2 - w.2)
  let b : F × F := (w.1 - z.1, w.2 - z.2)
  have hcs : a.1 * b.1 + a.2 * b.2 ≤ r₁ * r₂ :=
    cauchy_schwarz_2d a b hr₁ hr₂ h1 h2
  have hdiff :
      (r₁ + r₂) * (r₁ + r₂) - distSq u z = 2 * (r₁ * r₂ - (a.1 * b.1 + a.2 * b.2)) := by
    have hduz : distSq u z = normSq a + normSq b + 2 * (a.1 * b.1 + a.2 * b.2) := by
      dsimp only [a, b]
      unfold distSq normSq
      ring
    have ha : normSq a = r₁ * r₁ := h1
    have hb : normSq b = r₂ * r₂ := h2
    rw [hduz, ha, hb]
    ring
  have hnn : 0 ≤ (r₁ + r₂) * (r₁ + r₂) - distSq u z := by
    rw [hdiff]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hcs)
  exact sub_nonneg.mp hnn

private lemma circleArcPt_eq_div (z : F × F) {R : F} (hR : R ≠ 0) (r₀ t : F) :
    circleArcPt z R r₀ t =
      (r₀ * ((1 - t * t) * z.1 - (2 * t) * z.2) / (R * (1 + t * t)),
       r₀ * ((1 - t * t) * z.2 + (2 * t) * z.1) / (R * (1 + t * t))) := by
  have hd : 1 + t * t ≠ 0 := ne_of_gt (one_add_sq_pos t)
  have hD : R * (1 + t * t) ≠ 0 := mul_ne_zero hR hd
  unfold circleArcPt
  refine Prod.ext ?_ ?_
  · apply mul_right_cancel₀ hD
    rw [div_mul_cancel₀ _ hD]
    have hl :
        r₀ / R * ((1 - t * t) / (1 + t * t) * z.1 - 2 * t / (1 + t * t) * z.2) *
            (R * (1 + t * t)) =
          (r₀ / R * R) *
            (((1 - t * t) / (1 + t * t) * (1 + t * t)) * z.1 -
              ((2 * t) / (1 + t * t) * (1 + t * t)) * z.2) := by
      ring
    rw [hl, div_mul_cancel₀ _ hR, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
  · apply mul_right_cancel₀ hD
    rw [div_mul_cancel₀ _ hD]
    have hl :
        r₀ / R * ((1 - t * t) / (1 + t * t) * z.2 + 2 * t / (1 + t * t) * z.1) *
            (R * (1 + t * t)) =
          (r₀ / R * R) *
            (((1 - t * t) / (1 + t * t) * (1 + t * t)) * z.2 +
              ((2 * t) / (1 + t * t) * (1 + t * t)) * z.1) := by
      ring
    rw [hl, div_mul_cancel₀ _ hR, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]

private lemma normSq_circleArcPt (z : F × F) {R : F} (hR : R ≠ 0) (hz : normSq z = R * R)
    (r₀ t : F) :
    normSq (circleArcPt z R r₀ t) = r₀ * r₀ := by
  have hd : 1 + t * t ≠ 0 := ne_of_gt (one_add_sq_pos t)
  set D : F := R * (1 + t * t)
  have hD : D ≠ 0 := mul_ne_zero hR hd
  have hD2 : D * D ≠ 0 := mul_ne_zero hD hD
  apply mul_right_cancel₀ hD2
  rw [circleArcPt_eq_div z hR r₀ t]
  unfold normSq
  have hlhs :
      ((r₀ * ((1 - t * t) * z.1 - (2 * t) * z.2) / D) *
          (r₀ * ((1 - t * t) * z.1 - (2 * t) * z.2) / D) +
        (r₀ * ((1 - t * t) * z.2 + (2 * t) * z.1) / D) *
          (r₀ * ((1 - t * t) * z.2 + (2 * t) * z.1) / D)) * (D * D) =
        r₀ * r₀ * ((1 + t * t) * (1 + t * t)) * (z.1 * z.1 + z.2 * z.2) := by
    have hmul : ∀ a : F, (a / D) * (a / D) * (D * D) = a * a := fun a => by
      have : (a / D) * (a / D) * (D * D) = ((a / D) * D) * ((a / D) * D) := by ring
      rw [this, div_mul_cancel₀ _ hD]
    rw [add_mul, hmul, hmul]
    ring
  rw [hlhs]
  have hz' : z.1 * z.1 + z.2 * z.2 = R * R := hz
  rw [hz']
  dsimp only [D]
  ring

private lemma distSq_circleArcPt_center (z : F × F) {R : F} (hR : R ≠ 0) (hz : normSq z = R * R)
    (r₀ t : F) :
    distSq (circleArcPt z R r₀ t) z =
      (r₀ - R) * (r₀ - R) + 4 * r₀ * R * (t * t) / (1 + t * t) := by
  have hd : 1 + t * t ≠ 0 := ne_of_gt (one_add_sq_pos t)
  set D : F := R * (1 + t * t)
  have hD : D ≠ 0 := mul_ne_zero hR hd
  have hD2 : D * D ≠ 0 := mul_ne_zero hD hD
  apply mul_right_cancel₀ hD2
  rw [circleArcPt_eq_div z hR r₀ t]
  unfold distSq normSq
  have hsub : ∀ a b : F, (a / D - b) * (a / D - b) * (D * D) = (a - b * D) * (a - b * D) := by
    intro a b
    have : (a / D - b) * (a / D - b) * (D * D) = ((a / D - b) * D) * ((a / D - b) * D) := by ring
    rw [this, sub_mul, div_mul_cancel₀ _ hD]
  rw [add_mul, hsub, hsub]
  have hz' : z.1 * z.1 + z.2 * z.2 = R * R := hz
  have hlhs :
      (r₀ * ((1 - t * t) * z.1 - 2 * t * z.2) - z.1 * D) *
          (r₀ * ((1 - t * t) * z.1 - 2 * t * z.2) - z.1 * D) +
        (r₀ * ((1 - t * t) * z.2 + 2 * t * z.1) - z.2 * D) *
          (r₀ * ((1 - t * t) * z.2 + 2 * t * z.1) - z.2 * D) =
        (z.1 * z.1 + z.2 * z.2) *
          ((r₀ * (1 - t * t) - D) * (r₀ * (1 - t * t) - D) +
            (r₀ * (2 * t)) * (r₀ * (2 * t))) := by
    ring
  rw [hlhs, hz']
  have hrhs :
      ((r₀ - R) * (r₀ - R) + 4 * r₀ * R * (t * t) / (1 + t * t)) * (D * D) =
        (r₀ - R) * (r₀ - R) * (D * D) +
          4 * r₀ * R * (t * t) * (R * R * (1 + t * t)) := by
    rw [add_mul]
    congr 1
    dsimp only [D]
    have hsimp :
        4 * r₀ * R * (t * t) / (1 + t * t) * (R * (1 + t * t) * (R * (1 + t * t))) =
          (4 * r₀ * R * (t * t) / (1 + t * t) * (1 + t * t)) * (R * R * (1 + t * t)) := by
      ring
    rw [hsimp, div_mul_cancel₀ _ hd]
  rw [hrhs]
  dsimp only [D]
  ring

private lemma distSq_circleArcPt_chord (z : F × F) {R : F} (hR : R ≠ 0) (hz : normSq z = R * R)
    (r₀ t : F) :
    distSq (circleArcPt z R r₀ t) (circleArcPt z R r₀ (-t)) =
      16 * (r₀ * r₀) * (t * t) / ((1 + t * t) * (1 + t * t)) := by
  have hd : 1 + t * t ≠ 0 := ne_of_gt (one_add_sq_pos t)
  set D : F := R * (1 + t * t)
  have hD : D ≠ 0 := mul_ne_zero hR hd
  have hD2 : D * D ≠ 0 := mul_ne_zero hD hD
  apply mul_right_cancel₀ hD2
  have h2 :
      circleArcPt z R r₀ (-t) =
        (r₀ * ((1 - t * t) * z.1 + (2 * t) * z.2) / D,
         r₀ * ((1 - t * t) * z.2 - (2 * t) * z.1) / D) := by
    rw [circleArcPt_eq_div z hR r₀ (-t)]
    refine Prod.ext ?_ ?_
    · dsimp only [D]; congr 1 <;> ring
    · dsimp only [D]; congr 1 <;> ring
  rw [circleArcPt_eq_div z hR r₀ t, h2]
  unfold distSq normSq
  have hdiff : ∀ a b : F, (a / D - b / D) * (a / D - b / D) * (D * D) = (a - b) * (a - b) := by
    intro a b
    have : (a / D - b / D) * (a / D - b / D) * (D * D) =
        ((a / D - b / D) * D) * ((a / D - b / D) * D) := by ring
    rw [this, sub_mul, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
  rw [add_mul, hdiff, hdiff]
  have hz' : z.1 * z.1 + z.2 * z.2 = R * R := hz
  have hlhs :
      (r₀ * ((1 - t * t) * z.1 - 2 * t * z.2) - r₀ * ((1 - t * t) * z.1 + 2 * t * z.2)) *
          (r₀ * ((1 - t * t) * z.1 - 2 * t * z.2) - r₀ * ((1 - t * t) * z.1 + 2 * t * z.2)) +
        (r₀ * ((1 - t * t) * z.2 + 2 * t * z.1) - r₀ * ((1 - t * t) * z.2 - 2 * t * z.1)) *
          (r₀ * ((1 - t * t) * z.2 + 2 * t * z.1) - r₀ * ((1 - t * t) * z.2 - 2 * t * z.1)) =
        16 * (r₀ * r₀) * (t * t) * (z.1 * z.1 + z.2 * z.2) := by
    ring
  rw [hlhs, hz']
  dsimp only [D]
  have hd2 : (1 + t * t) * (1 + t * t) ≠ 0 := mul_ne_zero hd hd
  have hrhs :
      16 * (r₀ * r₀) * (t * t) / ((1 + t * t) * (1 + t * t)) *
          (R * (1 + t * t) * (R * (1 + t * t))) =
        (16 * (r₀ * r₀) * (t * t) / ((1 + t * t) * (1 + t * t)) *
          ((1 + t * t) * (1 + t * t))) * (R * R) := by
    ring
  rw [hrhs, div_mul_cancel₀ _ hd2]

/-! ### Part 1: Circular-arc embedding inside `Δ(z, δ) \ K` -/

private theorem circular_arc_in_disk_compl
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K)
    (z : F × F) (R δ : F) (hR : 0 < R) (hz : normSq z = R * R)
    (hbdr : IsBoundaryPt K z) (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ r₀ t₀ : F, 0 < r₀ ∧ 0 < t₀ ∧
      (∀ t : F, -t₀ ≤ t → t ≤ t₀ → circleArcPt z R r₀ t ∈ openDisk z δ \ K) ∧
      δ * δ < distSq (circleArcPt z R r₀ t₀) (circleArcPt z R r₀ (-t₀)) := by
  have hδ4 : 0 < δ / 4 := div_pos hδ (by norm_num)
  obtain ⟨_, ⟨w₀, hw₀_disk, hw₀_notK⟩⟩ := hbdr (δ / 4) hδ4
  obtain ⟨r₀, hr₀_nn, hr₀_sq⟩ := hsqrt (normSq w₀) (normSq_nonneg w₀)
  have hrev : (r₀ - R) * (r₀ - R) ≤ distSq w₀ z :=
    reverse_triangle_sq w₀ z hr₀_nn (le_of_lt hR) hr₀_sq.symm hz
  have hdiff_sq : (r₀ - R) * (r₀ - R) < (δ / 4) * (δ / 4) := lt_of_le_of_lt hrev hw₀_disk
  have hR_sub_r₀ : R - r₀ < δ / 4 := by
    apply lt_of_sq_lt_sq (le_of_lt hδ4)
    have : (R - r₀) * (R - r₀) = (r₀ - R) * (r₀ - R) := by ring
    rwa [this]
  have hr₀_gt_34R : 3 * R / 4 < r₀ := by
    have h1 : R - δ / 4 < r₀ := sub_lt_comm.mp hR_sub_r₀
    have h2 : 3 * R / 4 ≤ R - δ / 4 := by
      have hdiv : δ / 4 ≤ R / 4 := div_le_div_of_nonneg_right hδR (by norm_num)
      have heq : 3 * R / 4 = R - R / 4 := by ring
      rw [heq]
      exact sub_le_sub_left hdiv R
    exact lt_of_le_of_lt h2 h1
  have hr₀_pos : 0 < r₀ :=
    lt_trans (div_pos (mul_pos (by norm_num) hR) (by norm_num)) hr₀_gt_34R
  have hr₀_gt_34δ : 3 * δ / 4 < r₀ :=
    lt_of_le_of_lt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδR (by norm_num)) (by norm_num))
      hr₀_gt_34R
  let t₀ : F := δ / (3 * r₀)
  have ht₀_pos : 0 < t₀ := div_pos hδ (mul_pos (by norm_num) hr₀_pos)
  have hδ2 : 0 < δ * δ := mul_pos hδ hδ
  refine ⟨r₀, t₀, hr₀_pos, ht₀_pos, ?_, ?_⟩
  · intro t htl htu
    have hnotK : circleArcPt z R r₀ t ∉ K := by
      intro hin
      apply hw₀_notK
      apply hrot (circleArcPt z R r₀ t) w₀ _ hin
      rw [normSq_circleArcPt z (ne_of_gt hR) hz r₀ t, hr₀_sq]
    have hdisk : circleArcPt z R r₀ t ∈ openDisk z δ := by
      show distSq (circleArcPt z R r₀ t) z < δ * δ
      rw [distSq_circleArcPt_center z (ne_of_gt hR) hz r₀ t]
      have ht2_le : t * t ≤ t₀ * t₀ := by
        have hsum : 0 ≤ t₀ + t := by
          have h := add_le_add_left htl t₀
          rw [neg_add_cancel, add_comm] at h
          exact h
        have h1 : 0 ≤ (t₀ - t) * (t₀ + t) := mul_nonneg (sub_nonneg.mpr htu) hsum
        have h2 : (t₀ - t) * (t₀ + t) = t₀ * t₀ - t * t := by ring
        rw [h2] at h1
        exact sub_nonneg.mp h1
      have h1_le : 1 ≤ 1 + t * t := le_add_of_nonneg_right (mul_self_nonneg t)
      have h4rR_nn : 0 ≤ 4 * r₀ * R :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr₀_pos)) (le_of_lt hR)
      have hnum_nn : 0 ≤ 4 * r₀ * R * (t * t) := mul_nonneg h4rR_nn (mul_self_nonneg t)
      have hdiv_le : 4 * r₀ * R * (t * t) / (1 + t * t) ≤ 4 * r₀ * R * (t * t) :=
        div_le_self hnum_nn h1_le
      have hterm_le : 4 * r₀ * R * (t * t) ≤ 4 * r₀ * R * (t₀ * t₀) :=
        mul_le_mul_of_nonneg_left ht2_le h4rR_nn
      have hterm_eq : 4 * r₀ * R * (t₀ * t₀) = 4 * R * (δ * δ) / (9 * r₀) := by
        dsimp only [t₀]
        have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
        have h9r : 9 * r₀ ≠ 0 := mul_ne_zero (by norm_num) hr₀_ne
        have h3r : 3 * r₀ ≠ 0 := mul_ne_zero (by norm_num) hr₀_ne
        apply mul_right_cancel₀ h9r
        rw [div_mul_cancel₀ _ h9r]
        have hl :
            4 * r₀ * R * (δ / (3 * r₀) * (δ / (3 * r₀))) * (9 * r₀) =
              4 * R * ((δ / (3 * r₀) * (3 * r₀)) * (δ / (3 * r₀) * (3 * r₀))) := by
          ring
        rw [hl, div_mul_cancel₀ _ h3r]
      have hterm_lt : 4 * R * (δ * δ) / (9 * r₀) < 16 / 27 * (δ * δ) := by
        rw [div_lt_iff₀ (mul_pos (by norm_num) hr₀_pos)]
        have hmul : 16 / 27 * (δ * δ) * (9 * r₀) = 16 / 3 * r₀ * (δ * δ) := by ring
        rw [hmul]
        have hcoeff : 4 * R < 16 / 3 * r₀ := by
          have h := mul_lt_mul_of_pos_left hr₀_gt_34R (show (0 : F) < 16 / 3 by norm_num)
          have hl : 16 / 3 * (3 * R / 4) = 4 * R := by ring
          rwa [hl] at h
        exact mul_lt_mul_of_pos_right hcoeff hδ2
      have h16 : (δ / 4) * (δ / 4) = 1 / 16 * (δ * δ) := by ring
      have hfrac_lt : (1 / 16 + 16 / 27 : F) < 1 := by
        have heq : (1 / 16 + 16 / 27 : F) = 283 / 432 := by ring
        rw [heq, div_lt_iff₀ (by norm_num), one_mul]
        exact_mod_cast (by decide : (283 : ℕ) < 432)
      have hsum_lt : (1 / 16 + 16 / 27 : F) * (δ * δ) < 1 * (δ * δ) :=
        mul_lt_mul_of_pos_right hfrac_lt hδ2
      have hcomb : 1 / 16 * (δ * δ) + 16 / 27 * (δ * δ) = (1 / 16 + 16 / 27) * (δ * δ) := by ring
      calc
        (r₀ - R) * (r₀ - R) + 4 * r₀ * R * (t * t) / (1 + t * t)
            < 1 / 16 * (δ * δ) + 16 / 27 * (δ * δ) := by
              rw [← h16]
              exact add_lt_add hdiff_sq
                (lt_of_le_of_lt (le_trans hdiv_le hterm_le) (by rwa [hterm_eq]))
        _ = (1 / 16 + 16 / 27) * (δ * δ) := hcomb
        _ < 1 * (δ * δ) := hsum_lt
        _ = δ * δ := one_mul _
    exact ⟨hdisk, hnotK⟩
  · rw [distSq_circleArcPt_chord z (ne_of_gt hR) hz r₀ t₀]
    have ht₀_lt : t₀ < 4 / 9 := by
      dsimp only [t₀]
      rw [div_lt_iff₀ (mul_pos (by norm_num) hr₀_pos)]
      have h := mul_lt_mul_of_pos_left hr₀_gt_34δ (show (0 : F) < 4 / 3 by norm_num)
      have hl : 4 / 3 * (3 * δ / 4) = δ := by ring
      have hr : 4 / 3 * r₀ = 4 / 9 * (3 * r₀) := by ring
      rwa [hl, hr] at h
    have ht₀_sq_lt : t₀ * t₀ < 1 / 3 := by
      have h1 : t₀ * t₀ < (4 / 9 : F) * (4 / 9) :=
        mul_lt_mul'' ht₀_lt ht₀_lt (le_of_lt ht₀_pos) (le_of_lt ht₀_pos)
      refine lt_trans h1 ?_
      have heq : (4 / 9 : F) * (4 / 9) = 16 / 81 := by ring
      rw [heq, div_lt_div_iff₀ (by norm_num) (by norm_num), one_mul]
      have h16 : (16 : F) * 3 = ((48 : ℕ) : F) := by norm_num
      rw [h16]
      exact_mod_cast (by decide : (48 : ℕ) < 81)
    have hden_lt : (1 + t₀ * t₀) * (1 + t₀ * t₀) < 16 / 9 := by
      have h1 : 1 + t₀ * t₀ < 4 / 3 := by
        have h := add_lt_add_right ht₀_sq_lt (1 : F)
        have hr : (1 : F) + 1 / 3 = 4 / 3 := by ring
        rwa [hr] at h
      have h0 : 0 ≤ 1 + t₀ * t₀ := le_of_lt (one_add_sq_pos t₀)
      have h2 : (1 + t₀ * t₀) * (1 + t₀ * t₀) < (4 / 3 : F) * (4 / 3) :=
        mul_lt_mul'' h1 h1 h0 h0
      have hr : (4 / 3 : F) * (4 / 3) = 16 / 9 := by norm_num
      rwa [hr] at h2
    have hnum_eq : 16 * (r₀ * r₀) * (t₀ * t₀) = 16 / 9 * (δ * δ) := by
      dsimp only [t₀]
      have h3r : 3 * r₀ ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hr₀_pos)
      have hl :
          16 * (r₀ * r₀) * (δ / (3 * r₀) * (δ / (3 * r₀))) =
            16 / 9 * ((δ / (3 * r₀) * (3 * r₀)) * (δ / (3 * r₀) * (3 * r₀))) := by
        ring
      rw [hl, div_mul_cancel₀ _ h3r]
    rw [hnum_eq, lt_div_iff₀ (mul_pos (one_add_sq_pos t₀) (one_add_sq_pos t₀))]
    have hlt := mul_lt_mul_of_pos_left hden_lt hδ2
    rwa [mul_comm (δ * δ) (16 / 9)] at hlt

/-! ### Part 2: Openness of `Δ(z, δ) \ K` and uniform Vitushkin ratio bound `≤ 4` -/

private lemma openDisk_isPlaneOpen
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (z : F × F) (δ : F) (hδ : 0 < δ) :
    IsPlaneOpen (openDisk z δ) := by
  intro w hw
  obtain ⟨rw, hrw_nn, hrw_sq⟩ := hsqrt (distSq w z) (distSq_nonneg w z)
  have hrw_lt : rw < δ := lt_of_sq_lt_sq (le_of_lt hδ) (by rwa [hrw_sq])
  refine ⟨δ - rw, sub_pos.mpr hrw_lt, ?_⟩
  intro u hu
  obtain ⟨ru, hru_nn, hru_sq⟩ := hsqrt (distSq u w) (distSq_nonneg u w)
  have hru_lt : ru < δ - rw := lt_of_sq_lt_sq (le_of_lt (sub_pos.mpr hrw_lt)) (by rwa [hru_sq])
  have htri : distSq u z ≤ (ru + rw) * (ru + rw) :=
    triangle_sq u w z hru_nn hrw_nn hru_sq.symm hrw_sq.symm
  have hsum_lt : ru + rw < δ := lt_sub_iff_add_lt.mp hru_lt
  have hsq_lt : (ru + rw) * (ru + rw) < δ * δ :=
    mul_lt_mul'' hsum_lt hsum_lt (add_nonneg hru_nn hrw_nn) (add_nonneg hru_nn hrw_nn)
  exact lt_of_le_of_lt htri hsq_lt

private lemma isPlaneOpen_inter {U V : Set (F × F)}
    (hU : IsPlaneOpen U) (hV : IsPlaneOpen V) : IsPlaneOpen (U ∩ V) := by
  intro w ⟨hwU, hwV⟩
  obtain ⟨ε₁, hε₁, hsub₁⟩ := hU w hwU
  obtain ⟨ε₂, hε₂, hsub₂⟩ := hV w hwV
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro u hu
  have hmin_nn : 0 ≤ min ε₁ ε₂ := le_of_lt (lt_min hε₁ hε₂)
  have h1 : distSq u w < ε₁ * ε₁ :=
    lt_of_lt_of_le hu (mul_le_mul (min_le_left _ _) (min_le_left _ _) hmin_nn (le_of_lt hε₁))
  have h2 : distSq u w < ε₂ * ε₂ :=
    lt_of_lt_of_le hu (mul_le_mul (min_le_right _ _) (min_le_right _ _) hmin_nn (le_of_lt hε₂))
  exact ⟨hsub₁ h1, hsub₂ h2⟩

private theorem vitushkin_ratio_le_four
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K) (hclosed : IsPlaneOpen Kᶜ)
    (cap : AnalyticCapData F) (z : F × F) (R δ : F)
    (hR : 0 < R) (hz : normSq z = R * R) (hbdr : IsBoundaryPt K z)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    δ / 4 ≤ cap.α (openDisk z δ \ K) ∧
    cap.α (openDisk z δ \ planeInterior K) / cap.α (openDisk z δ \ K) ≤ 4 := by
  obtain ⟨r₀, t₀, hr₀, ht₀, harc_sub, hchord⟩ :=
    circular_arc_in_disk_compl hsqrt K hrot z R δ hR hz hbdr hδ hδR
  have hopen : IsPlaneOpen (openDisk z δ \ K) :=
    isPlaneOpen_inter (openDisk_isPlaneOpen hsqrt z δ hδ) hclosed
  have hα_eq_γ : cap.α (openDisk z δ \ K) = cap.γ (openDisk z δ \ K) :=
    cap.alpha_eq_gamma_open _ hopen
  have harc_cap :
      δ / 4 ≤ cap.γ {w : F × F | ∃ t : F, -t₀ ≤ t ∧ t ≤ t₀ ∧ w = circleArcPt z R r₀ t} :=
    cap.gamma_arc_ge z R r₀ t₀ δ hR hr₀ ht₀ hδ (le_of_lt hchord)
  have hsub :
      {w : F × F | ∃ t : F, -t₀ ≤ t ∧ t ≤ t₀ ∧ w = circleArcPt z R r₀ t} ⊆
        openDisk z δ \ K := by
    intro w ⟨t, htl, htu, hw⟩
    rw [hw]
    exact harc_sub t htl htu
  have hlow : δ / 4 ≤ cap.α (openDisk z δ \ K) := by
    rw [hα_eq_γ]
    exact le_trans harc_cap (cap.gamma_mono hsub)
  have hα_pos : 0 < cap.α (openDisk z δ \ K) :=
    lt_of_lt_of_le (div_pos hδ (by norm_num)) hlow
  have hup : cap.α (openDisk z δ \ planeInterior K) ≤ δ :=
    le_trans (cap.alpha_mono (fun _ hw => hw.1)) (cap.alpha_disk_le z δ hδ)
  refine ⟨hlow, ?_⟩
  rw [div_le_iff₀ hα_pos]
  have h4 : δ ≤ 4 * cap.α (openDisk z δ \ K) := by
    have h := mul_le_mul_of_nonneg_left hlow (show (0 : F) ≤ 4 by norm_num)
    have hl : 4 * (δ / 4) = δ := by ring
    rwa [hl] at h
  exact le_trans hup h4

/-! ### Part 3: Origin annulus dichotomy -/

private theorem origin_annulus_dichotomy
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K) (δ : F) (hδ : 0 < δ) :
    (∃ r₀ : F, δ / 2 < r₀ ∧ r₀ < δ ∧
      ∀ w : F × F, normSq w = r₀ * r₀ → w ∈ openDisk (0, 0) δ \ K) ∨
    (∀ w : F × F, (δ / 2) * (δ / 2) < normSq w → normSq w < δ * δ →
      w ∈ planeInterior K) := by
  by_cases hex :
      ∃ w : F × F, (δ / 2) * (δ / 2) < normSq w ∧ normSq w < δ * δ ∧ w ∉ K
  · left
    obtain ⟨w₀, hgt, hlt, hnotK⟩ := hex
    obtain ⟨r₀, hr₀_nn, hr₀_sq⟩ := hsqrt (normSq w₀) (normSq_nonneg w₀)
    have hr₀_gt : δ / 2 < r₀ := by
      apply lt_of_sq_lt_sq hr₀_nn
      rwa [hr₀_sq]
    have hr₀_lt : r₀ < δ := by
      apply lt_of_sq_lt_sq (le_of_lt hδ)
      rwa [hr₀_sq]
    refine ⟨r₀, hr₀_gt, hr₀_lt, ?_⟩
    intro w hw
    have hdisk : w ∈ openDisk (0, 0) δ := by
      show distSq w (0, 0) < δ * δ
      have h0 : distSq w (0, 0) = normSq w := by
        unfold distSq normSq
        ring
      rw [h0, hw, hr₀_sq]
      exact hlt
    have hwnotK : w ∉ K := by
      intro hin
      apply hnotK
      exact hrot w w₀ (by rw [hw, hr₀_sq]) hin
    exact ⟨hdisk, hwnotK⟩
  · right
    push Not at hex
    intro w hgt hlt
    obtain ⟨rw, hrw_nn, hrw_sq⟩ := hsqrt (normSq w) (normSq_nonneg w)
    have hrw_gt : δ / 2 < rw := by
      apply lt_of_sq_lt_sq hrw_nn
      rwa [hrw_sq]
    have hrw_lt : rw < δ := by
      apply lt_of_sq_lt_sq (le_of_lt hδ)
      rwa [hrw_sq]
    let ε : F := min (rw - δ / 2) (δ - rw)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr hrw_gt) (sub_pos.mpr hrw_lt)
    refine ⟨ε, hε_pos, ?_⟩
    intro u hu
    obtain ⟨ru, hru_nn, hru_sq⟩ := hsqrt (normSq u) (normSq_nonneg u)
    have hrev : (ru - rw) * (ru - rw) ≤ distSq u w :=
      reverse_triangle_sq u w hru_nn hrw_nn hru_sq.symm hrw_sq.symm
    have hdiff_sq : (ru - rw) * (ru - rw) < ε * ε := lt_of_le_of_lt hrev hu
    have hru_lt_hi : ru - rw < ε := lt_of_sq_lt_sq (le_of_lt hε_pos) hdiff_sq
    have hrw_lt_lo : rw - ru < ε := by
      apply lt_of_sq_lt_sq (le_of_lt hε_pos)
      have : (rw - ru) * (rw - ru) = (ru - rw) * (ru - rw) := by ring
      rwa [this]
    have hε1 : ε ≤ rw - δ / 2 := min_le_left _ _
    have hε2 : ε ≤ δ - rw := min_le_right _ _
    have hru_gt : δ / 2 < ru := by
      have h := lt_of_lt_of_le hrw_lt_lo hε1
      exact sub_lt_sub_iff_left rw |>.mp h
    have hru_lt : ru < δ := by
      have h := lt_of_lt_of_le hru_lt_hi hε2
      exact (sub_lt_sub_iff_right rw).mp h
    have hδ2_nn : 0 ≤ δ / 2 := le_of_lt (div_pos hδ (by norm_num))
    have hu_gt : (δ / 2) * (δ / 2) < normSq u := by
      rw [← hru_sq]
      exact mul_lt_mul'' hru_gt hru_gt hδ2_nn hδ2_nn
    have hu_lt : normSq u < δ * δ := by
      rw [← hru_sq]
      exact mul_lt_mul'' hru_lt hru_lt hru_nn hru_nn
    exact hex u hu_gt hu_lt

end OrderedFieldGeom

end OMA.P_mo_324056

theorem OMA.solution : type_of% @OMA.S_mo_324056.main :=
  fun hsqrt K hrot hclosed =>
    ⟨OMA.P_mo_324056.circular_arc_in_disk_compl hsqrt K hrot,
     OMA.P_mo_324056.vitushkin_ratio_le_four hsqrt K hrot hclosed,
     OMA.P_mo_324056.origin_annulus_dichotomy hsqrt K hrot⟩
