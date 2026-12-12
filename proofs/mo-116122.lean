import OMAStatements.S_mo_116122

namespace OMA.S_mo_116122
noncomputable section

-- The common denominator squared is positive regardless of its factors' signs.
private lemma test_iff (j a q f g : ℝ) (ha : a ≠ 0) (hd : D j a q ≠ 0) (hg : g ≠ 0) :
    R j a q ≤ f/g ↔
      0 ≤ (f * (a * D j a q) - (a * (j-a)+q) * g) * (a * D j a q * g) := by
  have h : 0 < (a * D j a q * g)^2 := sq_pos_of_ne_zero (by positivity)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right h]
  unfold R
  convert! Iff.rfl using 2
  field_simp

private lemma reciprocal (j a q : ℝ) (ha : a ≠ 0) (hd : D j a q ≠ 0) :
    R j a q ≤ 1/a ↔ 0 < a * D j a q ∨ j = a := by
  have he : 1/a - R j a q = (j-a)^2 / (a * D j a q) := by
    unfold R
    field_simp
    unfold D
    ring
  rw [← sub_nonneg, he]
  constructor
  · intro h
    rcases lt_or_gt_of_ne (mul_ne_zero ha hd) with hn | hp
    · right
      by_contra hj
      exact not_lt.mpr h (div_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)) hn)
    · exact .inl hp
  · rintro (hp | rfl)
    · exact div_nonneg (sq_nonneg _) hp.le
    · simp

-- Cross multiplication gives a quadratic in j, linear at t = 0.
private lemma roots {a q t : ℝ} (ha : a ≠ 0) :
    (∃ j : ℝ, t * D j a q = j-a+q/a) ↔ 0 ≤ delta a q t := by
  have hd : delta a q t = discrim t (-(a*t+1)) (q*t + a - q/a) := by
    unfold delta discrim
    field_simp
    ring
  rw [hd]
  constructor
  · rintro ⟨j, hj⟩
    have hz : t * (j * j) + (-(a*t+1)) * j + (q*t+a-q/a) = 0 := by
      unfold D at hj
      linarith
    rw [discrim_eq_sq_of_quadratic_eq_zero hz]
    exact sq_nonneg _
  · intro h
    by_cases ht : t = 0
    · exact ⟨a - q/a, by rw [ht]; ring⟩
    obtain ⟨j, hj⟩ := exists_quadratic_eq_zero ht
      ⟨_, (Real.mul_self_sqrt h).symm⟩
    refine ⟨j, ?_⟩
    unfold D
    linarith

-- The original numerator and denominator can vanish together only at q = 0.
private lemma pole {j a q : ℝ} (ha : a ≠ 0) (hd : D j a q = 0)
    (hn : j-a+q/a = 0) : q = 0 := by
  have hu := mul_eq_zero_of_left hn a
  rw [add_mul, div_mul_cancel₀ _ ha] at hu
  unfold D at hd
  have hj : j = a := by nlinarith [sq_nonneg (j-a)]
  rw [hj] at hd
  simpa using hd

private lemma image {a : ℝ} (q t : ℝ) (ha : a ≠ 0) :
    t ∈ rangeAt a q ↔ 0 ≤ delta a q t ∧ (q ≠ 0 ∨ (t ≠ 0 ∧ t ≠ 1/a)) := by
  constructor
  · rintro ⟨j, hd, hj⟩
    refine ⟨(roots ha).mp ⟨j, ((div_eq_iff hd).mp hj).symm⟩, ?_⟩
    by_cases hq : q ≠ 0
    · exact .inl hq
    right
    have hzero := not_ne_iff.mp hq
    subst q
    simp only [D, add_zero, mul_ne_zero_iff] at hd
    obtain ⟨hj0, hja⟩ := hd
    have h₁ : 1/j = t := by
      rw [← hj]
      unfold R D
      rw [zero_div, add_zero, add_zero]
      field_simp
    rw [← h₁]
    exact ⟨one_div_ne_zero hj0, by simpa using sub_ne_zero.mp hja⟩
  · rintro ⟨h, hq⟩
    by_cases hzero : q = 0
    · subst q
      obtain ⟨ht, ht'⟩ := hq.resolve_left (not_not.mpr rfl)
      have hj : 1/t ≠ a := fun he => ht' (by rw [← he]; simp)
      have hd : D (1/t) a 0 ≠ 0 := by
        rw [D, add_zero]
        exact mul_ne_zero (one_div_ne_zero ht) (sub_ne_zero.mpr hj)
      refine ⟨1/t, hd, (div_eq_iff hd).mpr ?_⟩
      unfold D
      field_simp
      ring
    · obtain ⟨j, hj⟩ := (roots ha).mpr h
      have hd : D j a q ≠ 0 := fun hd => hzero
        (pole ha hd (by rw [hd, mul_zero] at hj; exact hj.symm))
      exact ⟨j, hd, (div_eq_iff hd).mpr hj.symm⟩

private lemma upper_pos {a q : ℝ} (ha : 0 < a) (hq : a^2 ≤ 4*q) :
    IsGreatest (rangeAt a q) (1/a) := by
  have hq' : 0 < q := by nlinarith [sq_pos_of_pos ha]
  constructor
  · apply (image q _ ha.ne').mpr
    exact ⟨by simp [delta], .inl hq'.ne'⟩
  · intro t ht
    by_contra! hgt
    have hpos : 0 < t := (by positivity : 0 < 1/a).trans hgt
    have hneg : (a^2-4*q)*t-a < 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hpos.le]
    exact (not_lt.mpr ((image q t ha.ne').mp ht).1)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hneg)

private lemma upper_neg {a q : ℝ} (ha : a < 0) (hq : a^2 < 4*q) :
    IsGreatest (rangeAt a q) (-a/(4*q-a^2)) := by
  have hq' : 0 < q := by nlinarith [sq_nonneg a]
  have hd := sub_pos.mpr hq
  constructor
  · apply (image q _ ha.ne).mpr
    have hz : (a^2-4*q)*(-a/(4*q-a^2))-a = 0 := by
      rw [← neg_sub (4*q) (a^2), neg_mul, mul_div_cancel₀ _ hd.ne']
      ring
    exact ⟨by rw [delta, hz, mul_zero], .inl hq'.ne'⟩
  · intro t ht
    by_contra! hgt
    have hpos : 0 < t := (div_pos (neg_pos.mpr ha) hd).trans hgt
    have hlt : 1/a < t := (div_neg_of_pos_of_neg one_pos ha).trans hpos
    have hneg : (a^2-4*q)*t-a < 0 := by linarith [(div_lt_iff₀ hd).mp hgt]
    exact (not_lt.mpr ((image q t ha.ne).mp ht).1)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hneg)

-- In the remaining regimes any sufficiently large t passes the image test.
private lemma unbounded {a q : ℝ} (ha : a ≠ 0)
    (hp : ¬ (0 < a ∧ a^2 ≤ 4*q)) (hn : ¬ (a < 0 ∧ a^2 < 4*q)) (B : ℝ) :
    ∃ t ∈ rangeAt a q, B < t := by
  obtain ⟨t, h⟩ := exists_gt (max B (max 0 (max (1/a) (a/(a^2-4*q)))))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at h
  obtain ⟨hb, ht, h₁, h₂⟩ := h
  have h₃ : 0 ≤ (a^2-4*q)*t-a := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hq : 4*q ≤ a^2 := not_lt.mp (fun hq => hn ⟨hneg, hq⟩)
      linarith [mul_nonneg (sub_nonneg.mpr hq) ht.le]
    · have hq : 4*q < a^2 := not_le.mp (fun hq => hp ⟨hpos, hq⟩)
      linarith [(div_lt_iff₀ (sub_pos.mpr hq)).mp h₂]
  exact ⟨t, (image q t ha).mpr
    ⟨mul_nonneg (sub_nonneg.mpr h₁.le) h₃, .inr ⟨ht.ne', h₁.ne'⟩⟩, hb⟩

end
end OMA.S_mo_116122

open OMA.S_mo_116122 in
theorem OMA.solution : type_of% @OMA.S_mo_116122.main := by
  constructor
  · intro S J A Q F G
    constructor
    · intro h x hx ha hd
      obtain ⟨hg, hbound⟩ := h x hx ha hd
      exact ⟨hg, (test_iff _ _ _ _ _ ha hd hg).mp hbound⟩
    · intro h x hx ha hd
      obtain ⟨hg, hbound⟩ := h x hx ha hd
      exact ⟨hg, (test_iff _ _ _ _ _ ha hd hg).mpr hbound⟩
  · refine ⟨reciprocal, ?_⟩
    intro a q ha
    refine ⟨fun t => image q t ha, ?_⟩
    unfold envelope
    by_cases hp : 0 < a ∧ a^2 ≤ 4*q
    · rw [if_pos hp]
      exact upper_pos hp.1 hp.2
    rw [if_neg hp]
    by_cases hn : a < 0 ∧ a^2 < 4*q
    · rw [if_pos hn]
      exact upper_neg hn.1 hn.2
    rw [if_neg hn]
    exact unbounded ha hp hn
