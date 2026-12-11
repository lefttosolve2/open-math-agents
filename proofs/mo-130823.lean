import OMAStatements.S_mo_130823
import Mathlib

-- Problem: mo-130823
-- Upstream: https://mathoverflow.net/questions/130823
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_130823

open OMA.S_mo_130823

variable {r : ℕ}

lemma lp_zero : latticePoint (0 : Lattice r) = 0 := by
  ext i
  simp [latticePoint]

lemma lp_add (z w : Lattice r) :
    latticePoint (z + w) = latticePoint z + latticePoint w := by
  ext i
  simp [latticePoint]

lemma lp_neg (z : Lattice r) : latticePoint (-z) = -latticePoint z := by
  ext i
  simp [latticePoint]

lemma hzero (B : Form r) : height B 0 = 0 := by simp [height]

lemma hneg (B : Form r) (x : Space r) : height B (-x) = height B x := by
  simp [height]

lemma hnonneg (B : Form r) (hB : PositiveSymmetric B) (x : Space r) :
    0 ≤ height B x := by
  by_cases hx : x = 0
  · simp [hx, hzero]
  · exact (hB.2 x hx).le

lemma hadd (B : Form r) (hB : PositiveSymmetric B) (x t : Space r) :
    height B (x + t) = height B x + 2 * B t x + height B t := by
  simp only [height, map_add, LinearMap.add_apply]
  rw [hB.1 x t]
  ring

lemma hsmul (B : Form r) (c : ℝ) (x : Space r) :
    height B (c • x) = c ^ 2 * height B x := by
  simp [height, pow_two, mul_assoc]

lemma expand (x : Space r) : (∑ i : Fin r, x i • unitVector i) = x := by
  ext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [unitVector]
  · intro i hi hij
    simp [unitVector, Pi.single_eq_of_ne hij.symm]
  · simp

lemma slope_expand (a : Space r →ₗ[ℝ] ℝ) (x : Space r) :
    a x = ∑ i : Fin r, x i * a (unitVector i) := by
  conv_lhs => rw [← expand x]
  simp

lemma height_cont (B : Form r) : Continuous (height B) := by
  have he : height B = fun x => ∑ i : Fin r, x i * B (unitVector i) x := by
    funext x
    unfold height
    calc
      B x x = B (∑ i : Fin r, x i • unitVector i) x := by rw [expand]
      _ = _ := by simp
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (B (unitVector i)).continuous_of_finiteDimensional

lemma coercivity (B : Form r) (hB : PositiveSymmetric B) :
    ∃ m : ℝ, 0 < m ∧ ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x := by
  let S := Metric.sphere (0 : Space r) 1
  have hnorm : ∀ x : Space r, x ∈ S ↔ ‖x‖ = 1 := by
    intro x
    simp [S]
  have hrescale : ∀ x : Space r, x ≠ 0 → ‖x‖⁻¹ • x ∈ S := by
    intro x hx
    rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  by_cases hs : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Space r) 1).exists_isMinOn hs
      (height_cont B).continuousOn
    have hu0 : u ≠ 0 := by
      have he := (hnorm u).mp hu
      intro h
      simp [h] at he
    have hm : 0 < height B u := hB.2 _ hu0
    refine ⟨height B u, hm, ?_⟩
    intro i x
    by_cases hx : x = 0
    · simp [hx, hzero]
    · have hpos := norm_pos_iff.mpr hx
      have hn := (norm_le_pi_norm x i)
      rw [Real.norm_eq_abs] at hn
      have hsq : (x i)^2 ≤ ‖x‖^2 := by
        have := abs_nonneg (x i)
        nlinarith [sq_abs (x i), mul_nonneg (sub_nonneg.mpr hn) (add_nonneg this (norm_nonneg x))]
      have h := hmin (hrescale x hx)
      change height B u ≤ height B (‖x‖⁻¹ • x) at h
      rw [hsmul] at h
      have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul] at h'
      exact (mul_le_mul_of_nonneg_left hsq hm.le).trans (by simpa [mul_comm] using h')
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i x
    have hx : x = 0 := by
      by_contra hn
      exact hs ⟨_, hrescale x hn⟩
    simp [hx, hzero]

def contact (B : Form r) (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) : Set (Space r) :=
  latticePoint '' {z | a (latticePoint z) + b = height B (latticePoint z)}

def gap (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) (p : Space r × ℝ) : ℝ :=
  p.2 - (a p.1 + b)

lemma gap_mix (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) (p q : Space r × ℝ)
    (c d : ℝ) (h : c + d = 1) :
    gap a b (c • p + d • q) = c * gap a b p + d * gap a b q := by
  change c * p.2 + d * q.2 - (a (c • p.1 + d • q.1) + b) =
    c * (p.2 - (a p.1 + b)) + d * (q.2 - (a q.1 + b))
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination b * h

lemma face_character (B : Form r) (a : Space r →ₗ[ℝ] ℝ) (b : ℝ)
    (ha : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) :
    (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ∧
    Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2} = convexHull ℝ (contact B a b) := by
  let C := convexHull ℝ (contact B a b)
  let T : Set (Space r × ℝ) := {p | 0 ≤ gap a b p ∧ (gap a b p = 0 → p.1 ∈ C)}
  have ht : Convex ℝ T := by
    intro p hp q hq c d hc hd hcd
    change 0 ≤ gap a b p ∧ (gap a b p = 0 → p.1 ∈ C) at hp
    change 0 ≤ gap a b q ∧ (gap a b q = 0 → q.1 ∈ C) at hq
    change 0 ≤ gap a b (c • p + d • q) ∧ _
    rw [gap_mix a b p q c d hcd]
    refine ⟨add_nonneg (mul_nonneg hc hp.1) (mul_nonneg hd hq.1), ?_⟩
    intro he
    have hcp : c * gap a b p = 0 := by
      linarith [mul_nonneg hc hp.1, mul_nonneg hd hq.1]
    have hdq : d * gap a b q = 0 := by
      linarith [mul_nonneg hc hp.1, mul_nonneg hd hq.1]
    rcases mul_eq_zero.mp hcp with hc0 | hp0
    · have hd1 : d = 1 := by linarith
      have hq0 : gap a b q = 0 := by simpa [hd1] using hdq
      simpa [hc0, hd1] using hq.2 hq0
    · rcases mul_eq_zero.mp hdq with hd0 | hq0
      · have hc1 : c = 1 := by linarith
        simpa [hc1, hd0] using hp.2 hp0
      · exact (convex_convexHull ℝ (contact B a b)) (hp.2 hp0) (hq.2 hq0) hc hd hcd
  have hT : liftedHull B ⊆ T := by
    apply convexHull_min _ ht
    rintro p ⟨z, rfl⟩
    refine ⟨sub_nonneg.mpr (ha z), ?_⟩
    intro he
    apply subset_convexHull ℝ (contact B a b)
    exact ⟨z, (sub_eq_zero.mp he).symm, rfl⟩
  constructor
  · intro p hp
    exact sub_nonneg.mp (hT hp).1
  · apply Set.Subset.antisymm
    · rintro x ⟨p, ⟨hp, he⟩, rfl⟩
      exact (hT hp).2 (sub_eq_zero.mpr he.symm)
    · apply convexHull_min
      · rintro x ⟨z, hz, rfl⟩
        exact ⟨(latticePoint z, height B (latticePoint z)),
          ⟨subset_convexHull ℝ _ ⟨z, rfl⟩, hz⟩, rfl⟩
      · have hf : Convex ℝ {p ∈ liftedHull B | a p.1 + b = p.2} := by
          intro p hp q hq c d hc hd hcd
          refine ⟨(convex_convexHull ℝ _) hp.1 hq.1 hc hd hcd, ?_⟩
          apply Eq.symm
          apply sub_eq_zero.mp
          change gap a b (c • p + d • q) = 0
          rw [gap_mix a b p q c d hcd,
            show gap a b p = 0 from sub_eq_zero.mpr hp.2.symm,
            show gap a b q = 0 from sub_eq_zero.mpr hq.2.symm]
          ring
        exact hf.linear_image (LinearMap.fst ℝ (Space r) ℝ)


lemma lower_repr (B : Form r) (P : Set (Space r)) :
    P ∈ lowerCells B ↔ P.Nonempty ∧
      ∃ (a : Space r →ₗ[ℝ] ℝ) (b : ℝ),
        (∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) ∧
        P = convexHull ℝ (contact B a b) := by
  constructor
  · rintro ⟨hP, a, b, ha, he⟩
    have ha' : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z) :=
      fun z => ha _ (subset_convexHull ℝ _ ⟨z, rfl⟩)
    exact ⟨hP, a, b, ha', he.trans (face_character B a b ha').2⟩
  · rintro ⟨hP, a, b, ha, he⟩
    exact ⟨hP, a, b, (face_character B a b ha).1, he.trans (face_character B a b ha).2.symm⟩

lemma box_mem {z : Lattice r} {R : ℕ} :
    z ∈ latticeBox r R ↔ ∀ i : Fin r, |(z i : ℝ)| ≤ (R : ℝ) := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h i
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  · intro h i
    obtain ⟨h1, h2⟩ := h i
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2

lemma zero_box (R : ℕ) : (0 : Lattice r) ∈ latticeBox r R := by
  rw [box_mem]
  intro i
  simp

lemma unit_lp (i : Fin r) : latticePoint (Pi.single i (1 : ℤ)) = unitVector i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [latticePoint, unitVector]
  · simp [latticePoint, unitVector, Pi.single_eq_of_ne h]

lemma unit_box (i : Fin r) (R : ℕ) (hR : 1 ≤ R) :
    Pi.single i (1 : ℤ) ∈ latticeBox r R ∧ -(Pi.single i (1 : ℤ)) ∈ latticeBox r R := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  constructor <;> rw [box_mem] <;> intro j <;> by_cases hij : j = i
  · subst j
    simpa using hr
  · simp [Pi.single_eq_of_ne hij]
  · subst j
    simpa using hr
  · simp [Pi.single_eq_of_ne hij]

lemma slope_bound (B : Form r) (a : Space r →ₗ[ℝ] ℝ) (R : ℕ)
    (hR : 1 ≤ R) (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z))
    (i : Fin r) : |a (unitVector i)| ≤ height B (unitVector i) := by
  have hp := ha _ (unit_box i R hR).1
  have hn := ha _ (unit_box i R hR).2
  rw [unit_lp] at hp
  rw [lp_neg, unit_lp, hneg, map_neg] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

lemma outside_bound (B : Form r) (_hB : PositiveSymmetric B) (a : Space r →ₗ[ℝ] ℝ)
    (m : ℝ) (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x)
    (R : ℕ) (hR : 1 ≤ R) (hs : (∑ i : Fin r, height B (unitVector i)) ≤ m * R)
    (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z))
    (z : Lattice r) (hz : z ∉ latticeBox r R) :
    a (latticePoint z) < height B (latticePoint z) := by
  rw [box_mem] at hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  have hi' := lt_of_not_ge hi
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin r => |(z k : ℝ)|) ⟨i, Finset.mem_univ i⟩
  let M := |(z j : ℝ)|
  have hM : (R : ℝ) < M := hi'.trans_le (hj i (Finset.mem_univ i))
  have hMp : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg _) hM
  have hsum : a (latticePoint z) ≤ (∑ i : Fin r, height B (unitVector i)) * M := by
    rw [slope_expand, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    change (z k : ℝ) * a (unitVector k) ≤ height B (unitVector k) * M
    calc
      _ ≤ |(z k : ℝ) * a (unitVector k)| := le_abs_self _
      _ = |(z k : ℝ)| * |a (unitVector k)| := abs_mul _ _
      _ ≤ M * height B (unitVector k) :=
        mul_le_mul (hj k hk) (slope_bound B a R hR ha k) (abs_nonneg _) hMp.le
      _ = _ := mul_comm _ _
  calc
    _ ≤ _ := hsum
    _ ≤ (m * R) * M := mul_le_mul_of_nonneg_right hs hMp.le
    _ < m * M ^ 2 := by
      have hh := mul_lt_mul_of_pos_left hM hm
      nlinarith [mul_lt_mul_of_pos_right hh hMp]
    _ = m * ((latticePoint z) j)^2 := by
      change m * |(z j : ℝ)|^2 = m * (z j : ℝ)^2
      rw [sq_abs]
    _ ≤ _ := hco j _

lemma box_character (B : Form r) (hB : PositiveSymmetric B)
    (m : ℝ) (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x)
    (R : ℕ) (hR : 1 ≤ R) (hs : (∑ i : Fin r, height B (unitVector i)) ≤ m * R) :
    anchored (lowerCells B) = boxCells B R := by
  have hb : ∀ a : Space r →ₗ[ℝ] ℝ,
      (∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) →
      (∀ z : Lattice r, a (latticePoint z) + 0 ≤ height B (latticePoint z)) ∧
      contact B a 0 = latticePoint '' {z | z ∈ latticeBox r R ∧
        a (latticePoint z) = height B (latticePoint z)} := by
    intro a ha
    have hout : ∀ z : Lattice r, z ∉ latticeBox r R →
        a (latticePoint z) < height B (latticePoint z) :=
      fun z hz => outside_bound B hB a m hm hco R hR hs ha z hz
    constructor
    · intro z
      rw [add_zero]
      by_cases hz : z ∈ latticeBox r R
      · exact ha z hz
      · exact (hout z hz).le
    · unfold contact
      congr 1
      ext z
      simp only [Set.mem_ofPred_eq, add_zero]
      exact ⟨fun h => ⟨by
        by_contra hn
        exact (hout z hn).ne h, h⟩, fun h => h.2⟩
  ext P
  constructor
  · intro h
    obtain ⟨⟨hP, a, b, ha, he⟩, h0⟩ := h
    have hb_le : b ≤ 0 := by simpa [lp_zero, hzero] using ha _ (subset_convexHull ℝ _ ⟨(0 : Lattice r), rfl⟩)
    have hp_nonneg := (face_character B (0 : Space r →ₗ[ℝ] ℝ) 0 (fun z => by
      simp [hnonneg B hB])).1
    rw [he] at h0
    obtain ⟨p, ⟨hp, hp_eq⟩, hp0⟩ := h0
    have hb_nonneg : 0 ≤ b := by
      have hp' := hp_nonneg p hp
      rw [hp0, map_zero, zero_add] at hp_eq
      simpa [hp_eq] using hp'
    have hb0 : b = 0 := le_antisymm hb_le hb_nonneg
    subst b
    have ha' : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z) := by
      intro z hz
      simpa using ha _ (subset_convexHull ℝ _ ⟨z, rfl⟩)
    refine ⟨a, ha', ?_⟩
    rw [he, (face_character B a 0 (hb a ha').1).2, (hb a ha').2]
  · rintro ⟨a, ha, he⟩
    have hb' := hb a ha
    have he' : P = convexHull ℝ (contact B a 0) := by rw [he, hb'.2]
    have h0 : (0 : Space r) ∈ P := by
      rw [he']
      apply subset_convexHull ℝ _
      refine ⟨(0 : Lattice r), ?_, lp_zero⟩
      simp [lp_zero, hzero]
    exact ⟨(lower_repr B P).2 ⟨⟨0, h0⟩, a, 0, hb'.1, he'⟩, h0⟩


def shift (z : Lattice r) (P : Set (Space r)) : Set (Space r) :=
  (fun x => x + latticePoint z) '' P

lemma shift_cancel (z : Lattice r) (P : Set (Space r)) :
    shift (-z) (shift z P) = P := by
  unfold shift
  rw [← Set.image_comp]
  simp [lp_neg]

lemma shift_hull (z : Lattice r) (P : Set (Space r)) :
    shift z (convexHull ℝ P) = convexHull ℝ (shift z P) := by
  have he : (fun x : Space r => x + latticePoint z) =
      ⇑(AffineEquiv.constVAdd ℝ (Space r) (latticePoint z)).toAffineMap := by
    funext x
    change x + latticePoint z = latticePoint z + x
    exact add_comm _ _
  simpa only [shift, he] using
    (AffineEquiv.constVAdd ℝ (Space r) (latticePoint z)).toAffineMap.image_convexHull P

lemma shift_contact (B : Form r) (hB : PositiveSymmetric B)
    (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) (z : Lattice r) :
    let t := latticePoint z
    let a' := a + (2 : ℝ) • B t
    let b' := b - a t - height B t
    (∀ w : Lattice r, a' (latticePoint (w + z)) + b' - height B (latticePoint (w + z)) =
      a (latticePoint w) + b - height B (latticePoint w)) ∧
    shift z (contact B a b) = contact B a' b' := by
  dsimp
  have he (w : Lattice r) :
      (a + (2 : ℝ) • B (latticePoint z)) (latticePoint (w + z)) +
        (b - a (latticePoint z) - height B (latticePoint z)) -
        height B (latticePoint (w + z)) =
      a (latticePoint w) + b - height B (latticePoint w) := by
    rw [lp_add, hadd B hB]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, smul_eq_mul]
    unfold height
    ring
  refine ⟨he, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w + z, ?_, lp_add w z⟩
    apply sub_eq_zero.mp
    rw [he w]
    exact sub_eq_zero.mpr hw
  · rintro x ⟨w, hw, rfl⟩
    have hwz : w - z + z = w := sub_add_cancel _ _
    refine ⟨latticePoint (w - z), ⟨w - z, ?_, rfl⟩, ?_⟩
    · apply sub_eq_zero.mp
      rw [← he (w - z), hwz]
      exact sub_eq_zero.mpr hw
    · change latticePoint (w - z) + latticePoint z = latticePoint w
      rw [← lp_add, hwz]

lemma lower_shift (B : Form r) (hB : PositiveSymmetric B) (z : Lattice r)
    (P : Set (Space r)) (hP : P ∈ lowerCells B) : shift z P ∈ lowerCells B := by
  obtain ⟨hn, a, b, ha, he⟩ := (lower_repr B P).1 hP
  let t := latticePoint z
  let a' := a + (2 : ℝ) • B t
  let b' := b - a t - height B t
  obtain ⟨hshift, hcontact⟩ := shift_contact B hB a b z
  change (∀ w : Lattice r, a' (latticePoint (w + z)) + b' - height B (latticePoint (w + z)) =
    a (latticePoint w) + b - height B (latticePoint w)) at hshift
  change shift z (contact B a b) = contact B a' b' at hcontact
  apply (lower_repr B _).2
  refine ⟨hn.image _, a', b', ?_, ?_⟩
  · intro w
    apply sub_nonpos.mp
    have hh := hshift (w - z)
    rw [sub_add_cancel] at hh
    rw [hh]
    exact sub_nonpos.mpr (ha (w - z))
  · rw [he, shift_hull, hcontact]

lemma lower_shift_iff (B : Form r) (hB : PositiveSymmetric B) (z : Lattice r)
    (P : Set (Space r)) : shift z P ∈ lowerCells B ↔ P ∈ lowerCells B := by
  constructor
  · intro h
    have hh := lower_shift B hB (-z) _ h
    rwa [shift_cancel] at hh
  · exact lower_shift B hB z P

lemma hull_has_lattice (P : Set (Space r)) (S : Set (Lattice r))
    (hP : P.Nonempty) (he : P = convexHull ℝ (latticePoint '' S)) :
    ∃ z : Lattice r, latticePoint z ∈ P := by
  rw [he] at hP ⊢
  obtain ⟨x, z, hz, rfl⟩ := convexHull_nonempty_iff.mp hP
  exact ⟨z, subset_convexHull ℝ _ ⟨z, hz, rfl⟩⟩

lemma shift_origin (P : Set (Space r)) (z : Lattice r) (hz : latticePoint z ∈ P) :
    (0 : Space r) ∈ shift (-z) P := by
  exact ⟨latticePoint z, hz, by simp [lp_neg]⟩

end OMA.Aux_mo_130823

open OMA.S_mo_130823 OMA.Aux_mo_130823 in
theorem OMA.solution : type_of% @OMA.S_mo_130823.main := by
  intro r paving hInt hTrans
  constructor
  · rintro ⟨B, hB, hP⟩
    obtain ⟨m, hm, hco⟩ := coercivity B hB
    obtain ⟨R, hR⟩ := exists_nat_gt (max 1 ((∑ i : Fin r, height B (unitVector i)) / m))
    have hR1 : 1 ≤ R := by
      have hh : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR.le
      exact_mod_cast hh
    have hsum : (∑ i : Fin r, height B (unitVector i)) ≤ m * R := by
      have hh : (∑ i : Fin r, height B (unitVector i)) / m ≤ R :=
        (le_max_right _ _).trans hR.le
      simpa [mul_comm] using (div_le_iff₀ hm).mp hh
    refine ⟨B, m, R, hB, hm, hco, hR1, hsum, ?_⟩
    rw [← box_character B hB m hm hco R hR1 hsum, ← hP]
    ext P
    change (P ∈ paving ∧ (0 : Space r) ∈ P) ↔ ((P ∈ paving ∧ P ∉ ({∅} : Set (Set (Space r)))) ∧ (0 : Space r) ∈ P)
    constructor
    · rintro ⟨hp, h0⟩
      refine ⟨⟨hp, ?_⟩, h0⟩
      intro he
      exact Set.notMem_empty 0 (Set.mem_singleton_iff.mp he ▸ h0)
    · rintro ⟨⟨hp, _⟩, h0⟩
      exact ⟨hp, h0⟩
  · rintro ⟨B, m, R, hB, hm, hco, hR, hsum, hanc⟩
    refine ⟨B, hB, ?_⟩
    rw [← box_character B hB m hm hco R hR hsum] at hanc
    have transfer (P : Set (Space r)) (z : Lattice r) (hz : latticePoint z ∈ P) :
        P ∈ paving ↔ P ∈ lowerCells B := by
      have h0 := shift_origin P z hz
      have h1 := hTrans (-z) P
      change shift (-z) P ∈ paving ↔ P ∈ paving at h1
      have h2 := lower_shift_iff B hB (-z) P
      constructor
      · intro hp
        have h3 : shift (-z) P ∈ anchored paving := ⟨h1.mpr hp, h0⟩
        rw [hanc] at h3
        exact h2.mp h3.1
      · intro hp
        have h3 : shift (-z) P ∈ anchored (lowerCells B) := ⟨h2.mpr hp, h0⟩
        rw [← hanc] at h3
        exact h1.mp h3.1
    ext P
    constructor
    · rintro ⟨hp, hn⟩
      have hP : P.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using hn)
      obtain ⟨V, hV⟩ := hInt P hp
      obtain ⟨z, hz⟩ := hull_has_lattice P (V : Set (Lattice r)) hP hV
      exact (transfer P z hz).mp hp
    · intro hp
      obtain ⟨hn, a, b, ha, he⟩ := (lower_repr B P).mp hp
      obtain ⟨z, hz⟩ := hull_has_lattice P _ hn he
      exact ⟨(transfer P z hz).mpr hp, by simpa using hn.ne_empty⟩
