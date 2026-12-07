import OMAStatements.S_mo_385193
import Mathlib

-- Credit: @hooplajoop (building on mo-385193.R1 by @Air-crypto)

/-! Complementary level masses fix the centered second moment, so Jensen settles exponents up to two. For every larger exponent an explicit three-piece Holder potential, built from the maximizer of the balanced three-level curve, certifies the Kantorovich dual bound. -/

namespace RearrangementEstimate
open OMA.S_mo_385193

private theorem weight_outside (w : Law) (hw : Admissible w) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : w x = 0 := by
  by_contra hn
  exact hx (hw.2.1 x (Finsupp.mem_support_iff.mpr hn))

private theorem balance (w : Law) (hw : Admissible w) (x : ℝ) :
    (1-x) * w x = x * w (1-x) := by
  rcases lt_trichotomy x (1/2 : ℝ) with low | eq | high
  · by_cases hx : x < 0
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.1]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.2])]
      ring
    have h := (hw.2.2.2 (1-x) ⟨by linarith, by linarith⟩).1
    rw [show 1-(1-x) = x by ring] at h
    linarith only [h]
  · subst x
    norm_num
  · by_cases hx : 1 < x
    · rw [weight_outside w hw (x := x) (by intro h; linarith [h.2]),
          weight_outside w hw (x := 1-x) (by intro h; linarith [h.1])]
      ring
    have h := (hw.2.2.2 x ⟨high,le_of_not_gt hx⟩).1
    linarith only [h]

theorem centered_second (w : Law) (hw : Admissible w) :
    (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16 := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj : Function.Injective r := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (x - 1/2) * (x - 1)
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    linear_combination (x-1/2) * (balance w hw x).symm
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hsupport : w.support ⊆ T := Finset.subset_union_left
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset hsupport
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  have e (x : ℝ) : w x * (x - 3/4)^2 = g x + w x * (1/16) := by dsimp [g]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,hz,← Finset.sum_mul,hw.2.2.1]
  ring

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem overlap_nonneg (w : Law) (x y : ℝ) : 0 ≤ overlap w x y :=
  le_max_left _ _

theorem overlap_comm (w : Law) (x y : ℝ) : overlap w x y = overlap w y x := by
  unfold overlap
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

private noncomputable def lowerMass (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ s.filter (· < x), m y

private theorem sum_cumulative_differences (s : Finset ℝ) (m F : ℝ → ℝ) :
    (∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y))) =
      F 0 - F (∑ y ∈ s, m y) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hmem => (lt_irrefl a) (h a hmem)
    have hbelow : ∀ y ∈ s, lowerMass (insert a s) m y = lowerMass s m y := by
      intro y hy
      simp [lowerMass, Finset.filter_insert, not_lt_of_gt (h y hy)]
    have habove : lowerMass (insert a s) m a = ∑ z ∈ s, m z := by
      simp [lowerMass, Finset.filter_insert, Finset.filter_true_of_mem h]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, habove]
    have heq : (∑ y ∈ s, (F (lowerMass (insert a s) m y) -
        F (lowerMass (insert a s) m y + m y))) =
        ∑ y ∈ s, (F (lowerMass s m y) - F (lowerMass s m y + m y)) := by
      exact Finset.sum_congr rfl fun y hy => by rw [hbelow y hy]
    rw [heq, ih, add_comm (m a)]
    ring

private theorem overlap_interval (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = (max a (min b d)) - (max a (min b c)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem sum_overlap_row (w : Law) (hw : Admissible w) (x : ℝ) (hx : x ∈ w.support) :
    (∑ y ∈ w.support, overlap w x y) = w x := by
  classical
  have h0 : 0 ≤ below w x := Finset.sum_nonneg fun y _ => hw.1 y
  have hsum : (∑ z ∈ w.support, w z) = 1 := hw.2.2.1
  have hadd : below w x + w x ≤ 1 := by
    have hxnot : x ∉ w.support.filter (· < x) := by simp
    have hsub : insert x (w.support.filter (· < x)) ⊆ w.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_filter.mp hy).1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw.1 y)
    rw [Finset.sum_insert hxnot, hsum] at hle
    simpa [below, add_comm] using hle
  let F : ℝ → ℝ := fun t => max (below w x) (min (below w x + w x) (1 - t))
  calc
    (∑ y ∈ w.support, overlap w x y) =
        ∑ y ∈ w.support, (F (lowerMass w.support w y) -
          F (lowerMass w.support w y + w y)) := by
      apply Finset.sum_congr rfl
      intro y _
      exact overlap_interval _ _ _ _ (by linarith [hw.1 x]) (by linarith [hw.1 y])
    _ = F 0 - F (∑ y ∈ w.support, w y) := sum_cumulative_differences _ _ _
    _ = w x := by
      rw [hsum]
      simp [F, min_eq_left hadd, max_eq_right (show below w x ≤ below w x + w x by
        linarith [hw.1 x]), min_eq_right (show 0 ≤ below w x + w x by linarith [hw.1 x]),
        max_eq_left h0]

theorem sum_overlap_col (w : Law) (hw : Admissible w) (y : ℝ) (hy : y ∈ w.support) :
    (∑ x ∈ w.support, overlap w x y) = w y := by
  simpa only [overlap_comm w _ y] using sum_overlap_row w hw y hy

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_le_half_rpow (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (w : Law) (hw : Admissible w)
    (hcentered : (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    spread p w ≤ (1 / 2 : ℝ) ^ p := by
  classical
  let s := w.support
  let m : ℝ × ℝ → ℝ := fun z => overlap w z.1 z.2
  let d : ℝ × ℝ → ℝ := fun z => (z.1 - z.2)^2
  have hm : (∑ z ∈ s ×ˢ s, m z) = 1 := by
    rw [Finset.sum_product]
    exact (Finset.sum_congr rfl fun x hx => sum_overlap_row w hw x hx).trans hw.2.2.1
  have hmarg (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.1) = ∑ x ∈ s, w x * f x := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_row w hw x hx]
  have hmarg' (f : ℝ → ℝ) :
      (∑ z ∈ s ×ˢ s, m z * f z.2) = ∑ y ∈ s, w y * f y := by
    rw [Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [m, ← Finset.sum_mul]
    rw [sum_overlap_col w hw y hy]
  have hbound : (∑ z ∈ s ×ˢ s, m z * d z) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ z ∈ s ×ˢ s, m z * (2 * (z.1 - 3 / 4)^2 + 2 * (z.2 - 3 / 4)^2) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (overlap_nonneg _ _ _)
        dsimp [d]
        nlinarith [sq_nonneg (z.1 + z.2 - 3 / 2)]
      _ = (∑ z ∈ s ×ˢ s, (2 * (m z * (z.1 - 3 / 4)^2) +
          2 * (m z * (z.2 - 3 / 4)^2))) := by
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hmarg (fun t => (t - 3 / 4)^2), hmarg' (fun t => (t - 3 / 4)^2)]
        change 2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) +
          2 * (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = _
        norm_num [hcentered]
  have hrpow (t : ℝ) : (t^2) ^ (p / 2) = |t| ^ p := by
    rw [← sq_abs t, ← Real.rpow_natCast_mul (abs_nonneg t)]
    congr 1
    push_cast
    ring
  have hnonneg : 0 ≤ ∑ z ∈ s ×ˢ s, m z * d z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (overlap_nonneg _ _ _) (sq_nonneg _)
  have hJ := (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).le_map_sum
    (t := s ×ˢ s) (w := m) (p := d)
    (fun z _ => overlap_nonneg _ _ _) hm (fun z _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, d, hrpow] at hJ
  have hleft : spread p w = ∑ z ∈ s ×ˢ s, m z * |z.1 - z.2| ^ p := by
    rw [Finset.sum_product]
    rfl
  rw [hleft]
  have heq : (1 / 4 : ℝ) ^ (p / 2) = (1 / 2 : ℝ) ^ p := by
    have h := hrpow (1 / 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    convert h using 1
    norm_num
  rw [← heq]
  exact hJ.trans (Real.rpow_le_rpow hnonneg hbound (by linarith))

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

private noncomputable def halfLaw : Law := threeLevels (1 / 2) (1 / 2)

private theorem halfLaw_apply (t : ℝ) :
    halfLaw t = if t = 1 ∨ t = 1 / 2 then 1 / 2 else 0 := by
  classical
  by_cases h1 : t = 1
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hh : t = 1 / 2
  · subst t
    norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  have h1' : (1 : ℝ) ≠ t := Ne.symm h1
  have hh' : (1 / 2 : ℝ) ≠ t := Ne.symm hh
  norm_num [halfLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply,
    h1, hh, h1', hh', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

private theorem halfLaw_support : halfLaw.support = {1, 1 / 2} := by
  classical
  ext t
  rw [Finsupp.mem_support_iff, halfLaw_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h : t = 1 ∨ t = 1 / 2
  · rw [if_pos h]
    exact iff_of_true (by norm_num) h
  · rw [if_neg h]
    exact iff_of_false (not_not_intro rfl) h

theorem threeLevels_half_admissible : Admissible (threeLevels (1 / 2) (1 / 2)) := by
  change Admissible halfLaw
  classical
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [halfLaw_apply]
    split <;> norm_num
  · rw [halfLaw_support] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  · rw [halfLaw_support, Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [halfLaw_apply]
  · have hbelow : (1 : ℝ) - t < 1 / 2 := by linarith [ht.1]
    have hzero : halfLaw (1 - t) = 0 := by
      rw [halfLaw_apply]
      exact if_neg (fun h => h.elim (by intro he; linarith) (by intro he; linarith))
    rw [hzero]
    have hne : t ≠ (1 / 2 : ℝ) := ne_of_gt ht.1
    simp only [halfLaw_apply, or_iff_left hne]
    by_cases h1 : t = 1
    · subst t; norm_num
    · simp [h1]

private theorem halfLaw_below_one : below halfLaw 1 = 1 / 2 := by
  classical
  have hf : halfLaw.support.filter (· < (1 : ℝ)) = {1 / 2} := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, ht⟩
      · exact (lt_irrefl _ ht).elim
      · rfl
    · intro ht
      subst t
      norm_num
  simp [below, hf, halfLaw_apply]

private theorem halfLaw_below_half : below halfLaw (1 / 2) = 0 := by
  classical
  have hf : halfLaw.support.filter (· < (1 / 2 : ℝ)) = ∅ := by
    ext t
    rw [halfLaw_support]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl | rfl, ht⟩ <;> norm_num at ht
  rw [below, hf, Finset.sum_empty]

theorem spread_threeLevels_half (p : ℝ) :
    spread p (threeLevels (1 / 2) (1 / 2)) = (1 / 2 : ℝ) ^ p := by
  change (∑ x ∈ halfLaw.support, ∑ y ∈ halfLaw.support, overlap halfLaw x y * |x-y| ^ p) = _
  classical
  rw [halfLaw_support]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({1 / 2} : Finset ℝ) by norm_num),
    Finset.sum_singleton]
  norm_num [overlap, halfLaw_below_one, halfLaw_below_half, halfLaw_apply]
  ring

theorem half_attains_spread (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (hcentered : ∀ w : Law, Admissible w →
      (∑ x ∈ w.support, w x * (x - 3 / 4)^2) = 1 / 16) :
    Admissible (threeLevels (1 / 2) (1 / 2)) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels (1 / 2) (1 / 2)) := by
  refine ⟨threeLevels_half_admissible, fun w hw => ?_⟩
  rw [spread_threeLevels_half]
  exact spread_le_half_rpow p hp hp₂ w hw (hcentered w hw)

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem spread_threeLevels_balanced_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  classical
  let q : ℝ := (1 - x) / (2 - x)
  let z : ℝ := 1 - x
  let w := threeLevels x q
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq2 : q < 1 / 2 := by
    change (1 - x) / (2 - x) < 1 / 2
    apply (div_lt_iff₀ (by linarith : 0 < 2 - x)).2
    nlinarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hmassz : (1 - q) * (1 - x) = q := by
    dsimp [q]
    field_simp [show 2 - x ≠ 0 by linarith]
    ring
  have hmassx : (1 - q) * x = 1 - 2*q := by nlinarith only [hmassz]
  have hbase : w = Finsupp.single 1 q + Finsupp.single x (1 - 2*q) + Finsupp.single z q := by
    simp only [w, threeLevels, hmassz, hmassx, z]
  have hwone : w 1 = q := by
    simp [hbase, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1 - 2*q := by
    simp [hbase, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hbase, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hbase, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne hq.ne'
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 - q := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring
  change spread p w = 2 * q * x ^ p
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz]
  have hA : 1 - q + q = 1 := by ring
  have hB : q + (1 - 2*q) = 1-q := by ring
  have hC : 1 - (1-q) = q := by ring
  have hE : 0 ≤ 1-q := by linarith
  have hF : q ≤ 1-q := by linarith
  have hG : 1-q ≤ 1 := by linarith
  have hH : q ≤ 1 := by linarith
  simp only [hA, hB, hC, sub_self, sub_zero, zero_add, min_self, max_self,
    min_eq_left hG, min_eq_left hH, min_eq_left hF, min_eq_right hF,
    min_eq_right hG, min_eq_right hH, max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hE, max_eq_left hE, max_eq_right hF, max_eq_left hF,
    Real.zero_rpow hp.ne', abs_zero, mul_zero, zero_mul, zero_add, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    abs_neg, abs_of_pos (show 0 < x by linarith)]
  ring

private theorem spread_single (p a : ℝ) (hp : 0 < p) :
    spread p (Finsupp.single a 1) = 0 := by
  classical
  unfold spread
  simp [Finsupp.support_single, Real.zero_rpow hp.ne']

private theorem spread_twoLevels (p a b r : ℝ) (hp : 0 < p)
    (hab : a < b) (hr : 0 < r) (hr1 : r < 1) :
    spread p (Finsupp.single a r + Finsupp.single b (1-r)) =
      2 * min r (1-r) * (b-a)^p := by
  classical
  let w : Law := Finsupp.single a r + Finsupp.single b (1-r)
  have ha : w a = r := by simp [w, Finsupp.add_apply, hab.ne.symm]
  have hb : w b = 1-r := by simp [w, Finsupp.add_apply, hab.ne]
  have hs : w.support = {a,b} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hn
      by_contra! h
      exact hn (by simp [w, Finsupp.add_apply, Ne.symm h.1, Ne.symm h.2])
    · rintro (rfl | rfl)
      · exact ha.trans_ne hr.ne'
      · exact hb.trans_ne (by linarith)
  have hba : below w a = 0 := by
    have hf : w.support.filter (· < a) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, ht⟩ <;> linarith
    rw [below, hf, Finset.sum_empty]
  have hbb : below w b = r := by
    have hf : w.support.filter (· < b) = {a} := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [below, hf, Finset.sum_singleton, ha]
  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show a ∉ ({b} : Finset ℝ) by simpa using hab.ne),
    Finset.sum_singleton, sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hr' : 0 ≤ 1-r := by linarith
  have hh : r + (1-r) = 1 := by ring
  simp only [overlap, ha, hb, hba, hbb, zero_add, hh, sub_self, sub_zero, max_self,
    min_comm (1 : ℝ), max_eq_right (le_min hr.le hr'),
    abs_of_nonneg (sub_nonneg.mpr hab.le), abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub,
    min_self]
  have hmin : 1 - max r (1-r) = min r (1-r) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [hmin, max_eq_right (le_min hr.le hr')]
  ring

theorem spread_threeLevels_balanced (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x ((1 - x) / (2 - x))) =
      2 * ((1 - x) / (2 - x)) * x ^ p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) ((1 - 1 / 2) / (2 - 1 / 2)) =
        Finsupp.single (1 / 2 : ℝ) (2 / 3 : ℝ) + Finsupp.single 1 (1 - 2 / 3 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [h, spread_twoLevels p (1/2) 1 (2/3) hp (by norm_num) (by norm_num) (by norm_num)]
    congr 1 <;> norm_num [min_def]
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have h : threeLevels 1 ((1 - 1) / (2 - 1)) = Finsupp.single 1 (1 : ℝ) := by
      norm_num [threeLevels]
    rw [h, spread_single _ _ hp]
    norm_num
  exact spread_threeLevels_balanced_interior p x hp hx hx1

theorem spread_threeLevels_zero (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x 0) = 2 * (1-x) * (2*x-1)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have h : threeLevels (1 / 2) 0 = Finsupp.single (1 / 2 : ℝ) (1 : ℝ) := by
      ext t
      by_cases ht : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg ht, ite_self, add_zero]
    rw [h, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    rw [show threeLevels 1 0 = Finsupp.single 1 (1 : ℝ) by norm_num [threeLevels],
      spread_single _ _ hp]
    norm_num
  have hh : threeLevels x 0 = Finsupp.single (1-x) (1-x) + Finsupp.single x (1-(1-x)) := by
    simp [threeLevels, add_comm]
  rw [hh, spread_twoLevels p _ _ _ hp (by linarith) (by linarith) (by linarith)]
  rw [min_eq_left (by linarith), show x - (1-x) = 2*x-1 by ring]

private theorem spread_threeLevels_mass_half_interior (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 < x) (hx1 : x < 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  classical
  let q : ℝ := (1 - x) / 2
  let z : ℝ := 1 - x
  let w := threeLevels x (1/2)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq2 : q < 1 / 2 := by dsimp [q]; linarith
  have hz : z < x := by dsimp [z]; linarith
  have hz1 : z < 1 := hz.trans hx1
  have hwdef : w = Finsupp.single 1 (1/2) + Finsupp.single x (1/2-q) + Finsupp.single z q := by
    have ht : (1-1/2 : ℝ) * x = 1/2-q := by dsimp [q]; ring
    have ht' : (1-1/2 : ℝ) * (1-x) = q := by dsimp [q]; ring
    simp only [w, threeLevels, ht, ht', z]
  have hwone : w 1 = 1/2 := by
    simp [hwdef, Finsupp.add_apply, hx1.ne, hz1.ne]
  have hwx : w x = 1/2-q := by
    simp [hwdef, Finsupp.add_apply, hx1.ne.symm, hz.ne]
  have hwz : w z = q := by
    simp [hwdef, Finsupp.add_apply, hz1.ne.symm, hz.ne.symm]
  have hs : w.support = {1, x, z} := by
    ext t
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra! h
      exact ht (by simp [hwdef, Finsupp.add_apply,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
    · rintro (rfl | rfl | rfl)
      · exact hwone.trans_ne (by norm_num)
      · exact hwx.trans_ne (by linarith)
      · exact hwz.trans_ne hq.ne'
  have hbz : below w z = 0 := by
    unfold below
    have hf : w.support.filter (· < z) = ∅ := by
      ext t
      simp only [hs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, ht⟩
      all_goals linarith
    rw [hf, Finset.sum_empty]
  have hbx : below w x = q := by
    unfold below
    have hf : w.support.filter (· < x) = {z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hz⟩
    rw [hf, Finset.sum_singleton, hwz]
  have hb1 : below w 1 = 1 / 2 := by
    unfold below
    have hf : w.support.filter (· < 1) = {x, z} := by
      ext t
      simp [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, ht⟩
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hx1⟩
        · exact ⟨Or.inr (Or.inr rfl), hz1⟩
    rw [hf, Finset.sum_insert (by simpa using hz.ne.symm), Finset.sum_singleton, hwx, hwz]
    ring

  change spread p w = _
  unfold spread
  rw [hs]
  simp only [Finset.sum_insert (show (1 : ℝ) ∉ ({x,z} : Finset ℝ) by
      simp [hx1.ne.symm, hz1.ne.symm]),
    Finset.sum_insert (show x ∉ ({z} : Finset ℝ) by simpa using hz.ne.symm), Finset.sum_singleton]
  simp only [overlap, hbz, hbx, hb1, hwone, hwx, hwz, sub_self, abs_zero,
    Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add]
  have hhalf : (1 : ℝ)-1/2=1/2 := by norm_num
  have hmax : 0 ≤ 1/2-q := by linarith
  have hmax' : 0 ≤ (1/2 : ℝ) := by norm_num
  simp only [show (1/2 : ℝ)+1/2=1 by norm_num, show q+(1/2-q)=1/2 by ring,
    hhalf, sub_self, sub_zero, min_self, max_self, min_eq_left hq2.le,
    min_eq_right (show 1-q ≤ 1 by linarith), max_eq_right hq.le, max_eq_left hq.le,
    max_eq_right hmax, max_eq_right hmax',
    max_eq_right (show (1/2 : ℝ) ≤ 1-q by linarith),
    show (1 : ℝ) - (1-q) = q by ring,
    min_eq_left (show (1/2 : ℝ) ≤ 1 by norm_num),
    min_eq_left (show q ≤ 1-q by linarith),
    max_eq_right (show q ≤ 1-q by linarith),
    max_eq_left (show (1/2 : ℝ) - (1-q) ≤ 0 by linarith),
    max_eq_left (show q - (1/2 : ℝ) ≤ 0 by linarith),
    show (1 : ℝ)-q-1/2=1/2-q by ring, zero_mul, add_zero]
  simp only [show 1-z = x by dsimp [z]; ring, show z-1 = -x by dsimp [z]; ring,
    show x-1 = -(1-x) by ring, abs_neg, abs_of_pos (show 0 < x by linarith),
    abs_of_pos (show 0 < 1-x by linarith)]
  dsimp [q]
  ring

theorem spread_threeLevels_mass_half (p x : ℝ) (hp : 0 < p)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    spread p (threeLevels x (1/2)) = (1-x)*x^p+x*(1-x)^p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    have hh : threeLevels (1/2) (1/2) = Finsupp.single (1/2 : ℝ) (1/2 : ℝ) +
        Finsupp.single 1 (1-1/2 : ℝ) := by
      ext t
      by_cases h1 : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h2 : (1 / 2 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, show (1 : ℝ) - 1/2 = 1/2 by norm_num, Finsupp.add_apply,
        Finsupp.single_apply, if_neg h1, if_neg h2, add_zero]
    rw [hh, spread_twoLevels p (1/2) 1 (1/2) hp (by norm_num) (by norm_num) (by norm_num)]
    rw [show (1 : ℝ)-1/2=1/2 by norm_num, min_self]
    ring
  rcases hx1.eq_or_lt with he | hx1
  · subst x
    have hh : threeLevels 1 (1/2) = Finsupp.single 1 (1 : ℝ) := by
      ext t
      by_cases ht : (1 : ℝ) = t
      · subst t
        norm_num [threeLevels, Finsupp.add_apply, Finsupp.single_apply]
      simp only [threeLevels, sub_self, mul_zero, Finsupp.single_zero, add_zero,
        Finsupp.add_apply, Finsupp.single_apply, if_neg ht]
    rw [hh, spread_single _ _ hp]
    norm_num [Real.zero_rpow hp.ne']
  exact spread_threeLevels_mass_half_interior p x hp hx hx1

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem threeLevels_admissible (x q : ℝ) (hx : x ∈ Set.Icc (1/2 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Admissible (threeLevels x q) := by
  classical
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hcompl : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hpos : ∀ a b t : ℝ, 0 ≤ b → 0 ≤ (Finsupp.single a b : Law) t := by
    intro a b t hb
    rw [Finsupp.single_apply]
    split <;> positivity
  refine ⟨fun t => ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [threeLevels, Finsupp.add_apply]
    exact add_nonneg (add_nonneg (hpos _ _ _ hq.1) (hpos _ _ _ (mul_nonneg hq' hx₀)))
      (hpos _ _ _ (mul_nonneg hq' hcompl))
  · have hn := Finsupp.mem_support_iff.mp ht
    by_contra! h
    have hn1 : (1 : ℝ) ≠ t := by rintro rfl; exact h (by norm_num)
    have hnx : x ≠ t := by rintro rfl; exact h ⟨hx₀, hx.2⟩
    have hnz : 1-x ≠ t := by rintro rfl; exact h ⟨hcompl, by linarith⟩
    exact hn (by simp [threeLevels, Finsupp.add_apply, hn1, hnx, hnz])
  · change (threeLevels x q).sum (fun _ m => m) = 1
    unfold threeLevels
    simp only [Finsupp.sum_add_index' (h := fun (_ : ℝ) (v : ℝ) => v)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (h := fun (_ : ℝ) (v : ℝ) => v) rfl]
    ring
  · have hzt : 1-x ≠ t := by linarith [hx.1, ht.1]
    have hxt' : x ≠ 1-t := by linarith [hx.1, ht.1]
    have h1t' : (1 : ℝ) ≠ 1-t := by linarith [ht.1]
    have hval : threeLevels x q t =
        (if (1 : ℝ) = t then q else 0) + (if x = t then (1-q)*x else 0) := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hzt, add_zero]
    have hval' : threeLevels x q (1-t) = if x = t then (1-q)*(1-x) else 0 := by
      simp only [threeLevels, Finsupp.add_apply, Finsupp.single_apply, if_neg hxt',
        if_neg h1t', zero_add, show (1-x = 1-t) ↔ x = t by constructor <;> intro h <;> linarith]
    rw [hval, hval']
    by_cases ht1 : (1 : ℝ) = t
    · subst t
      by_cases hx1 : x = 1
      · subst x
        norm_num
      · simp [hx1]
    · by_cases hxt : x = t
      · subst t
        rw [if_neg ht1, if_pos rfl, if_pos rfl]
        constructor <;> ring
      · simp [ht1, hxt]

private noncomputable def threeCurveMaximum (p x : ℝ) : ℝ :=
  max (max (2 * (1-x) * (2*x-1)^p) (2 * ((1-x)/(2-x)) * x^p))
    ((1-x)*x^p+x*(1-x)^p)

theorem exists_threeCurve_maximizer (p : ℝ) (hp : 0 < p) :
    ∃ x ∈ Set.Icc (1/2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ y ∈ Set.Icc (1/2 : ℝ) 1, threeCurveMaximum p y ≤ spread p (threeLevels x q) := by
  let K := Set.Icc (1/2 : ℝ) 1
  have hcont : ContinuousOn (threeCurveMaximum p) K := by
    have hr : Continuous (fun z : ℝ => z ^ p) := Real.continuous_rpow_const hp.le
    have hlin : Continuous (fun z : ℝ => 1-z) := continuous_const.sub continuous_id
    have hlin' : Continuous (fun z : ℝ => 2*z-1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hdiv : ContinuousOn (fun z : ℝ => (1-z)/(2-z)) K :=
      hlin.continuousOn.div (continuous_const.sub continuous_id).continuousOn
        (fun z hz => by have hz' := hz.2; linarith)
    unfold threeCurveMaximum
    exact (((continuous_const.mul hlin).mul (hr.comp hlin')).continuousOn.sup
      ((continuousOn_const.mul hdiv).mul hr.continuousOn)).sup
      ((hlin.mul hr).add (continuous_id.mul (hr.comp hlin))).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := threeCurveMaximum p) (show K.Nonempty from ⟨1, by norm_num [K]⟩) hcont
  have hq : (1-x)/(2-x) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < 2-x := by linarith [hx.2]
    refine ⟨div_nonneg (by linarith [hx.2]) hden.le, (div_le_iff₀ hden).2 ?_⟩
    linarith
  have zeroMem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have halfMem : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have choose : ∃ q ∈ Set.Icc (0 : ℝ) 1, threeCurveMaximum p x = spread p (threeLevels x q) := by
    unfold threeCurveMaximum
    rcases max_choice (max (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p))
      ((1-x)*x^p+x*(1-x)^p) with h | h
    · rw [h]
      rcases max_choice (2*(1-x)*(2*x-1)^p) (2*((1-x)/(2-x))*x^p) with h' | h'
      · exact ⟨0, zeroMem, h'.trans (spread_threeLevels_zero p x hp hx.1 hx.2).symm⟩
      · exact ⟨_, hq, h'.trans (spread_threeLevels_balanced p x hp hx.1 hx.2).symm⟩
    · exact ⟨_, halfMem, h.trans (spread_threeLevels_mass_half p x hp hx.1 hx.2).symm⟩
  obtain ⟨q, hq, he⟩ := choose
  exact ⟨x, hx, q, hq, threeLevels_admissible x q hx hq, fun y hy => (hmax hy).trans_eq he⟩

end RearrangementEstimate

namespace RearrangementEstimate

open OMA.S_mo_385193

theorem complementary_average (w : Law) (hw : Admissible w) (φ : ℝ → ℝ) :
    (∑ x ∈ w.support, w x * φ x) =
      ∑ x ∈ w.support, w x * (x * φ x + (1-x) * φ (1-x)) := by
  classical
  let r : ℝ → ℝ := fun x => 1-x
  have inv (x : ℝ) : r (r x) = x := by dsimp [r]; ring
  have inj := (show Function.LeftInverse r r from inv).injective
  let T := w.support ∪ w.support.image r
  have mem_r {x : ℝ} (hx : x ∈ T) : r x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem r h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rw [inv]
      exact Finset.mem_union_left _ hz
  have t_image : T.image r = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact mem_r hy
    · intro hx
      exact Finset.mem_image.mpr ⟨r x,mem_r hx,inv x⟩
  let g : ℝ → ℝ := fun x => w x * (1-x) * (φ x - φ (1-x))
  have anti (x : ℝ) : g (r x) = -g x := by
    dsimp [g,r]
    rw [show 1-(1-x) = x by ring]
    linear_combination (φ x - φ (1-x)) * balance w hw x
  have hs : ∑ x ∈ T, g x = 0 := by
    have e : ∑ x ∈ T, g x = ∑ x ∈ T, g (r x) := by
      conv_lhs => rw [← t_image]
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    simp_rw [anti] at e
    rw [Finset.sum_neg_distrib] at e
    linarith
  have hz : ∑ x ∈ w.support, g x = 0 := by
    rw [← hs]
    apply Finset.sum_subset (show w.support ⊆ T from Finset.subset_union_left)
    intro x _ hx
    have e : w x = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hx)
    simp [g,e]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hz]
  apply Finset.sum_congr rfl
  intro x _
  dsimp [g]
  ring

theorem spread_dual_bound (w : Law) (hw : Admissible w) (p C : ℝ) (φ : ℝ → ℝ)
    (hmajor : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x-y|^p ≤ φ x + φ y)
    (hbudget : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2*(x*φ x+(1-x)*φ (1-x)) ≤ C) :
    spread p w ≤ C := by
  classical
  unfold spread
  calc
    _ ≤ ∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * (φ x + φ y) := by
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hmajor x (hw.2.1 x hx) y (hw.2.1 y hy)) (overlap_nonneg _ _ _)
    _ = 2 * ∑ x ∈ w.support, w x * φ x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := w.support) (t := w.support)
        (f := fun x y => overlap w x y * φ y)]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun x hx => congrArg (· * φ x) (sum_overlap_row w hw x hx)),
        Finset.sum_congr rfl (fun y hy => congrArg (· * φ y) (sum_overlap_col w hw y hy))]
      ring
    _ = ∑ x ∈ w.support, w x * (2*(x*φ x+(1-x)*φ (1-x))) := by
      rw [complementary_average w hw φ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ w.support, w x * C := by
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hbudget x (hw.2.1 x hx)) (hw.1 x)
    _ = C := by rw [← Finset.sum_mul,hw.2.2.1, one_mul]

end RearrangementEstimate

open Real Set

namespace MO385193

theorem mono_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; exact h x hx)

theorem anti_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; exact h x hx)

/-- Facts about the critical level. -/
theorem crit_facts {p y : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1)
    (hrel : p*(1-y)*(2-y) = y) :
    2*y^2-7*y+4 < 0 ∧ 719/1000 < y ∧ y*(p+2) < p+1 := by
  have h1 : 0 < (1-y)*(2-y) := by nlinarith
  have hA : 2*y^2-7*y+4 < 0 := by nlinarith
  refine ⟨hA, ?_, ?_⟩
  · nlinarith
  · nlinarith

noncomputable def Lf (p y t : ℝ) : ℝ := (p-1)*y - (p*y-1)*t
noncomputable def Qf (p y t : ℝ) : ℝ := 2*(p+1)*t - 2*y - p*t^2
noncomputable def Kf (y t : ℝ) : ℝ :=
  3*t^2*y^3 - 14*t^2*y^2 + 14*t^2*y - 4*t^2 + 2*t*y^5 - 12*t*y^4 + 28*t*y^3 - 32*t*y^2
  + 24*t*y - 8*t + 2*y^5 - 14*y^4 + 32*y^3 - 28*y^2 + 8*y
noncomputable def Gam (p y t : ℝ) : ℝ := t^p * Lf p y t / Qf p y t

theorem Kf_concave (y s t u : ℝ) :
    (u-t)*Kf y s - (u-s)*Kf y t - (s-t)*Kf y u
      = -((3*y-2)*(y^2-4*y+2))*(s-t)*(u-s)*(u-t) := by
  unfold Kf; ring

theorem Kf_y (y : ℝ) : Kf y y = y^2*(y^2-2)*(2*y^2-7*y+4) := by unfold Kf; ring

theorem Kf_one (y : ℝ) : Kf y 1 = (y-2)*(4*y^4-18*y^3+27*y^2-20*y+6) := by unfold Kf; ring

theorem Kf_half (y : ℝ) : Kf y (1/2) = (12*y^5-80*y^4+187*y^3-190*y^2+94*y-20)/4 := by
  unfold Kf; ring

theorem Kf_pos_y {y : ℝ} (hy1 : y < 1) (hq : 2*y^2-7*y+4 < 0) (hy : 719/1000 < y) :
    0 < Kf y y := by
  rw [Kf_y]
  have : y^2 - 2 < 0 := by nlinarith
  have h2 : 0 < y^2 := by positivity
  have := mul_pos_of_neg_of_neg this hq
  nlinarith

theorem Kf_pos_one {y : ℝ} (hy1 : y < 1) (hy : 719/1000 < y) : 0 < Kf y 1 := by
  rw [Kf_one]
  have hu0 : 0 < 1 - y := by linarith
  have hu1 : 1 - y < 281/1000 := by linarith
  have : 4*y^4-18*y^3+27*y^2-20*y+6 < 0 := by
    have e : 4*y^4-18*y^3+27*y^2-20*y+6
        = 4*(1-y)^4 + 2*(1-y)^3 - 3*(1-y)^2 + 4*(1-y) - 1 := by ring
    rw [e]
    set u := 1 - y
    nlinarith [mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0, pow_pos hu0 4]
  nlinarith

theorem Kf_half_nonneg {y : ℝ} (hy1 : y < 1) (hy : 3/4 ≤ y) : 0 ≤ Kf y (1/2) := by
  rw [Kf_half]
  have e : 12*y^5-80*y^4+187*y^3-190*y^2+94*y-20
      = 12*(y-3/4)^5 - 35*(y-3/4)^4 + 29/2*(y-3/4)^3 + 91/8*(y-3/4)^2
        + 547/64*(y-3/4) + 13/256 := by ring
  rw [e]
  have hu0 : 0 ≤ y - 3/4 := by linarith
  have hu1 : y - 3/4 ≤ 1/4 := by linarith
  set u := y - 3/4
  have h2 : 0 ≤ u^2 := by positivity
  have h3 : 0 ≤ u^3 := by positivity
  have h5 : 0 ≤ u^5 := by positivity
  have h4 : u^4 ≤ u^2/16 := by nlinarith [mul_nonneg h2 hu0]
  nlinarith

theorem Kf_lead_neg {y : ℝ} (hy1 : y < 1) (hy : 719/1000 < y) :
    (3*y-2)*(y^2-4*y+2) < 0 := by
  have : 0 < 3*y-2 := by linarith
  have : y^2-4*y+2 < 0 := by nlinarith
  nlinarith

/-- Nonnegativity of K propagates towards y. -/
theorem Kf_prop {y s t u : ℝ} (hy1 : y < 1) (hy : 719/1000 < y)
    (hts : t ≤ s) (hsu : s ≤ u) (ht : 0 ≤ Kf y t) (hu : 0 ≤ Kf y u) : 0 ≤ Kf y s := by
  rcases eq_or_lt_of_le (hts.trans hsu) with h | h
  · have : s = t := le_antisymm (h ▸ hsu) hts
    rw [this]; exact ht
  have e := Kf_concave y s t u
  have hl := Kf_lead_neg hy1 hy
  have hp : 0 ≤ -((3*y-2)*(y^2-4*y+2))*(s-t)*(u-s)*(u-t) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  have h1 : 0 ≤ (u-s)*Kf y t := mul_nonneg (by linarith) ht
  have h2 : 0 ≤ (s-t)*Kf y u := mul_nonneg (by linarith) hu
  have h3 : 0 ≤ (u-t)*Kf y s := by linarith
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg (show 0 < u - t by linarith) hc
  linarith

theorem Pi_identity (p y t : ℝ) (hrel : p*(1-y)*(2-y) = y) :
    (p*Lf p y t*Qf p y t - t*(p*y-1)*Qf p y t - t*Lf p y t*(2*(p+1)-2*p*t))
      * ((2-y)^3*(1-y)^3) = y*(y-t)*Kf y t := by
  unfold Lf Qf Kf
  linear_combination (p^2*t^3*y^5 - 6*p^2*t^3*y^4 + 13*p^2*t^3*y^3 - 12*p^2*t^3*y^2 + 4*p^2*t^3*y - 3*p^2*t^2*y^5 + 18*p^2*t^2*y^4 - 39*p^2*t^2*y^3 + 36*p^2*t^2*y^2 - 12*p^2*t^2*y + 2*p^2*t*y^5 - 12*p^2*t*y^4 + 26*p^2*t*y^3 - 24*p^2*t*y^2 + 8*p^2*t*y - p*t^3*y^5 + 6*p*t^3*y^4 - 10*p*t^3*y^3 + p*t^3*y^2 + 8*p*t^3*y - 4*p*t^3 + p*t^2*y^5 - 7*p*t^2*y^4 + 10*p*t^2*y^3 + 8*p*t^2*y^2 - 20*p*t^2*y + 8*p*t^2 + 2*p*t*y^6 - 14*p*t*y^5 + 40*p*t*y^4 - 56*p*t*y^3 + 36*p*t*y^2 - 8*p*t*y - 2*p*y^6 + 12*p*y^5 - 26*p*y^4 + 24*p*y^3 - 8*p*y^2 - 3*t^3*y^3 + 14*t^3*y^2 - 14*t^3*y + 4*t^3 - 2*t^2*y^5 + 15*t^2*y^4 - 42*t^2*y^3 + 46*t^2*y^2 - 28*t^2*y + 8*t^2 + 2*t*y^6 - 14*t*y^5 + 42*t*y^4 - 64*t*y^3 + 52*t*y^2 - 16*t*y + 2*y^6 - 14*y^5 + 32*y^4 - 28*y^3 + 8*y^2) * hrel

theorem Qf_pos {p y t : ℝ} (hp : 2 < p) (hy1 : y < 1) (ht : t ∈ Icc (1/2:ℝ) 1) :
    0 < Qf p y t := by
  unfold Qf
  nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2), ht.1, ht.2]

theorem Gam_hasDeriv {p y t : ℝ} (ht : 0 < t) (hq : Qf p y t ≠ 0) :
    HasDerivAt (Gam p y) (t^(p-1) *
      (p*Lf p y t*Qf p y t - t*(p*y-1)*Qf p y t - t*Lf p y t*(2*(p+1)-2*p*t))
        / (Qf p y t)^2) t := by
  have h1 : HasDerivAt (fun s : ℝ => s^p) (p*t^(p-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hL : HasDerivAt (fun s => Lf p y s) (-(p*y-1)) t := by
    have h := ((hasDerivAt_id' t).const_mul (p*y-1)).const_sub ((p-1)*y)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => by simp only [Lf]
  have hQ : HasDerivAt (fun s => Qf p y s) (2*(p+1)-2*p*t) t := by
    have h := (((hasDerivAt_id' t).const_mul (2*(p+1))).sub
      ((hasDerivAt_pow 2 t).const_mul p)).sub_const (2*y)
    refine (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => by simp only [Qf, Pi.sub_apply]; ring
  have hG := (h1.mul hL).div hQ hq
  have hpow : t^p = t^(p-1)*t := by
    rw [← Real.rpow_add_one ht.ne']; ring_nf
  refine (hG.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => rfl)
  simp only [Pi.mul_apply]
  rw [hpow]
  field_simp
  ring

theorem Gam_y {p y : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1) :
    Gam p y y = (1-y)*y^p/(2-y) := by
  unfold Gam Lf Qf
  have h1 : 0 < p*y := by positivity
  have h2 : 0 < 2 - y := by linarith
  rw [div_eq_div_iff (by nlinarith) h2.ne']
  ring

theorem Gam_deriv_sign {p y t : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hrel : p*(1-y)*(2-y) = y)
    (ht : 0 < t) :
    (0 ≤ (y-t)*Kf y t → 0 ≤ t^(p-1) *
      (p*Lf p y t*Qf p y t - t*(p*y-1)*Qf p y t - t*Lf p y t*(2*(p+1)-2*p*t))
        / (Qf p y t)^2) ∧
    ((y-t)*Kf y t ≤ 0 → t^(p-1) *
      (p*Lf p y t*Qf p y t - t*(p*y-1)*Qf p y t - t*Lf p y t*(2*(p+1)-2*p*t))
        / (Qf p y t)^2 ≤ 0) := by
  have e := Pi_identity p y t hrel
  have hc : 0 < (2-y)^3*(1-y)^3 := by
    have : 0 < 2 - y := by linarith
    have : 0 < 1 - y := by linarith
    positivity
  have ht' : 0 < t^(p-1) := Real.rpow_pos_of_pos ht _
  set P := p*Lf p y t*Qf p y t - t*(p*y-1)*Qf p y t - t*Lf p y t*(2*(p+1)-2*p*t)
  constructor
  · intro h
    have : 0 ≤ P := by
      by_contra hn
      push Not at hn
      have := mul_neg_of_neg_of_pos hn hc
      nlinarith
    positivity
  · intro h
    have : P ≤ 0 := by
      by_contra hn
      push Not at hn
      have := mul_pos hn hc
      nlinarith
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos ht'.le this

theorem Gam_mono {p y a b : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1)
    (hrel : p*(1-y)*(2-y) = y) (ha : 1/2 ≤ a) (hb : b ≤ 1)
    (h : ∀ x ∈ Ioo a b, 0 ≤ (y-x)*Kf y x) : MonotoneOn (Gam p y) (Icc a b) := by
  refine mono_Icc (fun x hx => Gam_hasDeriv (by linarith [hx.1])
    (Qf_pos hp hy1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne') ?_
  intro x hx
  exact (Gam_deriv_sign hy0 hy1 hrel (by linarith [hx.1])).1 (h x hx)

theorem Gam_anti {p y a b : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1)
    (hrel : p*(1-y)*(2-y) = y) (ha : 1/2 ≤ a) (hb : b ≤ 1)
    (h : ∀ x ∈ Ioo a b, (y-x)*Kf y x ≤ 0) : AntitoneOn (Gam p y) (Icc a b) := by
  refine anti_Icc (fun x hx => Gam_hasDeriv (by linarith [hx.1])
    (Qf_pos hp hy1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne') ?_
  intro x hx
  exact (Gam_deriv_sign hy0 hy1 hrel (by linarith [hx.1])).2 (h x hx)

theorem Gam_le {p y m : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1)
    (hrel : p*(1-y)*(2-y) = y) (hmC : (1-y)*y^p/(2-y) ≤ m) (hmH : (1/2:ℝ)^p/2 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) : Gam p y t ≤ m := by
  obtain ⟨hq7, hy7, hyb⟩ := crit_facts hp hy0 hy1 hrel
  have hKy := Kf_pos_y hy1 hq7 hy7
  have hK1 := Kf_pos_one hy1 hy7
  have hy2 : 1/2 < y := by linarith
  have hup : ∀ s ∈ Icc (1/2:ℝ) y, 0 ≤ Kf y s → Gam p y s ≤ (1-y)*y^p/(2-y) := by
    intro s hs hKs
    have hmono := Gam_mono hp hy0 hy1 hrel hs.1 hy1.le (fun x hx =>
      mul_nonneg (by linarith [hx.2]) (Kf_prop hy1 hy7 hx.1.le hx.2.le hKs hKy.le))
    have := hmono ⟨le_refl s, hs.2⟩ ⟨hs.2, le_refl y⟩ hs.2
    rw [Gam_y hp hy0 hy1] at this
    exact this
  by_cases hty : y ≤ t
  · have hanti := Gam_anti hp hy0 hy1 hrel hy2.le (le_refl 1) (fun x hx =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1])
        (Kf_prop hy1 hy7 hx.1.le hx.2.le hKy.le hK1.le))
    have := hanti ⟨le_refl y, hy1.le⟩ ⟨hty, ht.2⟩ hty
    rw [Gam_y hp hy0 hy1] at this
    linarith
  push Not at hty
  by_cases hKt : 0 ≤ Kf y t
  · exact (hup t ⟨ht.1, hty.le⟩ hKt).trans hmC
  push Not at hKt
  have hanti := Gam_anti (a := 1/2) (b := t) hp hy0 hy1 hrel (le_refl (1/2:ℝ)) ht.2 (fun x hx => by
    have hKx : Kf y x < 0 := by
      by_contra hc
      push Not at hc
      have := Kf_prop hy1 hy7 hx.2.le hty.le hc hKy.le
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) hKx.le)
  have h1 := hanti ⟨le_refl _, ht.1⟩ ⟨ht.1, le_refl t⟩ ht.1
  refine h1.trans ?_
  by_cases hy34 : y ≤ 3/4
  · have hq : 0 < Qf p y (1/2) := Qf_pos hp hy1 ⟨le_refl _, by norm_num⟩
    have hL : 2 * Lf p y (1/2) ≤ Qf p y (1/2) := by
      unfold Lf Qf; nlinarith
    have hpos : 0 < (1/2:ℝ)^p := by positivity
    unfold Gam
    rw [div_le_iff₀ hq]
    nlinarith
  · push Not at hy34
    exact (hup (1/2) ⟨le_refl _, hy2.le⟩ (Kf_half_nonneg hy1 hy34.le)).trans hmC

theorem Omega_nonneg {p y m : ℝ} (hp : 2 < p) (hy0 : 0 < y) (hy1 : y < 1)
    (hrel : p*(1-y)*(2-y) = y) (hmC : (1-y)*y^p/(2-y) ≤ m) (hmH : (1/2:ℝ)^p/2 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) : t^p * Lf p y t ≤ m * Qf p y t := by
  have h := Gam_le hp hy0 hy1 hrel hmC hmH ht
  have hq := Qf_pos hp hy1 ht
  unfold Gam at h
  rwa [div_le_iff₀ hq] at h

noncomputable def wv (p y m : ℝ) : ℝ := (m/(1-y))^((p-1)⁻¹)
noncomputable def Av (p y m : ℝ) : ℝ := m/(1-y)^p
noncomputable def Bv (p y m : ℝ) : ℝ := (wv p y m/(wv p y m-(1-y)))^(p-1)
noncomputable def phi (p y m t : ℝ) : ℝ :=
  if y ≤ t then Av p y m*(t-y)^p
  else if 1 - wv p y m ≤ t then Bv p y m*(y-t)^p else (1-t)^p - m

/-- Standing hypotheses on the parameters. -/
structure Hyp (p y m : ℝ) : Prop where
  hp : 2 < p
  hy0 : 0 < y
  hy1 : y < 1
  hrel : p*(1-y)*(2-y) = y
  hmC : (1-y)*y^p/(2-y) ≤ m
  hmH : (1/2:ℝ)^p/2 ≤ m
  hmU : m < (1-y)*y^(p-1)

theorem Hyp.zp_lt_m {p y m : ℝ} (H : Hyp p y m) : (1-y)^p < m := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1
  have hz : 0 < 1 - y := by linarith
  have h12 : 0 < (1-y)*(2-y) := by nlinarith
  have hy23 : 2/3 < y := by nlinarith [H.hrel]
  have hyz : 1 - y < y := by linarith
  have h1 : y/(1-y) ≤ (y/(1-y))^(p-1) := by
    conv_lhs => rw [← Real.rpow_one (y/(1-y))]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hz]; linarith) (by linarith)
  have h2 : (y/(1-y))^(p-1) = y^(p-1)/(1-y)^(p-1) := Real.div_rpow hy0.le hz.le _
  have hzp : (1-y)^p = (1-y)^(p-1)*(1-y) := by
    rw [← Real.rpow_add_one hz.ne']; ring_nf
  have hyp : y^p = y^(p-1)*y := by
    rw [← Real.rpow_add_one hy0.ne']; ring_nf
  have hzq : 0 < (1-y)^(p-1) := Real.rpow_pos_of_pos hz _
  rw [h2, le_div_iff₀ hzq] at h1
  have h1' : y*(1-y)^(p-1) ≤ y^(p-1)*(1-y) := by
    have := mul_le_mul_of_nonneg_right h1 hz.le
    calc y*(1-y)^(p-1) = y/(1-y)*(1-y)^(p-1)*(1-y) := by field_simp
      _ ≤ _ := this
  have key : (1-y)^p * (2-y) < (1-y)*y^p := by
    rw [hzp, hyp]
    have hA := mul_le_mul_of_nonneg_right h1' hy0.le
    have hB : (2-y)*(1-y)*(1-y)^(p-1) < y*y*(1-y)^(p-1) := by
      apply mul_lt_mul_of_pos_right _ hzq
      nlinarith
    nlinarith
  have h3 : (1-y)^p < (1-y)*y^p/(2-y) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  linarith [H.hmC]

theorem Hyp.m_pos {p y m : ℝ} (H : Hyp p y m) : 0 < m :=
  lt_of_le_of_lt (Real.rpow_nonneg (by linarith [H.hy1]) _) H.zp_lt_m

theorem Hyp.w_pow {p y m : ℝ} (H : Hyp p y m) : (wv p y m)^(p-1) = m/(1-y) := by
  unfold wv
  have hz : 0 < 1 - y := by linarith [H.hy1]
  exact Real.rpow_inv_rpow (div_pos H.m_pos hz).le (by linarith [H.hp])

theorem Hyp.w_pos {p y m : ℝ} (H : Hyp p y m) : 0 < wv p y m := by
  unfold wv
  have hz : 0 < 1 - y := by linarith [H.hy1]
  exact Real.rpow_pos_of_pos (div_pos H.m_pos hz) _

/-- Comparison through the (p-1)-th power. -/
theorem lt_of_rpow_lt {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < e)
    (h : a^e < b^e) : a < b := by
  by_contra hc
  push Not at hc
  have := Real.rpow_le_rpow hb hc he.le
  linarith

theorem Hyp.z_lt_w {p y m : ℝ} (H : Hyp p y m) : 1 - y < wv p y m := by
  have hz : 0 < 1 - y := by linarith [H.hy1]
  apply lt_of_rpow_lt hz.le H.w_pos.le (show 0 < p - 1 by linarith [H.hp])
  rw [H.w_pow, lt_div_iff₀ hz]
  have : (1-y)^(p-1)*(1-y) = (1-y)^p := by
    rw [← Real.rpow_add_one hz.ne']; ring_nf
  rw [this]; exact H.zp_lt_m

theorem Hyp.w_lt_y {p y m : ℝ} (H : Hyp p y m) : wv p y m < y := by
  have hz : 0 < 1 - y := by linarith [H.hy1]
  apply lt_of_rpow_lt H.w_pos.le H.hy0.le (show 0 < p - 1 by linarith [H.hp])
  rw [H.w_pow, div_lt_iff₀ hz]
  linarith [H.hmU]

theorem Hyp.A_eq {p y m : ℝ} (H : Hyp p y m) :
    Av p y m = (wv p y m/(1-y))^(p-1) := by
  have hz : 0 < 1 - y := by linarith [H.hy1]
  unfold Av
  rw [Real.div_rpow H.w_pos.le hz.le, H.w_pow]
  have : (1-y)^p = (1-y)^(p-1)*(1-y) := by
    rw [← Real.rpow_add_one hz.ne']; ring_nf
  rw [this]
  have := Real.rpow_pos_of_pos hz (p-1)
  field_simp

theorem Hyp.A_zp {p y m : ℝ} (H : Hyp p y m) : Av p y m * (1-y)^p = m := by
  have hz : 0 < 1 - y := by linarith [H.hy1]
  unfold Av
  have := Real.rpow_pos_of_pos hz p
  field_simp

theorem Hyp.one_le_A {p y m : ℝ} (H : Hyp p y m) : 1 ≤ Av p y m := by
  have hz : 0 < 1 - y := by linarith [H.hy1]
  unfold Av
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hz p)]
  linarith [H.zp_lt_m]

theorem Hyp.one_le_B {p y m : ℝ} (H : Hyp p y m) : 1 ≤ Bv p y m := by
  have hzw := H.z_lt_w
  have hz : 0 < 1 - y := by linarith [H.hy1]
  unfold Bv
  apply Real.one_le_rpow _ (by linarith [H.hp])
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem Hyp.junction1 {p y m : ℝ} (H : Hyp p y m) :
    Bv p y m * (wv p y m - (1-y))^(p-1) = (wv p y m)^(p-1) := by
  have hzw := H.z_lt_w
  have hw := H.w_pos
  unfold Bv
  have hne : wv p y m - (1 - y) ≠ 0 := by linarith
  rw [← Real.mul_rpow (div_pos hw (by linarith)).le (by linarith)]
  congr 1
  field_simp

theorem Hyp.junction2 {p y m : ℝ} (H : Hyp p y m) :
    Bv p y m * (wv p y m - (1-y))^p = (wv p y m)^p - m := by
  have hzw := H.z_lt_w
  have hw := H.w_pos
  have hz : 0 < 1 - y := by linarith [H.hy1]
  have e1 : (wv p y m - (1-y))^p = (wv p y m - (1-y))^(p-1) * (wv p y m - (1-y)) := by
    rw [← Real.rpow_add_one (by linarith)]; ring_nf
  have e2 : (wv p y m)^p = (wv p y m)^(p-1) * wv p y m := by
    rw [← Real.rpow_add_one hw.ne']; ring_nf
  rw [e1, ← mul_assoc, H.junction1, e2, H.w_pow]
  field_simp

/-- Hölder splitting with the conjugate weights A and B. -/
theorem Hyp.holder {p y m : ℝ} (H : Hyp p y m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^p ≤ Bv p y m * a^p + Av p y m * b^p := by
  have hzw := H.z_lt_w
  have hw := H.w_pos
  have hz : 0 < 1 - y := by linarith [H.hy1]
  set w := wv p y m
  set z := 1 - y
  set l := (w - z)/w
  set u := z/w
  have hl : 0 < l := div_pos (by linarith) hw
  have hu : 0 < u := div_pos hz hw
  have hlu : l + u = 1 := by simp only [l, u]; field_simp; ring
  have hc := (convexOn_rpow (show (1:ℝ) ≤ p by linarith [H.hp])).2
    (show a/l ∈ Ici (0:ℝ) from div_nonneg ha hl.le)
    (show b/u ∈ Ici (0:ℝ) from div_nonneg hb hu.le) hl.le hu.le hlu
  simp only [smul_eq_mul] at hc
  have e1 : l*(a/l) + u*(b/u) = a + b := by field_simp
  rw [e1] at hc
  have key (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) : d*(c/d)^p = (1/d)^(p-1) * c^p := by
    rw [Real.div_rpow hc hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow]
    have : d^p = d^(p-1)*d := by rw [← Real.rpow_add_one hd.ne']; ring_nf
    rw [this]
    have := Real.rpow_pos_of_pos hd (p-1)
    field_simp
  rw [key a l ha hl, key b u hb hu] at hc
  have hwne : w ≠ 0 := hw.ne'
  have hwz : w - z ≠ 0 := by linarith
  have hB : (1/l)^(p-1) = Bv p y m := by
    unfold Bv; congr 1; simp only [l]; field_simp
    change w = (w - z) * w / (w - z); field_simp
  have hA : (1/u)^(p-1) = Av p y m := by
    rw [H.A_eq]; congr 1; simp only [u]; field_simp
    change w = z * w / z; field_simp
  rw [hB, hA] at hc
  exact hc

theorem hasDerivAt_sub_rpow (c q x : ℝ) (h : x - c ≠ 0 ∨ 1 ≤ q) :
    HasDerivAt (fun u : ℝ => (u-c)^q) (q*(x-c)^(q-1)) x := by
  have := ((hasDerivAt_id' x).sub_const c).rpow_const (p := q) h
  simpa using this

theorem hasDerivAt_rsub_rpow (c q x : ℝ) (h : c - x ≠ 0 ∨ 1 ≤ q) :
    HasDerivAt (fun u : ℝ => (c-u)^q) (-(q*(c-x)^(q-1))) x := by
  have := ((hasDerivAt_id' x).const_sub c).rpow_const (p := q) h
  convert this using 1
  ring

theorem Hyp.h_mono {p y m : ℝ} (H : Hyp p y m) {s : ℝ} (hs : s ≤ 1 - wv p y m) :
    MonotoneOn (fun u => (u-s)^p - Av p y m*(u-y)^p) (Icc y 1) := by
  have hzw := H.z_lt_w
  have hw := H.w_pos
  have hz : 0 < 1 - y := by linarith [H.hy1]
  have hp1 : (1:ℝ) ≤ p := by linarith [H.hp]
  refine mono_Icc (f' := fun u => p*(u-s)^(p-1) - Av p y m*(p*(u-y)^(p-1)))
    (fun u hu => (hasDerivAt_sub_rpow s p u (Or.inr hp1)).sub
      ((hasDerivAt_sub_rpow y p u (Or.inr hp1)).const_mul _)) ?_
  intro u hu
  have hus : 0 ≤ u - s := by linarith [hu.1]
  have huy : 0 ≤ u - y := by linarith [hu.1]
  have hineq : wv p y m/(1-y)*(u-y) ≤ u - s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hz]
    nlinarith [hu.2]
  have h1 : Av p y m*(u-y)^(p-1) ≤ (u-s)^(p-1) := by
    rw [H.A_eq, ← Real.mul_rpow (div_pos hw hz).le huy]
    exact Real.rpow_le_rpow (mul_nonneg (div_pos hw hz).le huy) hineq (by linarith)
  have hp0 : 0 ≤ p := by linarith
  nlinarith

theorem Hyp.phi_ge {p y m : ℝ} (H : Hyp p y m) {s u : ℝ} (hsy : s < y)
    (hu : u ∈ Icc y 1) : (u-s)^p - Av p y m*(u-y)^p ≤ phi p y m s := by
  unfold phi
  rw [if_neg (not_le.2 hsy)]
  split_ifs with h
  · have := H.holder (a := y - s) (b := u - y) (by linarith) (by linarith [hu.1])
    rw [show y - s + (u - y) = u - s by ring] at this
    linarith
  · push Not at h
    have := H.h_mono h.le hu ⟨by linarith [H.hy1], le_refl 1⟩ hu.2
    simp only at this
    rw [H.A_zp] at this
    exact this

theorem Hyp.phi_ge_pow {p y m : ℝ} (H : Hyp p y m) {s : ℝ} (hsy : s < y) :
    (y-s)^p ≤ phi p y m s := by
  have := H.phi_ge hsy ⟨le_refl y, H.hy1.le⟩
  rwa [sub_self, Real.zero_rpow (by linarith [H.hp]), mul_zero, sub_zero] at this

theorem Hyp.phi_nonneg {p y m : ℝ} (H : Hyp p y m) (t : ℝ) : 0 ≤ phi p y m t := by
  by_cases h : y ≤ t
  · unfold phi; rw [if_pos h]
    exact mul_nonneg (by linarith [H.one_le_A]) (Real.rpow_nonneg (by linarith) _)
  · push Not at h
    exact (Real.rpow_nonneg (by linarith) _).trans (H.phi_ge_pow h)

theorem Hyp.major_aux {p y m : ℝ} (H : Hyp p y m) {s t : ℝ} (hst : s ≤ t) (ht1 : t ≤ 1) :
    |s-t|^p ≤ phi p y m s + phi p y m t := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hp0 : 0 ≤ p := by linarith [H.hp]
  by_cases hys : y ≤ s
  · have hyt : y ≤ t := le_trans hys hst
    have h1 : (t-s)^p ≤ (t-y)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp0
    have h2 : (t-y)^p ≤ phi p y m t := by
      unfold phi; rw [if_pos hyt]
      have := Real.rpow_nonneg (show 0 ≤ t - y by linarith) p
      nlinarith [H.one_le_A]
    linarith [H.phi_nonneg s]
  push Not at hys
  by_cases hyt : y ≤ t
  · have := H.phi_ge (u := t) hys ⟨hyt, ht1⟩
    have e : phi p y m t = Av p y m*(t-y)^p := by unfold phi; rw [if_pos hyt]
    linarith
  · push Not at hyt
    have h1 : (t-s)^p ≤ (y-s)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp0
    linarith [H.phi_ge_pow hys, H.phi_nonneg t]

theorem Hyp.major {p y m : ℝ} (H : Hyp p y m) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t|^p ≤ phi p y m s + phi p y m t := by
  intro s hs t ht
  rcases le_total s t with h | h
  · exact H.major_aux h ht.2
  · rw [abs_sub_comm, add_comm]; exact H.major_aux h hs.2


theorem quot_mono {P D P' D' : ℝ → ℝ} {a b : ℝ}
    (hP : ∀ x ∈ Icc a b, HasDerivAt P (P' x) x) (hD : ∀ x ∈ Icc a b, HasDerivAt D (D' x) x)
    (hDpos : ∀ x ∈ Icc a b, 0 < D x) (h : ∀ x ∈ Ioo a b, 0 ≤ P' x * D x - P x * D' x) :
    MonotoneOn (fun x => P x / D x) (Icc a b) := by
  refine mono_Icc (f' := fun x => (P' x * D x - P x * D' x) / (D x)^2)
    (fun x hx => (hP x hx).div (hD x hx) (hDpos x hx).ne') ?_
  intro x hx
  exact div_nonneg (h x hx) (sq_nonneg _)

theorem quot_anti {P D P' D' : ℝ → ℝ} {a b : ℝ}
    (hP : ∀ x ∈ Icc a b, HasDerivAt P (P' x) x) (hD : ∀ x ∈ Icc a b, HasDerivAt D (D' x) x)
    (hDpos : ∀ x ∈ Icc a b, 0 < D x) (h : ∀ x ∈ Ioo a b, P' x * D x - P x * D' x ≤ 0) :
    AntitoneOn (fun x => P x / D x) (Icc a b) := by
  refine anti_Icc (f' := fun x => (P' x * D x - P x * D' x) / (D x)^2)
    (fun x hx => (hP x hx).div (hD x hx) (hDpos x hx).ne') ?_
  intro x hx
  exact div_nonpos_of_nonpos_of_nonneg (h x hx) (sq_nonneg _)

noncomputable def Pn (p m t : ℝ) : ℝ := (2-t)*m - (1-t)*t^p

theorem Pn_hasDeriv (p m x : ℝ) (hx : 0 < x) :
    HasDerivAt (Pn p m) (-m + x^p - (1-x)*(p*x^(p-1))) x := by
  have h1 : HasDerivAt (fun s : ℝ => s^p) (p*x^(p-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 := (((hasDerivAt_id' x).const_sub 2).mul_const m).sub
    (((hasDerivAt_id' x).const_sub 1).mul h1)
  exact h2.congr_deriv (by ring)

theorem rpow_split {a : ℝ} (q : ℝ) (ha : 0 < a) : a^q = a^(q-1)*a := by
  rw [← Real.rpow_add_one ha.ne']; ring_nf

theorem Hyp.Pn_y {p y m : ℝ} (H : Hyp p y m) : 0 ≤ Pn p m y := by
  have h := H.hmC
  unfold Pn
  rw [div_le_iff₀ (by linarith [H.hy1])] at h
  linarith

theorem Hyp.y_gt {p y m : ℝ} (H : Hyp p y m) : 719/1000 < y :=
  (crit_facts H.hp H.hy0 H.hy1 H.hrel).2.1

/-- Budget on the top interval [y,1]. -/
theorem Hyp.region_I {p y m : ℝ} (H : Hyp p y m) {t : ℝ} (ht : t ∈ Icc y 1) :
    Av p y m * (t * (t-y)^p) ≤ Pn p m t := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1
  have hy7 := H.y_gt
  have hp1 : (1:ℝ) ≤ p := by linarith
  rcases eq_or_lt_of_le ht.1 with hty | hty
  · rw [← hty, sub_self, Real.zero_rpow (by linarith), mul_zero, mul_zero]
    exact H.Pn_y
  have hanti := quot_anti (a := t) (b := 1) (P := Pn p m)
    (P' := fun x => -m + x^p - (1-x)*(p*x^(p-1)))
    (D := fun x => x*(x-y)^p) (D' := fun x => (x-y)^p + x*(p*(x-y)^(p-1)))
    (fun x hx => Pn_hasDeriv p m x (by linarith [hx.1]))
    (fun x hx => by
      have h := (hasDerivAt_id' x).mul (hasDerivAt_sub_rpow y p x (Or.inr hp1))
      exact h.congr_deriv (by ring))
    (fun x hx => mul_pos (by linarith [hx.1]) (Real.rpow_pos_of_pos (by linarith [hx.1]) _))
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have hxy : 0 < x - y := by linarith [hx.1]
      have hO := Omega_nonneg hp hy0 hy1 H.hrel H.hmC H.hmH
        (t := x) ⟨by linarith [hx.1], hx.2.le⟩
      have e1 := rpow_split p hx0
      have e2 := rpow_split p hxy
      have hE := Real.rpow_pos_of_pos hxy (p-1)
      show (-m + x^p - (1-x)*(p*x^(p-1))) * (x*(x-y)^p)
        - Pn p m x * ((x-y)^p + x*(p*(x-y)^(p-1))) ≤ 0
      unfold Pn
      unfold Lf Qf at hO
      rw [e1, e2]
      rw [e1] at hO
      nlinarith [mul_nonneg hE.le (sub_nonneg.2 hO)])
  have := hanti ⟨le_refl t, ht.2⟩ ⟨ht.2, le_refl 1⟩ ht.2
  simp only at this
  have hD : 0 < t*(t-y)^p := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have h1 : Pn p m 1 / (1*(1-y)^p) = Av p y m := by
    unfold Pn Av; norm_num
  rw [h1, le_div_iff₀ hD] at this
  linarith

/-- Budget on the middle interval, propagated upwards from a starting point. -/
theorem Hyp.region_II {p y m : ℝ} (H : Hyp p y m) {a t : ℝ} (ha : 1/2 ≤ a) (hat : a ≤ t)
    (hty : t < y) (hB : Bv p y m * (a * (y-a)^p) ≤ Pn p m a) :
    Bv p y m * (t * (y-t)^p) ≤ Pn p m t := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1
  have hp1 : (1:ℝ) ≤ p := by linarith
  have hmono := quot_mono (a := a) (b := t) (P := Pn p m)
    (P' := fun x => -m + x^p - (1-x)*(p*x^(p-1)))
    (D := fun x => x*(y-x)^p) (D' := fun x => (y-x)^p + x*(-(p*(y-x)^(p-1))))
    (fun x hx => Pn_hasDeriv p m x (by linarith [hx.1]))
    (fun x hx => by
      have h := (hasDerivAt_id' x).mul (hasDerivAt_rsub_rpow y p x (Or.inr hp1))
      exact h.congr_deriv (by ring))
    (fun x hx => mul_pos (by linarith [hx.1]) (Real.rpow_pos_of_pos (by linarith [hx.2]) _))
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have hxy : 0 < y - x := by linarith [hx.2]
      have hO := Omega_nonneg hp hy0 hy1 H.hrel H.hmC H.hmH
        (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have e1 := rpow_split p hx0
      have e2 := rpow_split p hxy
      have hE := Real.rpow_pos_of_pos hxy (p-1)
      show 0 ≤ (-m + x^p - (1-x)*(p*x^(p-1))) * (x*(y-x)^p)
        - Pn p m x * ((y-x)^p + x*(-(p*(y-x)^(p-1))))
      unfold Pn
      unfold Lf Qf at hO
      rw [e1, e2]
      rw [e1] at hO
      nlinarith [mul_nonneg hE.le (sub_nonneg.2 hO)])
  have := hmono ⟨le_refl a, hat⟩ ⟨hat, le_refl t⟩ hat
  simp only at this
  have hDa : 0 < a*(y-a)^p := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hDt : 0 < t*(y-t)^p := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hBa : Bv p y m ≤ Pn p m a / (a*(y-a)^p) := by rw [le_div_iff₀ hDa]; exact hB
  have := hBa.trans this
  rwa [le_div_iff₀ hDt] at this

/-- The symmetric profile is increasing on the right half. -/
theorem Hyp.g_deriv_nonneg {p y m : ℝ} (H : Hyp p y m) {t : ℝ} (ht : 1/2 < t) (hty : t < y) :
    0 ≤ (y-t)^p + t*(-(p*(y-t)^(p-1))) + (-(t-(1-y))^p + (1-t)*(p*(t-(1-y))^(p-1))) := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1
  obtain ⟨_, hy7, hyb⟩ := crit_facts hp hy0 hy1 H.hrel
  have hq1 : (1:ℝ) ≤ p - 1 := by linarith
  set z := 1 - y with hz
  -- P/D is increasing on [1/2,t]
  have hmono := quot_mono (a := 1/2) (b := t)
    (P := fun x => (x-z)^(p-1) * ((1-x)*p - (x-z)))
    (P' := fun x => ((p-1)*(x-z)^(p-1-1)) * ((1-x)*p - (x-z)) + (x-z)^(p-1) * (-(p+1)))
    (D := fun x => (y-x)^(p-1) * (x*p - (y-x)))
    (D' := fun x => (-((p-1)*(y-x)^(p-1-1))) * (x*p - (y-x)) + (y-x)^(p-1) * (p+1))
    (fun x hx => by
      have hl : HasDerivAt (fun u : ℝ => (1-u)*p - (u-z)) (-(p+1)) x := by
        have := (((hasDerivAt_id' x).const_sub 1).mul_const p).sub ((hasDerivAt_id' x).sub_const z)
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_sub_rpow z (p-1) x (Or.inr hq1)).mul hl)
    (fun x hx => by
      have hl : HasDerivAt (fun u : ℝ => u*p - (y-u)) (p+1) x := by
        have := ((hasDerivAt_id' x).mul_const p).sub ((hasDerivAt_id' x).const_sub y)
        exact this.congr_deriv (by ring)
      exact (hasDerivAt_rsub_rpow y (p-1) x (Or.inr hq1)).mul hl)
    (fun x hx => by
      have : 0 < y - x := by linarith [hx.2]
      apply mul_pos (Real.rpow_pos_of_pos this _)
      nlinarith [hx.1])
    (fun x hx => by
      have hxz : 0 < x - z := by linarith [hx.1]
      have hyx : 0 < y - x := by linarith [hx.2]
      have e1 := rpow_split (p-1) hxz
      have e2 := rpow_split (p-1) hyx
      have hF := mul_pos (Real.rpow_pos_of_pos hxz (p-1-1)) (Real.rpow_pos_of_pos hyx (p-1-1))
      show 0 ≤ (((p-1)*(x-z)^(p-1-1)) * ((1-x)*p - (x-z)) + (x-z)^(p-1) * (-(p+1)))
          * ((y-x)^(p-1) * (x*p - (y-x)))
        - (x-z)^(p-1) * ((1-x)*p - (x-z))
          * ((-((p-1)*(y-x)^(p-1-1))) * (x*p - (y-x)) + (y-x)^(p-1) * (p+1))
      rw [e1, e2]
      set a := y - 1/2
      set u := x - 1/2
      set c := p/2 - a
      set d := p + 1
      have hxz' : x - z = a + u := by simp only [a, u, z]; ring
      have hyx' : y - x = a - u := by simp only [a, u]; ring
      have hal : (1-x)*p - (x-z) = c - d*u := by simp only [a, u, c, d, z]; ring
      have hbe : x*p - (y-x) = c + d*u := by simp only [a, u, c, d]; ring
      rw [hal, hbe, hxz', hyx']
      rw [hxz'] at hF; rw [hyx'] at hF
      have ha0 : 0 < a := by simp only [a]; linarith
      have hu0 : 0 ≤ u := by simp only [u]; linarith [hx.1]
      have hua : u ≤ a := by simp only [u, a]; linarith [hx.2]
      have hc1 : d*a ≤ c := by simp only [a, c, d]; nlinarith
      have hc2 : d*a ≤ (p-1)*c := by
        simp only [a, c, d]
        have : 4*y ≤ y*(p+2) := by nlinarith
        nlinarith
      have hdpos : 0 < d := by simp only [d]; linarith
      have hE0 : 0 ≤ a*c*((p-1)*c - d*a) := by
        apply mul_nonneg (mul_nonneg ha0.le (by nlinarith)) (by linarith)
      have hE1 : 0 ≤ a*(p-1)*(c^2 - d^2*a^2) := by
        apply mul_nonneg (mul_nonneg ha0.le (by linarith))
        have hda : 0 ≤ d*a := mul_nonneg hdpos.le ha0.le
        nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : 0 ≤ c + d*a)]
      have hE : 0 ≤ 2*a*(p-1)*(c^2 - d^2*u^2) - 2*c*d*(a^2 - u^2) := by
        have hsq : u^2 ≤ a^2 := by nlinarith
        have key : a^2 * (2*a*(p-1)*(c^2 - d^2*u^2) - 2*c*d*(a^2 - u^2))
            = 2*((a^2 - u^2) * (a*c*((p-1)*c - d*a)) + u^2 * (a*(p-1)*(c^2 - d^2*a^2))) := by
          ring
        have hR : 0 ≤ 2*((a^2 - u^2) * (a*c*((p-1)*c - d*a)) + u^2 * (a*(p-1)*(c^2 - d^2*a^2))) := by
          have := mul_nonneg (sub_nonneg.2 hsq) hE0
          have := mul_nonneg (sq_nonneg u) hE1
          linarith
        have ha2 : 0 < a^2 := by positivity
        by_contra hc; push Not at hc
        have := mul_neg_of_pos_of_neg ha2 hc
        linarith
      have key2 : ((p-1)*(a+u)^(p-1-1) * (c - d*u) + (a+u)^(p-1-1)*(a+u) * (-(p+1)))
          * ((a-u)^(p-1-1)*(a-u) * (c + d*u))
        - (a+u)^(p-1-1)*(a+u) * (c - d*u)
          * (-((p-1)*(a-u)^(p-1-1)) * (c + d*u) + (a-u)^(p-1-1)*(a-u) * (p+1))
        = ((a+u)^(p-1-1) * (a-u)^(p-1-1)) *
          (2*a*(p-1)*(c^2 - d^2*u^2) - 2*c*d*(a^2 - u^2)) := by
        simp only [d, c]; ring
      rw [key2]
      exact mul_nonneg hF.le hE)
  have hval := hmono ⟨le_refl _, ht.le⟩ ⟨ht.le, le_refl t⟩ ht.le
  simp only at hval
  have hyx : 0 < y - t := by linarith
  have hDt : 0 < (y-t)^(p-1) * (t*p - (y-t)) :=
    mul_pos (Real.rpow_pos_of_pos hyx _) (by nlinarith)
  have hD0 : 0 < (y-1/2)^(p-1) * (1/2*p - (y-1/2)) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by nlinarith)
  have h0 : (1/2-z)^(p-1) * ((1-1/2)*p - (1/2-z)) / ((y-1/2)^(p-1) * (1/2*p - (y-1/2))) = 1 := by
    rw [div_eq_one_iff_eq hD0.ne']
    simp only [z]; ring_nf
  rw [h0, le_div_iff₀ hDt, one_mul] at hval
  have htz : 0 < t - z := by simp only [z]; linarith
  rw [rpow_split p hyx, rpow_split p htz]
  nlinarith [hval]

/-- Monotonicity of the symmetric profile. -/
theorem Hyp.g_mono {p y m : ℝ} (H : Hyp p y m) {w : ℝ} (hw : w < y) :
    MonotoneOn (fun t => t*(y-t)^p + (1-t)*(t-(1-y))^p) (Icc (1/2) w) := by
  have hp1 : (1:ℝ) ≤ p := by linarith [H.hp]
  refine mono_Icc (f' := fun t => (y-t)^p + t*(-(p*(y-t)^(p-1))) +
      (-(t-(1-y))^p + (1-t)*(p*(t-(1-y))^(p-1)))) (fun x hx => ?_) ?_
  · have h1 := (hasDerivAt_id' x).mul (hasDerivAt_rsub_rpow y p x (Or.inr hp1))
    have h2 := ((hasDerivAt_id' x).const_sub 1).mul (hasDerivAt_sub_rpow (1-y) p x (Or.inr hp1))
    exact (h1.add h2).congr_deriv (by ring)
  · intro x hx
    exact H.g_deriv_nonneg hx.1 (by linarith [hx.2])

/-- Two-point mixing bound for exponents between 2 and 3. -/
theorem mix_le {p t : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t*(1-t)^p + (1-t)*t^p ≤ (1/2:ℝ)^p := by
  set q := p - 1 with hq
  have hq1 : 1 ≤ q := by linarith
  have hq2 : q ≤ 2 := by linarith
  set a := t; set b := 1 - t
  have ha : 0 ≤ a := ht0
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 1 := by simp only [a, b]; ring
  set S := a^2 + b^2
  have hS : 0 < S := by
    rcases eq_or_lt_of_le ha with h | h
    · simp only [S, ← h]; nlinarith
    · simp only [S]; positivity
  -- each power is bounded by the weighted mean
  have hpow (x : ℝ) (hx : 0 ≤ x) : x^q ≤ S^(q-1) * ((2-q)*x + (q-1)*(x^2/S)) := by
    have e : x^q = x^(2-q) * (S*(x^2/S))^(q-1) := by
      have e1 : S*(x^2/S) = x^2 := by field_simp
      rw [e1, ← Real.rpow_natCast_mul hx, ← Real.rpow_add' hx (by push_cast; linarith)]
      congr 1; push_cast; ring
    rw [e, Real.mul_rpow hS.le (div_nonneg (sq_nonneg x) hS.le)]
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2-q) (w₂ := q-1)
      (p₁ := x) (p₂ := x^2/S) (by linarith) (by linarith) hx
      (div_nonneg (sq_nonneg x) hS.le) (by ring)
    have hSq := Real.rpow_nonneg hS.le (q-1)
    nlinarith [mul_le_mul_of_nonneg_left this hSq]
  have hsum : a^q + b^q ≤ S^(q-1) := by
    have h1 := hpow a ha
    have h2 := hpow b hb
    have : (2-q)*a + (q-1)*(a^2/S) + ((2-q)*b + (q-1)*(b^2/S)) = 1 := by
      field_simp
      simp only [S]
      linear_combination (2-q)*(a^2+b^2)*hab
    calc a^q + b^q ≤ S^(q-1)*((2-q)*a + (q-1)*(a^2/S)) + S^(q-1)*((2-q)*b + (q-1)*(b^2/S)) :=
          add_le_add h1 h2
      _ = S^(q-1)*((2-q)*a + (q-1)*(a^2/S) + ((2-q)*b + (q-1)*(b^2/S))) := by ring
      _ = S^(q-1) := by rw [this, mul_one]
  -- bound the symmetric factor
  set v := 4*(a*b)
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by simp only [v]; nlinarith [sq_nonneg (a-b)]
  have hSv : S = (1/2)*(1 + (1-v)) := by
    simp only [S, v]; have : b = 1 - a := by linarith
    rw [this]; ring
  have hB := rpow_one_add_le_one_add_mul_self (s := 1-v) (by linarith)
    (p := q-1) (by linarith) (by linarith)
  have hSpow : S^(q-1) = (1/2:ℝ)^(q-1) * (1+(1-v))^(q-1) := by
    rw [hSv, Real.mul_rpow (by norm_num) (by linarith)]
  have hhalf : (1/2:ℝ)^p = (1/2)^(q-1) * (1/4) := by
    rw [hq, show p = (p-1-1) + 2 by ring, Real.rpow_add (by norm_num)]
    norm_num
    ring_nf
  have hap : a^p = a^q * a := by
    rw [hq, ← Real.rpow_add_one' ha (by linarith)]; ring_nf
  have hbp : b^p = b^q * b := by
    rw [hq, ← Real.rpow_add_one' hb (by linarith)]; ring_nf
  have hgoal : a*b^p + b*a^p = (a*b)*(a^q + b^q) := by rw [hap, hbp]; ring
  change a*b^p + b*a^p ≤ _
  rw [hgoal, hhalf]
  have hh2 := Real.rpow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (q-1)
  have hab0 : 0 ≤ a*b := mul_nonneg ha hb
  have step1 : (a*b)*(a^q+b^q) ≤ (a*b)*S^(q-1) := mul_le_mul_of_nonneg_left hsum hab0
  rw [hSpow] at step1
  have step2 : (a*b) * ((1/2)^(q-1) * (1+(1-v))^(q-1))
      ≤ (a*b) * ((1/2)^(q-1) * (1 + (q-1)*(1-v))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hh2) hab0
  have step3 : (a*b) * (1 + (q-1)*(1-v)) ≤ 1/4 := by
    have : (q-1)*(1-v) ≤ 1 - v := by nlinarith
    have : a*b = v/4 := by simp only [v]; ring
    rw [this]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left step3 hh2]

/-- Lower bound for the power of a number above one through the exponential. -/
theorem two_y_pow {p y : ℝ} (hp : 2 ≤ p) (hy : 1/2 < y) :
    4*y^2 + (4*y^2-2*y)*(p-2) ≤ (2*y)^p := by
  have h2y : 0 < 2*y := by linarith
  have e : (2*y)^p = (2*y)^((2:ℕ):ℝ) * (2*y)^(p-2) := by
    rw [← Real.rpow_add h2y]; norm_num
  rw [e, Real.rpow_natCast]
  have hK : 1 + (1 - (2*y)⁻¹)*(p-2) ≤ (2*y)^(p-2) := by
    rw [Real.rpow_def_of_pos h2y]
    have h1 := Real.one_sub_inv_le_log_of_pos h2y
    have h2 := Real.add_one_le_exp (Real.log (2*y) * (p-2))
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ p - 2 by linarith)]
  have e2 : (2*y)^2 * (1 + (1 - (2*y)⁻¹)*(p-2)) = 4*y^2 + (4*y^2-2*y)*(p-2) := by
    field_simp; ring
  rw [← e2]
  exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)

/-- The middle budget at the point one half, when the junction lies to its right. -/
theorem Hyp.Q12 {p y m : ℝ} (H : Hyp p y m) (hw : 1/2 ≤ wv p y m) :
    Bv p y m * (1/2 * (y-1/2)^p) ≤ Pn p m (1/2) := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1; have hy7 := H.y_gt
  have hzw := H.z_lt_w
  have hwpos := H.w_pos
  have hz : 0 < 1 - y := by linarith
  have hya : 0 < y - 1/2 := by linarith
  have hT : 0 < (1/2:ℝ)^p := by positivity
  have hT1 : (1/2:ℝ)^p = (1/2)^(p-1) * (1/2) := rpow_split p (by norm_num)
  -- step 1
  have step1 : Bv p y m * (y-1/2)^p ≤ (2*y-1)*(1/2)^p := by
    have hbase : wv p y m/(wv p y m-(1-y)) * (y-1/2) ≤ 1/2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hb0 : 0 ≤ wv p y m/(wv p y m-(1-y)) * (y-1/2) :=
      mul_nonneg (div_nonneg hwpos.le (by linarith)) hya.le
    have := Real.rpow_le_rpow hb0 hbase (show 0 ≤ p - 1 by linarith)
    rw [Real.mul_rpow (div_nonneg hwpos.le (by linarith)) hya.le] at this
    unfold Bv
    rw [rpow_split p hya, hT1]
    have hya' := hya.le
    nlinarith [mul_le_mul_of_nonneg_right this hya']
  -- step 2
  have step2 : 2*y*(1/2:ℝ)^p ≤ 3*m := by
    by_cases hy34 : y ≤ 3/4
    · have hwp := H.w_pow
      have hle : (1/2:ℝ)^(p-1) ≤ (wv p y m)^(p-1) :=
        Real.rpow_le_rpow (by norm_num) hw (by linarith)
      rw [hwp, le_div_iff₀ hz] at hle
      rw [hT1]
      have := Real.rpow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (p-1)
      nlinarith
    · push Not at hy34
      have hP := two_y_pow hp.le (by linarith : 1/2 < y)
      have hq : 3*y^2 - 13*y + 8 ≤ 0 := by nlinarith
      have key : (2-y)*(3*(1-y)*(4*y^2 + (4*y^2-2*y)*(p-2)) - 2*y*(2-y))
          = 2*y*(-(2*y-1)*(3*y^2-13*y+8)) := by
        linear_combination 3*(4*y^2-2*y)*H.hrel
      have hpos : 0 ≤ 2*y*(-(2*y-1)*(3*y^2-13*y+8)) := by
        apply mul_nonneg (by linarith)
        nlinarith
      have h1 : 2*y*(2-y) ≤ 3*(1-y)*(2*y)^p := by
        have : 0 ≤ 3*(1-y)*(4*y^2 + (4*y^2-2*y)*(p-2)) - 2*y*(2-y) := by
          by_contra hc; push Not at hc
          have := mul_neg_of_pos_of_neg (show 0 < 2 - y by linarith) hc
          linarith
        nlinarith
      have hyp : y^p = (1/2)^p * (2*y)^p := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
      have hC := H.hmC
      rw [hyp, div_le_iff₀ (by linarith)] at hC
      nlinarith [mul_le_mul_of_nonneg_left h1 hT.le]
  unfold Pn
  nlinarith

/-- A junction to the left of one half forces a small exponent. -/
theorem Hyp.p_le_three {p y m : ℝ} (H : Hyp p y m) (hw : wv p y m < 1/2) : p ≤ 3 := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1; have hy7 := H.y_gt
  have hz : 0 < 1 - y := by linarith
  by_contra hp3
  push Not at hp3
  have hlt : (wv p y m)^(p-1) < (1/2:ℝ)^(p-1) :=
    Real.rpow_lt_rpow H.w_pos.le hw (by linarith)
  rw [H.w_pow, div_lt_iff₀ hz] at hlt
  have hC := H.hmC
  rw [div_le_iff₀ (by linarith)] at hC
  have hT1 : (1/2:ℝ)^p = (1/2)^(p-1) * (1/2) := rpow_split p (by norm_num)
  have hyp : y^p = (1/2)^p * (2*y)^p := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
  have h3 : (2*y)^(3:ℝ) ≤ (2*y)^p :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hp3.le
  have e3 : (2*y)^(3:ℝ) = (2*y)^(3:ℕ) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [e3] at h3
  have hT := Real.rpow_pos_of_pos (show (0:ℝ) < 1/2 by norm_num) (p-1)
  rw [hyp, hT1] at hC
  have hy2 : (719/1000:ℝ)^2 < y^2 := by nlinarith
  have hy3 : (719/1000:ℝ)^3 < y^3 := by nlinarith
  have hcube : 4 - 2*y < (2*y)^3 := by
    rw [show (2*y)^3 = 8*y^3 by ring]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hT.le, mul_lt_mul_of_pos_left hcube hT]

theorem Hyp.phi_top {p y m : ℝ} (_H : Hyp p y m) {t : ℝ} (h : y ≤ t) :
    phi p y m t = Av p y m*(t-y)^p := by
  unfold phi; rw [if_pos h]

theorem Hyp.phi_mid {p y m : ℝ} (_H : Hyp p y m) {t : ℝ} (h : t < y) (h2 : 1 - wv p y m ≤ t) :
    phi p y m t = Bv p y m*(y-t)^p := by
  unfold phi; rw [if_neg (not_le.2 h), if_pos h2]

theorem Hyp.phi_low {p y m : ℝ} (H : Hyp p y m) {t : ℝ} (h : t < 1 - wv p y m) :
    phi p y m t = (1-t)^p - m := by
  have := H.z_lt_w
  unfold phi; rw [if_neg (by linarith), if_neg (not_le.2 h)]

theorem Hyp.phi_compl {p y m : ℝ} (H : Hyp p y m) {t : ℝ} (h : wv p y m ≤ t) :
    phi p y m (1-t) = t^p - m := by
  rcases eq_or_lt_of_le h with he | hl
  · have hzw := H.z_lt_w
    rw [H.phi_mid (by linarith) (by linarith), ← he,
      show y - (1 - wv p y m) = wv p y m - (1-y) by ring, H.junction2]
  · rw [H.phi_low (by linarith)]; ring_nf

/-- Budget on the right half. -/
theorem Hyp.budget_half {p y m : ℝ} (H : Hyp p y m) {t : ℝ} (ht1 : 1/2 ≤ t) (ht2 : t ≤ 1) :
    t * phi p y m t + (1-t) * phi p y m (1-t) ≤ m := by
  have hp := H.hp; have hy0 := H.hy0; have hy1 := H.hy1; have hy7 := H.y_gt
  have hzw := H.z_lt_w; have hwy := H.w_lt_y
  have hmH := H.hmH
  by_cases hty : y ≤ t
  · rw [H.phi_top hty, H.phi_compl (by linarith)]
    have := H.region_I ⟨hty, ht2⟩
    unfold Pn at this
    nlinarith
  push Not at hty
  by_cases hw : 1/2 ≤ wv p y m
  · have hQ := H.Q12 hw
    have ht' : phi p y m t = Bv p y m*(y-t)^p := H.phi_mid hty (by linarith)
    by_cases htw : wv p y m ≤ t
    · rw [ht', H.phi_compl htw]
      have := H.region_II (a := 1/2) le_rfl ht1 hty hQ
      unfold Pn at this
      nlinarith
    · push Not at htw
      rw [ht', H.phi_mid (t := 1-t) (by linarith) (by linarith)]
      have hg := H.g_mono hwy ⟨ht1, htw.le⟩ ⟨hw, le_refl _⟩ htw.le
      simp only at hg
      have hII := H.region_II (a := 1/2) le_rfl hw hwy hQ
      unfold Pn at hII
      have hj := H.junction2
      have hB := H.one_le_B
      rw [show y - (1-t) = t - (1-y) by ring]
      have := mul_le_mul_of_nonneg_left hg (show 0 ≤ Bv p y m by linarith)
      nlinarith
  · push Not at hw
    have hp3 := H.p_le_three hw
    have hc : phi p y m (1-t) = t^p - m := H.phi_compl (by linarith)
    rw [hc]
    by_cases hts : 1 - wv p y m ≤ t
    · rw [H.phi_mid hty hts]
      have hmix := mix_le (t := wv p y m) hp.le hp3 H.w_pos.le (by linarith)
      have hj := H.junction2
      have hB : Bv p y m * ((1 - wv p y m) * (y - (1 - wv p y m))^p) ≤ Pn p m (1 - wv p y m) := by
        rw [show y - (1 - wv p y m) = wv p y m - (1-y) by ring]
        unfold Pn
        rw [show (1:ℝ) - (1 - wv p y m) = wv p y m by ring]
        nlinarith
      have := H.region_II (a := 1 - wv p y m) (by linarith) hts hty hB
      unfold Pn at this
      nlinarith
    · push Not at hts
      rw [H.phi_low hts]
      have hmix := mix_le (t := t) hp.le hp3 (by linarith) ht2
      nlinarith

theorem Hyp.budget {p y m : ℝ} (H : Hyp p y m) :
    ∀ t ∈ Icc (0:ℝ) 1, 2*(t * phi p y m t + (1-t) * phi p y m (1-t)) ≤ 2*m := by
  intro t ht
  by_cases h : 1/2 ≤ t
  · linarith [H.budget_half h ht.2]
  · push Not at h
    have := H.budget_half (t := 1-t) (by linarith) (by linarith [ht.1])
    rw [show (1:ℝ) - (1-t) = t by ring] at this
    linarith

noncomputable def ystar (p : ℝ) : ℝ := ((3*p+1) - √(p^2+6*p+1))/(2*p)
noncomputable def mstar (p : ℝ) : ℝ :=
  max ((1-ystar p)*(ystar p)^p/(2-ystar p)) ((1/2:ℝ)^p/2)

theorem hyp_star {p : ℝ} (hp : 2 < p) : Hyp p (ystar p) (mstar p) := by
  have hs0 : 0 ≤ p^2+6*p+1 := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (p^2+6*p+1)
  have hY : ystar p * (2*p) = 3*p+1-√(p^2+6*p+1) := by
    unfold ystar; rw [div_mul_cancel₀ _ (by positivity)]
  set s := √(p^2+6*p+1)
  set y := ystar p
  have hy0 : 0 < y := by
    have : s < 3*p+1 := by nlinarith
    nlinarith
  have hy1 : y < 1 := by
    have : p + 1 < s := by nlinarith
    nlinarith
  have hrel : p*(1-y)*(2-y) = y := by
    have h4 : (p*(1-y)*(2-y) - y)*(4*p) = 0 := by
      linear_combination (2*p*y + (3*p+1-s) - 6*p - 2) * hY + hs
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · linarith
  have hC : (1-y)*y^p/(2-y) < (1-y)*y^(p-1) := by
    rw [div_lt_iff₀ (by linarith), rpow_split p hy0]
    have := Real.rpow_pos_of_pos hy0 (p-1)
    have : 0 < (1-y)*y^(p-1) := mul_pos (by linarith) this
    nlinarith
  have hH : (1/2:ℝ)^p/2 < (1-y)*y^(p-1) := by
    obtain ⟨_, hy7, _⟩ := crit_facts hp hy0 hy1 hrel
    have hB := one_add_mul_self_le_rpow_one_add (s := 2*y-1) (by linarith)
      (p := p-1) (by linarith)
    rw [show 1 + (2*y-1) = 2*y by ring] at hB
    have hyq : y^(p-1) = (1/2)^(p-1) * (2*y)^(p-1) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
    have hT1 : (1/2:ℝ)^p = (1/2)^(p-1) * (1/2) := rpow_split p (by norm_num)
    have hT := Real.rpow_pos_of_pos (show (0:ℝ) < 1/2 by norm_num) (p-1)
    have key : (2-y)*((1-y)*(1+(p-1)*(2*y-1)) - 1/4)
        = -(8*y^3 - 40*y^2 + 43*y - 14)/4 + (2*y-1)*(p*(1-y)*(2-y) - y) := by ring
    have hpoly : 0 < -(8*y^3 - 40*y^2 + 43*y - 14)/4 := by nlinarith
    rw [hrel, sub_self, mul_zero, add_zero] at key
    have h1 : 1/4 < (1-y)*(1+(p-1)*(2*y-1)) := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 - y by linarith) (by linarith : (1-y)*(1+(p-1)*(2*y-1)) - 1/4 ≤ 0)
      linarith
    rw [hyq, hT1]
    have h2 : (1-y)*(1+(p-1)*(2*y-1)) ≤ (1-y)*(2*y)^(p-1) :=
      mul_le_mul_of_nonneg_left hB (by linarith)
    nlinarith [mul_lt_mul_of_pos_left (h1.trans_le h2) hT]
  exact ⟨hp, hy0, hy1, hrel, le_max_left _ _, le_max_right _ _, max_lt hC hH⟩

theorem ystar_mem {p : ℝ} (hp : 2 < p) : ystar p ∈ Icc (1/2:ℝ) 1 := by
  have H := hyp_star hp
  exact ⟨by linarith [H.y_gt], H.hy1.le⟩

end MO385193

open OMA.S_mo_385193 RearrangementEstimate MO385193 in
theorem OMA.solution : type_of% @OMA.S_mo_385193.main := by
  intro p hp
  have hh : (1/2 : ℝ) ∈ Set.Icc (1/2 : ℝ) 1 := by norm_num
  have hq : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  by_cases hlow : p ≤ 2
  · exact ⟨_, hh, _, hq, half_attains_spread p (by linarith) hlow centered_second⟩
  push Not at hlow
  have H := hyp_star hlow
  obtain ⟨x, hx, q, hq', ha, hmax⟩ := exists_threeCurve_maximizer p (by linarith)
  refine ⟨x, hx, q, hq', ha, fun w hw => ?_⟩
  refine (spread_dual_bound w hw p (2 * mstar p) (phi p (ystar p) (mstar p))
    H.major H.budget).trans ?_
  have h1 := hmax _ (ystar_mem hlow)
  have h2 := hmax _ hh
  unfold threeCurveMaximum at h1 h2
  have hC : 2 * ((1 - ystar p) * ystar p ^ p / (2 - ystar p)) ≤ spread p (threeLevels x q) := by
    rw [show 2 * ((1 - ystar p) * ystar p ^ p / (2 - ystar p))
      = 2 * ((1 - ystar p) / (2 - ystar p)) * ystar p ^ p by ring]
    exact (le_max_of_le_left (le_max_right _ _)).trans h1
  have hH : 2 * ((1/2:ℝ)^p/2) ≤ spread p (threeLevels x q) := by
    rw [show 2 * ((1/2:ℝ)^p/2) = (1 - 1/2) * (1/2)^p + 1/2 * (1 - 1/2)^p by
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]; ring]
    exact (le_max_right _ _).trans h2
  unfold mstar
  rcases le_total ((1 - ystar p) * ystar p ^ p / (2 - ystar p)) ((1/2:ℝ)^p/2) with h | h
  · rw [max_eq_right h]; exact hH
  · rw [max_eq_left h]; exact hC
