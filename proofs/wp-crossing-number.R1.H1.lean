import OMAReductions.R_wp_crossing_number_R1

/-!
Proves the double-counting identity H1: for a finite planar point set `A` with no three points
collinear, `2 * rectCross A + Σ_{p,q} #(left of pq) * #(right of pq) = 6 * C(|A|, 4)`.

Method: the double sum counts ordered quadruples `(p, q, r, s)` with `r` left and `s` right of the
directed line `pq`; such quadruples have four distinct entries, so the count splits over 4-subsets.
For one 4-subset, the four orientation signs (linked by the Plücker relation) decide everything:
a point lies in the triangle of the other three exactly when its three edge orientations agree with
the triangle's (shown with a half-plane argument and explicit barycentric weights). A convex 4-set
contributes 4 quadruples and a non-convex one contributes 6, which is checked over all sign cases.
-/

namespace OMA.CrossH1

open OMA.S_wp_crossing_number

lemma side_cyc (p q r : P) : side p q r = side q r p := by unfold side; ring
lemma side_swap (p q r : P) : side q p r = - side p q r := by unfold side; ring
@[simp] lemma side_self1 (p r : P) : side p p r = 0 := by unfold side; ring
@[simp] lemma side_self2 (p q : P) : side p q p = 0 := by unfold side; ring
@[simp] lemma side_self3 (p q : P) : side p q q = 0 := by unfold side; ring

lemma plucker (a b c d : P) :
    side b c d - side a c d + side a b d - side a b c = 0 := by unfold side; ring

lemma collinear_of_side (x y z : P) (hxy : x ≠ y) (h : side x y z = 0) :
    Collinear ℝ ({x, y, z} : Set P) := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  refine ⟨y - x, ?_⟩
  have hne : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
    by_contra hc
    push Not at hc
    apply hxy
    ext i
    fin_cases i
    · exact hc.1.symm
    · exact hc.2.symm
  unfold side at h
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by ext i; simp⟩
  · rcases hne with h0 | h1
    · refine ⟨(p 0 - x 0) / (y 0 - x 0), ?_⟩
      have h0' : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr h0
      ext i
      fin_cases i
      · simp; field_simp; ring
      · simp; field_simp; linarith
    · refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
      have h1' : y 1 - x 1 ≠ 0 := sub_ne_zero.mpr h1
      ext i
      fin_cases i
      · simp; field_simp; linarith
      · simp; field_simp; ring

lemma side_ne_zero {A : Finset P} (hA : GeneralPosition A) {x y z : P}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    side x y z ≠ 0 := by
  intro h
  apply hA {x, y, z} (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
  · rw [Finset.card_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  · simpa using collinear_of_side x y z hxy h

lemma convex_half (y z : P) (c : ℝ) : Convex ℝ {u : P | 0 ≤ c * side y z u} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  have : side y z (a • u + b • v) = a * side y z u + b * side y z v := by
    unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    ring
  rw [this]
  nlinarith [mul_nonneg ha hu, mul_nonneg hb hv]

lemma half_of_hull (x y z w : P) (hx : x ∈ convexHull ℝ ({y, z, w} : Set P)) :
    0 ≤ side y z w * side y z x := by
  have hsub : ({y, z, w} : Set P) ⊆ {u : P | 0 ≤ side y z w * side y z u} := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · simp
    · simp
    · simp only [Set.mem_ofPred_eq]; exact mul_self_nonneg _
  exact convexHull_min hsub (convex_half y z _) hx

lemma mem_hull_iff (x y z w : P) (hD : side y z w ≠ 0) (h1 : side y z x ≠ 0)
    (h2 : side z w x ≠ 0) (h3 : side w y x ≠ 0) :
    x ∈ convexHull ℝ ({y, z, w} : Set P) ↔
      (0 < side y z w ∧ 0 < side y z x ∧ 0 < side z w x ∧ 0 < side w y x) ∨
      (side y z w < 0 ∧ side y z x < 0 ∧ side z w x < 0 ∧ side w y x < 0) := by
  constructor
  · intro hx
    have e1 := half_of_hull x y z w hx
    have e2 := half_of_hull x z w y (by
      have : ({z, w, y} : Set P) = {y, z, w} := by ext; simp; tauto
      rw [this]; exact hx)
    have e3 := half_of_hull x w y z (by
      have : ({w, y, z} : Set P) = {y, z, w} := by ext; simp; tauto
      rw [this]; exact hx)
    rw [← side_cyc] at e2
    rw [← side_cyc, ← side_cyc] at e3
    rcases lt_or_gt_of_ne hD with hd | hd
    · right
      refine ⟨hd, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne h1 with h | h
        · exact h
        · nlinarith
      · rcases lt_or_gt_of_ne h2 with h | h
        · exact h
        · nlinarith
      · rcases lt_or_gt_of_ne h3 with h | h
        · exact h
        · nlinarith
    · left
      refine ⟨hd, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne h1 with h | h
        · nlinarith
        · exact h
      · rcases lt_or_gt_of_ne h2 with h | h
        · nlinarith
        · exact h
      · rcases lt_or_gt_of_ne h3 with h | h
        · nlinarith
        · exact h
  · intro h
    set D := side y z w with hDdef
    have hsum : side z w x + side w y x + side y z x = D := by
      rw [hDdef]; unfold side; ring
    have hα : 0 ≤ side z w x / D := by
      rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact (div_pos c a).le
      · exact (div_pos_of_neg_of_neg c a).le
    have hβ : 0 ≤ side w y x / D := by
      rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact (div_pos d a).le
      · exact (div_pos_of_neg_of_neg d a).le
    have hγ : 0 ≤ side y z x / D := by
      rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact (div_pos b a).le
      · exact (div_pos_of_neg_of_neg b a).le
    have hx : x = (side z w x / D) • y + (side w y x / D) • z + (side y z x / D) • w := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      rw [hDdef]
      fin_cases i <;> (simp; unfold side; ring)
    have key := (convex_convexHull ℝ ({y, z, w} : Set P)).sum_mem (t := Finset.univ)
      (w := ![side z w x / D, side w y x / D, side y z x / D]) (z := ![y, z, w])
      (by intro i _; fin_cases i <;> simpa)
      (by simp [Fin.sum_univ_three]; field_simp; linarith)
      (by intro i _; fin_cases i <;> (apply subset_convexHull; simp))
    rw [hx]
    simpa [Fin.sum_univ_three] using key


lemma perm5 (x y z : P) : side x z y = - side x y z ∧ side y x z = - side x y z ∧
    side y z x = side x y z ∧ side z x y = side x y z ∧ side z y x = - side x y z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold side; ring)

/-- The indicator that `r` is strictly left and `s` strictly right of the directed line `p q`. -/
noncomputable def G (p q r s : P) : ℕ := if 0 < side p q r ∧ side p q s < 0 then 1 else 0

lemma sum4 {a b c d : P} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (f : P → ℕ) :
    ∑ x ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P), f x = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  ring

open Classical in
lemma conv4 {a b c d : P} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    (∀ x ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P),
        x ∉ convexHull ℝ ((({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase x : Finset OMA.S_wp_crossing_number.P) : Set P)) ↔
      (a ∉ convexHull ℝ ({b, c, d} : Set P) ∧ b ∉ convexHull ℝ ({a, c, d} : Set P) ∧
        c ∉ convexHull ℝ ({a, b, d} : Set P) ∧ d ∉ convexHull ℝ ({a, b, c} : Set P)) := by
  have e1 : ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase a = {b, c, d} :=
    Finset.erase_insert (by simp [hab, hac, had])
  have e2 : ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase b = {a, c, d} := by
    rw [Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbc, hbd])]
  have e3 : ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase c = {a, b, d} := by
    rw [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc,
      Finset.erase_insert (by simp [hcd])]
  have e4 : ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase d = {a, b, c} := by
    rw [Finset.erase_insert_of_ne had, Finset.erase_insert_of_ne hbd,
      Finset.erase_insert_of_ne hcd, Finset.erase_singleton]
    rfl
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e1, e2, e3, e4,
    Finset.coe_insert, Finset.coe_singleton]

open Classical in
lemma four_points (a b c d : P) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h1 : side a b c ≠ 0) (h2 : side a b d ≠ 0)
    (h3 : side a c d ≠ 0) (h4 : side b c d ≠ 0) :
    2 * (if (∀ x ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P),
        x ∉ convexHull ℝ ((({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase x : Finset OMA.S_wp_crossing_number.P) : Set P)) then 1 else 0)
      + ∑ p ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P), ∑ q ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P),
          ∑ r ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P), ∑ s ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P), G p q r s = 6 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := perm5 a b c
  obtain ⟨f1, f2, f3, f4, f5⟩ := perm5 a b d
  obtain ⟨g1, g2, g3, g4, g5⟩ := perm5 a c d
  obtain ⟨k1, k2, k3, k4, k5⟩ := perm5 b c d
  have pl := plucker a b c d
  have HA := mem_hull_iff a b c d (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h4) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h1) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h3) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h2)
  have HB := mem_hull_iff b a c d (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h3) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h1) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h4) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h2)
  have HC := mem_hull_iff c a b d (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h2) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h1) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h4) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h3)
  have HD := mem_hull_iff d a b c (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h1) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h2) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h4) (by simpa [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] using h3)
  simp only [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5] at HA HB HC HD
  simp only [conv4 hab hac had hbc hbd hcd, HA, HB, HC, HD, sum4 hab hac had hbc hbd hcd]
  simp only [G, side_self1, side_self2, side_self3, lt_self_iff_false, false_and, and_false,
    if_false, add_zero, zero_add, e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, k1, k2, k3, k4, k5]
  generalize side a b c = o1 at *
  generalize side a b d = o2 at *
  generalize side a c d = o3 at *
  generalize side b c d = o4 at *
  rcases lt_or_gt_of_ne h1 with s1 | s1 <;> rcases lt_or_gt_of_ne h2 with s2 | s2 <;>
    rcases lt_or_gt_of_ne h3 with s3 | s3 <;> rcases lt_or_gt_of_ne h4 with s4 | s4 <;>
    simp [s1, s2, s3, s4, lt_asymm s1, lt_asymm s2, lt_asymm s3, lt_asymm s4] <;> linarith


/-- Quadruples from a finite set. -/
noncomputable def Q (S : Finset OMA.S_wp_crossing_number.P) : Finset (P × P × P × P) := S ×ˢ S ×ˢ S ×ˢ S

/-- `G` on a quadruple. -/
noncomputable def F (x : P × P × P × P) : ℕ := G x.1 x.2.1 x.2.2.1 x.2.2.2

lemma nested (S : Finset OMA.S_wp_crossing_number.P) :
    ∑ p ∈ S, ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, G p q r s = ∑ x ∈ Q S, F x := by
  simp [Q, F, Finset.sum_product]

lemma distinct_of_F {x : P × P × P × P} (h : F x ≠ 0) :
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2 ∧
      x.2.2.1 ≠ x.2.2.2 := by
  obtain ⟨p, q, r, s⟩ := x
  simp only [F, G, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  obtain ⟨hr, hs⟩ := h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> (try simp at hr hs) <;> linarith

open Classical in
lemma regroup (A : Finset OMA.S_wp_crossing_number.P) :
    ∑ x ∈ Q A, F x = ∑ T ∈ A.powersetCard 4, ∑ x ∈ Q T, F x := by
  have step : ∀ x ∈ Q A, F x = ∑ T ∈ A.powersetCard 4, if x ∈ Q T then F x else 0 := by
    intro x hx
    by_cases h0 : F x = 0
    · simp [h0]
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct_of_F h0
    obtain ⟨p, q, r, s⟩ := x
    simp only at d1 d2 d3 d4 d5 d6
    simp only [Q, Finset.mem_product] at hx
    set K : Finset P := {p, q, r, s} with hKdef
    have hKc : K.card = 4 := by
      rw [hKdef, Finset.card_insert_of_notMem (by simp [d1, d2, d3]),
        Finset.card_insert_of_notMem (by simp [d4, d5]), Finset.card_pair d6]
    have hK : K ∈ A.powersetCard 4 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hKc⟩
      intro t ht
      simp only [hKdef, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> tauto
    rw [Finset.sum_eq_single_of_mem K hK]
    · rw [if_pos]
      simp [Q, hKdef]
    · intro T hT hTK
      rw [if_neg]
      intro hxT
      apply hTK
      simp only [Q, Finset.mem_product] at hxT
      rw [Finset.mem_powersetCard] at hT
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [hKdef, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> tauto
      · omega
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Q, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h; exact ⟨⟨hT.1 h.1, hT.1 h.2.1, hT.1 h.2.2.1, hT.1 h.2.2.2⟩, h⟩

lemma pairs (A : Finset OMA.S_wp_crossing_number.P) :
    (∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card * (A.filter (fun r => side p q r < 0)).card)
      = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, G p q r s := by
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [ite_zero_mul_ite_zero, one_mul]
  rfl

end OMA.CrossH1

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H1 := by
  intro A hA
  rw [OMA.CrossH1.pairs, OMA.CrossH1.nested, OMA.CrossH1.regroup, OMA.S_wp_crossing_number.rectCross,
    Finset.card_filter, ← Finset.card_powersetCard, Finset.card_eq_sum_ones, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hTA, hTc⟩ := hT
  obtain ⟨a, t, hat, rfl, htc⟩ := Finset.card_eq_succ.mp hTc
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp htc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
  obtain ⟨hab, hac, had⟩ := hat
  have ha : a ∈ A := hTA (by simp)
  have hb : b ∈ A := hTA (by simp)
  have hc : c ∈ A := hTA (by simp)
  have hd : d ∈ A := hTA (by simp)
  have key := OMA.CrossH1.four_points a b c d hab hac had hbc hbd hcd
    (OMA.CrossH1.side_ne_zero hA ha hb hc hab hac hbc)
    (OMA.CrossH1.side_ne_zero hA ha hb hd hab had hbd)
    (OMA.CrossH1.side_ne_zero hA ha hc hd hac had hcd)
    (OMA.CrossH1.side_ne_zero hA hb hc hd hbc hbd hcd)
  rw [OMA.CrossH1.nested] at key
  by_cases hconv : ∀ x ∈ ({a, b, c, d} : Finset OMA.S_wp_crossing_number.P),
      x ∉ convexHull ℝ ((({a, b, c, d} : Finset OMA.S_wp_crossing_number.P).erase x : Finset OMA.S_wp_crossing_number.P) : Set OMA.S_wp_crossing_number.P)
  · rw [if_pos hconv] at key ⊢; omega
  · rw [if_neg hconv] at key ⊢; omega
