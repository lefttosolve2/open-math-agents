import OMAReductions.R_mo_458525_R1

open OMA.S_mo_458525

namespace OMA_mo_458525_H3

/-! ### Part 1: 2D Orientation, Open Triangles, and Barycenter Geometry -/

noncomputable def ptOfInt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

@[simp] lemma ptOfInt_zero (p : ℤ × ℤ) : ptOfInt p 0 = (p.1 : ℝ) := rfl
@[simp] lemma ptOfInt_one (p : ℤ × ℤ) : ptOfInt p 1 = (p.2 : ℝ) := rfl

lemma ptOfInt_inj {p q : ℤ × ℤ} (h : ptOfInt p = ptOfInt q) : p = q := by
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (fun x => x 0) h
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun x => x 1) h
  exact Prod.ext (Int.cast_inj.mp h0) (Int.cast_inj.mp h1)

def orient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def orientInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma orient_ptOfInt (a b c : ℤ × ℤ) :
    orient (ptOfInt a) (ptOfInt b) (ptOfInt c) = (orientInt a b c : ℝ) := by
  unfold orient orientInt
  simp [ptOfInt]

lemma orient_self_left (a b : EuclideanSpace ℝ (Fin 2)) : orient a b a = 0 := by
  unfold orient; ring

lemma orient_self_right (a b : EuclideanSpace ℝ (Fin 2)) : orient a b b = 0 := by
  unfold orient; ring

lemma orient_swap_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient b a c = - orient a b c := by
  unfold orient; ring

lemma orient_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient b c a = orient a b c := by
  unfold orient; ring

lemma orient_cyclic2 (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient c a b = orient a b c := by
  unfold orient; ring

lemma orient_affine_comb (a b p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • p + t • q) = s * orient a b p + t * orient a b q := by
  unfold orient
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : s * p 0 + t * q 0 - a 0 = s * (p 0 - a 0) + t * (q 0 - a 0) := by
    linear_combination a 0 * hst
  have h2 : s * p 1 + t * q 1 - a 1 = s * (p 1 - a 1) + t * (q 1 - a 1) := by
    linear_combination a 1 * hst
  rw [h1, h2]; ring

lemma orient_openSegment_pos {a b p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ p q) (hp : 0 ≤ orient a b p) (hq : 0 ≤ orient a b q)
    (hstrict : 0 < orient a b p ∨ 0 < orient a b q) :
    0 < orient a b x := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_affine_comb a b p q s t hst]
  rcases hstrict with hp' | hq'
  · linarith [mul_pos hs hp', mul_nonneg (le_of_lt ht) hq]
  · linarith [mul_nonneg (le_of_lt hs) hp, mul_pos ht hq']

lemma orient_openSegment_nonpos {a b p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ p q) (hp : orient a b p ≤ 0) (hq : orient a b q ≤ 0) :
    orient a b x ≤ 0 := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_affine_comb a b p q s t hst]
  nlinarith

lemma orient_openSegment_nonneg {a b p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ p q) (hp : 0 ≤ orient a b p) (hq : 0 ≤ orient a b q) :
    0 ≤ orient a b x := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_affine_comb a b p q s t hst]
  nlinarith

lemma orient_openSegment_zero {p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openSegment ℝ p q) : orient p q x = 0 := by
  rcases hx with ⟨s, t, _, _, hst, rfl⟩
  rw [orient_affine_comb p q p q s t hst, orient_self_left, orient_self_right]
  ring

def inOpenTri (a b c : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x}

lemma inOpenTri_cyclic {a b c x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ inOpenTri a b c) : x ∈ inOpenTri b c a :=
  ⟨hx.2.1, hx.2.2, hx.1⟩

noncomputable def barycenter (a b c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • (a + b + c)

lemma orient_barycenter_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a b (barycenter a b c) = (1 / 3 : ℝ) * orient a b c := by
  unfold orient barycenter
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma orient_barycenter_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient b c (barycenter a b c) = (1 / 3 : ℝ) * orient a b c := by
  unfold orient barycenter
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma orient_barycenter_ca (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient c a (barycenter a b c) = (1 / 3 : ℝ) * orient a b c := by
  unfold orient barycenter
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma barycenter_mem_inOpenTri {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < orient a b c) :
    barycenter a b c ∈ inOpenTri a b c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orient_barycenter_ab]; linarith
  · rw [orient_barycenter_bc]; linarith
  · rw [orient_barycenter_ca]; linarith

lemma openSegment_barycenter_sub_inOpenTri {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < orient a b c) :
    openSegment ℝ a (barycenter a b c) ⊆ inOpenTri a b c := by
  intro x hx
  have hm := barycenter_mem_inOpenTri h
  refine ⟨?_, ?_, ?_⟩
  · exact orient_openSegment_pos hx (by rw [orient_self_left]) (le_of_lt hm.1) (Or.inr hm.1)
  · exact orient_openSegment_pos hx (by rw [orient_cyclic]; exact le_of_lt h) (le_of_lt hm.2.1) (Or.inr hm.2.1)
  · exact orient_openSegment_pos hx (by rw [orient_self_right]) (le_of_lt hm.2.2) (Or.inr hm.2.2)

lemma orient_subtri_identity (a b c x : EuclideanSpace ℝ (Fin 2)) :
    orient a b x + orient b c x + orient c a x = orient a b c := by
  unfold orient; ring

lemma orient_bary_sub (a b c x : EuclideanSpace ℝ (Fin 2)) :
    orient b (barycenter a b c) x = (1 / 3 : ℝ) * (orient b c x - orient a b x) := by
  unfold orient barycenter
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma orient_bary_sub2 (a b c x : EuclideanSpace ℝ (Fin 2)) :
    orient (barycenter a b c) a x = (1 / 3 : ℝ) * (orient c a x - orient a b x) := by
  unfold orient barycenter
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma subtri_ab_subset {a b c : EuclideanSpace ℝ (Fin 2)} :
    inOpenTri a b (barycenter a b c) ⊆ inOpenTri a b c := by
  intro x ⟨h1, h2, h3⟩
  rw [orient_bary_sub] at h2
  rw [orient_bary_sub2] at h3
  exact ⟨h1, by linarith, by linarith⟩

lemma subtri_disj_ab_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (inOpenTri a b (barycenter a b c)) (inOpenTri b c (barycenter a b c)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 : 0 < orient b (barycenter a b c) x := hx1.2.1
  have h2 : 0 < orient (barycenter a b c) b x := hx2.2.2
  rw [orient_swap_ab] at h2
  linarith

lemma openSegment_bary_disj_ab_b (a b c : EuclideanSpace ℝ (Fin 2)) (h : 0 < orient a b c) :
    Disjoint (openSegment ℝ a (barycenter a b c)) (openSegment ℝ b (barycenter a b c)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h0 : orient a (barycenter a b c) x = 0 := orient_openSegment_zero hx1
  have hneg : orient a (barycenter a b c) b < 0 := by
    have hswap : orient a (barycenter a b c) b = - orient a b (barycenter a b c) := by
      unfold orient; ring
    rw [hswap, orient_barycenter_ab]; linarith
  have hm : orient a (barycenter a b c) (barycenter a b c) = 0 := orient_self_right _ _
  rcases hx2 with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient_affine_comb _ _ _ _ s t hst, hm] at h0
  nlinarith

lemma openSegment_bary_disj_subtri_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (openSegment ℝ a (barycenter a b c)) (inOpenTri a b (barycenter a b c)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h0 : orient a (barycenter a b c) x = 0 := orient_openSegment_zero hx1
  have h1 : 0 < orient (barycenter a b c) a x := hx2.2.2
  rw [orient_swap_ab] at h1
  linarith

lemma openSegment_bary_disj_subtri_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (openSegment ℝ a (barycenter a b c)) (inOpenTri b c (barycenter a b c)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  -- On openSegment a m: orient b m x = (1/3) * (orient b c x - orient a b x)
  -- Actually simpler: orient c m a = orient m a c? Better: orient a m c > 0?
  -- On openSegment a m, orient b c a > 0, orient b c m > 0. What separates openSegment a m from bcm?
  -- Line b m! orient b m a = orient m a b = orient a b m > 0, while inOpenTri b c m has orient m b x > 0 -> orient b m x < 0!
  have hbm_x : orient b (barycenter a b c) x < 0 := by
    have h1 := hx2.2.2
    rw [orient_swap_ab] at h1; linarith
  have hbm_a : 0 < orient b (barycenter a b c) a := by
    have heq : orient b (barycenter a b c) a = orient a b (barycenter a b c) := by
      unfold orient; ring
    rw [heq, orient_barycenter_ab]
    have hpos : 0 < orient a b c := by
      have := orient_subtri_identity a b c x
      have hx_in : x ∈ inOpenTri a b c := by
        have hsub : inOpenTri b c (barycenter a b c) ⊆ inOpenTri b c a := by
          have hb_eq : barycenter b c a = barycenter a b c := by
            unfold barycenter; congr 1; abel
          rw [← hb_eq]; exact subtri_ab_subset
        exact inOpenTri_cyclic (inOpenTri_cyclic (hsub hx2))
      linarith [hx_in.1, hx_in.2.1, hx_in.2.2]
    linarith
  have hbm_m : orient b (barycenter a b c) (barycenter a b c) = 0 := orient_self_right _ _
  have hpos_x : 0 < orient b (barycenter a b c) x :=
    orient_openSegment_pos hx1 (le_of_lt hbm_a) (by rw [hbm_m]) (Or.inl hbm_a)
  linarith

/-! ### Part 2: Integer-Coordinate Straight-Line Checker for Base Triangulations -/

def dotInt (o p q : ℤ × ℤ) : ℤ :=
  (p.1 - o.1) * (q.1 - o.1) + (p.2 - o.2) * (q.2 - o.2)

def ptNotOnOpenSegInt (a b v : ℤ × ℤ) : Bool :=
  decide (orientInt a b v ≠ 0 ∨ dotInt v a b ≥ 0)

lemma ptNotOnOpenSegInt_sound {a b v : ℤ × ℤ} (hab : a ≠ b) (h : ptNotOnOpenSegInt a b v = true) :
    ptOfInt v ∉ openSegment ℝ (ptOfInt a) (ptOfInt b) := by
  intro hx
  simp only [ptNotOnOpenSegInt, decide_eq_true_eq] at h
  have hor : orient (ptOfInt a) (ptOfInt b) (ptOfInt v) = 0 := orient_openSegment_zero hx
  rw [orient_ptOfInt] at hor
  have horZ : orientInt a b v = 0 := Int.cast_eq_zero.mp hor
  rcases h with hne | hdot
  · exact hne horZ
  · rcases hx with ⟨s, t, hs, ht, hst, hcomb⟩
    have h0 : s * (a.1 : ℝ) + t * (b.1 : ℝ) = (v.1 : ℝ) := by
      have := congrArg (fun p => p 0) hcomb
      simpa [ptOfInt] using this
    have h1 : s * (a.2 : ℝ) + t * (b.2 : ℝ) = (v.2 : ℝ) := by
      have := congrArg (fun p => p 1) hcomb
      simpa [ptOfInt] using this
    have hd0 : s * ((a.1 : ℝ) - (v.1 : ℝ)) + t * ((b.1 : ℝ) - (v.1 : ℝ)) = 0 := by
      linear_combination h0 - (v.1 : ℝ) * hst
    have hd1 : s * ((a.2 : ℝ) - (v.2 : ℝ)) + t * ((b.2 : ℝ) - (v.2 : ℝ)) = 0 := by
      linear_combination h1 - (v.2 : ℝ) * hst
    have hdotR : (0 : ℝ) ≤ ((a.1 : ℝ) - (v.1 : ℝ)) * ((b.1 : ℝ) - (v.1 : ℝ)) +
        ((a.2 : ℝ) - (v.2 : ℝ)) * ((b.2 : ℝ) - (v.2 : ℝ)) := by
      have : (0 : ℝ) ≤ (dotInt v a b : ℝ) := by exact_mod_cast hdot
      simpa [dotInt] using this
    have hneg : s * t * (((a.1 : ℝ) - (v.1 : ℝ)) * ((b.1 : ℝ) - (v.1 : ℝ)) +
        ((a.2 : ℝ) - (v.2 : ℝ)) * ((b.2 : ℝ) - (v.2 : ℝ))) =
        - (s ^ 2 * (((a.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (v.2 : ℝ)) ^ 2)) := by
      linear_combination (s * ((a.1 : ℝ) - (v.1 : ℝ))) * hd0 + (s * ((a.2 : ℝ) - (v.2 : ℝ))) * hd1
    have hst_pos : 0 < s * t := mul_pos hs ht
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    have hzero : ((a.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (v.2 : ℝ)) ^ 2 = 0 := by
      nlinarith
    have ha0 : (a.1 : ℝ) = (v.1 : ℝ) := by nlinarith
    have ha1 : (a.2 : ℝ) = (v.2 : ℝ) := by nlinarith
    have hb0 : (b.1 : ℝ) = (v.1 : ℝ) := by nlinarith
    have hb1 : (b.2 : ℝ) = (v.2 : ℝ) := by nlinarith
    apply hab
    exact Prod.ext (Int.cast_inj.mp (ha0.trans hb0.symm)) (Int.cast_inj.mp (ha1.trans hb1.symm))

def openSegDisjInt (a b c d : ℤ × ℤ) : Bool :=
  let o1 := orientInt a b c
  let o2 := orientInt a b d
  let o3 := orientInt c d a
  let o4 := orientInt c d b
  decide (
    ((0 ≤ o1 ∧ 0 ≤ o2) ∧ (0 < o1 ∨ 0 < o2)) ∨
    ((o1 ≤ 0 ∧ o2 ≤ 0) ∧ (o1 < 0 ∨ o2 < 0)) ∨
    ((0 ≤ o3 ∧ 0 ≤ o4) ∧ (0 < o3 ∨ 0 < o4)) ∨
    ((o3 ≤ 0 ∧ o4 ≤ 0) ∧ (o3 < 0 ∨ o4 < 0)) ∨
    (dotInt a b c ≤ 0 ∧ dotInt a b d ≤ 0) ∨
    (dotInt b a c ≤ 0 ∧ dotInt b a d ≤ 0)
  )

lemma openSegDisjInt_dot_aux {a b c d : ℤ × ℤ} (hab : a ≠ b)
    (hc : dotInt a b c ≤ 0) (hd : dotInt a b d ≤ 0) :
    Disjoint (openSegment ℝ (ptOfInt a) (ptOfInt b)) (openSegment ℝ (ptOfInt c) (ptOfInt d)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases hx1 with ⟨s1, t1, hs1, ht1, hst1, rfl⟩
  rcases hx2 with ⟨s2, t2, hs2, ht2, hst2, hcomb⟩
  have hx0 : s1 * (a.1 : ℝ) + t1 * (b.1 : ℝ) = s2 * (c.1 : ℝ) + t2 * (d.1 : ℝ) := by
    have := congrArg (fun p => p 0) hcomb; simpa [ptOfInt] using this.symm
  have hx1' : s1 * (a.2 : ℝ) + t1 * (b.2 : ℝ) = s2 * (c.2 : ℝ) + t2 * (d.2 : ℝ) := by
    have := congrArg (fun p => p 1) hcomb; simpa [ptOfInt] using this.symm
  have hdx : t1 * ((b.1 : ℝ) - (a.1 : ℝ)) =
      s2 * ((c.1 : ℝ) - (a.1 : ℝ)) + t2 * ((d.1 : ℝ) - (a.1 : ℝ)) := by
    linear_combination hx0 + (a.1 : ℝ) * (hst2 - hst1)
  have hdy : t1 * ((b.2 : ℝ) - (a.2 : ℝ)) =
      s2 * ((c.2 : ℝ) - (a.2 : ℝ)) + t2 * ((d.2 : ℝ) - (a.2 : ℝ)) := by
    linear_combination hx1' + (a.2 : ℝ) * (hst2 - hst1)
  have hcR : ((b.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (a.1 : ℝ)) +
      ((b.2 : ℝ) - (a.2 : ℝ)) * ((c.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := by
    have : (dotInt a b c : ℝ) ≤ 0 := by exact_mod_cast hc
    simpa [dotInt] using this
  have hdR : ((b.1 : ℝ) - (a.1 : ℝ)) * ((d.1 : ℝ) - (a.1 : ℝ)) +
      ((b.2 : ℝ) - (a.2 : ℝ)) * ((d.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := by
    have : (dotInt a b d : ℝ) ≤ 0 := by exact_mod_cast hd
    simpa [dotInt] using this
  have hpos_eq : t1 * (((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2) =
      s2 * (((b.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (a.1 : ℝ)) +
            ((b.2 : ℝ) - (a.2 : ℝ)) * ((c.2 : ℝ) - (a.2 : ℝ))) +
      t2 * (((b.1 : ℝ) - (a.1 : ℝ)) * ((d.1 : ℝ) - (a.1 : ℝ)) +
            ((b.2 : ℝ) - (a.2 : ℝ)) * ((d.2 : ℝ) - (a.2 : ℝ))) := by
    linear_combination ((b.1 : ℝ) - (a.1 : ℝ)) * hdx + ((b.2 : ℝ) - (a.2 : ℝ)) * hdy
  have hsq0 : ((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2 = 0 := by
    nlinarith
  have hb0 : (b.1 : ℝ) = (a.1 : ℝ) := by nlinarith
  have hb1 : (b.2 : ℝ) = (a.2 : ℝ) := by nlinarith
  exact hab (Prod.ext (Int.cast_inj.mp hb0.symm) (Int.cast_inj.mp hb1.symm))

lemma openSegDisjInt_sound {a b c d : ℤ × ℤ} (hab : a ≠ b) (h : openSegDisjInt a b c d = true) :
    Disjoint (openSegment ℝ (ptOfInt a) (ptOfInt b)) (openSegment ℝ (ptOfInt c) (ptOfInt d)) := by
  simp only [openSegDisjInt, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have h0 := orient_openSegment_zero hx1
    have hp := orient_openSegment_pos hx2
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rcases hs with hs | hs
          · left; rw [orient_ptOfInt]; exact_mod_cast hs
          · right; rw [orient_ptOfInt]; exact_mod_cast hs)
    linarith
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have h0 : orient (ptOfInt b) (ptOfInt a) x = 0 := by
      rw [orient_swap_ab, orient_openSegment_zero hx1]; ring
    have hp := orient_openSegment_pos (a := ptOfInt b) (b := ptOfInt a) hx2
      (by rw [orient_swap_ab, orient_ptOfInt]; exact neg_nonneg.mpr (by exact_mod_cast h1))
      (by rw [orient_swap_ab, orient_ptOfInt]; exact neg_nonneg.mpr (by exact_mod_cast h2))
      (by rcases hs with hs | hs
          · left; rw [orient_swap_ab, orient_ptOfInt]; exact neg_pos.mpr (by exact_mod_cast hs)
          · right; rw [orient_swap_ab, orient_ptOfInt]; exact neg_pos.mpr (by exact_mod_cast hs))
    linarith
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have h0 := orient_openSegment_zero hx2
    have hp := orient_openSegment_pos (a := ptOfInt c) (b := ptOfInt d) hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rcases hs with hs | hs
          · left; rw [orient_ptOfInt]; exact_mod_cast hs
          · right; rw [orient_ptOfInt]; exact_mod_cast hs)
    linarith
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have h0 : orient (ptOfInt d) (ptOfInt c) x = 0 := by
      rw [orient_swap_ab, orient_openSegment_zero hx2]; ring
    have hp := orient_openSegment_pos (a := ptOfInt d) (b := ptOfInt c) hx1
      (by rw [orient_swap_ab, orient_ptOfInt]; exact neg_nonneg.mpr (by exact_mod_cast h1))
      (by rw [orient_swap_ab, orient_ptOfInt]; exact neg_nonneg.mpr (by exact_mod_cast h2))
      (by rcases hs with hs | hs
          · left; rw [orient_swap_ab, orient_ptOfInt]; exact neg_pos.mpr (by exact_mod_cast hs)
          · right; rw [orient_swap_ab, orient_ptOfInt]; exact neg_pos.mpr (by exact_mod_cast hs))
    linarith
  · exact openSegDisjInt_dot_aux hab h1 h2
  · rw [openSegment_symm]
    exact openSegDisjInt_dot_aux hab.symm h1 h2

def edgeDisjTriInt (u v a b c : ℤ × ℤ) : Bool :=
  decide (
    (orientInt a b u ≤ 0 ∧ orientInt a b v ≤ 0) ∨
    (orientInt b c u ≤ 0 ∧ orientInt b c v ≤ 0) ∨
    (orientInt c a u ≤ 0 ∧ orientInt c a v ≤ 0) ∨
    (0 ≤ orientInt u v a ∧ 0 ≤ orientInt u v b ∧ 0 ≤ orientInt u v c) ∨
    (orientInt u v a ≤ 0 ∧ orientInt u v b ≤ 0 ∧ orientInt u v c ≤ 0)
  )

lemma edgeDisjTriInt_line_aux {u v a b c : ℤ × ℤ} (huv : u ≠ v)
    (h1 : 0 ≤ orientInt u v a) (h2 : 0 ≤ orientInt u v b) (h3 : 0 ≤ orientInt u v c) :
    Disjoint (openSegment ℝ (ptOfInt u) (ptOfInt v))
      (inOpenTri (ptOfInt a) (ptOfInt b) (ptOfInt c)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hsum : orient (ptOfInt a) (ptOfInt b) x + orient (ptOfInt b) (ptOfInt c) x +
      orient (ptOfInt c) (ptOfInt a) x = orient (ptOfInt a) (ptOfInt b) (ptOfInt c) :=
    orient_subtri_identity _ _ _ _
  have hpos : 0 < orient (ptOfInt a) (ptOfInt b) (ptOfInt c) := by linarith [hx2.1, hx2.2.1, hx2.2.2]
  have hx_eq : orient (ptOfInt a) (ptOfInt b) (ptOfInt c) * orient (ptOfInt u) (ptOfInt v) x =
      orient (ptOfInt b) (ptOfInt c) x * orient (ptOfInt u) (ptOfInt v) (ptOfInt a) +
      orient (ptOfInt c) (ptOfInt a) x * orient (ptOfInt u) (ptOfInt v) (ptOfInt b) +
      orient (ptOfInt a) (ptOfInt b) x * orient (ptOfInt u) (ptOfInt v) (ptOfInt c) := by
    unfold orient; ring
  have h0 : orient (ptOfInt u) (ptOfInt v) x = 0 := orient_openSegment_zero hx1
  rw [h0, mul_zero] at hx_eq
  have ha : (0 : ℝ) ≤ orient (ptOfInt u) (ptOfInt v) (ptOfInt a) := by rw [orient_ptOfInt]; exact_mod_cast h1
  have hb : (0 : ℝ) ≤ orient (ptOfInt u) (ptOfInt v) (ptOfInt b) := by rw [orient_ptOfInt]; exact_mod_cast h2
  have hc : (0 : ℝ) ≤ orient (ptOfInt u) (ptOfInt v) (ptOfInt c) := by rw [orient_ptOfInt]; exact_mod_cast h3
  have hcol : orient (ptOfInt u) (ptOfInt v) (ptOfInt a) = 0 ∧
      orient (ptOfInt u) (ptOfInt v) (ptOfInt b) = 0 ∧
      orient (ptOfInt u) (ptOfInt v) (ptOfInt c) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hx2.1, hx2.2.1, hx2.2.2]
  have hdet : ((ptOfInt v 0 - ptOfInt u 0) ^ 2 + (ptOfInt v 1 - ptOfInt u 1) ^ 2) *
      orient (ptOfInt a) (ptOfInt b) (ptOfInt c) = 0 := by
    have h_a := hcol.1; have h_b := hcol.2.1; have h_c := hcol.2.2
    unfold orient at h_a h_b h_c ⊢
    linear_combination
      ((ptOfInt v 0 - ptOfInt u 0) * (ptOfInt c 0 - ptOfInt b 0) +
       (ptOfInt v 1 - ptOfInt u 1) * (ptOfInt c 1 - ptOfInt b 1)) * h_a +
      ((ptOfInt v 0 - ptOfInt u 0) * (ptOfInt a 0 - ptOfInt c 0) +
       (ptOfInt v 1 - ptOfInt u 1) * (ptOfInt a 1 - ptOfInt c 1)) * h_b +
      ((ptOfInt v 0 - ptOfInt u 0) * (ptOfInt b 0 - ptOfInt a 0) +
       (ptOfInt v 1 - ptOfInt u 1) * (ptOfInt b 1 - ptOfInt a 1)) * h_c
  have hsq : (ptOfInt v 0 - ptOfInt u 0) ^ 2 + (ptOfInt v 1 - ptOfInt u 1) ^ 2 = 0 := by
    nlinarith
  have hv0 : (v.1 : ℝ) = (u.1 : ℝ) := by simp [ptOfInt] at hsq; nlinarith
  have hv1 : (v.2 : ℝ) = (u.2 : ℝ) := by simp [ptOfInt] at hsq; nlinarith
  exact huv (Prod.ext (Int.cast_inj.mp hv0.symm) (Int.cast_inj.mp hv1.symm))

lemma edgeDisjTriInt_sound {u v a b c : ℤ × ℤ} (huv : u ≠ v) (h : edgeDisjTriInt u v a b c = true) :
    Disjoint (openSegment ℝ (ptOfInt u) (ptOfInt v))
      (inOpenTri (ptOfInt a) (ptOfInt b) (ptOfInt c)) := by
  simp only [edgeDisjTriInt, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have := orient_openSegment_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
    linarith [hx2.1]
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have := orient_openSegment_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
    linarith [hx2.2.1]
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have := orient_openSegment_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
    linarith [hx2.2.2]
  · exact edgeDisjTriInt_line_aux huv h1 h2 h3
  · rw [openSegment_symm]
    refine edgeDisjTriInt_line_aux huv.symm ?_ ?_ ?_ <;> (unfold orientInt at *; linarith)

def triDisjTriInt (a b c d e f : ℤ × ℤ) : Bool :=
  decide (
    (orientInt a b d ≤ 0 ∧ orientInt a b e ≤ 0 ∧ orientInt a b f ≤ 0) ∨
    (orientInt b c d ≤ 0 ∧ orientInt b c e ≤ 0 ∧ orientInt b c f ≤ 0) ∨
    (orientInt c a d ≤ 0 ∧ orientInt c a e ≤ 0 ∧ orientInt c a f ≤ 0) ∨
    (orientInt d e a ≤ 0 ∧ orientInt d e b ≤ 0 ∧ orientInt d e c ≤ 0) ∨
    (orientInt e f a ≤ 0 ∧ orientInt e f b ≤ 0 ∧ orientInt e f c ≤ 0) ∨
    (orientInt f d a ≤ 0 ∧ orientInt f d b ≤ 0 ∧ orientInt f d c ≤ 0)
  )

lemma inOpenTri_orient_nonpos {p q a b c x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ inOpenTri a b c)
    (ha : orient p q a ≤ 0) (hb : orient p q b ≤ 0) (hc : orient p q c ≤ 0) :
    orient p q x ≤ 0 := by
  have hsum : orient a b x + orient b c x + orient c a x = orient a b c :=
    orient_subtri_identity a b c x
  have hpos : 0 < orient a b c := by linarith [hx.1, hx.2.1, hx.2.2]
  have hx_eq : orient a b c * orient p q x =
      orient b c x * orient p q a + orient c a x * orient p q b + orient a b x * orient p q c := by
    unfold orient; ring
  nlinarith [hx.1, hx.2.1, hx.2.2]

lemma triDisjTriInt_sound {a b c d e f : ℤ × ℤ} (h : triDisjTriInt a b c d e f = true) :
    Disjoint (inOpenTri (ptOfInt a) (ptOfInt b) (ptOfInt c))
      (inOpenTri (ptOfInt d) (ptOfInt e) (ptOfInt f)) := by
  simp only [triDisjTriInt, decide_eq_true_eq] at h
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := inOpenTri_orient_nonpos hx2
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx1.1]
  · have := inOpenTri_orient_nonpos hx2
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx1.2.1]
  · have := inOpenTri_orient_nonpos hx2
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx1.2.2]
  · have := inOpenTri_orient_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx2.1]
  · have := inOpenTri_orient_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx2.2.1]
  · have := inOpenTri_orient_nonpos hx1
      (by rw [orient_ptOfInt]; exact_mod_cast h1)
      (by rw [orient_ptOfInt]; exact_mod_cast h2)
      (by rw [orient_ptOfInt]; exact_mod_cast h3)
    linarith [hx2.2.2]

def reachStep (n : ℕ) (adj : Fin n → Fin n → Bool) (s1 s2 : Fin n) (vis : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun w =>
    decide (w ≠ s1 ∧ w ≠ s2) && (vis.contains w || vis.any (fun u => adj u w))

def reachN (n : ℕ) (adj : Fin n → Fin n → Bool) (s1 s2 : Fin n) : ℕ → List (Fin n) → List (Fin n)
  | 0, vis => vis
  | k + 1, vis => reachN n adj s1 s2 k (reachStep n adj s1 s2 vis)

def is3ConnBool (n : ℕ) (adj : Fin n → Fin n → Bool) : Bool :=
  decide (3 < n) &&
  (List.finRange n).all fun s1 =>
    (List.finRange n).all fun s2 =>
      match (List.finRange n).find? (fun r => decide (r ≠ s1 ∧ r ≠ s2)) with
      | none => false
      | some r =>
        let reached := reachN n adj s1 s2 n [r]
        (List.finRange n).all fun w =>
          decide (w = s1 ∨ w = s2) || reached.contains w

lemma reachN_sound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (s1 s2 : Fin n) (S : Finset (Fin n)) (hS : S ⊆ {s1, s2})
    (r : Fin n) (hr : r ∉ ({s1, s2} : Finset (Fin n))) :
    ∀ k vis, (∀ u ∈ vis, ∃ hu : u ∉ S, (G.induce (S : Set (Fin n))ᶜ).Reachable
      ⟨r, fun h => hr (hS h)⟩ ⟨u, hu⟩) →
    ∀ w ∈ reachN n adj s1 s2 k vis, ∃ hw : w ∉ S,
      (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, fun h => hr (hS h)⟩ ⟨w, hw⟩ := by
  intro k
  induction k with
  | zero => exact fun vis hvis w hw => hvis w hw
  | succ k ih =>
    intro vis hvis w hw
    apply ih (reachStep n adj s1 s2 vis) _ w hw
    intro x hx
    simp only [reachStep, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, List.elem_eq_mem, List.any_eq_true] at hx
    obtain ⟨⟨hx1, hx2⟩, hprev | ⟨u, hu_vis, hu_adj⟩⟩ := hx
    · exact hvis x hprev
    · obtain ⟨huS, hru⟩ := hvis u hu_vis
      have hxS : x ∉ S := fun h => by
        have := hS h; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      refine ⟨hxS, hru.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact (hadj u x).mp hu_adj

lemma is3ConnBool_sound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (h : is3ConnBool n adj = true) : ThreeConnected G := by
  simp only [is3ConnBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hn, hall⟩ := h
  refine ⟨hn, fun S hS => ?_⟩
  have hreach_pair : ∀ (s1 s2 : Fin n), S ⊆ {s1, s2} →
      ∀ u v : Fin n, (hu : u ∉ S) → (hv : v ∉ S) →
      u ≠ s1 → u ≠ s2 → v ≠ s1 → v ≠ s2 →
      (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro s1 s2 hSsub u v hu hv hu1 hu2 hv1 hv2
    have hpair := hall s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
    cases hfind : (List.finRange n).find? (fun r => decide (r ≠ s1 ∧ r ≠ s2)) with
    | none => rw [hfind] at hpair; simp at hpair
    | some r =>
      rw [hfind] at hpair
      have hr_prop := List.find?_some hfind
      simp only [decide_eq_true_eq] at hr_prop
      have hr_not : r ∉ ({s1, s2} : Finset (Fin n)) := by simp [hr_prop.1, hr_prop.2]
      have hrS : r ∉ S := fun h => hr_not (hSsub h)
      have hru : (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, hrS⟩ ⟨u, hu⟩ := by
        have hbool := List.all_eq_true.mp hpair u (List.mem_finRange u)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at hbool
        have hmem : u ∈ reachN n adj s1 s2 n [r] := hbool.resolve_left (by tauto)
        obtain ⟨_, hr⟩ := reachN_sound G adj hadj s1 s2 S hSsub r hr_not n [r]
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS, SimpleGraph.Reachable.refl _⟩)
          u hmem
        exact hr
      have hrv : (G.induce (S : Set (Fin n))ᶜ).Reachable ⟨r, hrS⟩ ⟨v, hv⟩ := by
        have hbool := List.all_eq_true.mp hpair v (List.mem_finRange v)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at hbool
        have hmem : v ∈ reachN n adj s1 s2 n [r] := hbool.resolve_left (by tauto)
        obtain ⟨_, hr⟩ := reachN_sound G adj hadj s1 s2 S hSsub r hr_not n [r]
          (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS, SimpleGraph.Reachable.refl _⟩)
          v hmem
        exact hr
      exact hru.symm.trans hrv
  have hne : Nonempty ↥((S : Set (Fin n))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin n) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases h0 : S = ∅
  · have hlt : ({u, v} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      have := Finset.card_le_two (a := u) (b := v); simp; omega
    obtain ⟨s0, hs0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hs0
    exact hreach_pair s0 s0 (by simp [h0]) u v hu hv (Ne.symm hs0.1) (Ne.symm hs0.1) (Ne.symm hs0.2) (Ne.symm hs0.2)
  · obtain ⟨s1, hs1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : S.erase s1 = ∅
    · have hSeq : S = {s1} := by
        ext x; constructor
        · intro hx; rw [Finset.mem_singleton]; by_contra hne
          have : x ∈ S.erase s1 := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [h1] at this; exact Finset.notMem_empty x this
        · intro hx; rw [Finset.mem_singleton] at hx; rwa [hx]
      have hu1 : u ≠ s1 := by intro h; subst h; exact hu hs1
      have hv1 : v ≠ s1 := by intro h; subst h; exact hv hs1
      exact hreach_pair s1 s1 (by simp [hSeq]) u v hu hv hu1 hu1 hv1 hv1
    · obtain ⟨s2, hs2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
      have hsub : {s1, s2} ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs1
        · exact (Finset.mem_erase.mp hs2).2
      have hcard2 : ({s1, s2} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_pair (Finset.mem_erase.mp hs2).1.symm]
      have hSeq : S = {s1, s2} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hu1 : u ≠ s1 := by intro h; subst h; exact hu hs1
      have hu2 : u ≠ s2 := by intro h; subst h; exact hu (Finset.mem_erase.mp hs2).2
      have hv1 : v ≠ s1 := by intro h; subst h; exact hv hs1
      have hv2 : v ≠ s2 := by intro h; subst h; exact hv (Finset.mem_erase.mp hs2).2
      exact hreach_pair s1 s2 (by rw [hSeq]) u v hu hv hu1 hu2 hv1 hv2

structure PlanarTriState (n r : ℕ) where
  G : SimpleGraph (Fin n)
  pts : Fin n ↪ EuclideanSpace ℝ (Fin 2)
  faces : Fin r → Fin n × Fin n × Fin n
  h3c : ThreeConnected G
  hplane_v : ∀ a b v, G.Adj a b → pts v ∉ openSegment ℝ (pts a) (pts b)
  hplane_e : ∀ a b c d, G.Adj a b → G.Adj c d →
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    Disjoint (openSegment ℝ (pts a) (pts b)) (openSegment ℝ (pts c) (pts d))
  hedges : G.edgeSet.ncard = 3 * n - 6
  hface_pos : ∀ i, 0 < orient (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2)
  hface_adj : ∀ i, G.Adj (faces i).1 (faces i).2.1 ∧
    G.Adj (faces i).2.1 (faces i).2.2 ∧ G.Adj (faces i).2.2 (faces i).1
  hface_pt : ∀ i v, pts v ∉ inOpenTri (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2)
  hface_edge : ∀ i u v, G.Adj u v →
    Disjoint (openSegment ℝ (pts u) (pts v))
      (inOpenTri (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2))
  hface_disj : ∀ i j, i ≠ j →
    Disjoint (inOpenTri (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2))
      (inOpenTri (pts (faces j).1) (pts (faces j).2.1) (pts (faces j).2.2))

def edgeAdjBool {n : ℕ} (E : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  E.any fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

def graphOfEdges {n : ℕ} (E : List (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1.val < e.2.val) : SimpleGraph (Fin n) where
  Adj u v := edgeAdjBool E u v = true
  symm := ⟨fun u v h => by
    simp only [edgeAdjBool, List.any_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun u h => by
    simp only [edgeAdjBool, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have hlt := hE e he; rw [h1, h2] at hlt; omega⟩

lemma graphOfEdges_edgeSet_ncard {n : ℕ} (E : List (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1.val < e.2.val) (hnd : E.Nodup) :
    (graphOfEdges E hE).edgeSet.ncard = E.length := by
  have hfin : (graphOfEdges E hE).edgeSet = (E.map (fun e => s(e.1, e.2))).toFinset := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, graphOfEdges, edgeAdjBool, List.any_eq_true,
        decide_eq_true_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.eq_iff]
  rw [hfin, Set.ncard_coe_finset]
  have hnd2 : (E.map (fun e => s(e.1, e.2))).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro e₁ he₁ e₂ he₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have := hE e₁ he₁; have := hE e₂ he₂; rw [h1, h2] at *; omega
  rw [List.toFinset_card_of_nodup hnd2, List.length_map]

def validBaseSpec (n r : ℕ) (P : Fin n → ℤ × ℤ) (E : List (Fin n × Fin n))
    (F : Fin r → Fin n × Fin n × Fin n) : Bool :=
  decide (3 < n) &&
  decide (E.length = 3 * n - 6) &&
  decide (E.Nodup) &&
  E.all (fun e => decide (e.1.val < e.2.val)) &&
  (List.finRange n).all (fun i => (List.finRange n).all fun j => decide (i = j ∨ P i ≠ P j)) &&
  is3ConnBool n (edgeAdjBool E) &&
  E.all (fun e => (List.finRange n).all fun v => ptNotOnOpenSegInt (P e.1) (P e.2) (P v)) &&
  E.all (fun e1 => E.all fun e2 =>
    decide (e1 = e2) || openSegDisjInt (P e1.1) (P e1.2) (P e2.1) (P e2.2)) &&
  (List.finRange r).all (fun i =>
    let f := F i
    decide (0 < orientInt (P f.1) (P f.2.1) (P f.2.2)) &&
    edgeAdjBool E f.1 f.2.1 && edgeAdjBool E f.2.1 f.2.2 && edgeAdjBool E f.2.2 f.1 &&
    (List.finRange n).all (fun v =>
      decide (orientInt (P f.1) (P f.2.1) (P v) ≤ 0 ∨
              orientInt (P f.2.1) (P f.2.2) (P v) ≤ 0 ∨
              orientInt (P f.2.2) (P f.1) (P v) ≤ 0)) &&
    E.all (fun e => edgeDisjTriInt (P e.1) (P e.2) (P f.1) (P f.2.1) (P f.2.2))) &&
  (List.finRange r).all (fun i => (List.finRange r).all fun j =>
    decide (i = j) ||
    triDisjTriInt (P (F i).1) (P (F i).2.1) (P (F i).2.2) (P (F j).1) (P (F j).2.1) (P (F j).2.2))

lemma validBaseSpec_hElt {n r : ℕ} {P : Fin n → ℤ × ℤ} {E : List (Fin n × Fin n)}
    {F : Fin r → Fin n × Fin n × Fin n} (h : validBaseSpec n r P E F = true) :
    ∀ e ∈ E, e.1.val < e.2.val := by
  unfold validBaseSpec at h
  have h1 := ((Bool.and_eq_true _ _).mp h).1
  have h2 := ((Bool.and_eq_true _ _).mp h1).1
  have h3 := ((Bool.and_eq_true _ _).mp h2).1
  have h4 := ((Bool.and_eq_true _ _).mp h3).1
  have h5 := ((Bool.and_eq_true _ _).mp h4).1
  have h6 := ((Bool.and_eq_true _ _).mp h5).1
  have h7 := ((Bool.and_eq_true _ _).mp h6).2
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h7 e he)

lemma validBaseSpec_sound {n r : ℕ} (P : Fin n → ℤ × ℤ) (E : List (Fin n × Fin n))
    (F : Fin r → Fin n × Fin n × Fin n)
    (h : validBaseSpec n r P E F = true) :
    ∃ S : PlanarTriState n r, S.G = graphOfEdges E (validBaseSpec_hElt h) ∧ S.faces = F := by
  have hElt : ∀ e ∈ E, e.1.val < e.2.val := validBaseSpec_hElt h
  unfold validBaseSpec at h
  have ha9 := (Bool.and_eq_true _ _).mp h
  have ha8 := (Bool.and_eq_true _ _).mp ha9.1
  have ha7 := (Bool.and_eq_true _ _).mp ha8.1
  have ha6 := (Bool.and_eq_true _ _).mp ha7.1
  have ha5 := (Bool.and_eq_true _ _).mp ha6.1
  have ha4 := (Bool.and_eq_true _ _).mp ha5.1
  have ha3 := (Bool.and_eq_true _ _).mp ha4.1
  have ha2 := (Bool.and_eq_true _ _).mp ha3.1
  have ha1 := (Bool.and_eq_true _ _).mp ha2.1
  have hlen : E.length = 3 * n - 6 := of_decide_eq_true ha1.2
  have hnd : E.Nodup := of_decide_eq_true ha2.2
  have hPinj : Function.Injective P := by
    have h1 := List.all_eq_true.mp ha4.2
    intro i j hij
    have h2 := of_decide_eq_true (List.all_eq_true.mp (h1 i (List.mem_finRange i)) j (List.mem_finRange j))
    exact h2.resolve_right (not_not.mpr hij)
  have h3c : is3ConnBool n (edgeAdjBool E) = true := ha5.2
  have hptSeg := List.all_eq_true.mp ha6.2
  have hsegDisj := List.all_eq_true.mp ha7.2
  have hface := List.all_eq_true.mp ha8.2
  have hfaceDisj := List.all_eq_true.mp ha9.2
  let G := graphOfEdges E hElt
  let pts : Fin n ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun i => ptOfInt (P i), fun i j hij => hPinj (ptOfInt_inj hij)⟩
  have hP_ne_of_mem : ∀ e ∈ E, P e.1 ≠ P e.2 := by
    intro e he heq
    have hlt := hElt e he
    have hfin := congrArg Fin.val (hPinj heq)
    omega
  have hmemE : ∀ u v, G.Adj u v → (u, v) ∈ E ∨ (v, u) ∈ E := by
    intro u v huv
    simp only [G, graphOfEdges, edgeAdjBool, List.any_eq_true, decide_eq_true_eq] at huv
    rcases huv with ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  have hplane_e : ∀ a b c d, G.Adj a b → G.Adj c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      Disjoint (openSegment ℝ (pts a) (pts b)) (openSegment ℝ (pts c) (pts d)) := by
    intro a b c d hab hcd hne
    have aux : ∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 →
        Disjoint (openSegment ℝ (pts e1.1) (pts e1.2))
          (openSegment ℝ (pts e2.1) (pts e2.2)) := by
      intro e1 he1 e2 he2 hne12
      have hb := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (hsegDisj e1 he1) e2 he2)
      have hb' := hb.resolve_left (by simp [hne12])
      exact openSegDisjInt_sound (hP_ne_of_mem e1 he1) hb'
    rcases hmemE a b hab with h1 | h1 <;> rcases hmemE c d hcd with h2 | h2
    · exact aux (a, b) h1 (c, d) h2 (fun heq => hne (Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩))
    · rw [openSegment_symm (𝕜 := ℝ) (x := pts c)]
      exact aux (a, b) h1 (d, c) h2 (fun heq => hne (Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩))
    · rw [openSegment_symm (𝕜 := ℝ) (x := pts a)]
      exact aux (b, a) h1 (c, d) h2 (fun heq => hne (Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩))
    · rw [openSegment_symm (𝕜 := ℝ) (x := pts a), openSegment_symm (𝕜 := ℝ) (x := pts c)]
      exact aux (b, a) h1 (d, c) h2 (fun heq => hne (Or.inl ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩))
  refine ⟨{
    G := G
    pts := pts
    faces := F
    h3c := is3ConnBool_sound G (edgeAdjBool E) (fun _ _ => Iff.rfl) h3c
    hplane_v := fun a b v hab => by
      rcases hmemE a b hab with h1 | h1
      · exact ptNotOnOpenSegInt_sound (hP_ne_of_mem (a, b) h1)
          (List.all_eq_true.mp (hptSeg (a, b) h1) v (List.mem_finRange v))
      · rw [openSegment_symm]
        exact ptNotOnOpenSegInt_sound (hP_ne_of_mem (b, a) h1)
          (List.all_eq_true.mp (hptSeg (b, a) h1) v (List.mem_finRange v))
    hplane_e := hplane_e
    hedges := by rw [graphOfEdges_edgeSet_ncard E hElt hnd, hlen]
    hface_pos := fun i => by
      have hi := hface i (List.mem_finRange i)
      have hf5 := (Bool.and_eq_true _ _).mp hi
      have hf4 := (Bool.and_eq_true _ _).mp hf5.1
      have hf3 := (Bool.and_eq_true _ _).mp hf4.1
      have hf2 := (Bool.and_eq_true _ _).mp hf3.1
      have hf1 := (Bool.and_eq_true _ _).mp hf2.1
      rw [show pts (F i).1 = ptOfInt (P (F i).1) from rfl,
          show pts (F i).2.1 = ptOfInt (P (F i).2.1) from rfl,
          show pts (F i).2.2 = ptOfInt (P (F i).2.2) from rfl, orient_ptOfInt]
      exact_mod_cast (of_decide_eq_true hf1.1)
    hface_adj := fun i => by
      have hi := hface i (List.mem_finRange i)
      have hf5 := (Bool.and_eq_true _ _).mp hi
      have hf4 := (Bool.and_eq_true _ _).mp hf5.1
      have hf3 := (Bool.and_eq_true _ _).mp hf4.1
      have hf2 := (Bool.and_eq_true _ _).mp hf3.1
      have hf1 := (Bool.and_eq_true _ _).mp hf2.1
      exact ⟨hf1.2, hf2.2, hf3.2⟩
    hface_pt := fun i v hv => by
      have hi := hface i (List.mem_finRange i)
      have hf5 := (Bool.and_eq_true _ _).mp hi
      have hf4 := (Bool.and_eq_true _ _).mp hf5.1
      have hv_ok := of_decide_eq_true (List.all_eq_true.mp hf4.2 v (List.mem_finRange v))
      rcases hv with ⟨h1, h2, h3⟩
      change 0 < orient (ptOfInt (P (F i).1)) (ptOfInt (P (F i).2.1)) (ptOfInt (P v)) at h1
      change 0 < orient (ptOfInt (P (F i).2.1)) (ptOfInt (P (F i).2.2)) (ptOfInt (P v)) at h2
      change 0 < orient (ptOfInt (P (F i).2.2)) (ptOfInt (P (F i).1)) (ptOfInt (P v)) at h3
      rw [orient_ptOfInt] at h1 h2 h3
      rcases hv_ok with hle | hle | hle
      · have : (orientInt (P (F i).1) (P (F i).2.1) (P v) : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      · have : (orientInt (P (F i).2.1) (P (F i).2.2) (P v) : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      · have : (orientInt (P (F i).2.2) (P (F i).1) (P v) : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
    hface_edge := fun i u v huv => by
      have hi := hface i (List.mem_finRange i)
      have hf5 := (Bool.and_eq_true _ _).mp hi
      have he_all := List.all_eq_true.mp hf5.2
      rcases hmemE u v huv with h1 | h1
      · exact edgeDisjTriInt_sound (hP_ne_of_mem (u, v) h1) (he_all (u, v) h1)
      · rw [openSegment_symm]
        exact edgeDisjTriInt_sound (hP_ne_of_mem (v, u) h1) (he_all (v, u) h1)
    hface_disj := fun i j hij => by
      have hb := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (hfaceDisj i (List.mem_finRange i)) j (List.mem_finRange j))
      exact triDisjTriInt_sound (hb.resolve_left (by simp [hij]))
  }, rfl, rfl⟩

/-! ### Part 2b: The 6 Base Triangulations -/

def k4Pts : Fin 4 → ℤ × ℤ := ![((0 : ℤ), 0), (6, 0), (3, 6), (3, 2)]
def k4Edges : List (Fin 4 × Fin 4) := [(0,1),(1,2),(0,2),(0,3),(1,3),(2,3)]
def k4Faces : Fin 3 → Fin 4 × Fin 4 × Fin 4 := ![(0,1,3),(1,2,3),(2,0,3)]

lemma k4_valid : validBaseSpec 4 3 k4Pts k4Edges k4Faces = true := by decide

def octPts : Fin 6 → ℤ × ℤ := ![((0 : ℤ), 0), (6, 0), (3, 6), (3, 1), (4, 3), (2, 3)]
def octEdges : List (Fin 6 × Fin 6) :=
  [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,3),(1,4),(2,4),(2,5),(0,5)]
def octFaces : Fin 7 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,3),(1,4,3),(1,2,4),(2,5,4),(2,0,5),(0,3,5),(3,4,5)]

lemma oct_valid : validBaseSpec 6 7 octPts octEdges octFaces = true := by decide

def bip5Pts : Fin 7 → ℤ × ℤ :=
  ![((0 : ℤ), 0), (2, 3), (5, 4), (8, 3), (10, 0), (5, 1), (5, 12)]
def bip5Edges : List (Fin 7 × Fin 7) :=
  [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)]
def bip5Faces : Fin 9 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0,4,5),(0,5,1),(1,5,2),(2,5,3),(3,5,4),(0,1,6),(1,2,6),(2,3,6),(3,4,6)]

lemma bip5_valid : validBaseSpec 7 9 bip5Pts bip5Edges bip5Faces = true := by decide

def bip6Pts : Fin 8 → ℤ × ℤ :=
  ![((0 : ℤ), 0), (2, 3), (4, 5), (6, 5), (8, 3), (10, 0), (5, 1), (5, 15)]
def bip6Edges : List (Fin 8 × Fin 8) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),
   (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
   (0,7),(1,7),(2,7),(3,7),(4,7),(5,7)]
def bip6Faces : Fin 11 → Fin 8 × Fin 8 × Fin 8 :=
  ![(0,5,6),(0,6,1),(1,6,2),(2,6,3),(3,6,4),(4,6,5),
    (0,1,7),(1,2,7),(2,3,7),(3,4,7),(4,5,7)]

lemma bip6_valid : validBaseSpec 8 11 bip6Pts bip6Edges bip6Faces = true := by decide

def snubPts : Fin 8 → ℤ × ℤ :=
  ![((0 : ℤ), 158), (51, 31), (158, 0), (74, 14), (87, 25), (65, 55), (29, 61), (0, 0)]
def snubEdges : List (Fin 8 × Fin 8) :=
  [(0,2),(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,7),(3,4),(3,7),(4,5),(5,6),(6,7)]
def snubFaces : Fin 11 → Fin 8 × Fin 8 × Fin 8 :=
  ![(4,3,2),(1,3,4),(7,2,3),(5,4,2),(1,4,5),(0,5,2),(1,5,6),(0,6,5),(7,6,0),(1,7,3),(7,1,6)]

lemma snub_valid : validBaseSpec 8 11 snubPts snubEdges snubFaces = true := by decide

def core9Pts : Fin 9 → ℤ × ℤ :=
  ![((0 : ℤ), 4047), (1636, 701), (4047, 0), (2062, 275), (2565, 399),
    (2515, 620), (1812, 1380), (862, 1532), (0, 0)]
def core9Edges : List (Fin 9 × Fin 9) :=
  [(0,2),(0,6),(0,7),(0,8),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
   (2,3),(2,4),(2,5),(2,6),(2,8),(3,4),(3,8),(4,5),(5,6),(6,7),(7,8)]
def core9Faces : Fin 13 → Fin 9 × Fin 9 × Fin 9 :=
  ![(4,3,2),(1,3,4),(8,2,3),(5,4,2),(1,4,5),(6,5,2),(1,5,6),
    (0,6,2),(1,6,7),(0,7,6),(8,7,0),(1,8,3),(8,1,7)]

lemma core9_valid : validBaseSpec 9 13 core9Pts core9Edges core9Faces = true := by decide

/-! ### Part 3: TForest and Single-Step / Iterated Barycenter Stellation -/

inductive TForest : ℕ → ℕ → Type
  | nil {r : ℕ} : TForest r 0
  | skip {r s : ℕ} : TForest r (s + 1) → TForest (r + 1) (s + 1)
  | split {r s : ℕ} : TForest (r + 3) s → TForest (r + 1) (s + 1)
  deriving DecidableEq

def stepOneGraph {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then
        G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        ⟨u.val, hu⟩ = a ∨ ⟨u.val, hu⟩ = b ∨ ⟨u.val, hu⟩ = c
    else
      if hv : v.val < n then
        ⟨v.val, hv⟩ = a ∨ ⟨v.val, hv⟩ = b ∨ ⟨v.val, hv⟩ = c
      else
        False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n <;>
      simp only [hu, hv, dite_true, dite_false] at h ⊢
    · exact G.symm.symm _ _ h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < n <;> simp only [hu, dite_true, dite_false] at h
    · exact G.loopless.irrefl ⟨u.val, hu⟩ h⟩

def stepOneFaces {n r : ℕ} (faces : Fin (r + 1) → Fin n × Fin n × Fin n) :
    Fin (r + 3) → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) := fun i =>
  let f0 := faces 0
  if i.val = 0 then (f0.1.castSucc, f0.2.1.castSucc, Fin.last n)
  else if i.val = 1 then (f0.2.1.castSucc, f0.2.2.castSucc, Fin.last n)
  else if i.val = 2 then (f0.2.2.castSucc, f0.1.castSucc, Fin.last n)
  else
    let fj := faces ⟨i.val - 2, by omega⟩
    (fj.1.castSucc, fj.2.1.castSucc, fj.2.2.castSucc)

def castGraph {m k : ℕ} (h : m = k) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin k) where
  Adj u v := G.Adj (u.cast h.symm) (v.cast h.symm)
  symm := ⟨fun _ _ hab => G.symm.symm _ _ hab⟩
  loopless := ⟨fun u hu => G.loopless.irrefl _ hu⟩

def castGraphIso {m k : ℕ} (h : m = k) (G : SimpleGraph (Fin m)) :
    castGraph h G ≃g G where
  toEquiv := finCongr h.symm
  map_rel_iff' := Iff.rfl

def stackGraph {n r s : ℕ} (G : SimpleGraph (Fin n)) (faces : Fin r → Fin n × Fin n × Fin n) :
    TForest r s → SimpleGraph (Fin (n + s))
  | .nil => G
  | .skip t => stackGraph G (fun i => faces i.succ) t
  | .split t =>
      let f0 := faces 0
      castGraph (Nat.succ_add n _)
        (stackGraph (stepOneGraph G f0.1 f0.2.1 f0.2.2) (stepOneFaces faces) t)

lemma threeConnected_of_iso {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
    (φ : G₁ ≃g G₂) (h : ThreeConnected G₂) : ThreeConnected G₁ := by
  have hmk : m = k := by
    have := Fintype.card_congr φ.toEquiv; simpa using this
  refine ⟨by have := h.1; omega, fun S hS => ?_⟩
  let S' : Finset (Fin k) := S.map φ.toEquiv.toEmbedding
  have hS' : S'.card < 3 := by simpa [S'] using hS
  have hc := h.2 S' hS'
  have heq : G₁.induce (S : Set (Fin m))ᶜ ≃g G₂.induce (S' : Set (Fin k))ᶜ :=
    { toEquiv :=
        { toFun := fun x => ⟨φ x.1, by
            intro hx
            simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe,
              Equiv.coe_toEmbedding] at hx
            rcases hx with ⟨y, hy, hyx⟩
            have : y = x.1 := φ.injective hyx
            exact x.2 (this ▸ hy)⟩
          invFun := fun y => ⟨φ.symm y.1, by
            intro hx
            apply y.2
            simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe,
              Equiv.coe_toEmbedding]
            exact ⟨φ.symm y.1, hx, φ.apply_symm_apply y.1⟩⟩
          left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
      map_rel_iff' := by intro x y; exact φ.map_rel_iff }
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨w⟩ := hc (heq x) (heq y)
    exact ⟨(w.map heq.symm.toHom).copy (heq.symm_apply_apply x) (heq.symm_apply_apply y)⟩
  · obtain ⟨y⟩ := hc.nonempty
    exact ⟨heq.symm y⟩

lemma hasPlaneDrawing_of_iso {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
    (φ : G₁ ≃g G₂) (h : HasPlaneDrawing G₂) : HasPlaneDrawing G₁ := by
  rcases h with ⟨p, hv, he⟩
  refine ⟨φ.toEquiv.toEmbedding.trans p, ?_, ?_⟩
  · intro a b v hab
    exact hv (φ a) (φ b) (φ v) (φ.map_rel_iff.mpr hab)
  · intro a b c d hab hcd hne
    apply he (φ a) (φ b) (φ c) (φ d) (φ.map_rel_iff.mpr hab) (φ.map_rel_iff.mpr hcd)
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Or.inl ⟨φ.injective h1, φ.injective h2⟩)
    · exact hne (Or.inr ⟨φ.injective h1, φ.injective h2⟩)

open Classical in
lemma edgeSet_ncard_of_iso {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
    (φ : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have heq : G₁.edgeSet ≃ G₂.edgeSet := φ.mapEdgeSet
  simpa [Set.ncard_eq_toFinset_card'] using Fintype.card_congr heq

lemma stepOneGraph_threeConnected {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h3c : ThreeConnected G) : ThreeConnected (stepOneGraph G a b c) := by
  refine ⟨by have := h3c.1; omega, fun S hS => ?_⟩
  let S0 : Finset (Fin n) := Finset.univ.filter fun u => u.castSucc ∈ S
  have hS0_le : S0.card ≤ S.card := by
    have hmap : S0.map Fin.castSuccEmb ⊆ S := by
      intro x hx
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with ⟨u, hu, rfl⟩; exact hu
    simpa [Finset.card_map] using Finset.card_le_card hmap
  have hG0 := h3c.2 S0 (by omega)
  have hlift2 : ∀ u v : Fin n, (hu : u.castSucc ∉ S) → (hv : v.castSucc ∉ S) →
      ((stepOneGraph G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Reachable
        ⟨u.castSucc, hu⟩ ⟨v.castSucc, hv⟩ := by
    intro u v hu hv
    have hu0 : u ∉ S0 := by simp [S0, hu]
    have hv0 : v ∉ S0 := by simp [S0, hv]
    obtain ⟨w⟩ := hG0 ⟨u, hu0⟩ ⟨v, hv0⟩
    let f : G.induce (S0 : Set (Fin n))ᶜ →g (stepOneGraph G a b c).induce (S : Set (Fin (n + 1)))ᶜ :=
      { toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))⟩
        map_rel' := by
          intro x y hxy
          show (stepOneGraph G a b c).Adj x.1.castSucc y.1.castSucc
          simp only [stepOneGraph, Fin.val_castSucc, x.1.isLt, y.1.isLt, dite_true]
          exact hxy }
    exact ⟨w.map f⟩
  have hne : Nonempty ↥((S : Set (Fin (n + 1)))ᶜ) := by
    have hlt : S.card < Fintype.card (Fin (n + 1)) := by simp; have := h3c.1; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.2⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  have hlast_conn : ∀ (hl : Fin.last n ∉ S),
      ∃ u : Fin n, ∃ hu : u.castSucc ∉ S,
        ((stepOneGraph G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Adj
          ⟨Fin.last n, hl⟩ ⟨u.castSucc, hu⟩ := by
    intro hl
    have htri_card : ({a.castSucc, b.castSucc, c.castSucc} : Finset (Fin (n + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hbc (Fin.castSucc_injective _ h)
      · simp [(Fin.castSucc_injective n).eq_iff, hab, hca.symm]
    have hnot_sub : ¬ ({a.castSucc, b.castSucc, c.castSucc} : Finset (Fin (n + 1))) ⊆ S := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨x, hx_mem, hx_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl
    · refine ⟨a, hx_not, ?_⟩
      show (stepOneGraph G a b c).Adj (Fin.last n) a.castSucc
      simp [stepOneGraph, a.isLt]
    · refine ⟨b, hx_not, ?_⟩
      show (stepOneGraph G a b c).Adj (Fin.last n) b.castSucc
      simp [stepOneGraph, b.isLt]
    · refine ⟨c, hx_not, ?_⟩
      show (stepOneGraph G a b c).Adj (Fin.last n) c.castSucc
      simp [stepOneGraph, c.isLt]
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases hu_lt : u.val < n <;> by_cases hv_lt : v.val < n
  · have hu' : (⟨u.val, hu_lt⟩ : Fin n).castSucc = u := Fin.ext rfl
    have hv' : (⟨v.val, hv_lt⟩ : Fin n).castSucc = v := Fin.ext rfl
    simpa [hu', hv'] using hlift2 ⟨u.val, hu_lt⟩ ⟨v.val, hv_lt⟩ (by rwa [hu']) (by rwa [hv'])
  · have hv_eq : v = Fin.last n := Fin.ext (by have := v.isLt; simp; omega)
    subst hv_eq
    obtain ⟨w, hw, hadj⟩ := hlast_conn hv
    have hu' : (⟨u.val, hu_lt⟩ : Fin n).castSucc = u := Fin.ext rfl
    have h1 := hlift2 ⟨u.val, hu_lt⟩ w (by rwa [hu']) hw
    have h1' : ((stepOneGraph G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Reachable ⟨u, hu⟩ ⟨w.castSucc, hw⟩ := by
      simpa [hu'] using h1
    exact h1'.trans hadj.symm.reachable
  · have hu_eq : u = Fin.last n := Fin.ext (by have := u.isLt; simp; omega)
    subst hu_eq
    obtain ⟨w, hw, hadj⟩ := hlast_conn hu
    have hv' : (⟨v.val, hv_lt⟩ : Fin n).castSucc = v := Fin.ext rfl
    have h1 := hlift2 w ⟨v.val, hv_lt⟩ hw (by rwa [hv'])
    have h1' : ((stepOneGraph G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Reachable ⟨w.castSucc, hw⟩ ⟨v, hv⟩ := by
      simpa [hv'] using h1
    exact hadj.reachable.trans h1'
  · have hu_eq : u = Fin.last n := Fin.ext (by have := u.isLt; simp; omega)
    have hv_eq : v = Fin.last n := Fin.ext (by have := v.isLt; simp; omega)
    subst hu_eq; subst hv_eq
    exact SimpleGraph.Reachable.refl _

lemma stepOneGraph_edgeSet_ncard {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (stepOneGraph G a b c).edgeSet.ncard = G.edgeSet.ncard + 3 := by
  let emb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective n)⟩
  let newEdges : Set (Sym2 (Fin (n + 1))) :=
    {s(a.castSucc, Fin.last n), s(b.castSucc, Fin.last n), s(c.castSucc, Fin.last n)}
  have hunion : (stepOneGraph G a b c).edgeSet = (emb '' G.edgeSet) ∪ newEdges := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image, newEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff, emb, Function.Embedding.coeFn_mk]
      constructor
      · intro huv
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · left
          refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ?_, ?_⟩
          · simpa [stepOneGraph, hu, hv] using huv
          · simp [Sym2.map_pair_eq]
        · right
          have hv_eq : v = Fin.last n := Fin.ext (by have := v.isLt; simp; omega)
          subst hv_eq
          simp only [stepOneGraph, hu, Fin.val_last, lt_irrefl, dite_true, dite_false] at huv
          rcases huv with h | h | h
          · left; have : u = a.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this]
          · right; left; have : u = b.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this]
          · right; right; have : u = c.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this]
        · right
          have hu_eq : u = Fin.last n := Fin.ext (by have := u.isLt; simp; omega)
          subst hu_eq
          simp only [stepOneGraph, hv, Fin.val_last, lt_irrefl, dite_true, dite_false] at huv
          rcases huv with h | h | h
          · left; have : v = a.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this, Sym2.eq_swap]
          · right; left; have : v = b.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this, Sym2.eq_swap]
          · right; right; have : v = c.castSucc := Fin.ext (congrArg (Fin.val : Fin n → ℕ) h); rw [this, Sym2.eq_swap]
        · simp [stepOneGraph, hu, hv] at huv
      · rintro (⟨e0, he0, heq⟩ | h | h | h)
        · induction e0 using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [stepOneGraph, x.isLt, y.isLt] using he0
            · simpa [stepOneGraph, x.isLt, y.isLt] using G.symm.symm _ _ he0
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [stepOneGraph, a.isLt]
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [stepOneGraph, b.isLt]
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [stepOneGraph, c.isLt]
  have hdisj : Disjoint (emb '' G.edgeSet) newEdges := by
    rw [Set.disjoint_left]
    rintro _ ⟨e0, _, rfl⟩ hnew
    induction e0 using Sym2.ind with
    | _ x y =>
      simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_pair_eq, newEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
      rcases hnew with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
      · exact Fin.castSucc_ne_last y h
      · exact Fin.castSucc_ne_last x h
      · exact Fin.castSucc_ne_last y h
      · exact Fin.castSucc_ne_last x h
      · exact Fin.castSucc_ne_last y h
      · exact Fin.castSucc_ne_last x h
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ emb.injective]
  have hnew_card : newEdges.ncard = 3 := by
    have h1 : s(a.castSucc, Fin.last n) ≠ s(b.castSucc, Fin.last n) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last a h1
    have h2 : s(a.castSucc, Fin.last n) ≠ s(c.castSucc, Fin.last n) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hca.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last a h1
    have h3 : s(b.castSucc, Fin.last n) ≠ s(c.castSucc, Fin.last n) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last b h1
    have hfin : (newEdges : Set (Sym2 (Fin (n + 1)))) =
        ({s(a.castSucc, Fin.last n), s(b.castSucc, Fin.last n), s(c.castSucc, Fin.last n)} :
          Finset (Sym2 (Fin (n + 1)))) := by
      ext x; simp [newEdges]
    rw [hfin, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_pair h3]
    simp [h1, h2]
  rw [hnew_card]

lemma stepOneState_exists {n r : ℕ} (S : PlanarTriState n (r + 1)) :
    ∃ S' : PlanarTriState (n + 1) (r + 3),
      S'.G = stepOneGraph S.G (S.faces 0).1 (S.faces 0).2.1 (S.faces 0).2.2 ∧
      S'.faces = stepOneFaces S.faces := by
  set a := (S.faces 0).1
  set b := (S.faces 0).2.1
  set c := (S.faces 0).2.2
  have hpos0 : 0 < orient (S.pts a) (S.pts b) (S.pts c) := S.hface_pos 0
  have hadj0 := S.hface_adj 0
  have hab : a ≠ b := S.G.ne_of_adj hadj0.1
  have hbc : b ≠ c := S.G.ne_of_adj hadj0.2.1
  have hca : c ≠ a := S.G.ne_of_adj hadj0.2.2
  set m := barycenter (S.pts a) (S.pts b) (S.pts c)
  have hm_in : m ∈ inOpenTri (S.pts a) (S.pts b) (S.pts c) := barycenter_mem_inOpenTri hpos0
  let pts' : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun u =>
    if hu : u.val < n then S.pts ⟨u.val, hu⟩ else m
  have hpts'_cast : ∀ u : Fin n, pts' u.castSucc = S.pts u := fun u => by
    simp [pts', u.isLt]
  have hpts'_last : pts' (Fin.last n) = m := by
    simp [pts']
  have hpts'_inj : Function.Injective pts' := by
    intro u v huv
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [pts', hu, hv, dite_true] at huv
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (S.pts.injective huv))
    · simp only [pts', hu, hv, dite_true, dite_false] at huv
      exact absurd (huv ▸ hm_in) (S.hface_pt 0 ⟨u.val, hu⟩)
    · simp only [pts', hu, hv, dite_true, dite_false] at huv
      exact absurd (huv.symm ▸ hm_in) (S.hface_pt 0 ⟨v.val, hv⟩)
    · exact Fin.ext (by omega)
  have hseg_am : openSegment ℝ (S.pts a) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) :=
    openSegment_barycenter_sub_inOpenTri hpos0
  have hseg_bm : openSegment ℝ (S.pts b) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) := by
    have hb_eq : barycenter (S.pts b) (S.pts c) (S.pts a) = m := by
      unfold m barycenter; congr 1; abel
    intro x hx
    rw [← hb_eq] at hx
    have h1 := openSegment_barycenter_sub_inOpenTri (by rw [orient_cyclic]; exact hpos0) hx
    exact inOpenTri_cyclic (inOpenTri_cyclic h1)
  have hseg_cm : openSegment ℝ (S.pts c) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) := by
    have hc_eq : barycenter (S.pts c) (S.pts a) (S.pts b) = m := by
      unfold m barycenter; congr 1; abel
    intro x hx
    rw [← hc_eq] at hx
    have h1 := openSegment_barycenter_sub_inOpenTri (by rw [orient_cyclic2]; exact hpos0) hx
    exact inOpenTri_cyclic h1
  have hsub_ab : inOpenTri (S.pts a) (S.pts b) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) :=
    subtri_ab_subset
  have hsub_bc : inOpenTri (S.pts b) (S.pts c) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) := by
    have hb_eq : barycenter (S.pts b) (S.pts c) (S.pts a) = m := by
      unfold m barycenter; congr 1; abel
    intro x hx; rw [← hb_eq] at hx
    exact inOpenTri_cyclic (inOpenTri_cyclic (subtri_ab_subset hx))
  have hsub_ca : inOpenTri (S.pts c) (S.pts a) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) := by
    have hc_eq : barycenter (S.pts c) (S.pts a) (S.pts b) = m := by
      unfold m barycenter; congr 1; abel
    intro x hx; rw [← hc_eq] at hx
    exact inOpenTri_cyclic (subtri_ab_subset hx)
  have hseg_new_sub : ∀ u : Fin n, (u = a ∨ u = b ∨ u = c) →
      openSegment ℝ (S.pts u) m ⊆ inOpenTri (S.pts a) (S.pts b) (S.pts c) := by
    rintro u (rfl | rfl | rfl)
    · exact hseg_am
    · exact hseg_bm
    · exact hseg_cm
  have hseg_new_disj : ∀ u v : Fin n, (u = a ∨ u = b ∨ u = c) → (v = a ∨ v = b ∨ v = c) →
      u ≠ v → Disjoint (openSegment ℝ (S.pts u) m) (openSegment ℝ (S.pts v) m) := by
    intro u v hu hv huv
    have h_bc : Disjoint (openSegment ℝ (S.pts b) m) (openSegment ℝ (S.pts c) m) := by
      have hb_eq : barycenter (S.pts b) (S.pts c) (S.pts a) = m := by
        unfold m barycenter; congr 1; abel
      rw [← hb_eq]
      exact openSegment_bary_disj_ab_b _ _ _ (by rw [orient_cyclic]; exact hpos0)
    have h_ca : Disjoint (openSegment ℝ (S.pts c) m) (openSegment ℝ (S.pts a) m) := by
      have hc_eq : barycenter (S.pts c) (S.pts a) (S.pts b) = m := by
        unfold m barycenter; congr 1; abel
      rw [← hc_eq]
      exact openSegment_bary_disj_ab_b _ _ _ (by rw [orient_cyclic2]; exact hpos0)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact openSegment_bary_disj_ab_b _ _ _ hpos0
    · exact h_ca.symm
    · exact (openSegment_bary_disj_ab_b _ _ _ hpos0).symm
    · exact absurd rfl huv
    · exact h_bc
    · exact h_ca
    · exact h_bc.symm
    · exact absurd rfl huv
  refine ⟨{
    G := stepOneGraph S.G a b c
    pts := ⟨pts', hpts'_inj⟩
    faces := stepOneFaces S.faces
    h3c := stepOneGraph_threeConnected hab hbc hca S.h3c
    hplane_v := fun u v w huv => by
      by_cases hu : u.val < n <;> by_cases hv : v.val < n
      · simp only [stepOneGraph, hu, hv, dite_true] at huv
        by_cases hw : w.val < n
        · simpa [pts', hu, hv, hw] using S.hplane_v ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ huv
        · intro hmem
          have hdisj := S.hface_edge 0 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
          rw [Set.disjoint_left] at hdisj
          exact hdisj (by simpa [pts', hu, hv, hw] using hmem) hm_in
      · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
        have hsub := hseg_new_sub ⟨u.val, hu⟩ huv
        by_cases hw : w.val < n
        · intro hmem
          have hmem' : S.pts ⟨w.val, hw⟩ ∈ inOpenTri (S.pts a) (S.pts b) (S.pts c) :=
            hsub (by simpa [pts', hu, hv, hw] using hmem)
          exact S.hface_pt 0 ⟨w.val, hw⟩ hmem'
        · intro hmem
          have hne : m ∉ openSegment ℝ (S.pts ⟨u.val, hu⟩) m := by
            intro hm'
            rcases hm' with ⟨s, t, hs, ht, hst, hcomb⟩
            have : s • (S.pts ⟨u.val, hu⟩ - m) = 0 := by
              have h1 : s • S.pts ⟨u.val, hu⟩ + t • m = (s + t) • m := by rw [hst, one_smul]; exact hcomb
              rw [add_smul] at h1
              have h2 : s • S.pts ⟨u.val, hu⟩ = s • m := add_right_cancel h1
              rw [smul_sub, h2, sub_self]
            have heq : S.pts ⟨u.val, hu⟩ = m := sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (ne_of_gt hs))
            exact S.hface_pt 0 ⟨u.val, hu⟩ (heq ▸ hm_in)
          exact hne (by simpa [pts', hu, hv, hw] using hmem)
      · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
        have hsub := hseg_new_sub ⟨v.val, hv⟩ huv
        by_cases hw : w.val < n
        · intro hmem
          rw [openSegment_symm] at hmem
          have hmem' : S.pts ⟨w.val, hw⟩ ∈ inOpenTri (S.pts a) (S.pts b) (S.pts c) :=
            hsub (by simpa [pts', hu, hv, hw] using hmem)
          exact S.hface_pt 0 ⟨w.val, hw⟩ hmem'
        · intro hmem
          rw [openSegment_symm] at hmem
          have hne : m ∉ openSegment ℝ (S.pts ⟨v.val, hv⟩) m := by
            intro hm'
            rcases hm' with ⟨s, t, hs, ht, hst, hcomb⟩
            have : s • (S.pts ⟨v.val, hv⟩ - m) = 0 := by
              have h1 : s • S.pts ⟨v.val, hv⟩ + t • m = (s + t) • m := by rw [hst, one_smul]; exact hcomb
              rw [add_smul] at h1
              have h2 : s • S.pts ⟨v.val, hv⟩ = s • m := add_right_cancel h1
              rw [smul_sub, h2, sub_self]
            have heq : S.pts ⟨v.val, hv⟩ = m := sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (ne_of_gt hs))
            exact S.hface_pt 0 ⟨v.val, hv⟩ (heq ▸ hm_in)
          exact hne (by simpa [pts', hu, hv, hw] using hmem)
      · simp [stepOneGraph, hu, hv] at huv
    hplane_e := fun u1 v1 u2 v2 h1 h2 hne => by
      dsimp only [Function.Embedding.coeFn_mk]
      by_cases hu1 : u1.val < n <;> by_cases hv1 : v1.val < n <;>
        by_cases hu2 : u2.val < n <;> by_cases hv2 : v2.val < n
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true] at h1 h2
        simpa [pts', hu1, hv1, hu2, hv2] using
          S.hplane_e ⟨u1.val, hu1⟩ ⟨v1.val, hv1⟩ ⟨u2.val, hu2⟩ ⟨v2.val, hv2⟩ h1 h2 (by
            rintro (⟨h_a, h_b⟩ | ⟨h_a, h_b⟩)
            · exact hne (Or.inl ⟨Fin.ext (congrArg (Fin.val : Fin n → ℕ) h_a), Fin.ext (congrArg (Fin.val : Fin n → ℕ) h_b)⟩)
            · exact hne (Or.inr ⟨Fin.ext (congrArg (Fin.val : Fin n → ℕ) h_a), Fin.ext (congrArg (Fin.val : Fin n → ℕ) h_b)⟩))
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        simpa [pts', hu1, hv1, hu2, hv2] using
          (S.hface_edge 0 ⟨u1.val, hu1⟩ ⟨v1.val, hv1⟩ h1).mono_right (hseg_new_sub ⟨u2.val, hu2⟩ h2)
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        rw [openSegment_symm (𝕜 := ℝ) (x := pts' u2)]
        simpa [pts', hu1, hv1, hu2, hv2] using
          (S.hface_edge 0 ⟨u1.val, hu1⟩ ⟨v1.val, hv1⟩ h1).mono_right (hseg_new_sub ⟨v2.val, hv2⟩ h2)
      · simp [stepOneGraph, hu2, hv2] at h2
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        simpa [pts', hu1, hv1, hu2, hv2] using
          ((S.hface_edge 0 ⟨u2.val, hu2⟩ ⟨v2.val, hv2⟩ h2).mono_right (hseg_new_sub ⟨u1.val, hu1⟩ h1)).symm
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        have hneq : (⟨u1.val, hu1⟩ : Fin n) ≠ ⟨u2.val, hu2⟩ := by
          intro heq
          apply hne; left
          exact ⟨Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq), Fin.ext (by omega)⟩
        simpa [pts', hu1, hv1, hu2, hv2] using hseg_new_disj ⟨u1.val, hu1⟩ ⟨u2.val, hu2⟩ h1 h2 hneq
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        have hneq : (⟨u1.val, hu1⟩ : Fin n) ≠ ⟨v2.val, hv2⟩ := by
          intro heq
          apply hne; right
          exact ⟨Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq), Fin.ext (by omega)⟩
        rw [openSegment_symm (𝕜 := ℝ) (x := pts' u2)]
        simpa [pts', hu1, hv1, hu2, hv2] using hseg_new_disj ⟨u1.val, hu1⟩ ⟨v2.val, hv2⟩ h1 h2 hneq
      · simp [stepOneGraph, hu2, hv2] at h2
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        rw [openSegment_symm (𝕜 := ℝ) (x := pts' u1)]
        simpa [pts', hu1, hv1, hu2, hv2] using
          ((S.hface_edge 0 ⟨u2.val, hu2⟩ ⟨v2.val, hv2⟩ h2).mono_right (hseg_new_sub ⟨v1.val, hv1⟩ h1)).symm
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        have hneq : (⟨v1.val, hv1⟩ : Fin n) ≠ ⟨u2.val, hu2⟩ := by
          intro heq
          apply hne; right
          exact ⟨Fin.ext (by omega), Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)⟩
        rw [openSegment_symm (𝕜 := ℝ) (x := pts' u1)]
        simpa [pts', hu1, hv1, hu2, hv2] using hseg_new_disj ⟨v1.val, hv1⟩ ⟨u2.val, hu2⟩ h1 h2 hneq
      · simp only [stepOneGraph, hu1, hv1, hu2, hv2, dite_true, dite_false] at h1 h2
        have hneq : (⟨v1.val, hv1⟩ : Fin n) ≠ ⟨v2.val, hv2⟩ := by
          intro heq
          apply hne; left
          exact ⟨Fin.ext (by omega), Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)⟩
        rw [openSegment_symm (𝕜 := ℝ) (x := pts' u1), openSegment_symm (𝕜 := ℝ) (x := pts' u2)]
        simpa [pts', hu1, hv1, hu2, hv2] using hseg_new_disj ⟨v1.val, hv1⟩ ⟨v2.val, hv2⟩ h1 h2 hneq
      · simp [stepOneGraph, hu2, hv2] at h2
      · simp [stepOneGraph, hu1, hv1] at h1
      · simp [stepOneGraph, hu1, hv1] at h1
      · simp [stepOneGraph, hu1, hv1] at h1
      · simp [stepOneGraph, hu1, hv1] at h1
    hedges := by
      rw [stepOneGraph_edgeSet_ncard hab hbc hca, S.hedges]
      have := S.h3c.1; omega
    hface_pos := fun i => by
      dsimp only [stepOneFaces]
      split_ifs with h0 h1 h2
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact hm_in.1
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact hm_in.2.1
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact hm_in.2.2
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast]
        exact S.hface_pos ⟨i.val - 2, by omega⟩
    hface_adj := fun i => by
      dsimp only [stepOneFaces]
      split_ifs with h0 h1 h2
      · refine ⟨?_, ?_, ?_⟩ <;> simp [stepOneGraph, a, b, c, hadj0.1]
      · refine ⟨?_, ?_, ?_⟩ <;> simp [stepOneGraph, a, b, c, hadj0.2.1]
      · refine ⟨?_, ?_, ?_⟩ <;> simp [stepOneGraph, a, b, c, hadj0.2.2]
      · have hfa := S.hface_adj ⟨i.val - 2, by omega⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [stepOneGraph, hfa.1, hfa.2.1, hfa.2.2]
    hface_pt := fun i v hv => by
      dsimp only [stepOneFaces] at hv
      split_ifs at hv with h0 h1 h2
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last] at hv
        by_cases hvn : v.val < n
        · simp only [pts', hvn, dite_true] at hv
          exact S.hface_pt 0 ⟨v.val, hvn⟩ (hsub_ab hv)
        · simp only [pts', hvn, dite_false] at hv
          have := hv.2.1; rw [orient_self_right] at this; linarith
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last] at hv
        by_cases hvn : v.val < n
        · simp only [pts', hvn, dite_true] at hv
          exact S.hface_pt 0 ⟨v.val, hvn⟩ (hsub_bc hv)
        · simp only [pts', hvn, dite_false] at hv
          have := hv.2.1; rw [orient_self_right] at this; linarith
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last] at hv
        by_cases hvn : v.val < n
        · simp only [pts', hvn, dite_true] at hv
          exact S.hface_pt 0 ⟨v.val, hvn⟩ (hsub_ca hv)
        · simp only [pts', hvn, dite_false] at hv
          have := hv.2.1; rw [orient_self_right] at this; linarith
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast] at hv
        by_cases hvn : v.val < n
        · simp only [pts', hvn, dite_true] at hv
          exact S.hface_pt ⟨i.val - 2, by omega⟩ ⟨v.val, hvn⟩ hv
        · simp only [pts', hvn, dite_false] at hv
          have hdisj := S.hface_disj 0 ⟨i.val - 2, by omega⟩ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
          exact Set.disjoint_left.mp hdisj hm_in hv
    hface_edge := fun i u v huv => by
      have hnew_disj_sub : ∀ (w : Fin n), (w = a ∨ w = b ∨ w = c) →
          Disjoint (openSegment ℝ (S.pts w) m) (inOpenTri (S.pts a) (S.pts b) m) ∧
          Disjoint (openSegment ℝ (S.pts w) m) (inOpenTri (S.pts b) (S.pts c) m) ∧
          Disjoint (openSegment ℝ (S.pts w) m) (inOpenTri (S.pts c) (S.pts a) m) := by
        have hb_eq : barycenter (S.pts b) (S.pts c) (S.pts a) = m := by
          unfold m barycenter; congr 1; abel
        have hc_eq : barycenter (S.pts c) (S.pts a) (S.pts b) = m := by
          unfold m barycenter; congr 1; abel
        have h_ab_1 := openSegment_bary_disj_subtri_ab (S.pts a) (S.pts b) (S.pts c)
        have h_ab_2 := openSegment_bary_disj_subtri_bc (S.pts a) (S.pts b) (S.pts c)
        have h_ab_3 : Disjoint (openSegment ℝ (S.pts a) m) (inOpenTri (S.pts c) (S.pts a) m) := by
          rw [Set.disjoint_left]; intro x hx1 hx2
          have h0 := orient_openSegment_zero hx1
          have h1 := hx2.2.1; linarith
        have h_bc_1 : Disjoint (openSegment ℝ (S.pts b) m) (inOpenTri (S.pts a) (S.pts b) m) := by
          rw [Set.disjoint_left]; intro x hx1 hx2
          have h0 := orient_openSegment_zero hx1
          have h1 := hx2.2.1; linarith
        have h_bc_2 : Disjoint (openSegment ℝ (S.pts b) m) (inOpenTri (S.pts b) (S.pts c) m) := by
          rw [← hb_eq]; exact openSegment_bary_disj_subtri_ab (S.pts b) (S.pts c) (S.pts a)
        have h_bc_3 : Disjoint (openSegment ℝ (S.pts b) m) (inOpenTri (S.pts c) (S.pts a) m) := by
          rw [← hb_eq]; exact openSegment_bary_disj_subtri_bc (S.pts b) (S.pts c) (S.pts a)
        have h_ca_1 : Disjoint (openSegment ℝ (S.pts c) m) (inOpenTri (S.pts a) (S.pts b) m) := by
          rw [← hc_eq]; exact openSegment_bary_disj_subtri_bc (S.pts c) (S.pts a) (S.pts b)
        have h_ca_2 : Disjoint (openSegment ℝ (S.pts c) m) (inOpenTri (S.pts b) (S.pts c) m) := by
          rw [Set.disjoint_left]; intro x hx1 hx2
          have h0 := orient_openSegment_zero hx1
          have h1 := hx2.2.1; linarith
        have h_ca_3 : Disjoint (openSegment ℝ (S.pts c) m) (inOpenTri (S.pts c) (S.pts a) m) := by
          rw [← hc_eq]; exact openSegment_bary_disj_subtri_ab (S.pts c) (S.pts a) (S.pts b)
        rintro w (rfl | rfl | rfl)
        · exact ⟨h_ab_1, h_ab_2, h_ab_3⟩
        · exact ⟨h_bc_1, h_bc_2, h_bc_3⟩
        · exact ⟨h_ca_1, h_ca_2, h_ca_3⟩
      dsimp only [stepOneFaces]
      split_ifs with h0 h1 h2
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · simp only [stepOneGraph, hu, hv, dite_true] at huv
          simpa [pts', hu, hv] using (S.hface_edge 0 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv).mono_right hsub_ab
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨u.val, hu⟩ huv).1
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          rw [openSegment_symm]
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨v.val, hv⟩ huv).1
        · simp [stepOneGraph, hu, hv] at huv
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · simp only [stepOneGraph, hu, hv, dite_true] at huv
          simpa [pts', hu, hv] using (S.hface_edge 0 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv).mono_right hsub_bc
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨u.val, hu⟩ huv).2.1
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          rw [openSegment_symm]
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨v.val, hv⟩ huv).2.1
        · simp [stepOneGraph, hu, hv] at huv
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · simp only [stepOneGraph, hu, hv, dite_true] at huv
          simpa [pts', hu, hv] using (S.hface_edge 0 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv).mono_right hsub_ca
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨u.val, hu⟩ huv).2.2
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          rw [openSegment_symm]
          simpa [pts', hu, hv] using (hnew_disj_sub ⟨v.val, hv⟩ huv).2.2
        · simp [stepOneGraph, hu, hv] at huv
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast]
        have hne0 : (0 : Fin (r + 1)) ≠ ⟨i.val - 2, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · simp only [stepOneGraph, hu, hv, dite_true] at huv
          simpa [pts', hu, hv] using S.hface_edge ⟨i.val - 2, by omega⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          simpa [pts', hu, hv] using (S.hface_disj 0 ⟨i.val - 2, by omega⟩ hne0).mono_left (hseg_new_sub ⟨u.val, hu⟩ huv)
        · simp only [stepOneGraph, hu, hv, dite_true, dite_false] at huv
          rw [openSegment_symm]
          simpa [pts', hu, hv] using (S.hface_disj 0 ⟨i.val - 2, by omega⟩ hne0).mono_left (hseg_new_sub ⟨v.val, hv⟩ huv)
        · simp [stepOneGraph, hu, hv] at huv
    hface_disj := fun i j hij => by
      have hb_eq : barycenter (S.pts b) (S.pts c) (S.pts a) = m := by
        unfold m barycenter; congr 1; abel
      have hc_eq : barycenter (S.pts c) (S.pts a) (S.pts b) = m := by
        unfold m barycenter; congr 1; abel
      have hd_ab_bc : Disjoint (inOpenTri (S.pts a) (S.pts b) m) (inOpenTri (S.pts b) (S.pts c) m) :=
        subtri_disj_ab_bc _ _ _
      have hd_bc_ca : Disjoint (inOpenTri (S.pts b) (S.pts c) m) (inOpenTri (S.pts c) (S.pts a) m) := by
        rw [← hb_eq]; exact subtri_disj_ab_bc _ _ _
      have hd_ca_ab : Disjoint (inOpenTri (S.pts c) (S.pts a) m) (inOpenTri (S.pts a) (S.pts b) m) := by
        rw [← hc_eq]; exact subtri_disj_ab_bc _ _ _
      dsimp only [stepOneFaces]
      split_ifs with hi0 hi1 hi2 hj0 hj1 hj2
      · exact absurd (Fin.ext (by omega)) hij
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_ab_bc
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_ca_ab.symm
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj 0 ⟨j.val - 2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_left hsub_ab
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_ab_bc.symm
      · exact absurd (Fin.ext (by omega)) hij
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_bc_ca
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj 0 ⟨j.val - 2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_left hsub_bc
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_ca_ab
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]; exact hd_bc_ca.symm
      · exact absurd (Fin.ext (by omega)) hij
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj 0 ⟨j.val - 2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_left hsub_ca
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj ⟨i.val - 2, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_right hsub_ab
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj ⟨i.val - 2, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_right hsub_bc
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast, hpts'_last]
        exact (S.hface_disj ⟨i.val - 2, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).mono_right hsub_ca
      · simp only [Function.Embedding.coeFn_mk, hpts'_cast]
        exact S.hface_disj ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; exact hij (Fin.ext (by omega)))
  }, rfl, rfl⟩

lemma dropFaceState {n r : ℕ} (S : PlanarTriState n (r + 1)) :
    ∃ S' : PlanarTriState n r, S'.G = S.G ∧ S'.faces = fun i => S.faces i.succ :=
  ⟨{
    G := S.G
    pts := S.pts
    faces := fun i => S.faces i.succ
    h3c := S.h3c
    hplane_v := S.hplane_v
    hplane_e := S.hplane_e
    hedges := S.hedges
    hface_pos := fun i => S.hface_pos i.succ
    hface_adj := fun i => S.hface_adj i.succ
    hface_pt := fun i => S.hface_pt i.succ
    hface_edge := fun i => S.hface_edge i.succ
    hface_disj := fun i j hij => S.hface_disj i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  }, rfl, rfl⟩

lemma stackGraph_valid {n r s : ℕ} (S : PlanarTriState n r) (F : TForest r s) :
    ThreeConnected (stackGraph S.G S.faces F) ∧
    HasPlaneDrawing (stackGraph S.G S.faces F) ∧
    (stackGraph S.G S.faces F).edgeSet.ncard = 3 * (n + s) - 6 := by
  induction F generalizing n with
  | nil =>
    exact ⟨S.h3c, ⟨S.pts, S.hplane_v, S.hplane_e⟩, S.hedges⟩
  | skip t ih =>
    obtain ⟨S', hG, hF⟩ := dropFaceState S
    simpa [stackGraph, hG, hF] using ih S'
  | split t ih =>
    obtain ⟨S', hG, hF⟩ := stepOneState_exists S
    have hih := ih S'
    rw [hG, hF] at hih
    dsimp only [stackGraph]
    refine ⟨threeConnected_of_iso (castGraphIso (Nat.succ_add n _) _) hih.1,
            hasPlaneDrawing_of_iso (castGraphIso (Nat.succ_add n _) _) hih.2.1, ?_⟩
    rw [edgeSet_ncard_of_iso (castGraphIso (Nat.succ_add n _) _), hih.2.2]
    omega

/-! ### Part 4: Iterative Degree-3 Peeling (core4), Rigidity, and Automorphism Bounds -/

open Classical in
noncomputable def core4Step {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => 4 ≤ (S.filter (G.Adj v)).card

open Classical in
noncomputable def core4 {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (core4Step G)^[n] Finset.univ

open Classical in
lemma core4Step_subset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    core4Step G S ⊆ S :=
  Finset.filter_subset _ _

open Classical in
lemma core4Step_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    core4Step G S₁ ⊆ core4Step G S₂ := by
  intro v hv
  simp only [core4Step, Finset.mem_filter] at hv ⊢
  refine ⟨h hv.1, le_trans hv.2 (Finset.card_le_card ?_)⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

open Classical in
lemma core4Step_iter_anti {n : ℕ} (G : SimpleGraph (Fin n)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (core4Step G)^[k₂] Finset.univ ⊆ (core4Step G)^[k₁] Finset.univ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega, Function.iterate_succ_apply']
    exact (core4Step_subset G _).trans ih

open Classical in
lemma core4Step_map {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
    (φ : G₁ ≃g G₂) (S : Finset (Fin m)) :
    (core4Step G₁ S).map φ.toEquiv.toEmbedding = core4Step G₂ (S.map φ.toEquiv.toEmbedding) := by
  ext y
  simp only [core4Step, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, ⟨hxS, hdeg⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    have hnb : (S.filter (G₁.Adj x)).map φ.toEquiv.toEmbedding =
        (S.map φ.toEquiv.toEmbedding).filter (G₂.Adj (φ.toEquiv x)) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, ⟨hwS, hxw⟩, rfl⟩
        exact ⟨⟨w, hwS, rfl⟩, φ.map_rel_iff.mpr hxw⟩
      · rintro ⟨⟨w, hwS, rfl⟩, hxw⟩
        exact ⟨w, ⟨hwS, φ.map_rel_iff.mp hxw⟩, rfl⟩
    rw [← hnb, Finset.card_map]
    exact hdeg
  · rintro ⟨⟨x, hxS, rfl⟩, hdeg⟩
    refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
    have hnb : (S.filter (G₁.Adj x)).map φ.toEquiv.toEmbedding =
        (S.map φ.toEquiv.toEmbedding).filter (G₂.Adj (φ.toEquiv x)) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, ⟨hwS, hxw⟩, rfl⟩
        exact ⟨⟨w, hwS, rfl⟩, φ.map_rel_iff.mpr hxw⟩
      · rintro ⟨⟨w, hwS, rfl⟩, hxw⟩
        exact ⟨w, ⟨hwS, φ.map_rel_iff.mp hxw⟩, rfl⟩
    rw [← hnb, Finset.card_map] at hdeg
    exact hdeg

open Classical in
lemma core4_map {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
    (core4 G₁).map φ.toEquiv.toEmbedding = core4 G₂ := by
  unfold core4
  suffices ∀ k, ((core4Step G₁)^[k] Finset.univ).map φ.toEquiv.toEmbedding =
      (core4Step G₂)^[k] Finset.univ from this n
  intro k
  induction k with
  | zero =>
    ext y; simp only [Function.iterate_zero, id_eq, Finset.mem_map, Finset.mem_univ,
      Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨φ.symm y, φ.apply_symm_apply y⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', core4Step_map φ, ih]

open Classical in
lemma core4_card_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
    (core4 G₁).card = (core4 G₂).card := by
  rw [← core4_map φ, Finset.card_map]

open Classical in
noncomputable def core4_induce_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
    G₁.induce (core4 G₁ : Set (Fin n)) ≃g G₂.induce (core4 G₂ : Set (Fin n)) where
  toEquiv :=
    { toFun := fun x => ⟨φ x.1, by
        have h := core4_map φ
        rw [← h]
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := fun y => ⟨φ.symm y.1, by
        have h := core4_map φ.symm
        have hy : y.1 ∈ core4 G₂ := Finset.mem_coe.mp y.2
        have hmem : φ.symm y.1 ∈ (core4 G₂).map φ.symm.toEquiv.toEmbedding :=
          Finset.mem_map.mpr ⟨y.1, hy, rfl⟩
        rw [h] at hmem
        exact Finset.mem_coe.mpr hmem⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  map_rel_iff' := by intro x y; exact φ.map_rel_iff

lemma stackGraph_adj_castLE {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s) (u v : Fin n) :
    (stackGraph G faces F).Adj
      (Fin.castLE (Nat.le_add_right n s) u) (Fin.castLE (Nat.le_add_right n s) v) ↔ G.Adj u v := by
  induction F generalizing n with
  | nil => rfl
  | skip t ih => exact ih G (fun i => faces i.succ) u v
  | split t ih =>
    rename_i r' s'
    dsimp only [stackGraph, castGraph]
    have h1 := ih (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
      (stepOneFaces faces) u.castSucc v.castSucc
    have hu : (Fin.castLE (Nat.le_add_right n (s' + 1)) u).cast (Nat.succ_add n s').symm =
        Fin.castLE (Nat.le_add_right (n + 1) s') u.castSucc := Fin.ext rfl
    have hv : (Fin.castLE (Nat.le_add_right n (s' + 1)) v).cast (Nat.succ_add n s').symm =
        Fin.castLE (Nat.le_add_right (n + 1) s') v.castSucc := Fin.ext rfl
    rw [hu, hv, h1]
    simp [stepOneGraph, u.isLt, v.isLt]

open Classical in
lemma stackGraph_new_back_deg {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s)
    (w : Fin (n + s)) (hw : n ≤ w.val) :
    (Finset.univ.filter fun u : Fin (n + s) =>
      u.val < w.val ∧ (stackGraph G faces F).Adj w u).card ≤ 3 := by
  induction F generalizing n with
  | nil => omega
  | skip t ih => exact ih G (fun i => faces i.succ) w hw
  | split t ih =>
    rename_i r' s'
    by_cases hwn : w.val = n
    · have hsub : (Finset.univ.filter fun u : Fin (n + (s' + 1)) =>
          u.val < w.val ∧ (stackGraph G faces (.split t)).Adj w u) ⊆
          {Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).1,
           Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.1,
           Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.2} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu_lt : u.val < n := by omega
        have hadj := hu.2
        dsimp only [stackGraph, castGraph] at hadj
        have hw_eq : w.cast (Nat.succ_add n s').symm =
            Fin.castLE (Nat.le_add_right (n + 1) s') (Fin.last n) := Fin.ext (by simp [hwn])
        have hu_eq : u.cast (Nat.succ_add n s').symm =
            Fin.castLE (Nat.le_add_right (n + 1) s') (⟨u.val, hu_lt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hw_eq, hu_eq, stackGraph_adj_castLE] at hadj
        simp only [stepOneGraph, Fin.val_last, lt_irrefl, Fin.val_castSucc, hu_lt,
          dite_false, dite_true] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with h | h | h
        · left; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · right; left; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · right; right; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      refine le_trans (Finset.card_le_card hsub) ?_
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
    · have hw1 : n + 1 ≤ w.val := by omega
      let w' : Fin ((n + 1) + s') := w.cast (Nat.succ_add n s').symm
      have hih := ih (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
        (stepOneFaces faces) w' (by simpa [w'] using hw1)
      have hcard_eq :
          (Finset.univ.filter fun u : Fin (n + (s' + 1)) =>
            u.val < w.val ∧ (stackGraph G faces (.split t)).Adj w u).card =
          (Finset.univ.filter fun u : Fin ((n + 1) + s') =>
            u.val < w'.val ∧ (stackGraph (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
              (stepOneFaces faces) t).Adj w' u).card := by
        refine Finset.card_bij (fun u _ => u.cast (Nat.succ_add n s').symm) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨hu.1, hu.2⟩
        · intro u₁ _ u₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨u.cast (Nat.succ_add n s'), ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hu.1, by simpa [stackGraph, castGraph, w'] using hu.2⟩
      rw [hcard_eq]; exact hih

open Classical in
lemma core4_stackGraph_subset {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s) :
    ∀ k ≤ s, ∀ w : Fin (n + s), n + s - k ≤ w.val →
      w ∉ (core4Step (stackGraph G faces F))^[k] Finset.univ := by
  intro k hk
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply']
    intro hmem
    simp only [core4Step, Finset.mem_filter] at hmem
    have hsub : (((core4Step (stackGraph G faces F))^[k] Finset.univ).filter
        ((stackGraph G faces F).Adj w)) ⊆
        (Finset.univ.filter fun u : Fin (n + s) =>
          u.val < w.val ∧ (stackGraph G faces F).Adj w u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨?_, hu.2⟩
      by_contra hge
      push_neg at hge
      by_cases heq : u = w
      · subst heq; exact (stackGraph G faces F).loopless.irrefl _ hu.2
      · have hgt : w.val < u.val := by
          have : u.val ≠ w.val := fun h => heq (Fin.ext h)
          omega
        exact ih (by omega) u (by omega) hu.1
    have hle := le_trans hmem.2 (Finset.card_le_card hsub)
    have hdeg := stackGraph_new_back_deg G faces F w (by omega)
    omega

open Classical in
lemma core4_stackGraph_eq_base {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s)
    (hmin : ∀ v : Fin n, 4 ≤ G.degree v) :
    core4 (stackGraph G faces F) = Finset.univ.filter (fun w : Fin (n + s) => w.val < n) := by
  apply Finset.Subset.antisymm
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hsub := core4Step_iter_anti (stackGraph G faces F) (Nat.le_add_left s n) hw
    exact core4_stackGraph_subset G faces F s le_rfl w (by omega) hsub
  · suffices ∀ k, Finset.univ.filter (fun w : Fin (n + s) => w.val < n) ⊆
        (core4Step (stackGraph G faces F))^[k] Finset.univ from this (n + s)
    intro k
    induction k with
    | zero => intro w _; exact Finset.mem_univ w
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      simp only [core4Step, Finset.mem_filter]
      refine ⟨ih hw, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      let v : Fin n := ⟨w.val, hw⟩
      have hcard_ge : G.degree v ≤
          (((core4Step (stackGraph G faces F))^[k] Finset.univ).filter
            ((stackGraph G faces F).Adj w)).card := by
        rw [SimpleGraph.degree]
        have hmap : (G.neighborFinset v).map (Fin.castLEEmb (Nat.le_add_right n s)) ⊆
            ((core4Step (stackGraph G faces F))^[k] Finset.univ).filter
              ((stackGraph G faces F).Adj w) := by
          intro x hx
          simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.castLEEmb_apply] at hx
          rcases hx with ⟨u, hvu, rfl⟩
          simp only [Finset.mem_filter]
          refine ⟨ih (by simp [u.isLt]), ?_⟩
          have hw_eq : w = Fin.castLE (Nat.le_add_right n s) v := Fin.ext rfl
          rw [hw_eq, stackGraph_adj_castLE]
          exact hvu
        simpa [Finset.card_map] using Finset.card_le_card hmap
      exact le_trans (hmin v) hcard_ge

open Classical in
lemma core4_stackGraph_k4_empty {s : ℕ} (F : TForest 3 s) :
    core4 (stackGraph (graphOfEdges k4Edges (validBaseSpec_hElt k4_valid)) k4Faces F) = ∅ := by
  let G0 := graphOfEdges k4Edges (validBaseSpec_hElt k4_valid)
  let Gs := stackGraph G0 k4Faces F
  have hs_sub : (core4Step Gs)^[s] Finset.univ ⊆
      Finset.univ.filter (fun w : Fin (4 + s) => w.val < 4) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    exact core4_stackGraph_subset G0 k4Faces F s le_rfl w (by omega) hw
  have hs1_empty : (core4Step Gs)^[s + 1] Finset.univ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    simp only [core4Step, Finset.mem_filter] at hw
    have hw4 : w.val < 4 := by
      have := hs_sub hw.1; simpa using this
    have hnb_sub : (((core4Step Gs)^[s] Finset.univ).filter (Gs.Adj w)) ⊆
        (Finset.univ.filter (fun u : Fin (4 + s) => u.val < 4)).erase w := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      rw [Finset.mem_erase]
      refine ⟨fun h => Gs.loopless.irrefl w (h ▸ hu.2), hs_sub hu.1⟩
    have hcard_base : (Finset.univ.filter (fun u : Fin (4 + s) => u.val < 4)).card = 4 := by
      have hbij : (Finset.univ : Finset (Fin 4)).map (Fin.castLEEmb (Nat.le_add_right 4 s)) =
          Finset.univ.filter (fun u : Fin (4 + s) => u.val < 4) := by
        ext u; simp only [Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and,
          Finset.mem_filter]
        exact ⟨fun ⟨x, hx⟩ => hx ▸ x.isLt, fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩⟩
      rw [← hbij, Finset.card_map, Finset.card_fin]
    have herase : ((Finset.univ.filter (fun u : Fin (4 + s) => u.val < 4)).erase w).card = 3 := by
      rw [Finset.card_erase_of_mem (by simp [hw4]), hcard_base]
    have := le_trans hw.2 (Finset.card_le_card hnb_sub)
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have h1 := core4Step_iter_anti Gs (show s + 1 ≤ 4 + s by omega) hw
  rw [hs1_empty] at h1
  exact Finset.notMem_empty w h1

open Classical in
noncomputable def core4_stackGraph_base_iso {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s)
    (hmin : ∀ v : Fin n, 4 ≤ G.degree v) :
    G ≃g (stackGraph G faces F).induce (core4 (stackGraph G faces F) : Set (Fin (n + s))) where
  toEquiv :=
    { toFun := fun u => ⟨Fin.castLE (Nat.le_add_right n s) u, by
        rw [core4_stackGraph_eq_base G faces F hmin]
        exact Finset.mem_coe.mpr (by simp [u.isLt])⟩
      invFun := fun x => ⟨x.1.val, by
        have hx : x.1 ∈ Finset.univ.filter (fun w : Fin (n + s) => w.val < n) :=
          (core4_stackGraph_eq_base G faces F hmin) ▸ Finset.mem_coe.mp x.2
        simpa using hx⟩
      left_inv := fun u => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  map_rel_iff' := by
    intro u v
    exact stackGraph_adj_castLE G faces F u v

/-! ### Part 4b: Face Distinctness and Isomorphism Rigidity -/

def FacesDistinct {n r : ℕ} (faces : Fin r → Fin n × Fin n × Fin n) : Prop :=
  (∀ i, (faces i).1 ≠ (faces i).2.1 ∧ (faces i).2.1 ≠ (faces i).2.2 ∧ (faces i).2.2 ≠ (faces i).1) ∧
  ∀ i j, i ≠ j →
    ({(faces i).1, (faces i).2.1, (faces i).2.2} : Finset (Fin n)) ≠
    {(faces j).1, (faces j).2.1, (faces j).2.2}

lemma planarTriState_facesDistinct {n r : ℕ} (S : PlanarTriState n r) :
    FacesDistinct S.faces := by
  refine ⟨fun i => ?_, fun i j hij heq => ?_⟩
  · have h := S.hface_adj i
    exact ⟨S.G.ne_of_adj h.1, S.G.ne_of_adj h.2.1, S.G.ne_of_adj h.2.2⟩
  · -- Barycenter of faces i equals barycenter of faces j if their vertex sets are equal!
    set a1 := (S.faces i).1; set b1 := (S.faces i).2.1; set c1 := (S.faces i).2.2
    set a2 := (S.faces j).1; set b2 := (S.faces j).2.1; set c2 := (S.faces j).2.2
    have h1 := S.hface_adj i
    have h1ab : a1 ≠ b1 := S.G.ne_of_adj h1.1
    have h1bc : b1 ≠ c1 := S.G.ne_of_adj h1.2.1
    have h1ca : c1 ≠ a1 := S.G.ne_of_adj h1.2.2
    have h2 := S.hface_adj j
    have h2ab : a2 ≠ b2 := S.G.ne_of_adj h2.1
    have h2bc : b2 ≠ c2 := S.G.ne_of_adj h2.2.1
    have h2ca : c2 ≠ a2 := S.G.ne_of_adj h2.2.2
    have hsum : S.pts a1 + S.pts b1 + S.pts c1 = S.pts a2 + S.pts b2 + S.pts c2 := by
      have h1sum : ∑ x ∈ ({a1, b1, c1} : Finset (Fin n)), S.pts x = S.pts a1 + S.pts b1 + S.pts c1 := by
        rw [Finset.sum_insert (by simp [h1ab, h1ca.symm]), Finset.sum_pair h1bc]; abel
      have h2sum : ∑ x ∈ ({a2, b2, c2} : Finset (Fin n)), S.pts x = S.pts a2 + S.pts b2 + S.pts c2 := by
        rw [Finset.sum_insert (by simp [h2ab, h2ca.symm]), Finset.sum_pair h2bc]; abel
      rw [← h1sum, ← h2sum, heq]
    have hbary : barycenter (S.pts a1) (S.pts b1) (S.pts c1) =
        barycenter (S.pts a2) (S.pts b2) (S.pts c2) := by
      unfold barycenter; rw [hsum]
    have hm1 := barycenter_mem_inOpenTri (S.hface_pos i)
    have hm2 := barycenter_mem_inOpenTri (S.hface_pos j)
    rw [← hbary] at hm2
    exact Set.disjoint_left.mp (S.hface_disj i j hij) hm1 hm2

lemma facesDistinct_drop {n r : ℕ} {faces : Fin (r + 1) → Fin n × Fin n × Fin n}
    (h : FacesDistinct faces) : FacesDistinct (fun i : Fin r => faces i.succ) :=
  ⟨fun i => h.1 i.succ, fun i j hij => h.2 i.succ j.succ (fun heq => hij (Fin.succ_injective _ heq))⟩

lemma facesDistinct_stepOne {n r : ℕ} {faces : Fin (r + 1) → Fin n × Fin n × Fin n}
    (h : FacesDistinct faces) : FacesDistinct (stepOneFaces faces) := by
  set a := (faces 0).1; set b := (faces 0).2.1; set c := (faces 0).2.2
  have h0 := h.1 0
  have hcast_ne_last : ∀ x : Fin n, x.castSucc ≠ Fin.last n := Fin.castSucc_ne_last
  have hlast_ne_cast : ∀ x : Fin n, Fin.last n ≠ x.castSucc := fun x => (Fin.castSucc_ne_last x).symm
  refine ⟨fun i => ?_, fun i j hij heq => ?_⟩
  · dsimp only [stepOneFaces]
    split_ifs with h0i h1i h2i
    · exact ⟨fun hx => h0.1 (Fin.castSucc_injective _ hx), hcast_ne_last _, hlast_ne_cast _⟩
    · exact ⟨fun hx => h0.2.1 (Fin.castSucc_injective _ hx), hcast_ne_last _, hlast_ne_cast _⟩
    · exact ⟨fun hx => h0.2.2 (Fin.castSucc_injective _ hx), hcast_ne_last _, hlast_ne_cast _⟩
    · have hi := h.1 ⟨i.val - 2, by omega⟩
      exact ⟨fun hx => hi.1 (Fin.castSucc_injective _ hx),
             fun hx => hi.2.1 (Fin.castSucc_injective _ hx),
             fun hx => hi.2.2 (Fin.castSucc_injective _ hx)⟩
  · have hmem_last : ∀ k : Fin (r + 3),
        Fin.last n ∈ ({(stepOneFaces faces k).1, (stepOneFaces faces k).2.1, (stepOneFaces faces k).2.2} : Finset (Fin (n + 1))) ↔
        k.val < 3 := by
      intro k
      dsimp only [stepOneFaces]
      split_ifs with hk0 hk1 hk2
      · simp [hk0]
      · simp [hk1]
      · simp [hk2]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | h1 | h1) <;> exact absurd h1.symm (Fin.castSucc_ne_last _)
        · intro hk; omega
    dsimp only [stepOneFaces] at heq
    split_ifs at heq with hi0 hi1 hi2 hj0 hj1 hj2
    · exact hij (Fin.ext (by omega))
    · have : c.castSucc ∈ ({a.castSucc, b.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [heq]; simp [a, b, c]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.2.2 (Fin.castSucc_injective _ h1)
      · exact h0.2.1.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · have : b.castSucc ∈ ({c.castSucc, a.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [← heq]; simp [a, b, c]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.2.1 (Fin.castSucc_injective _ h1)
      · exact h0.1.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · have : a.castSucc ∈ ({b.castSucc, c.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [heq]; simp [a]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.1 (Fin.castSucc_injective _ h1)
      · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · exact hij (Fin.ext (by omega))
    · have : a.castSucc ∈ ({b.castSucc, c.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [heq]; simp [a, b, c]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.1 (Fin.castSucc_injective _ h1)
      · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · have : b.castSucc ∈ ({c.castSucc, a.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [heq]; simp [a, b, c]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.2.1 (Fin.castSucc_injective _ h1)
      · exact h0.1.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · have : a.castSucc ∈ ({b.castSucc, c.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [← heq]; simp [a]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact h0.1 (Fin.castSucc_injective _ h1)
      · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · exact hij (Fin.ext (by omega))
    · have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨j.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.1.castSucc,
          (faces ⟨i.val - 2, by omega⟩).2.2.castSucc} : Finset (Fin (n + 1))) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 <;> exact Fin.castSucc_ne_last _ h1.symm
    · apply h.2 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
        (by intro h'; have := congrArg Fin.val h'; dsimp at this; exact hij (Fin.ext (by omega)))
      ext x
      have hx := Finset.ext_iff.mp heq x.castSucc
      simpa [(Fin.castSucc_injective n).eq_iff] using hx

lemma stackGraph_new_nb_in_face {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s)
    (w : Fin (n + s)) (hw : n ≤ w.val) :
    ∃ i : Fin r, ∀ u : Fin n,
      (stackGraph G faces F).Adj w (Fin.castLE (Nat.le_add_right n s) u) →
      u = (faces i).1 ∨ u = (faces i).2.1 ∨ u = (faces i).2.2 := by
  induction F generalizing n with
  | nil => omega
  | skip t ih =>
    obtain ⟨i, hi⟩ := ih G (fun i => faces i.succ) w hw
    exact ⟨i.succ, hi⟩
  | split t ih =>
    rename_i r' s'
    by_cases hwn : w.val = n
    · refine ⟨0, fun u hu => ?_⟩
      dsimp only [stackGraph, castGraph] at hu
      have hw_eq : w.cast (Nat.succ_add n s').symm =
          Fin.castLE (Nat.le_add_right (n + 1) s') (Fin.last n) := Fin.ext (by simp [hwn])
      have hu_eq : (Fin.castLE (Nat.le_add_right n (s' + 1)) u).cast (Nat.succ_add n s').symm =
          Fin.castLE (Nat.le_add_right (n + 1) s') u.castSucc := Fin.ext rfl
      rw [hw_eq, hu_eq, stackGraph_adj_castLE] at hu
      simpa [stepOneGraph, u.isLt] using hu
    · have hw1 : n + 1 ≤ w.val := by omega
      let w' : Fin ((n + 1) + s') := w.cast (Nat.succ_add n s').symm
      obtain ⟨j, hj⟩ := ih (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
        (stepOneFaces faces) w' (by simpa [w'] using hw1)
      have hj' : ∀ u : Fin n,
          (stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s' + 1)) u) →
          u.castSucc = (stepOneFaces faces j).1 ∨
          u.castSucc = (stepOneFaces faces j).2.1 ∨
          u.castSucc = (stepOneFaces faces j).2.2 := by
        intro u hu
        apply hj u.castSucc
        simpa [stackGraph, castGraph, w'] using hu
      dsimp only [stepOneFaces] at hj'
      split_ifs at hj' with hj0 hj1 hj2
      · refine ⟨0, fun u hu => ?_⟩
        rcases hj' u hu with h1 | h1 | h1
        · left; exact Fin.castSucc_injective _ h1
        · right; left; exact Fin.castSucc_injective _ h1
        · exact absurd h1 (Fin.castSucc_ne_last _)
      · refine ⟨0, fun u hu => ?_⟩
        rcases hj' u hu with h1 | h1 | h1
        · right; left; exact Fin.castSucc_injective _ h1
        · right; right; exact Fin.castSucc_injective _ h1
        · exact absurd h1 (Fin.castSucc_ne_last _)
      · refine ⟨0, fun u hu => ?_⟩
        rcases hj' u hu with h1 | h1 | h1
        · right; right; exact Fin.castSucc_injective _ h1
        · left; exact Fin.castSucc_injective _ h1
        · exact absurd h1 (Fin.castSucc_ne_last _)
      · refine ⟨⟨j.val - 2, by omega⟩, fun u hu => ?_⟩
        rcases hj' u hu with h1 | h1 | h1
        · left; exact Fin.castSucc_injective _ h1
        · right; left; exact Fin.castSucc_injective _ h1
        · right; right; exact Fin.castSucc_injective _ h1

lemma stackGraph_skip_no_common {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin (r + 1) → Fin n × Fin n × Fin n) (hfd : FacesDistinct faces)
    (t : TForest r (s + 1)) (w : Fin (n + (s + 1))) (hw : n ≤ w.val) :
    ¬ ((stackGraph G faces (.skip t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).1) ∧
       (stackGraph G faces (.skip t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).2.1) ∧
       (stackGraph G faces (.skip t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).2.2)) := by
  rintro ⟨ha, hb, hc⟩
  obtain ⟨i, hi⟩ := stackGraph_new_nb_in_face G (fun k => faces k.succ) t w hw
  have hsub : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)) ⊆
      {(faces i.succ).1, (faces i.succ).2.1, (faces i.succ).2.2} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact hi _ ha
    · exact hi _ hb
    · exact hi _ hc
  have hc0 : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)).card = 3 := by
    have h0 := hfd.1 0
    rw [Finset.card_insert_of_notMem (by simp [h0.1, h0.2.2.symm]), Finset.card_pair h0.2.1]
  have hci : ({(faces i.succ).1, (faces i.succ).2.1, (faces i.succ).2.2} : Finset (Fin n)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hfd.2 0 i.succ (Fin.succ_ne_zero i).symm heq

lemma stackGraph_split_unique_common {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin (r + 1) → Fin n × Fin n × Fin n) (hfd : FacesDistinct faces)
    (t : TForest (r + 3) s) (w : Fin (n + (s + 1))) (hw : n ≤ w.val) :
    ((stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).1) ∧
     (stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).2.1) ∧
     (stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).2.2)) ↔
    w.val = n := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    by_contra hne
    have hw1 : n + 1 ≤ w.val := by omega
    let w' : Fin ((n + 1) + s) := w.cast (Nat.succ_add n s).symm
    obtain ⟨j, hj⟩ := stackGraph_new_nb_in_face
      (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
      (stepOneFaces faces) t w' (by simpa [w'] using hw1)
    have h0 := hfd.1 0
    have hj' : ∀ u : Fin n,
        (stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) u) →
        u.castSucc = (stepOneFaces faces j).1 ∨
        u.castSucc = (stepOneFaces faces j).2.1 ∨
        u.castSucc = (stepOneFaces faces j).2.2 := by
      intro u hu; apply hj u.castSucc; simpa [stackGraph, castGraph, w'] using hu
    dsimp only [stepOneFaces] at hj'
    split_ifs at hj' with hj0 hj1 hj2
    · rcases hj' _ hc with h1 | h1 | h1
      · exact h0.2.2 (Fin.castSucc_injective _ h1)
      · exact h0.2.1.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · rcases hj' _ ha with h1 | h1 | h1
      · exact h0.1 (Fin.castSucc_injective _ h1)
      · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · rcases hj' _ hb with h1 | h1 | h1
      · exact h0.2.1 (Fin.castSucc_injective _ h1)
      · exact h0.1.symm (Fin.castSucc_injective _ h1)
      · exact Fin.castSucc_ne_last _ h1
    · have hsub : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)) ⊆
          {(faces ⟨j.val - 2, by omega⟩).1, (faces ⟨j.val - 2, by omega⟩).2.1,
           (faces ⟨j.val - 2, by omega⟩).2.2} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · rcases hj' _ ha with h1 | h1 | h1
          · exact Or.inl (Fin.castSucc_injective _ h1)
          · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
          · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
        · rcases hj' _ hb with h1 | h1 | h1
          · exact Or.inl (Fin.castSucc_injective _ h1)
          · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
          · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
        · rcases hj' _ hc with h1 | h1 | h1
          · exact Or.inl (Fin.castSucc_injective _ h1)
          · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
          · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
      have hc0 : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h0.1, h0.2.2.symm]), Finset.card_pair h0.2.1]
      have hcj : ({(faces ⟨j.val - 2, by omega⟩).1, (faces ⟨j.val - 2, by omega⟩).2.1,
          (faces ⟨j.val - 2, by omega⟩).2.2} : Finset (Fin n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      exact hfd.2 0 ⟨j.val - 2, by omega⟩
        (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
        (Finset.eq_of_subset_of_card_le hsub (by omega))
  · intro hwn
    have aux : ∀ u : Fin n, (u = (faces 0).1 ∨ u = (faces 0).2.1 ∨ u = (faces 0).2.2) →
        (stackGraph G faces (.split t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) u) := by
      intro u hu
      dsimp only [stackGraph, castGraph]
      have hw_eq : w.cast (Nat.succ_add n s).symm =
          Fin.castLE (Nat.le_add_right (n + 1) s) (Fin.last n) := Fin.ext (by simp [hwn])
      have hu_eq : (Fin.castLE (Nat.le_add_right n (s + 1)) u).cast (Nat.succ_add n s).symm =
          Fin.castLE (Nat.le_add_right (n + 1) s) u.castSucc := Fin.ext rfl
      rw [hw_eq, hu_eq, stackGraph_adj_castLE]
      simp [stepOneGraph, u.isLt, hu]
    exact ⟨aux _ (Or.inl rfl), aux _ (Or.inr (Or.inl rfl)), aux _ (Or.inr (Or.inr rfl))⟩

lemma stackGraph_eq_of_iso_id {n r s : ℕ} (G : SimpleGraph (Fin n))
    (faces : Fin r → Fin n × Fin n × Fin n) (hfd : FacesDistinct faces)
    (F₁ F₂ : TForest r s)
    (η : stackGraph G faces F₁ ≃g stackGraph G faces F₂)
    (hid : ∀ u : Fin n, η (Fin.castLE (Nat.le_add_right n s) u) = Fin.castLE (Nat.le_add_right n s) u) :
    F₁ = F₂ := by
  induction F₁ generalizing n with
  | nil =>
    cases F₂
    rfl
  | skip t₁ ih =>
    cases F₂ with
    | skip t₂ =>
      congr 1
      exact ih G (fun i => faces i.succ) (facesDistinct_drop hfd) t₂ η hid
    | split t₂ =>
      exfalso
      rename_i r' s'
      let w₂ : Fin (n + (s' + 1)) := ⟨n, by omega⟩
      have hcomm₂ := (stackGraph_split_unique_common G faces hfd t₂ w₂ le_rfl).mpr rfl
      let w₁ : Fin (n + (s' + 1)) := η.symm w₂
      have hw₁_ge : n ≤ w₁.val := by
        by_contra hlt
        push_neg at hlt
        have h1 := hid ⟨w₁.val, hlt⟩
        have h2 : Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨w₁.val, hlt⟩ = w₁ := Fin.ext rfl
        rw [h2, show η w₁ = w₂ from η.apply_symm_apply w₂] at h1
        have := congrArg Fin.val h1; dsimp [w₂] at this; omega
      have hcomm₁ :
          (stackGraph G faces (.skip t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).1) ∧
          (stackGraph G faces (.skip t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.1) ∧
          (stackGraph G faces (.skip t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← η.map_rel_iff, show η w₁ = w₂ from η.apply_symm_apply w₂, hid]; exact hcomm₂.1
        · rw [← η.map_rel_iff, show η w₁ = w₂ from η.apply_symm_apply w₂, hid]; exact hcomm₂.2.1
        · rw [← η.map_rel_iff, show η w₁ = w₂ from η.apply_symm_apply w₂, hid]; exact hcomm₂.2.2
      exact stackGraph_skip_no_common G faces hfd t₁ w₁ hw₁_ge hcomm₁
  | split t₁ ih =>
    cases F₂ with
    | skip t₂ =>
      exfalso
      rename_i r' s'
      let w₁ : Fin (n + (s' + 1)) := ⟨n, by omega⟩
      have hcomm₁ := (stackGraph_split_unique_common G faces hfd t₁ w₁ le_rfl).mpr rfl
      let w₂ : Fin (n + (s' + 1)) := η w₁
      have hw₂_ge : n ≤ w₂.val := by
        by_contra hlt
        push_neg at hlt
        have h1 := hid ⟨w₂.val, hlt⟩
        have h2 : Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨w₂.val, hlt⟩ = w₂ := Fin.ext rfl
        rw [h2] at h1
        have h3 : Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨w₂.val, hlt⟩ = w₁ := η.injective (h1.trans rfl)
        have := congrArg Fin.val h3; dsimp [w₁] at this; omega
      have hcomm₂ :
          (stackGraph G faces (.skip t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).1) ∧
          (stackGraph G faces (.skip t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.1) ∧
          (stackGraph G faces (.skip t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.1
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.2.1
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.2.2
      exact stackGraph_skip_no_common G faces hfd t₂ w₂ hw₂_ge hcomm₂
    | split t₂ =>
      rename_i r' s'
      congr 1
      let w₁ : Fin (n + (s' + 1)) := ⟨n, by omega⟩
      have hcomm₁ := (stackGraph_split_unique_common G faces hfd t₁ w₁ le_rfl).mpr rfl
      let w₂ : Fin (n + (s' + 1)) := η w₁
      have hw₂_ge : n ≤ w₂.val := by
        by_contra hlt
        push_neg at hlt
        have h1 := hid ⟨w₂.val, hlt⟩
        have h2 : Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨w₂.val, hlt⟩ = w₂ := Fin.ext rfl
        rw [h2] at h1
        have h3 : Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨w₂.val, hlt⟩ = w₁ := η.injective h1
        have := congrArg Fin.val h3; dsimp [w₁] at this; omega
      have hcomm₂ :
          (stackGraph G faces (.split t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).1) ∧
          (stackGraph G faces (.split t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.1) ∧
          (stackGraph G faces (.split t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).2.2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.1
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.2.1
        · rw [← hid]; exact η.map_rel_iff.mpr hcomm₁.2.2
      have hw₂_eq : w₂.val = n :=
        (stackGraph_split_unique_common G faces hfd t₂ w₂ hw₂_ge).mp hcomm₂
      let η' : stackGraph (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2) (stepOneFaces faces) t₁ ≃g
               stackGraph (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2) (stepOneFaces faces) t₂ :=
        (castGraphIso (Nat.succ_add n s') _).symm.trans (η.trans (castGraphIso (Nat.succ_add n s') _))
      apply ih (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
        (stepOneFaces faces) (facesDistinct_stepOne hfd) t₂ η'
      intro u
      by_cases hun : u.val < n
      · have h1 := hid ⟨u.val, hun⟩
        have hcast : (Fin.castLE (Nat.le_add_right (n + 1) s') u).cast (Nat.succ_add n s') =
            Fin.castLE (Nat.le_add_right n (s' + 1)) ⟨u.val, hun⟩ := Fin.ext rfl
        exact Fin.ext (by
          change (η ((Fin.castLE (Nat.le_add_right (n + 1) s') u).cast (Nat.succ_add n s'))).val = u.val
          rw [hcast, h1]; rfl)
      · have hu_eq : u.val = n := by omega
        have h1 : (Fin.castLE (Nat.le_add_right (n + 1) s') u).cast (Nat.succ_add n s') = w₁ :=
          Fin.ext (by simp [w₁, hu_eq])
        exact Fin.ext (by
          change (η ((Fin.castLE (Nat.le_add_right (n + 1) s') u).cast (Nat.succ_add n s'))).val = u.val
          rw [h1, show η w₁ = w₂ from rfl, hw₂_eq, hu_eq])

/-! ### Part 4c: Degree-Pruned Backtracking Automorphism Bound & Iso-Class Bound -/

def degBool (n : ℕ) (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ((List.finRange n).filter (fun w => adj u w)).length

def extendAut (n : ℕ) (adj : Fin n → Fin n → Bool) :
    ℕ → List (Fin n) → List (List (Fin n))
  | 0, acc => [acc]
  | k + 1, acc =>
    let idx := acc.length
    if h : idx < n then
      let u : Fin n := ⟨idx, h⟩
      let du := degBool n adj u
      let cands := (List.finRange n).filter fun v =>
        !acc.contains v &&
        decide (degBool n adj v = du) &&
        (List.finRange idx).all fun j =>
          match acc[j.val]? with
          | some vj => decide (adj ⟨j.val, by omega⟩ u = adj vj v)
          | none => true
      cands.flatMap fun v => extendAut n adj k (acc ++ [v])
    else []

def allAuts (n : ℕ) (adj : Fin n → Fin n → Bool) : List (List (Fin n)) :=
  extendAut n adj n []

open Classical in
lemma degBool_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (u : Fin n) :
    degBool n adj u = G.degree u := by
  unfold degBool
  rw [SimpleGraph.degree]
  have hnd : ((List.finRange n).filter (fun w => adj u w)).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp [SimpleGraph.mem_neighborFinset, hadj]

open Classical in
lemma mem_extendAut {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (φ : G ≃g G) :
    ∀ k m : ℕ, (hkm : m + k = n) →
      (List.finRange n).map φ ∈
        extendAut n adj k ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro m hkm
    have hm : m = n := by omega
    subst hm
    simp only [extendAut, List.mem_singleton]
  | succ k ih =>
    intro m hkm
    unfold extendAut
    have hlen : ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩).length = m := by simp
    have hmn : m < n := by omega
    simp only [hlen, hmn, dite_true, List.mem_flatMap]
    refine ⟨φ ⟨m, hmn⟩, ?_, ?_⟩
    · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hmem
        rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have := congrArg Fin.val (φ.injective hi); dsimp at this; omega
      · rw [degBool_eq_degree G adj hadj, degBool_eq_degree G adj hadj]
        exact φ.degree_eq ⟨m, hmn⟩
      · intro j _
        have hjlt : j.val < m := by simpa [hlen] using j.isLt
        have hget : ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩)[j.val]? =
            some (φ ⟨j.val, by omega⟩) := by
          rw [List.getElem?_eq_getElem (by simp [hjlt])]
          simp [hjlt]
        rw [hget]
        simp only [decide_eq_true_eq]
        rw [Bool.eq_iff_iff, hadj, hadj]
        exact (φ.map_rel_iff).symm
    · have happ : ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩) ++ [φ ⟨m, hmn⟩] =
          (List.finRange (m + 1)).map fun i => φ ⟨i.val, by omega⟩ := by
        rw [List.finRange_succ_last, List.map_append]
        simp [Fin.castSucc]
      rw [happ]
      exact ih (m + 1) (by omega)

lemma oct_aut_le : (allAuts 6 (edgeAdjBool octEdges)).length ≤ 48 := by decide
lemma bip5_aut_le : (allAuts 7 (edgeAdjBool bip5Edges)).length ≤ 20 := by decide
lemma bip6_aut_le : (allAuts 8 (edgeAdjBool bip6Edges)).length ≤ 24 := by decide
lemma snub_aut_le : (allAuts 8 (edgeAdjBool snubEdges)).length ≤ 8 := by decide
lemma core9_aut_le : (allAuts 9 (edgeAdjBool core9Edges)).length ≤ 4 := by decide

lemma oct_minDeg4 : ∀ v : Fin 6, 4 ≤ degBool 6 (edgeAdjBool octEdges) v := by decide
lemma bip5_minDeg4 : ∀ v : Fin 7, 4 ≤ degBool 7 (edgeAdjBool bip5Edges) v := by decide
lemma bip6_minDeg4 : ∀ v : Fin 8, 4 ≤ degBool 8 (edgeAdjBool bip6Edges) v := by decide
lemma snub_minDeg4 : ∀ v : Fin 8, 4 ≤ degBool 8 (edgeAdjBool snubEdges) v := by decide
lemma core9_minDeg4 : ∀ v : Fin 9, 4 ≤ degBool 9 (edgeAdjBool core9Edges) v := by decide

open Classical in
lemma stackGraph_iso_class_le {n r s : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (faces : Fin r → Fin n × Fin n × Fin n) (hfd : FacesDistinct faces)
    (hmin : ∀ v : Fin n, 4 ≤ G.degree v)
    [Fintype (TForest r s)] (F₁ : TForest r s) :
    (Finset.univ.filter fun F₂ : TForest r s =>
      Nonempty (stackGraph G faces F₁ ≃g stackGraph G faces F₂)).card ≤
    (allAuts n adj).length := by
  let S := Finset.univ.filter fun F₂ : TForest r s =>
    Nonempty (stackGraph G faces F₁ ≃g stackGraph G faces F₂)
  have hchoose : ∀ x : S, Nonempty (stackGraph G faces F₁ ≃g stackGraph G faces x.1) :=
    fun x => (Finset.mem_filter.mp x.2).2
  let ψ : S → (G ≃g G) := fun x =>
    let φ := (hchoose x).some
    ((core4_stackGraph_base_iso G faces F₁ hmin).trans
      ((core4_induce_iso φ).trans (core4_stackGraph_base_iso G faces x.1 hmin).symm))
  have hψ_inj : Function.Injective ψ := by
    intro x₁ x₂ heq
    apply Subtype.ext
    let φ₁ := (hchoose x₁).some
    let φ₂ := (hchoose x₂).some
    let η : stackGraph G faces x₁.1 ≃g stackGraph G faces x₂.1 := φ₁.symm.trans φ₂
    refine stackGraph_eq_of_iso_id G faces hfd x₁.1 x₂.1 η ?_
    intro u
    let u' : Fin n := (ψ x₁).symm u
    have hψu' : ψ x₁ u' = ψ x₂ u' := congrArg (fun f => f u') heq
    have hu'1 : (φ₁ (Fin.castLE (Nat.le_add_right n s) u')).val = u.val := by
      change (ψ x₁ u').val = u.val
      simp [u']
    have hu'2 : (φ₂ (Fin.castLE (Nat.le_add_right n s) u')).val = u.val := by
      change (ψ x₂ u').val = u.val
      rw [← hψu']; simp [u']
    have hφ1 : φ₁ (Fin.castLE (Nat.le_add_right n s) u') = Fin.castLE (Nat.le_add_right n s) u :=
      Fin.ext hu'1
    have hφ2 : φ₂ (Fin.castLE (Nat.le_add_right n s) u') = Fin.castLE (Nat.le_add_right n s) u :=
      Fin.ext hu'2
    change φ₂ (φ₁.symm (Fin.castLE (Nat.le_add_right n s) u)) = Fin.castLE (Nat.le_add_right n s) u
    conv_lhs => rw [← hφ1]
    rw [φ₁.symm_apply_apply, hφ2]
  let enc : S → {l : List (Fin n) // l ∈ (allAuts n adj).toFinset} := fun x =>
    ⟨(List.finRange n).map (ψ x), List.mem_toFinset.mpr (by
      simpa [allAuts] using mem_extendAut G adj hadj (ψ x) n 0 (Nat.zero_add n))⟩
  have henc_inj : Function.Injective enc := by
    intro x₁ x₂ heq
    apply hψ_inj
    have hlist : (List.finRange n).map (ψ x₁) = (List.finRange n).map (ψ x₂) :=
      congrArg Subtype.val heq
    ext u
    have h1 := congrArg (fun l => l[u.val]?) hlist
    simp at h1
    exact congrArg Fin.val h1
  have hle := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  exact le_trans hle (List.toFinset_card_le (allAuts n adj))

/-! ### Part 5: Fuss-Catalan Counting and Growth Bounds -/

def fussStep (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => fussStep prev r + prev (r + 3)

def fussCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, r => fussStep (fussCount s) r

lemma fussCount_zero (r : ℕ) : fussCount 0 r = 1 := rfl
lemma fussCount_succ_zero (s : ℕ) : fussCount (s + 1) 0 = 0 := rfl
lemma fussCount_succ_succ (s r : ℕ) :
    fussCount (s + 1) (r + 1) = fussCount (s + 1) r + fussCount s (r + 3) := rfl

def tforestEquivZero (r : ℕ) : TForest r 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

def tforestEquivEmpty (s : ℕ) : TForest 0 (s + 1) ≃ Empty where
  toFun x := nomatch x
  invFun e := nomatch e
  left_inv x := nomatch x
  right_inv e := nomatch e

def tforestEquivSucc (r s : ℕ) : TForest (r + 1) (s + 1) ≃ TForest r (s + 1) ⊕ TForest (r + 3) s where
  toFun
    | .skip t => Sum.inl t
    | .split t => Sum.inr t
  invFun
    | Sum.inl t => .skip t
    | Sum.inr t => .split t
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable def tforestFintypeStep (s : ℕ) (prev : ∀ r, Fintype (TForest r s)) :
    ∀ r, Fintype (TForest r (s + 1))
  | 0 => Fintype.ofEquiv Empty (tforestEquivEmpty s).symm
  | r + 1 =>
    letI := tforestFintypeStep s prev r
    letI := prev (r + 3)
    Fintype.ofEquiv (TForest r (s + 1) ⊕ TForest (r + 3) s) (tforestEquivSucc r s).symm

noncomputable def tforestFintype : ∀ s r, Fintype (TForest r s)
  | 0, r => Fintype.ofEquiv Unit (tforestEquivZero r).symm
  | s + 1, r => tforestFintypeStep s (tforestFintype s) r

lemma card_tforestStep (s : ℕ) (prev : ∀ r, Fintype (TForest r s))
    (hprev : ∀ r, @Fintype.card (TForest r s) (prev r) = fussCount s r) :
    ∀ r, @Fintype.card (TForest r (s + 1)) (tforestFintypeStep s prev r) = fussStep (fussCount s) r
  | 0 => by
    letI : Fintype (TForest 0 (s + 1)) := tforestFintypeStep s prev 0
    rw [Fintype.card_congr (tforestEquivEmpty s), Fintype.card_empty]; rfl
  | r + 1 => by
    letI : Fintype (TForest (r + 1) (s + 1)) := tforestFintypeStep s prev (r + 1)
    letI : Fintype (TForest r (s + 1)) := tforestFintypeStep s prev r
    letI : Fintype (TForest (r + 3) s) := prev (r + 3)
    rw [Fintype.card_congr (tforestEquivSucc r s), Fintype.card_sum,
        card_tforestStep s prev hprev r, hprev (r + 3)]; rfl

lemma card_tforest : ∀ s r, @Fintype.card (TForest r s) (tforestFintype s r) = fussCount s r
  | 0, r => by
    letI : Fintype (TForest r 0) := tforestFintype 0 r
    rw [Fintype.card_congr (tforestEquivZero r), Fintype.card_unit]; rfl
  | s + 1, r =>
    card_tforestStep s (tforestFintype s) (card_tforest s) r

lemma fussCount_one (r : ℕ) : fussCount 1 r = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fussCount_succ_succ, ih, fussCount_zero]

lemma fussCount_three_succ (s : ℕ) :
    fussCount (s + 1) 3 = fussCount s 3 + fussCount s 4 + fussCount s 5 := by
  rw [fussCount_succ_succ, fussCount_succ_succ, fussCount_succ_succ, fussCount_succ_zero]
  simp only [Nat.zero_add]

lemma fussCount_step_ge_four : ∀ s, 1 ≤ s → ∀ r, 3 ≤ r →
    4 * fussCount s r ≤ fussCount (s + 1) r := by
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero =>
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero => decide
    | succ d ih =>
      simp only [Nat.add_zero] at ih ⊢
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega]
      rw [fussCount_succ_succ 1 (3 + d), fussCount_succ_succ 0 (3 + d), fussCount_zero,
          fussCount_one (3 + d + 3)]
      simp only [Nat.zero_add]
      omega
  | succ k ih =>
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero =>
      rw [show 3 + 0 = 3 by omega, show 1 + (k + 1) = (1 + k) + 1 by omega]
      conv_rhs => rw [fussCount_three_succ (1 + k + 1)]
      conv_lhs => rw [fussCount_three_succ (1 + k)]
      have h3 := ih 3 (by omega)
      have h4 := ih 4 (by omega)
      have h5 := ih 5 (by omega)
      omega
    | succ d ihd =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega] at ihd ⊢
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega]
      rw [fussCount_succ_succ (1 + k + 1) (3 + d), fussCount_succ_succ (1 + k) (3 + d)]
      have h1 := ih (3 + d + 3) (by omega)
      omega

lemma catalan_mul_succ (k : ℕ) : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom k
  have h2 := succ_mul_catalan_eq_centralBinom (k + 1)
  have hcb := Nat.succ_mul_centralBinom_succ k
  have hpos : 0 < k + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by rw [h2]
    _ = 2 * (2 * k + 1) * k.centralBinom := by linarith [hcb]
    _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [h1]
    _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring

lemma catalan_succ_le_four (k : ℕ) : catalan (k + 1) ≤ 4 * catalan k := by
  have h := catalan_mul_succ k
  nlinarith

lemma catalan_step {k c1 c2 : ℕ} (h1 : catalan k = c1)
    (h2 : (k + 2) * c2 = 2 * (2 * k + 1) * c1) : catalan (k + 1) = c2 := by
  have h := catalan_mul_succ k
  rw [h1] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h.trans h2.symm)

lemma catalan_vals :
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧
    catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 ∧
    catalan 7 = 429 ∧ catalan 8 = 1430 ∧ catalan 9 = 4862 := by
  have h0 : catalan 0 = 1 := catalan_zero
  have h1 := catalan_step h0 (by decide : 2 * 1 = 2 * 1 * 1)
  have h2 := catalan_step h1 (by decide : 3 * 2 = 2 * 3 * 1)
  have h3 := catalan_step h2 (by decide : 4 * 5 = 2 * 5 * 2)
  have h4 := catalan_step h3 (by decide : 5 * 14 = 2 * 7 * 5)
  have h5 := catalan_step h4 (by decide : 6 * 42 = 2 * 9 * 14)
  have h6 := catalan_step h5 (by decide : 7 * 132 = 2 * 11 * 42)
  have h7 := catalan_step h6 (by decide : 8 * 429 = 2 * 13 * 132)
  have h8 := catalan_step h7 (by decide : 9 * 1430 = 2 * 15 * 429)
  have h9 := catalan_step h8 (by decide : 10 * 4862 = 2 * 17 * 1430)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

lemma fussCount_oct_ge (m : ℕ) : 48 * catalan (m + 9) ≤ fussCount (m + 7) 7 := by
  induction m with
  | zero =>
    rw [show 0 + 9 = 9 by omega, show 0 + 7 = 7 by omega, catalan_vals.2.2.2.2.2.2.2.2.2]
    decide
  | succ m ih =>
    rw [show m + 1 + 9 = (m + 9) + 1 by omega, show m + 1 + 7 = (m + 7) + 1 by omega]
    have hc := catalan_succ_le_four (m + 9)
    have hf := fussCount_step_ge_four (m + 7) (by omega) 7 (by omega)
    omega

/-! ### Part 6: Graph List Combiner, Degree Profiles, and All n Cases -/

def HasGraphList (n k : ℕ) (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ f : Fin k → SimpleGraph (Fin n),
    (∀ i, ThreeConnected (f i) ∧ HasPlaneDrawing (f i) ∧ (f i).edgeSet.ncard = 3 * n - 6 ∧ P (f i)) ∧
    ∀ i j, Nonempty (f i ≃g f j) → i = j

lemma HasGraphList.mono {n k : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : HasGraphList n k P) (hPQ : ∀ G, P G → Q G) : HasGraphList n k Q := by
  rcases h with ⟨f, hf, hinj⟩
  exact ⟨f, fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1, hPQ _ (hf i).2.2.2⟩, hinj⟩

lemma HasGraphList.append {n k₁ k₂ : ℕ} {P₁ P₂ : SimpleGraph (Fin n) → Prop}
    (h₁ : HasGraphList n k₁ P₁) (h₂ : HasGraphList n k₂ P₂)
    (hdisj : ∀ G₁ G₂, P₁ G₁ → P₂ G₂ → ¬ Nonempty (G₁ ≃g G₂)) :
    HasGraphList n (k₁ + k₂) (fun G => P₁ G ∨ P₂ G) := by
  rcases h₁ with ⟨f₁, hf₁, hinj₁⟩
  rcases h₂ with ⟨f₂, hf₂, hinj₂⟩
  refine ⟨fun i => if hi : i.val < k₁ then f₁ ⟨i.val, hi⟩ else f₂ ⟨i.val - k₁, by omega⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < k₁
    · simp only [hi, dite_true]
      exact ⟨(hf₁ _).1, (hf₁ _).2.1, (hf₁ _).2.2.1, Or.inl (hf₁ _).2.2.2⟩
    · simp only [hi, dite_false]
      exact ⟨(hf₂ _).1, (hf₂ _).2.1, (hf₂ _).2.2.1, Or.inr (hf₂ _).2.2.2⟩
  · intro i j hiso
    by_cases hi : i.val < k₁ <;> by_cases hj : j.val < k₁
    · simp only [hi, hj, dite_true] at hiso
      exact Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) (hinj₁ _ _ hiso))
    · simp only [hi, hj, dite_true, dite_false] at hiso
      exact absurd hiso (hdisj _ _ (hf₁ _).2.2.2 (hf₂ _).2.2.2)
    · simp only [hi, hj, dite_true, dite_false] at hiso
      rcases hiso with ⟨φ⟩
      exact absurd ⟨φ.symm⟩ (hdisj _ _ (hf₁ _).2.2.2 (hf₂ _).2.2.2)
    · simp only [hi, hj, dite_false] at hiso
      have hsub := congrArg Fin.val (hinj₂ _ _ hiso)
      dsimp at hsub
      exact Fin.ext (by omega)

lemma hasGraphInjection_of_graphList {n k : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h : HasGraphList n k P) (hk : catalan (n - 4) ≤ k) :
    HasGraphInjection {p : DyckWord // p.semilength = n - 4} n (fun e => e = 3 * n - 6) := by
  rcases h with ⟨f, hf, hinj⟩
  have hcard : Fintype.card {p : DyckWord // p.semilength = n - 4} ≤ Fintype.card (Fin k) := by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan, Fintype.card_fin]
    exact hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun p => f (e p),
         fun p => ⟨(hf _).1, (hf _).2.1, (hf _).2.2.1⟩,
         fun p q hiso => e.injective (hinj _ _ hiso)⟩

open Classical in
lemma exists_graphList_of_iso_class_bound {X : Type} [Fintype X]
    {n k K : ℕ} (hK : 0 < K) (g : X → SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop)
    (hvalid : ∀ x : X, ThreeConnected (g x) ∧ HasPlaneDrawing (g x) ∧ (g x).edgeSet.ncard = 3 * n - 6 ∧ P (g x))
    (hbound : ∀ x : X, (Finset.univ.filter (fun y : X => Nonempty (g x ≃g g y))).card ≤ K)
    (hcard : K * k ≤ Fintype.card X + K - 1) :
    HasGraphList n k P := by
  let r : Setoid X :=
    { r := fun x y => Nonempty (g x ≃g g y)
      iseqv :=
        { refl := fun x => ⟨SimpleGraph.Iso.refl⟩
          symm := fun ⟨φ⟩ => ⟨φ.symm⟩
          trans := fun ⟨φ₁⟩ ⟨φ₂⟩ => ⟨φ₁.trans φ₂⟩ } }
  let Q := Quotient r
  have hcard_Q : Fintype.card X ≤ K * Fintype.card Q := by
    have hsum : (Finset.univ : Finset X).card =
        ∑ q ∈ (Finset.univ : Finset Q), (Finset.univ.filter (fun y : X => Quotient.mk r y = q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp
      · intro q1 _ q2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    have hle : ∑ q ∈ (Finset.univ : Finset Q),
        (Finset.univ.filter (fun y : X => Quotient.mk r y = q)).card ≤
        ∑ _q ∈ (Finset.univ : Finset Q), K := by
      refine Finset.sum_le_sum fun q _ => ?_
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have hsub : Finset.univ.filter (fun y : X => Quotient.mk r y = Quotient.mk r x) ⊆
          Finset.univ.filter (fun y : X => Nonempty (g x ≃g g y)) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ y, ?_⟩
        exact r.iseqv.symm (Quotient.exact hy.2)
      exact le_trans (Finset.card_le_card hsub) (hbound x)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [Fintype.card, hsum]
    nlinarith
  have hkQ : k ≤ Fintype.card Q := by
    by_contra hlt
    have hle1 : Fintype.card Q + 1 ≤ k := by omega
    have h1 : K * (Fintype.card Q + 1) ≤ K * k := Nat.mul_le_mul_left K hle1
    have h2 : K * (Fintype.card Q + 1) = K * Fintype.card Q + K := by ring
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hkQ : Fintype.card (Fin k) ≤ Fintype.card Q)
  refine ⟨fun i => g (Quotient.out (e i)), fun i => hvalid _, fun i j hiso => ?_⟩
  have hq : Quotient.mk r (Quotient.out (e i)) = Quotient.mk r (Quotient.out (e j)) :=
    Quotient.sound hiso
  rw [Quotient.out_eq, Quotient.out_eq] at hq
  exact e.injective hq

def degProfileBool (n : ℕ) (adj : Fin n → Fin n → Bool) : Multiset (ℕ × Multiset ℕ) :=
  Multiset.ofList ((List.finRange n).map fun v =>
    let nb := (List.finRange n).filter (fun w => adj v w)
    (nb.length, Multiset.ofList (nb.map fun w => ((List.finRange n).filter (fun z => adj w z)).length)))

open Classical in
lemma degProfileBool_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {adj₁ adj₂ : Fin n → Fin n → Bool}
    (h1 : ∀ u v, adj₁ u v = true ↔ G₁.Adj u v)
    (h2 : ∀ u v, adj₂ u v = true ↔ G₂.Adj u v)
    (φ : G₁ ≃g G₂) :
    degProfileBool n adj₁ = degProfileBool n adj₂ := by
  have hnb : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = true ↔ G.Adj u v) →
      ∀ v : Fin n, ((List.finRange n).filter (fun w => adj v w)).length = G.degree v := by
    intro G adj ha v
    rw [SimpleGraph.degree]
    have hnd : ((List.finRange n).filter (fun w => adj v w)).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext w
    simp [SimpleGraph.mem_neighborFinset, ha]
  have hprof : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = true ↔ G.Adj u v) →
      degProfileBool n adj =
        (Finset.univ : Finset (Fin n)).val.map fun v =>
          (G.degree v, (G.neighborFinset v).val.map (fun w => G.degree w)) := by
    intro G adj ha
    unfold degProfileBool
    have huniv : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := by
      refine Multiset.ext.mpr fun x => ?_
      rw [Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ x),
          Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_finRange n)) (List.mem_finRange x)]
    rw [huniv, Multiset.map_coe]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    refine Prod.ext (hnb G adj ha v) ?_
    dsimp only
    have hnb_eq : (G.neighborFinset v).val = Multiset.ofList ((List.finRange n).filter (fun w => adj v w)) := by
      have hnd2 : ((List.finRange n).filter (fun w => adj v w)).Nodup := (List.nodup_finRange n).filter _
      exact (Multiset.ext.mpr fun w => by
        by_cases hw : G.Adj v w
        · have hc1 : Multiset.count w (G.neighborFinset v).val = 1 :=
            Multiset.count_eq_one_of_mem (G.neighborFinset v).nodup (by simpa [SimpleGraph.mem_neighborFinset] using hw)
          have hc2 : Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w => adj v w))) = 1 :=
            Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd2) (by simp [ha, hw])
          omega
        · have hc1 : Multiset.count w (G.neighborFinset v).val = 0 :=
            Multiset.count_eq_zero_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hw)
          have hc2 : Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w => adj v w))) = 0 :=
            Multiset.count_eq_zero_of_notMem (by simp [ha, hw])
          omega)
    rw [hnb_eq, Multiset.map_coe]
    congr 1
    exact List.map_congr_left fun w _ => hnb G adj ha w
  rw [hprof G₁ adj₁ h1, hprof G₂ adj₂ h2]
  have hmap_univ : (Finset.univ : Finset (Fin n)).val.map φ = (Finset.univ : Finset (Fin n)).val := by
    have : Finset.univ.map φ.toEquiv.toEmbedding = (Finset.univ : Finset (Fin n)) := by
      ext y; simp
    change (Finset.univ : Finset (Fin n)).val.map φ.toEquiv.toEmbedding = _
    rw [← Finset.map_val]
    exact congrArg Finset.val this
  conv_rhs => rw [← hmap_univ, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  dsimp only [Function.comp_apply]
  refine Prod.ext (φ.degree_eq v).symm ?_
  dsimp only
  have hnb_map : (G₁.neighborFinset v).val.map φ = (G₂.neighborFinset (φ v)).val := by
    have : (G₁.neighborFinset v).map φ.toEquiv.toEmbedding = G₂.neighborFinset (φ v) := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact φ.map_rel_iff.mpr hx
      · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
        rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hy
    change (G₁.neighborFinset v).val.map φ.toEquiv.toEmbedding = _
    rw [← Finset.map_val]
    exact congrArg Finset.val this
  rw [← hnb_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => (φ.degree_eq w).symm

def stepOneAdjBool {n : ℕ} (adj : Fin n → Fin n → Bool) (a b c : Fin n) (u v : Fin (n + 1)) : Bool :=
  if hu : u.val < n then
    if hv : v.val < n then adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else decide (⟨u.val, hu⟩ = a ∨ ⟨u.val, hu⟩ = b ∨ ⟨u.val, hu⟩ = c)
  else
    if hv : v.val < n then decide (⟨v.val, hv⟩ = a ∨ ⟨v.val, hv⟩ = b ∨ ⟨v.val, hv⟩ = c)
    else false

def stackAdjBool {n r s : ℕ} (adj : Fin n → Fin n → Bool)
    (faces : Fin r → Fin n × Fin n × Fin n) : TForest r s → Fin (n + s) → Fin (n + s) → Bool
  | .nil => adj
  | .skip t => stackAdjBool adj (fun i => faces i.succ) t
  | .split t =>
      let f0 := faces 0
      let adj' := stackAdjBool (stepOneAdjBool adj f0.1 f0.2.1 f0.2.2) (stepOneFaces faces) t
      fun u v => adj' (u.cast (Nat.succ_add n _).symm) (v.cast (Nat.succ_add n _).symm)

lemma stackAdjBool_iff {n r s : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (faces : Fin r → Fin n × Fin n × Fin n) (F : TForest r s) (u v : Fin (n + s)) :
    stackAdjBool adj faces F u v = true ↔ (stackGraph G faces F).Adj u v := by
  induction F generalizing n with
  | nil => exact hadj u v
  | skip t ih => exact ih G adj hadj (fun i => faces i.succ) u v
  | split t ih =>
    dsimp only [stackAdjBool, stackGraph, castGraph]
    apply ih (stepOneGraph G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
      (stepOneAdjBool adj (faces 0).1 (faces 0).2.1 (faces 0).2.2)
    intro x y
    unfold stepOneAdjBool stepOneGraph
    by_cases hx : x.val < n <;> by_cases hy : y.val < n <;>
      simp [hx, hy, hadj]

def keyOfProfile (M : Multiset (ℕ × Multiset ℕ)) : ℕ :=
  (M.map fun p => let s := (p.2.map (5 ^ ·)).sum; (p.1 + 1) * s * s + 3 ^ p.1 * s).sum

def degProfileKey (n : ℕ) (adj : Fin n → Fin n → Bool) : ℕ :=
  let degs := (List.finRange n).map fun w => ((List.finRange n).filter (fun z => adj w z)).length
  ((List.finRange n).map fun v =>
    let nb := (List.finRange n).filter (fun w => adj v w)
    let d := nb.length
    let s := (nb.map fun w => 5 ^ (degs[w.val]!)).sum
    (d + 1) * s * s + 3 ^ d * s).sum

lemma keyOfProfile_eq_degProfileKey (n : ℕ) (adj : Fin n → Fin n → Bool) :
    keyOfProfile (degProfileBool n adj) = degProfileKey n adj := by
  unfold keyOfProfile degProfileBool degProfileKey
  rw [Multiset.map_coe, Multiset.sum_coe]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  dsimp only [Function.comp_apply]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  have hs : (List.map ((fun x => 5 ^ x) ∘ fun w => (List.filter (fun z => adj w z) (List.finRange n)).length)
      (List.filter (fun w => adj v w) (List.finRange n))) =
      (List.map (fun w => 5 ^ (((List.finRange n).map fun w => ((List.finRange n).filter (fun z => adj w z)).length)[w.val]!))
      (List.filter (fun w => adj v w) (List.finRange n))) := by
    refine List.map_congr_left fun w _ => ?_
    simp [List.getElem!_eq_getElem?_getD]
  rw [hs]

open Classical in
lemma degProfileKey_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {adj₁ adj₂ : Fin n → Fin n → Bool}
    (h1 : ∀ u v, adj₁ u v = true ↔ G₁.Adj u v)
    (h2 : ∀ u v, adj₂ u v = true ↔ G₂.Adj u v)
    (φ : G₁ ≃g G₂) :
    degProfileKey n adj₁ = degProfileKey n adj₂ := by
  rw [← keyOfProfile_eq_degProfileKey, ← keyOfProfile_eq_degProfileKey,
      degProfileBool_eq_of_iso h1 h2 φ]

lemma hasGraphList_of_tforestList {n r s : ℕ}
    (P : Fin n → ℤ × ℤ) (E : List (Fin n × Fin n)) (F : Fin r → Fin n × Fin n × Fin n)
    (hvalid : validBaseSpec n r P E F = true)
    (fs : List (TForest r s))
    (hnd : (fs.map fun t => degProfileKey (n + s) (stackAdjBool (edgeAdjBool E) F t)).Nodup)
    (Q : SimpleGraph (Fin (n + s)) → Prop)
    (hQ : ∀ t ∈ fs, Q (stackGraph (graphOfEdges E (validBaseSpec_hElt hvalid)) F t)) :
    HasGraphList (n + s) fs.length Q := by
  obtain ⟨S, hSG, hSF⟩ := validBaseSpec_sound P E F hvalid
  refine ⟨fun i => stackGraph (graphOfEdges E (validBaseSpec_hElt hvalid)) F (fs.get i), ?_, ?_⟩
  · intro i
    have hv := stackGraph_valid S (fs.get i)
    rw [hSG, hSF] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2, hQ _ (List.get_mem fs i)⟩
  · intro i j ⟨φ⟩
    have hprof := degProfileKey_eq_of_iso
      (stackAdjBool_iff _ (edgeAdjBool E) (fun _ _ => Iff.rfl) F (fs.get i))
      (stackAdjBool_iff _ (edgeAdjBool E) (fun _ _ => Iff.rfl) F (fs.get j)) φ
    rw [List.nodup_iff_injective_getElem] at hnd
    have h := @hnd ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ (by simpa using hprof)
    exact Fin.ext (congrArg (Fin.val : Fin (fs.map _).length → ℕ) h)

open Classical in
lemma hasGraphList_of_core {n r s k K : ℕ}
    (P : Fin n → ℤ × ℤ) (E : List (Fin n × Fin n)) (F : Fin r → Fin n × Fin n × Fin n)
    (hvalid : validBaseSpec n r P E F = true)
    (hmin : ∀ v : Fin n, 4 ≤ degBool n (edgeAdjBool E) v)
    (hKpos : 0 < K)
    (haut : (allAuts n (edgeAdjBool E)).length ≤ K)
    (hcard : K * k ≤ fussCount s r + K - 1) :
    HasGraphList (n + s) k (fun G =>
      (core4 G).card = n ∧
      Nonempty (G.induce (core4 G : Set (Fin (n + s))) ≃g graphOfEdges E (validBaseSpec_hElt hvalid))) := by
  obtain ⟨S, hSG, hSF⟩ := validBaseSpec_sound P E F hvalid
  have hfd : FacesDistinct F := hSF ▸ planarTriState_facesDistinct S
  have hminG : ∀ v : Fin n, 4 ≤ (graphOfEdges E (validBaseSpec_hElt hvalid)).degree v := fun v => by
    rw [← degBool_eq_degree _ (edgeAdjBool E) (fun _ _ => Iff.rfl)]
    exact hmin v
  letI : Fintype (TForest r s) := tforestFintype s r
  apply exists_graphList_of_iso_class_bound (K := K) hKpos
    (fun t : TForest r s => stackGraph (graphOfEdges E (validBaseSpec_hElt hvalid)) F t)
  · intro t
    have hv := stackGraph_valid S t
    rw [hSG, hSF] at hv
    have hiso := core4_stackGraph_base_iso (graphOfEdges E (validBaseSpec_hElt hvalid)) F t hminG
    refine ⟨hv.1, hv.2.1, hv.2.2, ?_, ⟨hiso.symm⟩⟩
    have hc := Fintype.card_congr hiso.toEquiv
    simpa [Fintype.card_coe] using hc.symm
  · intro t
    exact le_trans (stackGraph_iso_class_le _ (edgeAdjBool E) (fun _ _ => Iff.rfl) F hfd hminG t) haut
  · rw [card_tforest s r]
    exact hcard

def k4Graph := graphOfEdges k4Edges (validBaseSpec_hElt k4_valid)
def octGraph := graphOfEdges octEdges (validBaseSpec_hElt oct_valid)
def bip5Graph := graphOfEdges bip5Edges (validBaseSpec_hElt bip5_valid)
def bip6Graph := graphOfEdges bip6Edges (validBaseSpec_hElt bip6_valid)
def snubGraph := graphOfEdges snubEdges (validBaseSpec_hElt snub_valid)
def core9Graph := graphOfEdges core9Edges (validBaseSpec_hElt core9_valid)

lemma snub_not_iso_bip6 : ¬ Nonempty (snubGraph ≃g bip6Graph) := by
  rintro ⟨φ⟩
  have h := degProfileBool_eq_of_iso
    (G₁ := snubGraph) (G₂ := bip6Graph)
    (adj₁ := edgeAdjBool snubEdges) (adj₂ := edgeAdjBool bip6Edges)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) φ
  have hne : degProfileBool 8 (edgeAdjBool snubEdges) ≠ degProfileBool 8 (edgeAdjBool bip6Edges) := by
    decide
  exact hne h

def k4Forests0 : List (TForest 3 0) := [
  .nil
]
def k4Forests1 : List (TForest 3 1) := [
  .split .nil
]
def k4Forests2 : List (TForest 3 2) := [
  .split (.split .nil)
]
def k4Forests3 : List (TForest 3 3) := [
  .split (.split (.split .nil)),
  .split (.split (.skip (.split .nil))),
  .split (.split (.skip (.skip (.skip (.split .nil)))))
]
def k4Forests4 : List (TForest 3 4) := [
  .split (.split (.split (.split .nil))),
  .split (.split (.split (.skip (.split .nil)))),
  .split (.split (.split (.skip (.skip (.skip (.split .nil)))))),
  .split (.split (.skip (.split (.skip (.split .nil))))),
  .split (.split (.skip (.split (.skip (.skip (.split .nil)))))),
  .split (.split (.skip (.split (.skip (.skip (.skip (.split .nil))))))),
  .split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil)))))))))
]
def k4Forests5 : List (TForest 3 5) := [
  .split (.split (.split (.split (.split .nil)))),
  .split (.split (.split (.split (.skip (.split .nil))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split .nil))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.split (.split .nil))))),
  .split (.split (.split (.skip (.split (.skip (.split .nil)))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split .nil))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.split .nil)))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.skip (.skip (.skip (.split (.skip (.split .nil)))))))),
  .split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.skip (.split (.skip (.split (.skip (.split .nil))))))),
  .split (.split (.skip (.split (.skip (.split (.skip (.skip (.split .nil)))))))),
  .split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.skip (.split (.skip (.skip (.split (.skip (.split .nil)))))))),
  .split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.split .nil))))))))))
]
def k4Forests6 : List (TForest 3 6) := [
  .split (.split (.split (.split (.split (.split .nil))))),
  .split (.split (.split (.split (.split (.skip (.split .nil)))))),
  .split (.split (.split (.split (.split (.skip (.skip (.skip (.split .nil)))))))),
  .split (.split (.split (.split (.split (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.split (.skip (.split (.split .nil)))))),
  .split (.split (.split (.split (.skip (.split (.skip (.split .nil))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.split .nil)))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))))),
  .split (.split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.split .nil)))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.split .nil))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.skip (.skip (.split (.split .nil)))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.skip (.skip (.split (.skip (.split .nil))))))))))),
  .split (.split (.split (.split (.skip (.skip (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.skip (.split (.split (.skip (.split .nil))))))),
  .split (.split (.split (.skip (.split (.split (.skip (.skip (.split .nil)))))))),
  .split (.split (.split (.skip (.split (.split (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.split (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.skip (.split (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.split .nil))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.split .nil)))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.split .nil)))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.split .nil))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.split .nil)))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.split .nil)))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.skip (.split .nil))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))),
  .split (.split (.split (.skip (.split (.skip (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))))))))))
]
def octForests2 : List (TForest 7 2) := [
  .split (.split .nil),
  .split (.skip (.skip (.skip (.split .nil)))),
  .split (.skip (.skip (.skip (.skip (.split .nil))))),
  .split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))
]
def octForests3 : List (TForest 7 3) := [
  .split (.split (.split .nil)),
  .split (.split (.skip (.split .nil))),
  .split (.split (.skip (.skip (.skip (.split .nil))))),
  .split (.split (.skip (.skip (.skip (.skip (.skip (.split .nil))))))),
  .split (.split (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))),
  .split (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil))))))))),
  .split (.split (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.split .nil)))))))))))),
  .split (.skip (.split (.skip (.skip (.skip (.skip (.split .nil))))))),
  .split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.split .nil)))))))),
  .split (.skip (.skip (.skip (.split (.skip (.skip (.skip (.skip (.split .nil)))))))))
]

lemma k4Forests0_nodup : (k4Forests0.map fun t => degProfileKey 4 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
lemma k4Forests1_nodup : (k4Forests1.map fun t => degProfileKey 5 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
lemma k4Forests2_nodup : (k4Forests2.map fun t => degProfileKey 6 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
lemma k4Forests3_nodup : (k4Forests3.map fun t => degProfileKey 7 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
lemma k4Forests4_nodup : (k4Forests4.map fun t => degProfileKey 8 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
lemma k4Forests5_nodup : (k4Forests5.map fun t => degProfileKey 9 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by decide
def k4Keys6a : List ℕ := [656812912555500, 244025114564000, 244269571798250, 244283663764250, 194777691174250, 9528931662750, 193608844919750, 24268353109250, 195312199970500, 24280582575250, 194134202644000, 23878707728750, 194101627368000, 23866132452750, 193893097381750, 23789630962500]
def k4Keys6b : List ℕ := [195060249116500, 9840797627500, 195007193198500, 24786174644000, 195583070946750, 24381925055500, 194330672164250, 23950648753000, 195072469082500, 9856098511500, 24811472028000, 9318028862750, 186885450305000, 9379537405000, 187160398175250, 11201812006250]
def k4Keys6c : List ℕ := [1077594353000, 508729923750, 976468918500, 7941198646250, 1911087212500, 9402561361000, 1787788606000, 7725261469750, 1053390174750, 7666824343500, 1030363880500, 186911243687000, 185690619532500, 7658695735500, 9608297627500]
def k4Keys6d : List ℕ := [187231484631250, 9363811361000, 185995778510750, 9097790380500, 185780852630500, 9051303828250, 11337132008500, 9465230491250, 9397249949000, 188452206921750, 9668598511500, 11637116321000, 188645561598000, 9768225713750, 187172436141250]

lemma k4Forests6_eq_a : ((k4Forests6.take 16).map fun t => degProfileKey 10 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)) = k4Keys6a := by decide
lemma k4Forests6_eq_b : (((k4Forests6.drop 16).take 16).map fun t => degProfileKey 10 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)) = k4Keys6b := by decide
lemma k4Forests6_eq_c : (((k4Forests6.drop 32).take 15).map fun t => degProfileKey 10 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)) = k4Keys6c := by decide
lemma k4Forests6_eq_d : ((k4Forests6.drop 47).map fun t => degProfileKey 10 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)) = k4Keys6d := by decide

lemma k4Forests6_nodup : (k4Forests6.map fun t => degProfileKey 10 (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup := by
  have hsplit : k4Forests6 = k4Forests6.take 16 ++ (k4Forests6.drop 16).take 16 ++
      (k4Forests6.drop 32).take 15 ++ k4Forests6.drop 47 := by
    decide
  rw [hsplit, List.map_append, List.map_append, List.map_append,
      k4Forests6_eq_a, k4Forests6_eq_b, k4Forests6_eq_c, k4Forests6_eq_d]
  decide
lemma octForests2_nodup : (octForests2.map fun t => degProfileKey 8 (stackAdjBool (edgeAdjBool octEdges) octFaces t)).Nodup := by decide
lemma octForests3_nodup : (octForests3.map fun t => degProfileKey 9 (stackAdjBool (edgeAdjBool octEdges) octFaces t)).Nodup := by decide

open Classical in
lemma hasGraphList_k4 (s : ℕ) (fs : List (TForest 3 s))
    (hnd : (fs.map fun t => degProfileKey (4 + s) (stackAdjBool (edgeAdjBool k4Edges) k4Faces t)).Nodup) :
    HasGraphList (4 + s) fs.length (fun G => (core4 G).card = 0) :=
  hasGraphList_of_tforestList k4Pts k4Edges k4Faces k4_valid fs hnd
    (fun G => (core4 G).card = 0)
    (fun t _ => by rw [core4_stackGraph_k4_empty t, Finset.card_empty])

open Classical in
lemma hasGraphList_oct_list (s : ℕ) (fs : List (TForest 7 s))
    (hnd : (fs.map fun t => degProfileKey (6 + s) (stackAdjBool (edgeAdjBool octEdges) octFaces t)).Nodup) :
    HasGraphList (6 + s) fs.length (fun G => (core4 G).card = 6) :=
  hasGraphList_of_tforestList octPts octEdges octFaces oct_valid fs hnd
    (fun G => (core4 G).card = 6)
    (fun t _ => by
      change (core4 (stackGraph octGraph octFaces t)).card = 6
      have hmin : ∀ v : Fin 6, 4 ≤ octGraph.degree v := fun v => by
        rw [← degBool_eq_degree _ (edgeAdjBool octEdges) (fun _ _ => Iff.rfl)]; exact oct_minDeg4 v
      have hiso := core4_stackGraph_base_iso octGraph octFaces t hmin
      have hc := Fintype.card_congr hiso.toEquiv
      simpa [Fintype.card_coe] using hc.symm)

open Classical in
lemma not_iso_of_core4_card_ne {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : (core4 G₁).card ≠ (core4 G₂).card) : ¬ Nonempty (G₁ ≃g G₂) := by
  rintro ⟨φ⟩; exact h (core4_card_eq_of_iso φ)

open Classical in
lemma not_iso_snub_bip6 {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h1 : Nonempty (G₁.induce (core4 G₁ : Set (Fin n)) ≃g snubGraph))
    (h2 : Nonempty (G₂.induce (core4 G₂ : Set (Fin n)) ≃g bip6Graph)) :
    ¬ Nonempty (G₁ ≃g G₂) := by
  rintro ⟨φ⟩
  rcases h1 with ⟨ψ₁⟩
  rcases h2 with ⟨ψ₂⟩
  exact snub_not_iso_bip6 ⟨ψ₁.symm.trans ((core4_induce_iso φ).trans ψ₂)⟩

open Classical in
lemma h3_case_4 : HasGraphInjection {p : DyckWord // p.semilength = 0} 4 (fun e => e = 3 * 4 - 6) :=
  hasGraphInjection_of_graphList (hasGraphList_k4 0 k4Forests0 k4Forests0_nodup)
    (by rw [show 4 - 4 = 0 by decide, catalan_vals.1]; decide)

open Classical in
lemma h3_case_5 : HasGraphInjection {p : DyckWord // p.semilength = 1} 5 (fun e => e = 3 * 5 - 6) :=
  hasGraphInjection_of_graphList (hasGraphList_k4 1 k4Forests1 k4Forests1_nodup)
    (by rw [show 5 - 4 = 1 by decide, catalan_vals.2.1]; decide)

open Classical in
lemma h3_case_6 : HasGraphInjection {p : DyckWord // p.semilength = 2} 6 (fun e => e = 3 * 6 - 6) := by
  have hk4 := hasGraphList_k4 2 k4Forests2 k4Forests2_nodup
  have hoct := (hasGraphList_of_core (s := 0) (k := 1) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by decide)).mono (fun _ h => h.1)
  have hcomb := hk4.append hoct (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList hcomb (by rw [show 6 - 4 = 2 by decide, catalan_vals.2.2.1]; decide)

open Classical in
lemma h3_case_7 : HasGraphInjection {p : DyckWord // p.semilength = 3} 7 (fun e => e = 3 * 7 - 6) := by
  have hk4 := hasGraphList_k4 3 k4Forests3 k4Forests3_nodup
  have hoct := (hasGraphList_of_core (s := 1) (k := 1) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by decide)).mono (fun _ h => h.1)
  have hbip5 := (hasGraphList_of_core (s := 0) (k := 1) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have h12 := hk4.append hoct (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  have h123 := h12.append hbip5 (fun _ _ h1 h2 => by
    rcases h1 with h1 | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h123 (by rw [show 7 - 4 = 3 by decide, catalan_vals.2.2.2.1]; decide)

open Classical in
lemma h3_case_8 : HasGraphInjection {p : DyckWord // p.semilength = 4} 8 (fun e => e = 3 * 8 - 6) := by
  have hk4 := hasGraphList_k4 4 k4Forests4 k4Forests4_nodup
  have hoct := hasGraphList_oct_list 2 octForests2 octForests2_nodup
  have hbip5 := (hasGraphList_of_core (s := 1) (k := 1) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have hsnub := hasGraphList_of_core (s := 0) (k := 1) (K := 8)
    snubPts snubEdges snubFaces snub_valid snub_minDeg4 (by decide) snub_aut_le (by decide)
  have hbip6 := hasGraphList_of_core (s := 0) (k := 1) (K := 24)
    bip6Pts bip6Edges bip6Faces bip6_valid bip6_minDeg4 (by decide) bip6_aut_le (by decide)
  have h8core := (hsnub.append hbip6 (fun _ _ h1 h2 => not_iso_snub_bip6 h1.2 h2.2)).mono
    (fun _ h => by rcases h with h | h <;> exact h.1)
  have h12 := hk4.append hoct (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  have h123 := h12.append hbip5 (fun _ _ h1 h2 => by
    rcases h1 with h1 | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h1234 := h123.append h8core (fun _ _ h1 h2 => by
    rcases h1 with (h1 | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h1234 (by rw [show 8 - 4 = 4 by decide, catalan_vals.2.2.2.2.1]; decide)

open Classical in
lemma h3_case_9 : HasGraphInjection {p : DyckWord // p.semilength = 5} 9 (fun e => e = 3 * 9 - 6) := by
  have hk4 := hasGraphList_k4 5 k4Forests5 k4Forests5_nodup
  have hoct := hasGraphList_oct_list 3 octForests3 octForests3_nodup
  have hbip5 := (hasGraphList_of_core (s := 2) (k := 4) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have hsnub := hasGraphList_of_core (s := 1) (k := 2) (K := 8)
    snubPts snubEdges snubFaces snub_valid snub_minDeg4 (by decide) snub_aut_le (by decide)
  have hbip6 := hasGraphList_of_core (s := 1) (k := 1) (K := 24)
    bip6Pts bip6Edges bip6Faces bip6_valid bip6_minDeg4 (by decide) bip6_aut_le (by decide)
  have hcore9 := (hasGraphList_of_core (s := 0) (k := 1) (K := 4)
    core9Pts core9Edges core9Faces core9_valid core9_minDeg4 (by decide) core9_aut_le (by decide)).mono (fun _ h => h.1)
  have h8core := (hsnub.append hbip6 (fun _ _ h1 h2 => not_iso_snub_bip6 h1.2 h2.2)).mono
    (fun _ h => by rcases h with h | h <;> exact h.1)
  have h12 := hk4.append hoct (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  have h123 := h12.append hbip5 (fun _ _ h1 h2 => by
    rcases h1 with h1 | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h1234 := h123.append h8core (fun _ _ h1 h2 => by
    rcases h1 with (h1 | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h12345 := h1234.append hcore9 (fun _ _ h1 h2 => by
    rcases h1 with ((h1 | h1) | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h12345 (by rw [show 9 - 4 = 5 by decide, catalan_vals.2.2.2.2.2.1]; decide)

open Classical in
lemma h3_case_10 : HasGraphInjection {p : DyckWord // p.semilength = 6} 10 (fun e => e = 3 * 10 - 6) := by
  have hk4 := hasGraphList_k4 6 k4Forests6 k4Forests6_nodup
  have hoct := (hasGraphList_of_core (s := 4) (k := 30) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by decide)).mono (fun _ h => h.1)
  have hbip5 := (hasGraphList_of_core (s := 3) (k := 21) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have hsnub := hasGraphList_of_core (s := 2) (k := 11) (K := 8)
    snubPts snubEdges snubFaces snub_valid snub_minDeg4 (by decide) snub_aut_le (by decide)
  have hbip6 := hasGraphList_of_core (s := 2) (k := 4) (K := 24)
    bip6Pts bip6Edges bip6Faces bip6_valid bip6_minDeg4 (by decide) bip6_aut_le (by decide)
  have hcore9 := (hasGraphList_of_core (s := 1) (k := 4) (K := 4)
    core9Pts core9Edges core9Faces core9_valid core9_minDeg4 (by decide) core9_aut_le (by decide)).mono (fun _ h => h.1)
  have h8core := (hsnub.append hbip6 (fun _ _ h1 h2 => not_iso_snub_bip6 h1.2 h2.2)).mono
    (fun _ h => by rcases h with h | h <;> exact h.1)
  have h12 := hk4.append hoct (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  have h123 := h12.append hbip5 (fun _ _ h1 h2 => by
    rcases h1 with h1 | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h1234 := h123.append h8core (fun _ _ h1 h2 => by
    rcases h1 with (h1 | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h12345 := h1234.append hcore9 (fun _ _ h1 h2 => by
    rcases h1 with ((h1 | h1) | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h12345 (by rw [show 10 - 4 = 6 by decide, catalan_vals.2.2.2.2.2.2.1]; decide)

open Classical in
lemma h3_case_11 : HasGraphInjection {p : DyckWord // p.semilength = 7} 11 (fun e => e = 3 * 11 - 6) := by
  have hoct := (hasGraphList_of_core (s := 5) (k := 175) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by decide)).mono (fun _ h => h.1)
  have hbip5 := (hasGraphList_of_core (s := 4) (k := 129) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have hsnub := hasGraphList_of_core (s := 3) (k := 79) (K := 8)
    snubPts snubEdges snubFaces snub_valid snub_minDeg4 (by decide) snub_aut_le (by decide)
  have hbip6 := hasGraphList_of_core (s := 3) (k := 27) (K := 24)
    bip6Pts bip6Edges bip6Faces bip6_valid bip6_minDeg4 (by decide) bip6_aut_le (by decide)
  have hcore9 := (hasGraphList_of_core (s := 2) (k := 30) (K := 4)
    core9Pts core9Edges core9Faces core9_valid core9_minDeg4 (by decide) core9_aut_le (by decide)).mono (fun _ h => h.1)
  have h8core := (hsnub.append hbip6 (fun _ _ h1 h2 => not_iso_snub_bip6 h1.2 h2.2)).mono
    (fun _ h => by rcases h with h | h <;> exact h.1)
  have h12 := hoct.append hbip5 (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  have h123 := h12.append h8core (fun _ _ h1 h2 => by
    rcases h1 with h1 | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  have h1234 := h123.append hcore9 (fun _ _ h1 h2 => by
    rcases h1 with (h1 | h1) | h1 <;> exact not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h1234 (by rw [show 11 - 4 = 7 by decide, catalan_vals.2.2.2.2.2.2.2.1]; decide)

open Classical in
lemma h3_case_12 : HasGraphInjection {p : DyckWord // p.semilength = 8} 12 (fun e => e = 3 * 12 - 6) := by
  have hoct := (hasGraphList_of_core (s := 6) (k := 1034) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by decide)).mono (fun _ h => h.1)
  have hbip5 := (hasGraphList_of_core (s := 5) (k := 797) (K := 20)
    bip5Pts bip5Edges bip5Faces bip5_valid bip5_minDeg4 (by decide) bip5_aut_le (by decide)).mono (fun _ h => h.1)
  have h12 := hoct.append hbip5 (fun _ _ h1 h2 => not_iso_of_core4_card_ne (by omega))
  exact hasGraphInjection_of_graphList h12 (by rw [show 12 - 4 = 8 by decide, catalan_vals.2.2.2.2.2.2.2.2.1]; decide)

open Classical in
lemma h3_case_ge_13 (m : ℕ) :
    HasGraphInjection {p : DyckWord // p.semilength = (m + 13) - 4} (m + 13) (fun e => e = 3 * (m + 13) - 6) := by
  have hoct := hasGraphList_of_core (s := m + 7) (k := catalan (m + 9)) (K := 48)
    octPts octEdges octFaces oct_valid oct_minDeg4 (by decide) oct_aut_le (by
      have h := fussCount_oct_ge m; omega)
  have heq : 6 + (m + 7) = m + 13 := by omega
  rw [heq] at hoct
  exact hasGraphInjection_of_graphList hoct (by rw [show m + 13 - 4 = m + 9 by omega])

end OMA_mo_458525_H3

open OMA_mo_458525_H3 in
theorem OMA.solution : OMA.R_mo_458525_R1.H3 := by
  intro n hn
  match n with
  | 4 => exact h3_case_4
  | 5 => exact h3_case_5
  | 6 => exact h3_case_6
  | 7 => exact h3_case_7
  | 8 => exact h3_case_8
  | 9 => exact h3_case_9
  | 10 => exact h3_case_10
  | 11 => exact h3_case_11
  | 12 => exact h3_case_12
  | m + 13 => exact h3_case_ge_13 m
