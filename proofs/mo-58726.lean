import OMAStatements.S_mo_58726

/-!
# A counterexample on fifteen vertices

Take the complement of the once-subdivided complete graph on five vertices.
Two arms of independent edges give an induced four-cycle in the complement.
If all such cycles cross, the resulting side constraints preclude crossings
between straight segments joining the original five vertices.
-/

open OMA.S_mo_58726

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of a triangle. -/
private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma orient_cycle (a b c : Plane) : orient b c a = orient a b c := by
  unfold orient
  ring

private lemma orient_swap (a b c : Plane) : orient b a c = -orient a b c := by
  unfold orient
  ring

private lemma orient_swap_last (a b c : Plane) : orient a c b = -orient a b c := by
  unfold orient
  ring

private lemma orient_left (a b : Plane) : orient a b a = 0 := by simp [orient]
private lemma orient_right (a b : Plane) : orient a b b = 0 := by unfold orient; ring

private lemma orient_combination (a b c d : Plane) (u v : ℝ) (huv : u + v = 1) :
    orient a b (u • c + v • d) = u * orient a b c + v * orient a b d := by
  have hv : v = 1 - u := by linarith
  rw [hv]
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma collinear_of_orient_zero {a b c : Plane} (hab : a ≠ b)
    (h : orient a b c = 0) : Collinear ℝ ({a, b, c} : Set Plane) := by
  have hc : c ∈ affineSpan ℝ ({a, b} : Set Plane) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    unfold orient at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        apply PiLp.ext
        intro i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      rw [AffineMap.lineMap_apply_module']
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      fin_cases i
      · change (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = c 0
        rw [h0] at h ⊢
        have := (mul_eq_zero.mp (show (b 1 - a 1) * (c 0 - a 0) = 0 by linarith)).resolve_left h1
        linarith
      · change (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = c 1
        rw [div_mul_cancel₀ _ h1]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      rw [AffineMap.lineMap_apply_module']
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      fin_cases i
      · change (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = c 0
        rw [div_mul_cancel₀ _ h0]
        ring
      · change (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = c 1
        field_simp [h0]
        linear_combination -h
  apply (collinear_insert_of_mem_affineSpan_pair hc).subset
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

private def SameSide (a b c d : Plane) : Prop := 0 < orient a b c * orient a b d

private lemma SameSide.symm {a b c d : Plane} (h : SameSide a b c d) : SameSide a b d c := by
  simpa only [SameSide, mul_comm] using h

private lemma same_sign_trans {x y z : ℝ} (hxy : 0 < x * y) (hyz : 0 < y * z) :
    0 < x * z := by
  rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rcases mul_pos_iff.mp hyz with ⟨hy', hz⟩ | ⟨hy', hz⟩
  · exact mul_pos hx hz
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg hx hz

private lemma SameSide.trans {a b c d e : Plane} (h₁ : SameSide a b c d)
    (h₂ : SameSide a b d e) : SameSide a b c e :=
  same_sign_trans h₁ h₂

/-- An intersection between transverse edges of a four-cycle forces its two diagonals
to have endpoints on the same side of each other's supporting lines. -/
private lemma sameSide_of_intersection {a b c d : Plane} (hab : a ≠ b)
    (hc : orient a b c ≠ 0) (hd : orient a b d ≠ 0)
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) : SameSide a b c d := by
  obtain ⟨z, ⟨r, s, _, hs, hrs, hz⟩, ⟨t, u, _, hu, htu, hz'⟩⟩ := h
  have he : s * orient a b c = u * orient a b d := by
    have e := congrArg (orient a b) (hz.trans hz'.symm)
    simpa only [orient_combination a b a c r s hrs, orient_combination a b b d t u htu,
      orient_left, orient_right, mul_zero, zero_add] using e
  have hs' : s ≠ 0 := by
    intro hs'
    have hu' : u = 0 := (mul_eq_zero.mp (by simpa [hs'] using he.symm)).resolve_right hd
    have hr' : r = 1 := by linarith
    have ht' : t = 1 := by linarith
    exact hab (by simpa [hr', hs', ht', hu'] using hz.trans hz'.symm)
  have hsp := lt_of_le_of_ne hs (Ne.symm hs')
  unfold SameSide
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · exact mul_pos_of_neg_of_neg hc'
      (neg_of_mul_neg_right (he ▸ mul_neg_of_pos_of_neg hsp hc') hu)
  · exact mul_pos hc' (pos_of_mul_pos_right (he ▸ mul_pos hsp hc') hu)

/-- Both pairs of endpoints straddle the other pair's line. -/
private def Cross (a b c d : Plane) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

private lemma Cross.swap_left {a b c d : Plane} (h : Cross a b c d) : Cross b a c d := by
  simpa only [Cross, orient_swap a b, neg_mul_neg, mul_comm] using h

private lemma Cross.swap_right {a b c d : Plane} (h : Cross a b c d) : Cross a b d c := by
  simpa only [Cross, orient_swap c d, neg_mul_neg, mul_comm] using h

private lemma orient_difference (a b c d : Plane) :
    orient c d a - orient c d b = orient a b d - orient a b c := by
  unfold orient
  ring

private lemma orient_exchange (a b c d x : Plane) :
    orient a b d * orient a x c - orient a b c * orient a x d =
      orient a x b * orient c d a := by
  unfold orient
  ring

private lemma same_sign_of_cross {u v s t x y z : ℝ} (huv : u * v < 0)
    (hst : s * t < 0) (hdiff : s - t = v - u) (hxy : 0 < x * y)
    (he : v * x - u * y = z * s) : 0 < z * x := by
  have ⟨hvs, hus⟩ : 0 < v * s ∧ 0 < (-u) * s := by
    rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases mul_neg_iff.mp hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · linarith
    · exact ⟨mul_pos_of_neg_of_neg hv hs, mul_pos_of_neg_of_neg (neg_lt_zero.mpr hu) hs⟩
    · exact ⟨mul_pos hv hs, mul_pos (neg_pos.mpr hu) hs⟩
    · linarith
  have hxx : 0 < x * x := mul_self_pos.mpr (left_ne_zero_of_mul hxy.ne')
  have hp : 0 < (z * x) * (s * s) := calc
    0 < (v * s) * (x * x) + ((-u) * s) * (x * y) :=
      add_pos (mul_pos hvs hxx) (mul_pos hus hxy)
    _ = (z * x) * (s * s) := by linear_combination (x * s) * he
  exact pos_of_mul_pos_left hp (mul_self_nonneg s)

/-- An arm line that keeps both endpoints of the crossing base on one side also keeps
the far endpoint of its own base on that side. -/
private lemma Cross.side {a b c d x : Plane} (h : Cross a b c d)
    (hside : SameSide a x c d) : SameSide a x b c :=
  same_sign_of_cross h.1 h.2 (orient_difference a b c d) hside (orient_exchange a b c d x)

/-- A point is strictly inside a triangle if it is on the interior side of all three lines. -/
private def Inside (a b c x : Plane) : Prop :=
  SameSide b c x a ∧ SameSide c a x b ∧ SameSide a b x c

private lemma orient_barycentric (a b c x p q : Plane) :
    orient a b c * orient p q x =
      orient b c x * orient p q a + orient c a x * orient p q b +
        orient a b x * orient p q c := by
  unfold orient
  ring

private lemma Inside.avoids_line {a b c x y : Plane} (h : Inside a b c x)
    (hb : SameSide x y a b) (hc : SameSide x y a c) : False := by
  have h₁ : 0 < orient b c x * orient a b c := by
    simpa only [SameSide, orient_cycle a b c] using h.1
  have h₂ : 0 < orient c a x * orient a b c := by
    simpa only [SameSide, ← orient_cycle c a b] using h.2.1
  have h₃ : 0 < orient a b x * orient a b c := h.2.2
  have haa : 0 < orient x y a * orient x y a := mul_self_pos.mpr (left_ne_zero_of_mul
    (show 0 < orient x y a * orient x y b from hb).ne')
  have he := orient_barycentric a b c x x y
  rw [orient_left, mul_zero] at he
  have hz : (orient b c x * orient a b c) * (orient x y a * orient x y a) +
      (orient c a x * orient a b c) * (orient x y a * orient x y b) +
      (orient a b x * orient a b c) * (orient x y a * orient x y c) = 0 := by
    linear_combination -(orient a b c * orient x y a) * he
  exact (add_pos (add_pos (mul_pos h₁ haa) (mul_pos h₂ hb)) (mul_pos h₃ hc)).ne' hz

/-- The endpoint on the apex side of the base must lie inside the triangle
formed by the two arms. -/
private lemma Cross.inside {a b c d x : Plane} (h : Cross a b c d)
    (hax : SameSide a x c d) (hbx : SameSide b x c d)
    (hbase : SameSide a b c x) : Inside a b x c := by
  refine ⟨?_, ?_, hbase⟩
  · exact (h.swap_left.side hbx).symm
  · simpa only [SameSide, orient_swap x a, neg_mul_neg] using (h.side hax).symm

/-- Two length-two paths whose independent arms satisfy the side constraints
have base segments that cannot properly cross. -/
private lemma no_cross_of_subdivision {a b c d x y : Plane}
    (hax : SameSide a x c d) (hbx : SameSide b x c d)
    (hcy : SameSide c y a b) (hcy' : SameSide c y a x)
    (hdy : SameSide d y a b) (hdy' : SameSide d y a x)
    (hnz : orient a b x ≠ 0) : ¬ Cross a b c d := by
  intro h
  have hbase : SameSide a b c x ∨ SameSide a b d x := by
    rcases mul_neg_iff.mp h.1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      rcases lt_or_gt_of_ne hnz with hx | hx
    · exact Or.inr (mul_pos_of_neg_of_neg hd hx)
    · exact Or.inl (mul_pos hc hx)
    · exact Or.inl (mul_pos_of_neg_of_neg hc hx)
    · exact Or.inr (mul_pos hd hx)
  rcases hbase with hc | hd
  · exact (h.inside hax hbx hc).avoids_line hcy hcy'
  · exact (h.swap_right.inside hax.symm hbx.symm hd).avoids_line hdy hdy'

private lemma orient_decompose (a b c d : Plane) :
    orient b c d + orient c a d + orient a b d = orient a b c := by
  unfold orient
  ring

private lemma mul_le_sq_of_abs_le {s t : ℝ} (h : |s| ≤ |t|) : s * t ≤ t * t := by
  calc
    s * t ≤ |s * t| := le_abs_self _
    _ = |s| * |t| := abs_mul _ _
    _ ≤ |t| * |t| := mul_le_mul_of_nonneg_right h (abs_nonneg t)
    _ = t * t := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg t)]

/-- A point outside a maximum-area triangle gives a crossing with the opposite edge. -/
private lemma sameSide_of_max {a b c d : Plane} (ht : orient a b c ≠ 0)
    (hu : orient b c d ≠ 0) (hv : |orient c a d| ≤ |orient a b c|)
    (hw : |orient a b d| ≤ |orient a b c|)
    (hcross : ¬ Cross b c a d) : SameSide b c d a := by
  let t := orient a b c
  let u := orient b c d
  let v := orient c a d
  let w := orient a b d
  have hsumArea : u + v + w = t := orient_decompose a b c d
  have hsum : u * t + v * t + w * t = t * t := by
    linear_combination t * hsumArea
  have hvle : v * t ≤ t * t := mul_le_sq_of_abs_le hv
  have hwle : w * t ≤ t * t := mul_le_sq_of_abs_le hw
  change 0 < u * orient b c a
  rw [orient_cycle a b c]
  change 0 < u * t
  by_contra! hn
  have hn' : u * t < 0 := lt_of_le_of_ne hn (mul_ne_zero hu ht)
  have hvp : 0 < v * t := by linarith only [hsum, hn', hwle]
  have hwp : 0 < w * t := by linarith only [hsum, hn', hvle]
  apply hcross
  constructor
  · rw [orient_cycle a b c, mul_comm]
    exact hn'
  · rw [orient_swap_last a b d, orient_cycle c a d, neg_mul, neg_lt_zero]
    exact same_sign_trans hwp (by rwa [mul_comm])

/-- When both pairs lie on one side of the other's line, one of the
other two pairings crosses. -/
private lemma cross_of_sameSides {a b c d : Plane} (h₁ : SameSide a b c d)
    (h₂ : SameSide c d a b) : Cross a c b d ∨ Cross a d b c := by
  let u := orient a b c
  let v := orient a b d
  let s := orient a c d
  let t := orient b c d
  have hst : 0 < s * t := by
    simpa only [SameSide, orient_cycle a c d, orient_cycle b c d] using h₂
  have cross₁ : Cross a c b d ↔ 0 < u * s ∧ 0 < v * t := by
    unfold Cross
    rw [orient_swap_last a b c, orient_cycle a b d, orient_swap_last b c d]
    simp only [neg_mul, mul_neg, neg_lt_zero, u, v, s, t]
  have cross₂ : Cross a d b c ↔ v * s < 0 ∧ u * t < 0 := by
    unfold Cross
    rw [orient_swap_last a b d, orient_swap_last a c d, orient_cycle a b c]
    simp only [neg_mul_neg, u, v, s, t]
  rw [cross₁, cross₂]
  rcases mul_pos_iff.mp h₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases mul_pos_iff.mp hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl ⟨mul_pos hu hs, mul_pos hv ht⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hv hs, mul_neg_of_pos_of_neg hu ht⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos hv hs, mul_neg_of_neg_of_pos hu ht⟩
  · exact Or.inl ⟨mul_pos_of_neg_of_neg hu hs, mul_pos_of_neg_of_neg hv ht⟩

private lemma sameSide_three {p q a b c : Plane} (ha : orient p q a ≠ 0)
    (hb : orient p q b ≠ 0) (hc : orient p q c ≠ 0) :
    SameSide p q a b ∨ SameSide p q b c ∨ SameSide p q c a := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  all_goals
    first
    | exact Or.inl (mul_pos ha hb)
    | exact Or.inl (mul_pos_of_neg_of_neg ha hb)
    | exact Or.inr (Or.inl (mul_pos hb hc))
    | exact Or.inr (Or.inl (mul_pos_of_neg_of_neg hb hc))
    | exact Or.inr (Or.inr (mul_pos hc ha))
    | exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hc ha))

/-- The five-point case of the convex quadrilateral theorem, in terms of its diagonals. -/
private lemma five_cross (p : Fin 5 → Plane)
    (hgen : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    ∃ a b c d, Cross (p a) (p b) (p c) (p d) := by
  by_contra! h
  obtain ⟨⟨a, b, c⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5))
    (fun x => |orient (p x.1) (p x.2.1) (p x.2.2)|) Finset.univ_nonempty
  have maxArea (i j k : Fin 5) :
      |orient (p i) (p j) (p k)| ≤ |orient (p a) (p b) (p c)| :=
    hmax (i, j, k) (Finset.mem_univ _)
  have hpos : 0 < |orient (p a) (p b) (p c)| :=
    (abs_pos.mpr (hgen 0 1 2 (by decide) (by decide) (by decide))).trans_le (maxArea 0 1 2)
  have hnz := abs_pos.mp hpos
  have hab : a ≠ b := by
    rintro rfl
    exact hnz (by simp [orient])
  have hbc : b ≠ c := by
    rintro rfl
    exact hnz (orient_right _ _)
  have hac : a ≠ c := by
    rintro rfl
    exact hnz (orient_left _ _)
  -- Both vertices outside the chosen triple must lie inside its triangle.
  let rest : Finset (Fin 5) := {a, b, c}ᶜ
  have hrest : 1 < rest.card := by
    simp [rest, Finset.card_compl, hab, hac, hbc]
  obtain ⟨d, e, hd, he, hde⟩ := Finset.one_lt_card_iff.mp hrest
  have inside (x : Fin 5) (hx : x ∈ rest) : Inside (p a) (p b) (p c) (p x) := by
    obtain ⟨hxa, hxb, hxc⟩ : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [rest] using hx
    have hcyc := orient_cycle (p a) (p b) (p c)
    have hcyc' := orient_cycle (p b) (p c) (p a)
    refine ⟨sameSide_of_max hnz (hgen b c x hbc hxc.symm hxb.symm)
      (maxArea c a x) (maxArea a b x) (h b c a x), ?_, ?_⟩
    · exact sameSide_of_max (by rwa [hcyc]) (hgen c a x hac.symm hxa.symm hxc.symm)
        (by rw [hcyc]; exact maxArea a b x)
        (by rw [hcyc]; exact maxArea b c x) (h c a b x)
    · exact sameSide_of_max (by rwa [hcyc', hcyc]) (hgen a b x hab hxb.symm hxa.symm)
        (by rw [hcyc', hcyc]; exact maxArea b c x)
        (by rw [hcyc', hcyc]; exact maxArea c a x) (h a b c x)
  obtain ⟨hda, hdb, hdc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [rest] using hd
  obtain ⟨hea, heb, hec⟩ : e ≠ a ∧ e ≠ b ∧ e ≠ c := by simpa [rest] using he
  have hid := inside d hd
  have hie := inside e he
  have impossible (i j : Fin 5) (hij : SameSide (p i) (p j) (p d) (p e))
      (hji : SameSide (p d) (p e) (p i) (p j)) : False := by
    rcases cross_of_sameSides hij hji with hc | hc
    · exact h i d j e hc
    · exact h i e j d hc
  -- The line through the two interior points leaves two triangle vertices on one side.
  rcases sameSide_three (hgen d e a hde hea hda) (hgen d e b hde heb hdb)
    (hgen d e c hde hec hdc) with hs | hs | hs
  · exact impossible a b (hid.2.2.trans hie.2.2.symm) hs
  · exact impossible b c (hid.1.trans hie.1.symm) hs
  · exact impossible c a (hid.2.1.trans hie.2.1.symm) hs

private def CrossingFourCycles {V : Type} (G : SimpleGraph V) (p : V → Plane) : Prop :=
  ∀ v : Fin 4 → V, IsInducedCycle G v →
    ∃ i j : Fin 4, j ≠ i ∧ j ≠ nxt i ∧ nxt j ≠ i ∧
      (segment ℝ (p (v i)) (p (v (nxt i))) ∩
        segment ℝ (p (v j)) (p (v (nxt j)))).Nonempty

private lemma induced_four_cycle {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hne₁ : a ≠ b) (hne₂ : c ≠ d) (hab : ¬ G.Adj a b) (hcd : ¬ G.Adj c d)
    (hac : G.Adj a c) (hcb : G.Adj c b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    IsInducedCycle G ![a, c, b, d] := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> intro hij
    all_goals first | rfl | (exfalso; solve_by_elim [Ne.symm, SimpleGraph.Adj.ne])
  · intro i j
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact iff_of_true hac (by decide)
      | exact iff_of_true hcb (by decide)
      | exact iff_of_true hbd (by decide)
      | exact iff_of_true hda (by decide)
      | exact iff_of_true hac.symm (by decide)
      | exact iff_of_true hcb.symm (by decide)
      | exact iff_of_true hbd.symm (by decide)
      | exact iff_of_true hda.symm (by decide)
      | exact iff_of_false hab (by decide)
      | exact iff_of_false (fun h => hab h.symm) (by decide)
      | exact iff_of_false hcd (by decide)
      | exact iff_of_false (fun h => hcd h.symm) (by decide)
      | exact iff_of_false G.irrefl (by decide)

private lemma four_cycle_intersections {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (hcross : CrossingFourCycles G p) {a b c d : V}
    (hcycle : IsInducedCycle G ![a, c, b, d]) :
    (segment ℝ (p a) (p c) ∩ segment ℝ (p b) (p d)).Nonempty ∨
    (segment ℝ (p c) (p b) ∩ segment ℝ (p d) (p a)).Nonempty := by
  obtain ⟨i, j, hji, hj, hi, h⟩ := hcross ![a, c, b, d] hcycle
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hji (by decide)).elim
    | exact (hj (by decide)).elim
    | exact (hi (by decide)).elim
    | exact Or.inl h
    | exact Or.inr h
    | exact Or.inl (by rw [Set.inter_comm]; exact h)
    | exact Or.inr (by rw [Set.inter_comm]; exact h)

private lemma SameSide.swap_line {a b c d : Plane} (h : SameSide a b c d) :
    SameSide b a c d := by
  simpa only [SameSide, orient_swap b a, neg_mul_neg] using h

private lemma sameSides_of_intersection {a b c d : Plane} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : orient a b c ≠ 0) (hd : orient a b d ≠ 0)
    (ha : orient c d a ≠ 0) (hb : orient c d b ≠ 0)
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) :
    SameSide a b c d ∧ SameSide c d a b :=
  ⟨sameSide_of_intersection hab hc hd h,
    sameSide_of_intersection hcd ha hb (by rwa [segment_symm ℝ c a, segment_symm ℝ d b])⟩

private lemma sameSides_of_crossing_cycle {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (hinj : Function.Injective p)
    (hgen : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (hcross : CrossingFourCycles G p) {a b c d : V}
    (hne₁ : a ≠ b) (hne₂ : c ≠ d) (hab : ¬ G.Adj a b) (hcd : ¬ G.Adj c d)
    (hac : G.Adj a c) (hcb : G.Adj c b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    SameSide (p a) (p b) (p c) (p d) ∧ SameSide (p c) (p d) (p a) (p b) := by
  have hc := hgen a b c hne₁ hcb.ne.symm hac.ne
  have hd := hgen a b d hne₁ hbd.ne hda.ne.symm
  have ha := hgen c d a hne₂ hda.ne hac.ne.symm
  have hb := hgen c d b hne₂ hbd.ne.symm hcb.ne
  rcases four_cycle_intersections hcross
    (induced_four_cycle hne₁ hne₂ hab hcd hac hcb hbd hda) with h | h
  · exact sameSides_of_intersection (hinj.ne hne₁) (hinj.ne hne₂) hc hd ha hb h
  · have ha' : orient (p d) (p c) (p a) ≠ 0 := by rwa [orient_swap, neg_ne_zero]
    have hb' : orient (p d) (p c) (p b) ≠ 0 := by rwa [orient_swap, neg_ne_zero]
    have hs := sameSides_of_intersection (hinj.ne hne₁) (hinj.ne hne₂.symm)
      hd hc ha' hb'
      (by rwa [segment_symm ℝ (p a) (p d), segment_symm ℝ (p b) (p c), Set.inter_comm])
    exact ⟨hs.1.symm, hs.2.swap_line⟩

private abbrev SubdivisionEdge := {e : Fin 5 × Fin 5 // e.1 < e.2}
private abbrev Vertex := Fin 5 ⊕ SubdivisionEdge

private abbrev branch (i : Fin 5) : Vertex := Sum.inl i

private def edgeVertex (i j : Fin 5) (h : i ≠ j) : Vertex :=
  Sum.inr ⟨(min i j, max i j), min_lt_max.mpr h⟩

private lemma edgeVertex_comm (i j : Fin 5) (h : i ≠ j) :
    edgeVertex i j h = edgeVertex j i h.symm := by
  unfold edgeVertex
  congr 1
  apply Subtype.ext
  exact Prod.ext (min_comm i j) (max_comm i j)

private def subdivisionAdj : Vertex → Vertex → Prop
  | .inl i, .inr e => i = e.val.1 ∨ i = e.val.2
  | .inr e, .inl i => i = e.val.1 ∨ i = e.val.2
  | _, _ => False

/-- The graph obtained by subdividing each edge of the complete graph on five vertices once. -/
private def subdivision : SimpleGraph Vertex where
  Adj := subdivisionAdj
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

private lemma adj_branch_edgeVertex (i j k : Fin 5) (hjk : j ≠ k) :
    subdivision.Adj (branch i) (edgeVertex j k hjk) ↔ i = j ∨ i = k := by
  change i = min j k ∨ i = max j k ↔ i = j ∨ i = k
  rcases le_total j k with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, or_comm]

/-- Two arms of independent subdivided edges induce a matching, so in the complement
their four endpoints form an induced four-cycle whose diagonals are the arms. -/
private lemma arm_sides (p : Vertex → Plane) (hp : Function.Injective p)
    (hgen : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (hcross : CrossingFourCycles (subdivisionᶜ) p)
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) :
    SameSide (p (branch i)) (p (edgeVertex i j hij)) (p (branch k)) (p (edgeVertex k l hkl)) ∧
    SameSide (p (branch k)) (p (edgeVertex k l hkl)) (p (branch i)) (p (edgeVertex i j hij)) := by
  have hi := (adj_branch_edgeVertex i i j hij).mpr (Or.inl rfl)
  have hk := (adj_branch_edgeVertex k k l hkl).mpr (Or.inl rfl)
  have hnoti : ¬ subdivision.Adj (branch i) (edgeVertex k l hkl) :=
    fun h => ((adj_branch_edgeVertex i k l hkl).mp h).elim hik hil
  have hnotk : ¬ subdivision.Adj (branch k) (edgeVertex i j hij) :=
    fun h => ((adj_branch_edgeVertex k i j hij).mp h).elim hik.symm hjk.symm
  have hmid : edgeVertex i j hij ≠ edgeVertex k l hkl := by
    intro he
    exact hnoti (he ▸ hi)
  have hne₁ : branch i ≠ edgeVertex i j hij := by simp [edgeVertex]
  have hne₂ : branch k ≠ edgeVertex k l hkl := by simp [edgeVertex]
  have hne₃ : branch k ≠ edgeVertex i j hij := by simp [edgeVertex]
  have hne₄ : branch i ≠ edgeVertex k l hkl := by simp [edgeVertex]
  apply sameSides_of_crossing_cycle hp hgen hcross hne₁ hne₂
  · exact fun h => ((SimpleGraph.compl_adj _ _ _).mp h).2 hi
  · exact fun h => ((SimpleGraph.compl_adj _ _ _).mp h).2 hk
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨by simpa using hik, fun h => h⟩
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hne₃, hnotk⟩
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hmid, fun h => h⟩
  · exact ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne₄, hnoti⟩).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58726.main) := by
  intro h
  let e : Vertex ≃ Fin 15 := Fintype.equivFinOfCardEq (by decide)
  let G := (subdivisionᶜ).comap e.symm
  obtain ⟨p, hp, hcol, hcycles⟩ := h 15 G
  let q : Vertex → Plane := p ∘ e
  have hq : Function.Injective q := hp.comp e.injective
  have hgen (a b c : Vertex) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      orient (q a) (q b) (q c) ≠ 0 := by
    intro hz
    exact hcol (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hac)
      (collinear_of_orient_zero (hq.ne hab) hz)
  have hfour : CrossingFourCycles (subdivisionᶜ) q := by
    intro v hv
    have hv' : IsInducedCycle G (e ∘ v) := by
      refine ⟨e.injective.comp hv.1, ?_⟩
      intro i j
      simpa only [G, SimpleGraph.comap_adj, Function.comp_apply, Equiv.symm_apply_apply]
        using hv.2 i j
    exact hcycles 4 (e ∘ v) le_rfl hv'
  obtain ⟨a, b, c, d, hcross⟩ := five_cross (q ∘ branch) (by
    intro i j k hij hjk hik
    exact hgen _ _ _ (by simpa using hij) (by simpa using hjk) (by simpa using hik))
  change Cross (q (branch a)) (q (branch b)) (q (branch c)) (q (branch d)) at hcross
  have hab : a ≠ b := by rintro rfl; simp [Cross, orient] at hcross
  have hcd : c ≠ d := by rintro rfl; simp [Cross, orient] at hcross
  have hac : a ≠ c := by rintro rfl; simp [Cross, orient_left] at hcross
  have had : a ≠ d := by rintro rfl; simp [Cross, orient_left] at hcross
  have hbc : b ≠ c := by rintro rfl; simp [Cross, orient_right] at hcross
  have hbd : b ≠ d := by rintro rfl; simp [Cross, orient_right] at hcross
  have hac' := arm_sides q hq hgen hfour hab hcd hac had hbc
  have had' := arm_sides q hq hgen hfour hab hcd.symm had hac hbd
  have hbc' := arm_sides q hq hgen hfour hab.symm hcd hbc hbd hac
  have hbd' := arm_sides q hq hgen hfour hab.symm hcd.symm hbd hbc had
  rw [edgeVertex_comm d c hcd.symm] at had'
  rw [edgeVertex_comm b a hab.symm] at hbc'
  rw [edgeVertex_comm b a hab.symm, edgeVertex_comm d c hcd.symm] at hbd'
  exact no_cross_of_subdivision (hac'.1.trans had'.1.symm) (hbc'.1.trans hbd'.1.symm)
    (hac'.2.trans hbc'.2.symm) hac'.2 (had'.2.trans hbd'.2.symm) had'.2
    (hgen _ _ _ (by simpa using hab) (by simp [edgeVertex]) (by simp [edgeVertex])) hcross
