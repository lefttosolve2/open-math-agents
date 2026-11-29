import OMAStatements.S_mo_371123

open Set OMA.S_mo_371123

theorem OMA.solution : type_of% @OMA.S_mo_371123.main := by
  classical
  intro s hs hs1
  refine ⟨id, ⟨continuous_id.continuousOn, strictMono_id.strictMonoOn _, rfl, rfl⟩, ?_, ?_⟩
  · simp [slow]
  intro X Y
  let S := (↑(X ∪ Y) : Set ℝ)
  have hfin : S.Finite := (X ∪ Y).finite_toSet
  let d := min s (1 - s)
  have hd : 0 < d := lt_min hs (sub_pos.mpr hs1)
  obtain ⟨m, hm, hmS⟩ : ∃ m ∈ Ioo (0 : ℝ) d, m ∉ S := by
    by_contra! hn
    exact (Set.Ioo_infinite hd) (hfin.subset hn)
  have ho : IsOpen (Ioo (0 : ℝ) d ∩ Sᶜ) := isOpen_Ioo.inter hfin.isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho m ⟨hm, hmS⟩
  let a := m - r / 2
  let b := m + r / 2
  have ha : a ∈ Ioo (0 : ℝ) d := (hball (show a ∈ Metric.ball m r by
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [show a - m = -(r / 2) by dsimp [a]; ring, abs_neg, abs_of_pos (by positivity)]
    linarith)).1
  have hb : b ∈ Ioo (0 : ℝ) d := (hball (show b ∈ Metric.ball m r by
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [show b - m = r / 2 by dsimp [b]; ring, abs_of_pos (by positivity)]
    linarith)).1
  have havoid (x : ℝ) (hx : x ∈ S) : ¬ (a < x ∧ x < b) := by
    intro hab
    have hmbr : x ∈ Metric.ball m r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [a, b] at hab
      constructor <;> linarith [hab.1, hab.2]
    exact (hball hmbr).2 hx
  let B (x : ℝ) := max 0 (min (x - a) (b - x))
  let h (x : ℝ) := x + B x / 2
  have hB : LipschitzWith 1 B := by
    have left : LipschitzWith 1 (fun x : ℝ => x - a) :=
      LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_sub_right]; simp)
    have right : LipschitzWith 1 (fun x : ℝ => b - x) :=
      LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_sub_left]; simp)
    simpa using (left.min right).const_max 0
  have hmono : StrictMono h := by
    intro x y hxy
    have hh := hB.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_neg (sub_neg.mpr hxy)] at hh
    have hl := (abs_le.mp hh).2
    change x + B x / 2 < y + B y / 2
    linarith
  have hfix (x : ℝ) (hx : ¬ (a < x ∧ x < b)) : h x = x := by
    have hh : min (x - a) (b - x) ≤ 0 := by
      by_contra! hh
      exact hx ⟨by linarith [(lt_min_iff.mp hh).1], by linarith [(lt_min_iff.mp hh).2]⟩
    simp [h, B, max_eq_left hh]
  have ha0 : 0 < a := ha.1
  have hbs : b < s := hb.2.trans_le (min_le_left ..)
  have hm1 : m ≤ 1 - s := (hm.2.trans_le (min_le_right ..)).le
  have hcont : Continuous h := continuous_id.add (hB.continuous.div_const 2)
  refine ⟨h, ⟨hcont.continuousOn, hmono.strictMonoOn _, hfix 0 (by intro k; linarith [k.1]),
    hfix 1 (by intro k; linarith [k.2])⟩, ?_, ?_, ?_⟩
  · refine ⟨m, ⟨hm.1.le, hm1⟩, ?_⟩
    rw [hfix (m + s) (by intro k; linarith [k.2, hm.1])]
    have hBm : 0 < B m := by
      change 0 < max 0 (min (m - a) (b - m))
      refine (lt_min ?_ ?_).trans_le (le_max_right _ _)
      all_goals dsimp [a, b]; linarith
    change m + s - (m + B m / 2) < s
    linarith
  · intro x hx
    exact hfix x (havoid x (Finset.mem_union_left _ hx))
  · intro y hy x _
    have hh : h y = y := hfix y (havoid y (Finset.mem_union_right _ hy))
    change h x = y ↔ x = y
    conv_lhs => rw [← hh]
    exact hmono.injective.eq_iff
