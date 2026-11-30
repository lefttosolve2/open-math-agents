import OMAStatements.S_mo_208019

open OMA.S_mo_208019 Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  classical
  have leEdge (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : s i ≤ edge s :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have attain (s : Fin (n + 1) → ℝ) : ∃ i, s i = edge s := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image s) _)
    exact ⟨i, hi⟩
  have bounds (s : Fin (n + 1) → ℝ) {z : ℝ} (hz : edge s < z) :
      1 / (z - edge s) ≤ cauchy s z ∧ cauchy s z ≤ ((n : ℝ) + 1) / (z - edge s) := by
    obtain ⟨i, hi⟩ := attain s
    constructor
    · rw [← hi]
      exact Finset.single_le_sum (f := fun j => 1 / (z - s j))
        (fun j _ => one_div_nonneg.mpr (by linarith [leEdge s j])) (Finset.mem_univ i)
    · calc
        _ ≤ ∑ _ : Fin (n + 1), 1 / (z - edge s) :=
          Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le (by linarith)
            (sub_le_sub_left (leEdge s j) z)
        _ = _ := by simp [div_eq_mul_inv]
  have gap (s : Fin (n + 1) → ℝ) {e z : ℝ} (he : 0 < e) (h : IsLevel s e z) :
      1 / e ≤ z - edge s ∧ z - edge s ≤ ((n : ℝ) + 1) / e := by
    obtain ⟨hlo, hhi⟩ := bounds s h.1
    rw [h.2] at hlo hhi
    have hp : 0 < z - edge s := sub_pos.mpr h.1
    exact ⟨(div_le_iff₀ he).mpr (by simpa [mul_comm] using (div_le_iff₀ hp).mp hlo),
      (le_div_iff₀ he).mpr (by simpa [mul_comm] using (le_div_iff₀ hp).mp hhi)⟩
  have level (s : Fin (n + 1) → ℝ) {e : ℝ} (he : 0 < e) : ∃! z, IsLevel s e z := by
    let p := edge s + 1 / e
    let q := edge s + ((n : ℝ) + 1) / e
    have hn : (0 : ℝ) ≤ n := by positivity
    have hp : edge s < p := by dsimp [p]; exact lt_add_of_pos_right _ (by positivity)
    have hq : edge s < q := by dsimp [q]; exact lt_add_of_pos_right _ (by positivity)
    have hpq : p ≤ q := by
      dsimp [p, q]
      gcongr
      linarith
    have lower : e ≤ cauchy s p := by
      have h := (bounds s hp).1
      have h' : 1 / (p - edge s) = e := by dsimp [p]; rw [add_sub_cancel_left]; field_simp
      rwa [h'] at h
    have upper : cauchy s q ≤ e := by
      have h := (bounds s hq).2
      have h' : ((n : ℝ) + 1) / (q - edge s) = e := by
        dsimp [q]
        rw [add_sub_cancel_left]
        field_simp
      rwa [h'] at h
    have hc : ContinuousOn (cauchy s) (Icc p q) := by
      unfold cauchy
      apply continuousOn_finsetSum
      intro i _
      exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun z hz => ne_of_gt (by linarith [hz.1, leEdge s i]))
    obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hpq hc ⟨upper, lower⟩
    have hz' : edge s < z := hp.trans_le hz.1
    refine ⟨z, ⟨hz', hze⟩, fun w hw => ?_⟩
    have strict : StrictAntiOn (cauchy s) (Ioi (edge s)) := by
      intro x hx y hy hxy
      unfold cauchy
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        one_div_lt_one_div_of_lt (by linarith [mem_Ioi.mp hx, leEdge s i])
          (sub_lt_sub_right hxy _)
    exact strict.injOn hw.1 hz' (hw.2.trans hze.symm)
  refine ⟨?_, fun e he => ⟨level a he, ?_⟩⟩
  · intro heq
    have cmp (s t : Fin (n + 1) → ℝ) (hst : edge t < edge s)
        (h : ∀ z > edge s, cauchy s z = cauchy t z) : False := by
      let e := ((n : ℝ) + 1) / (edge s - edge t)
      have he : 0 < e := by dsimp [e]; positivity
      obtain ⟨z, hz, _⟩ := level s he
      have hzt : IsLevel t e z := ⟨hst.trans hz.1, (h z hz.1).symm.trans hz.2⟩
      have hu := (gap t he hzt).2
      have hcancel : ((n : ℝ) + 1) / e = edge s - edge t := by
        dsimp [e]
        field_simp
      rw [hcancel] at hu
      linarith [hz.1]
    rcases lt_trichotomy (edge a) (edge b) with h | h | h
    · exact (cmp b a h fun z hz => (heq z (by rwa [max_eq_right h.le])).symm).elim
    · exact h
    · exact (cmp a b h fun z hz => heq z (by rwa [max_eq_left h.le])).elim
  · intro x y hx hy
    obtain ⟨hx₁, hx₂⟩ := gap a he hx
    obtain ⟨hy₁, hy₂⟩ := gap b he hy
    rw [add_div] at hx₂ hy₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
