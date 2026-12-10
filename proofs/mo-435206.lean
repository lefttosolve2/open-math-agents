import OMAStatements.S_mo_435206

namespace OMA.S_mo_435206

lemma a_one (ω : ℕ → Bool) (n : ℕ) : a 1 0 ω n = n + 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    simp only [a, ih]
    split_ifs <;> push_cast <;> ring

lemma sum_a (ω : ℕ → Bool) (N : ℕ) :
    (∑ i ∈ Finset.range N, a 1 0 ω i) = (N : ℝ) * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, a_one]
    push_cast
    ring

lemma avg_tendsto (ω : ℕ → Bool) :
    Filter.Tendsto (average 1 0 ω) Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / 2) Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [average, sum_a]
  field_simp

end OMA.S_mo_435206

theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  rintro ⟨F, hF⟩
  have h := hF 0 1 0 ⟨le_refl _, zero_le_one, zero_le_one, le_refl _, le_refl _⟩
    (fun _ => false) ⟨fun _ _ => rfl, fun h => absurd h zero_ne_one⟩
  exact not_tendsto_nhds_of_tendsto_atTop (OMA.S_mo_435206.avg_tendsto _) _ h
