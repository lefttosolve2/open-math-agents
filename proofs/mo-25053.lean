import OMAStatements.S_mo_25053

open MeasureTheory Filter Topology
open OMA.S_mo_25053

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, _, hf⟩ := h 1 le_rfl 0 0 ⟨0, by simp⟩
  apply hf
  have hid : T 0 0 = id := by
    funext g x
    simp [T]
    <;> ring
  filter_upwards with x
  exact ⟨f x, by simpa [hid] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))⟩
