import OMAStatements.S_mo_319920

open OMA.S_mo_319920 Set

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro h
  letI : TopologicalSpace (ℕ → ℝ) := boxTopology
  letI : PathConnectedSpace (ℕ → ℝ) := h
  let B : Set (ℕ → ℝ) := {f | ∃ M : ℝ, ∀ n, f n ≤ M}
  let V (f : ℕ → ℝ) := Set.pi univ fun n => Ioo (f n - 1) (f n + 1)
  have hV (f : ℕ → ℝ) : IsOpen (V f) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, fun _ => isOpen_Ioo, rfl⟩
  have hfV (f : ℕ → ℝ) : f ∈ V f := by
    intro n _
    exact ⟨by linarith, by linarith⟩
  have hVB (f g : ℕ → ℝ) (hg : g ∈ V f) : f ∈ B ↔ g ∈ B := by
    constructor
    · rintro ⟨M,hM⟩
      exact ⟨M+1, fun n => (hg n (mem_univ _)).2.le.trans (add_le_add_left (hM n) 1)⟩
    · rintro ⟨M,hM⟩
      exact ⟨M+1, fun n => by linarith [(hg n (mem_univ _)).1, hM n]⟩
  have hB : IsClopen B := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_forall_mem_open.mpr fun f hf =>
        ⟨V f, fun g hg hgb => hf ((hVB f g hg).mpr hgb), hV f, hfV f⟩
    · exact isOpen_iff_forall_mem_open.mpr fun f hf =>
        ⟨V f, fun g hg => (hVB f g hg).mp hf, hV f, hfV f⟩
  have he : B = univ := (isClopen_iff.mp hB).resolve_left (by
    intro h0
    have hz : (fun _ : ℕ => (0 : ℝ)) ∈ B := ⟨0, fun _ => le_rfl⟩
    rw [h0] at hz
    exact hz)
  have hb : (fun n : ℕ => (n : ℝ)) ∈ B := he.symm ▸ mem_univ _
  obtain ⟨M,hM⟩ := hb
  obtain ⟨n,hn⟩ := exists_nat_gt M
  exact hn.not_ge (hM n)
