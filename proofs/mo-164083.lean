import OMAStatements.S_mo_164083
open OMA.S_mo_164083

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  rcases hF with ⟨hb, hm, ht⟩
  have eu (i t : Fin (n+1)) : ∃ j, i ≤ j ∧ upper F i t = F j t := by
    simpa only [upper, Finset.mem_Ici] using (Finset.exists_mem_eq_sup' (s := Finset.Ici i) ⟨i, Finset.mem_Ici.mpr le_rfl⟩ (fun j => F j t))
  have el (i t : Fin (n+1)) : ∃ j, j ≤ i ∧ lower F i t = F j t := by
    simpa only [lower, Finset.mem_Iic] using (Finset.exists_mem_eq_inf' (s := Finset.Iic i) ⟨i, Finset.mem_Iic.mpr le_rfl⟩ (fun j => F j t))
  have U (i j t : Fin (n+1)) (h : i ≤ j) : F j t ≤ upper F i t :=
    Finset.le_sup' (fun k => F k t) (Finset.mem_Ici.mpr h)
  have L (i j t : Fin (n+1)) (h : i ≤ j) : lower F j t ≤ F i t :=
    Finset.inf'_le (fun k => F k t) (Finset.mem_Iic.mpr h)
  have sm : StochMonotone (project F) := by
    intro t i j hij
    obtain ⟨a, ha, ea⟩ := eu j t
    obtain ⟨b, hb', eb⟩ := el i t
    change (upper F j t + lower F j t) / 2 ≤ (upper F i t + lower F i t) / 2
    rw [ea, eb]
    linarith [U i a t (hij.trans ha), L b j t (hb'.trans hij)]
  refine ⟨⟨?_, ?_, ?_⟩, sm, ?_⟩
  · intro i t
    obtain ⟨a, _, ea⟩ := eu i t
    obtain ⟨b, _, eb⟩ := el i t
    simp only [project, ea, eb]
    constructor <;> linarith [(hb a t).1, (hb a t).2, (hb b t).1, (hb b t).2]
  · intro i t s hts
    obtain ⟨a, ha, ea⟩ := eu i t
    obtain ⟨b, hb', eb⟩ := el i s
    simp only [project, ea, eb]
    linarith [hm a hts, hm b hts, U i a s ha, L b i t hb']
  · intro i
    obtain ⟨a, _, ea⟩ := eu i (Fin.last n)
    obtain ⟨b, _, eb⟩ := el i (Fin.last n)
    rw [project, ea, eb, ht a, ht b]
    norm_num
  · intro ε _
    have nec (G : Rows n) (hs : StochMonotone G) (hw : Within F G ε) (i j t : Fin (n+1)) (h : i ≤ j) : F j t - F i t ≤ 2 * ε := by
      have h1 := (abs_le.mp (hw j t)).2
      have h2 := (abs_le.mp (hw i t)).1
      have h3 : G j t ≤ G i t := hs t h
      linarith
    have suffi (hv : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) : Within F (project F) ε := by
      intro i t
      obtain ⟨a, ha, ea⟩ := eu i t
      obtain ⟨b, hb', eb⟩ := el i t
      apply abs_le.mpr
      simp only [project]
      constructor
      · linarith [hv i a t ha, L i i t le_rfl]
      · linarith [hv b i t hb', U i i t le_rfl]
    exact ⟨⟨suffi, nec _ sm⟩, fun G _ hs hw => suffi (nec G hs hw)⟩
