import OMAStatements.S_oeis_a257705

namespace OMA

lemma a257705_step_ge (L : List (ℤ × ℤ)) (hL : 2 ≤ L.headI.1) :
    2 ≤ (S_oeis_a257705.step L).1 := by
  unfold S_oeis_a257705.step
  simp only
  split_ifs with hS
  · have hm := Finset.max'_mem _ hS
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    simp only
    omega
  · simp only
    omega

lemma a257705_hist_ge (n : ℕ) : 2 ≤ (S_oeis_a257705.hist 2 0 n).headI.1 := by
  induction n with
  | zero => simp [S_oeis_a257705.hist]
  | succ n ih =>
    simp only [S_oeis_a257705.hist, List.headI_cons]
    exact a257705_step_ge _ ih

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257705.main) := by
  intro h
  have h2 := ((h 2 0).2.1 (by norm_num)).2
  have h1 : (1 : ℤ) ∈ Set.range (OMA.S_oeis_a257705.A 2 0) := by
    rw [h2]; simp
  obtain ⟨n, hn⟩ := h1
  have := OMA.a257705_hist_ge n
  unfold OMA.S_oeis_a257705.A at hn
  omega
