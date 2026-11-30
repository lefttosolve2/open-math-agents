import OMAStatements.S_arxiv_2312_16776

open OMA.S_arxiv_2312_16776

private lemma stepInverse {n : ℕ} {i j : Fin n} (h : i ≠ j)
    {S C : Finset (Fin n)} (he : step i j (some S) = some C) :
    C.Nonempty ∧ step j i (some C) = some S := by
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · have hc : S.erase j = C := by simpa [step, hi, hj] using he
      subst C
      have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨h, hi⟩
      exact ⟨⟨i, hi'⟩, by
        simp [step, hi', Finset.notMem_erase, Finset.insert_erase hj]⟩
    · have hc : insert i S = C := by simpa [step, hi, hj] using he
      subst C
      have hj' : j ∈ insert i S := Finset.mem_insert.mpr (Or.inr hj)
      exact ⟨⟨i, Finset.mem_insert_self _ _⟩, by
        simp [step, hj', Finset.erase_insert hi]⟩
  · simp [step, hj] at he

private lemma stepLength {n : ℕ} {i j : Fin n} (h : i ≠ j) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  have hstop : (step i j)^[lengthUp i j S] (some S) ≠ none ∧
      (step i j)^[lengthUp i j S + 1] (some S) = none := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [lengthUp, Function.iterate_succ_apply', step, hi, hj, h, Ne.symm h,
        Finset.mem_erase]
  refine ⟨hstop.1, ?_⟩
  intro k hk
  change (step i j)^[k] (some S) ≠ none at hk
  by_contra! hlt
  have hdecomp : k = (k - (lengthUp i j S + 1)) + (lengthUp i j S + 1) := by omega
  apply hk
  rw [hdecomp, Function.iterate_add_apply, hstop.2]
  exact Function.iterate_fixed rfl _

private lemma stepWeight {n : ℕ} {i j : Fin n} (h : i ≠ j)
    {S C : Finset (Fin n)} (he : step i j (some S) = some C) :
    weight C - weight S =
      if Even (lengthUp i j S) then Pi.single i 1 else -(Pi.single j 1) := by
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · have hc : S.erase j = C := by simpa [step, hi, hj] using he
      subst C
      funext a
      by_cases ha : a = j
      · subst a
        norm_num [weight, hj, lengthUp, hi]
      · simp [weight, hj, lengthUp, hi, ha, Ne.symm ha, Finset.mem_erase, Pi.single_apply]
    · have hc : insert i S = C := by simpa [step, hi, hj] using he
      subst C
      funext a
      by_cases ha : a = i
      · subst a
        norm_num [weight, hi, hj, lengthUp]
      · simp [weight, hj, lengthUp, hi, ha, Ne.symm ha, Finset.mem_insert, Pi.single_apply]
  · simp [step, hj] at he

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _
  have h : i ≠ j := by
    rintro rfl
    omega
  dsimp only
  refine ⟨stepLength h S, stepLength h.symm S, ?_, ?_, ?_, ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp, hi, hj]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp, weight, hi, hj]
  · intro C he
    exact he.elim (fun he => (stepInverse h he).1) (fun hf => (stepInverse h.symm hf).1)
  · intro C
    exact ⟨⟨fun he => (stepInverse h he).2, fun hf => (stepInverse h.symm hf).2⟩,
      stepWeight h⟩
