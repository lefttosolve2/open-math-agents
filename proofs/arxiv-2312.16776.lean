import OMAStatements.S_arxiv_2312_16776
import Mathlib

open OMA.S_arxiv_2312_16776

lemma greatest_aux {α : Type} (e : Option α → Option α) (he : e none = none) (x : Option α) (m : ℕ)
    (h1 : e^[m] x ≠ none) (h2 : e^[m + 1] x = none) : IsGreatest {k : ℕ | e^[k] x ≠ none} m := by
  refine ⟨h1, fun k hk => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  apply hk
  have h3 : e^[d + (m + 1)] x = none := by
    rw [Function.iterate_add_apply, h2, Function.iterate_fixed he]
  rw [Nat.add_comm] at h3
  exact h3

lemma l12 {n : ℕ} (i j : Fin n) (hne : i ≠ j) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  apply greatest_aux _ rfl
  · by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;>
      simp [lengthUp, step, hi, hj, hne, hne.symm, Function.iterate_succ_apply]
  · by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;>
      simp [lengthUp, step, hi, hj, hne, hne.symm, Function.iterate_succ_apply]

lemma l34 {n : ℕ} (i j : Fin n) (S : Finset (Fin n)) :
    Even (lengthUp i j S + lengthUp j i S) ∧
      ((lengthUp j i S : ℕ) : ℤ) - (lengthUp i j S : ℕ) = 2 * (weight S i - weight S j) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp, weight, hi, hj]

lemma step_mem {n : ℕ} (i j : Fin n) (hne : i ≠ j) (S C : Finset (Fin n))
    (h : step i j (some S) = some C) : i ∈ C := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [step, hi, hj] at h
  all_goals (subst h; simp [hi, hne])

lemma step_inv {n : ℕ} (i j : Fin n) (hne : i ≠ j) (S C : Finset (Fin n))
    (h : step i j (some S) = some C) : step j i (some C) = some S := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [step, hi, hj] at h
  · subst h
    simp [step, hi, hj, hne, Finset.insert_erase hj]
  · subst h
    simp [step, hi, hj, hne, Finset.erase_insert hi]

lemma weight_erase {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) :
    weight (S.erase j) - weight S = -(Pi.single j 1) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [weight, hj]
  · simp [weight, Finset.mem_erase, hk, Pi.single_apply]

lemma weight_insert {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    weight (insert i S) - weight S = Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [weight, hi]
  · simp [weight, Finset.mem_insert, hk, Pi.single_apply]

lemma l6 {n : ℕ} (i j : Fin n) (hne : i ≠ j) (S C : Finset (Fin n))
    (h : step i j (some S) = some C) :
    weight C - weight S =
      if Even (lengthUp i j S) then Pi.single i 1 else -(Pi.single j 1) := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [step, hi, hj] at h
  · subst h
    simp [lengthUp, hi, hj, weight_erase S j hj]
  · subst h
    simp [lengthUp, hi, hj, weight_insert S i hi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S hS
  have hne : i ≠ j := by
    rintro rfl
    omega
  intro e f ε φ
  refine ⟨l12 i j hne S, l12 j i hne.symm S, (l34 i j S).1, (l34 i j S).2, ?_, ?_⟩
  · rintro C (h | h)
    · exact ⟨i, step_mem i j hne S C h⟩
    · exact ⟨j, step_mem j i hne.symm S C h⟩
  · intro C
    exact ⟨⟨step_inv i j hne S C, step_inv j i hne.symm C S⟩, l6 i j hne S C⟩
