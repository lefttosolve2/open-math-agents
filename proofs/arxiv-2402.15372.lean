import OMAStatements.S_arxiv_2402_15372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d _ u _ hu
  unfold OMA.S_arxiv_2402_15372.cliqueWeight
  have hN : (0:ℤ) < (n:ℤ) + d + 1 := by positivity
  generalize hNdef : (n:ℤ) + d + 1 = N at hN hu ⊢
  have hle : ∀ i, (u i ≤ (n:ℤ) + d ↔ u i < N) := fun i => by omega
  simp only [hle]
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (h i).2
  · intro hs
    by_contra hc
    push_neg at hc
    obtain ⟨i, hi⟩ := hc
    by_cases h0 : u i < 0
    · have hneg : ∀ j, u j / N ≤ 0 := fun j => by
        have := hu j i
        have : u j / N < 1 := (Int.ediv_lt_iff_lt_mul hN).2 (by linarith)
        omega
      have hi' : u i / N < 0 := (Int.ediv_lt_iff_lt_mul hN).2 (by linarith)
      have : ∑ j, u j / N < ∑ _j : Fin n, (0:ℤ) :=
        Finset.sum_lt_sum (fun j _ => hneg j) ⟨i, Finset.mem_univ _, hi'⟩
      simp at this
      omega
    · have hge : N ≤ u i := by
        have := hi (by omega)
        omega
      have hpos : ∀ j, 0 ≤ u j / N := fun j => by
        have := hu i j
        exact Int.ediv_nonneg (by linarith) hN.le
      have hi' : 1 ≤ u i / N := (Int.le_ediv_iff_mul_le hN).2 (by linarith)
      have : ∑ _j : Fin n, (0:ℤ) < ∑ j, u j / N :=
        Finset.sum_lt_sum (fun j _ => hpos j) ⟨i, Finset.mem_univ _, by omega⟩
      simp at this
      omega
