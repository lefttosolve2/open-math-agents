import OMAStatements.S_mo_149397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t h
  by_contra hc
  push Not at hc
  have hlt : ∑ i, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => hc i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn'] at h
  linarith
