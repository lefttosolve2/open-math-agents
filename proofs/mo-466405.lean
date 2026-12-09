import OMAStatements.S_mo_466405

-- Problem: Kaplan-Yorke dimension at the end of the spectrum
-- Upstream: formal-conjectures statements/mo-466405.lean:0 (declaration OMA.S_mo_466405.main)
-- Credit: @MatthewTomas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo466405Proof

open OMA.S_mo_466405

private lemma ky_eq_n {n : ℕ} (L : Fin n → ℝ) (hL : 0 < ∑ i, L i) : ky L = (n : ℝ) := by
  unfold ky
  have hmem : (n : ℝ) ∈ {d : ℝ | d ∈ Set.Icc (0 : ℝ) (n : ℝ) ∧
      0 ≤ ∑ i : Fin n, min 1 (max 0 (d - (i.val : ℝ))) * L i} := by
    refine ⟨⟨Nat.cast_nonneg n, le_rfl⟩, ?_⟩
    have hterm : ∀ i : Fin n, min (1 : ℝ) (max 0 ((n : ℝ) - (i.val : ℝ))) * L i = L i := by
      intro i
      have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      have h1 : (1 : ℝ) ≤ (n : ℝ) - (i.val : ℝ) := by linarith
      have hmax : max (0 : ℝ) ((n : ℝ) - (i.val : ℝ)) = (n : ℝ) - (i.val : ℝ) :=
        max_eq_right (by linarith)
      rw [hmax, min_eq_left h1, one_mul]
    simp_rw [hterm]
    exact le_of_lt hL
  have hbdd : BddAbove {d : ℝ | d ∈ Set.Icc (0 : ℝ) (n : ℝ) ∧
      0 ≤ ∑ i : Fin n, min 1 (max 0 (d - (i.val : ℝ))) * L i} :=
    ⟨(n : ℝ), fun d hd => hd.1.2⟩
  exact le_antisymm (csSup_le ⟨(n : ℝ), hmem⟩ fun d hd => hd.1.2) (le_csSup hbdd hmem)

end OMA.Mo466405Proof

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  refine ⟨fun {n} L hL => OMA.Mo466405Proof.ky_eq_n L hL, fun L hL => ?_⟩
  have hsum : 0 < ∑ i : Fin 1, L i := by simpa using hL
  simpa using OMA.Mo466405Proof.ky_eq_n L hsum
