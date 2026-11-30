import OMAStatements.S_mo_330895

/-!
Proof: take `n = 4`, which is composite. Its only primality radius is `r = 1` (`3` and `5` are
prime; `r = 2` gives `6` and `r = 3` gives `1`, `r = 4` gives `0`). So `g 4 = 1`, and the Sidon
set `S = {1}` has `S.card = 1 > (1 - ε) · 1` for every `ε > 0`.
-/

namespace OMA.S_mo_330895

theorem radii_four : primalityRadii 4 = {1} := by
  decide

end OMA.S_mo_330895

open OMA.S_mo_330895 in
theorem OMA.solution : type_of% @OMA.S_mo_330895.main := by
  intro ε hε
  refine ⟨4, by decide, by norm_num, {1}, by rw [radii_four], ?_, ?_⟩
  · intro a ha b hb c hc d hd _
    simp only [Finset.mem_singleton] at ha hb hc hd
    subst ha hb hc hd
    exact Or.inl ⟨rfl, rfl⟩
  · have hg : g 4 = 1 := by unfold g; rw [radii_four]; rfl
    rw [hg]
    simp
    linarith
