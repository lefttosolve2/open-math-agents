import Mathlib

/-!
# Free groups of larger rank embed into the free group of rank 2
Source: https://mathoverflow.net/questions/79528
The asker wants to know in which varieties of groups the relatively free groups of bigger
rank embed into those of smaller rank. For the variety of all groups, the relatively free
groups are the free groups. The claim below: the free group of countably infinite rank
embeds in the free group of rank 2, and hence every free group of finite rank does too.
-/

namespace OMA.S_mo_79528

theorem main :
    (∃ f : FreeGroup ℕ →* FreeGroup (Fin 2), Function.Injective f) ∧
    (∀ n : ℕ, ∃ f : FreeGroup (Fin n) →* FreeGroup (Fin 2), Function.Injective f) := by
  sorry

end OMA.S_mo_79528
