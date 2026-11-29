import OMAStatements.S_mo_214373
import Mathlib

-- Problem: non averaging sequences in finite groups (MathOverflow 214373)
-- Credit: @yhay81
-- Enumerate {0,1}^n by Fin (2^n). In ZMod 3, 2a = b + c with a, b, c in {0,1} forces
-- a = b = c (checked by decide), so 2 x_i = x_j + x_k coordinatewise forces x_i = x_j = x_k.

namespace OMA.P214373

def emb (a : Fin 2) : ZMod 3 := (a.val : ZMod 3)

theorem emb_inj : ∀ a b : Fin 2, emb a = emb b → a = b := by decide

theorem key : ∀ a b c : Fin 2, emb a + emb a = emb b + emb c → a = b ∧ b = c := by decide

theorem vals : ∀ a : Fin 2, emb a = 0 ∨ emb a = 1 := by decide

end OMA.P214373

open OMA.P214373 in
theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  have hc : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
  let e : Fin (2 ^ n) ≃ (Fin n → Fin 2) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i m => emb (e i m), ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    funext m
    exact emb_inj _ _ (congrFun h m)
  · intro i m
    exact vals _
  · intro i j k hne h
    apply hne
    have hm : ∀ m, e i m = e j m ∧ e j m = e k m := fun m => key _ _ _ (congrFun h m)
    exact ⟨e.injective (funext fun m => (hm m).1), e.injective (funext fun m => (hm m).2)⟩
