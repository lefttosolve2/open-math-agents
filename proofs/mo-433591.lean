import OMAStatements.S_mo_433591

namespace OMA.P_mo_433591

open OMA.S_mo_433591

theorem solution : ∀ n : ℕ,
  let N := n+3
  (0 : ZMod N)=((N : ℕ) : ZMod N) ∧
  (∀ i : ℕ, ((i+1 : ℕ) : ZMod N) = (i : ZMod N)+1) ∧
  Function.Bijective (fun i : Fin N => ((i.val : ℕ) : ZMod N)) := by
  intro n
  dsimp only
  refine ⟨by simp, fun i => by push_cast; rfl, ?_⟩
  have hNe : NeZero (n + 3) := ⟨by omega⟩
  constructor
  · intro i j hij
    have hi := congr_arg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hi
    exact Fin.ext hi
  · intro x
    exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩

end OMA.P_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := OMA.P_mo_433591.solution
