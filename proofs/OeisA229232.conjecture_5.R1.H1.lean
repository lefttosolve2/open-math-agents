import OMAReductions.R_OeisA229232_conjecture_5_R1
import Mathlib

-- Proof of OeisA229232.conjecture_5.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA229232.conjecture_5.R1.H1`

Given any circular bijection `b : Fin m ≃ Fˣ`, cyclically shifts indices by `j₀ = b.symm 1`
(via the `Fin m` addition bijection `i ↦ i + j₀`), obtaining `b' 0 = 1` while preserving every
adjacent product `b' i * b' (i + 1) + 1`.
-/

namespace OMA.P_OeisA229232_conjecture_5_R1_H1

open OeisA229232

theorem proof : OMA.R_OeisA229232_conjecture_5_R1.H1 := by
  intro F _ _ hF
  set m := Fintype.card F - 1
  have hm : 0 < m := by omega
  constructor
  · rintro ⟨b, hb⟩
    set j₀ : Fin m := b.symm 1
    let shift : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨(i.val + j₀.val) % m, Nat.mod_lt _ hm⟩
        invFun := fun i => ⟨(i.val + (m - j₀.val)) % m, Nat.mod_lt _ hm⟩
        left_inv := fun i => by
          apply Fin.ext
          dsimp
          have hlt := i.isLt
          have hjlt := j₀.isLt
          rw [Nat.mod_add_mod, show i.val + j₀.val + (m - j₀.val) = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        right_inv := fun i => by
          apply Fin.ext
          dsimp
          have hlt := i.isLt
          have hjlt := j₀.isLt
          rw [Nat.mod_add_mod, show i.val + (m - j₀.val) + j₀.val = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt] }
    refine ⟨shift.trans b, ?_, fun i => ?_⟩
    · have h0 : shift ⟨0, hm⟩ = j₀ := by
        apply Fin.ext
        simp [shift, Nat.mod_eq_of_lt j₀.isLt]
      simp [Equiv.trans_apply, h0, j₀]
    · have hnext : shift ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ =
          ⟨((shift i).val + 1) % m, Nat.mod_lt _ hm⟩ := by
        apply Fin.ext
        simp only [shift, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + 1 + j₀.val = i.val + j₀.val + 1 by omega]
      change IsPrimitiveRoot
        ((b (shift i) : F) * (b (shift ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) : F) + 1) m
      rw [hnext]
      exact hb (shift i)
  · rintro ⟨b, _, hb⟩
    exact ⟨b, hb⟩

end OMA.P_OeisA229232_conjecture_5_R1_H1

theorem OMA.solution : OMA.R_OeisA229232_conjecture_5_R1.H1 :=
  OMA.P_OeisA229232_conjecture_5_R1_H1.proof
