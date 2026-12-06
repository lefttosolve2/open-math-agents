import OMAStatements.S_mo_393440
import Mathlib

/-!
# Proof of mo-393440

Verifies each small-case maximum `best m n` (`1 ≤ m ≤ n ≤ 4`) by checking each
conjunct separately via `decide +kernel`.
-/

namespace OMA.P_mo_393440

open OMA.S_mo_393440

private lemma b11 : best 1 1 = 2 := by decide +kernel
private lemma b12 : best 1 2 = 2 := by decide +kernel
private lemma b13 : best 1 3 = 2 := by decide +kernel
private lemma b14 : best 1 4 = 2 := by decide +kernel
private lemma b22 : best 2 2 = 4 := by decide +kernel
private lemma b23 : best 2 3 = 4 := by decide +kernel
private lemma b24 : best 2 4 = 4 := by decide +kernel
private lemma b33 : best 3 3 = 7 := by decide +kernel
private lemma b34 : best 3 4 = 8 := by decide +kernel
private lemma b44 : best 4 4 = 11 := by decide +kernel

theorem main_proof :
    (best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2) ∧
    (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4) ∧
    (best 3 3 = 7 ∧ best 3 4 = 8) ∧ best 4 4 = 11 :=
  ⟨⟨b11, b12, b13, b14⟩, ⟨b22, b23, b24⟩, ⟨b33, b34⟩, b44⟩

end OMA.P_mo_393440

theorem OMA.solution : type_of% @OMA.S_mo_393440.main := OMA.P_mo_393440.main_proof
