import OMAStatements.S_mo_206961
import Mathlib

open OMA.S_mo_206961 Equiv

private abbrev A4 := ↥(alternatingGroup (Fin 4))
private def ord (g : A4) : ℕ := if g = 1 then 1 else if g ^ 2 = 1 then 2 else 3
private def prd : List A4 → Multiset A4
  | [] => {1}
  | g :: L => (Multiset.range (ord g)).bind fun k => (prd L).map (g ^ k * ·)

private def a : A4 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩
private def b : A4 := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.2 (by decide)⟩
private def c : A4 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩
private def l0 : List A4 := [1, a, b, a * b].flatMap fun k => [k, k * c, k * c ^ 2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206961.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho (g : A4) : orderOf g = ord g := by
    unfold ord; split_ifs with h1 h2
    · simp [h1]
    · exact orderOf_eq_prime h2 h1
    · exact orderOf_eq_prime (((by decide : ∀ x : A4, x ^ 2 = 1 ∨ x ^ 3 = 1) g).resolve_left h2) h1
  have hp (L : List A4) : prods L = prd L := by
    induction L with
    | nil => rfl
    | cons g L ih => simp [prods, prd, ho, ih]
  have he := h A4 l0 (by decide) (by decide) 1 a
  rw [hp] at he
  revert he; decide +kernel
