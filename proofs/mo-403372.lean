import OMAStatements.S_mo_403372
import Mathlib

/-!
# Proof of mo-403372

Maps `survivors p q hpq a b c d` bijectively via the Chinese remainder isomorphism
`ZMod.chineseRemainder hpq : ZMod (p * q) ≃+* ZMod p × ZMod q` onto the product
`(Finset.univ.erase a |>.erase b) ×ˢ (Finset.univ.erase c |>.erase d)` and evaluates the
cardinalities using `a ≠ b` and `c ≠ d`.
-/

open OMA.S_mo_403372

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e := ZMod.chineseRemainder hpq
  let S₁ : Finset (ZMod p) := (Finset.univ.erase a).erase b
  let S₂ : Finset (ZMod q) := (Finset.univ.erase c).erase d
  have hbij : (survivors p q hpq a b c d).card = (S₁ ×ˢ S₂).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [survivors, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [S₁, S₂, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨hx.2.1, hx.1⟩, ⟨hx.2.2.2, hx.2.2.1⟩⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro y hy
      simp only [S₁, S₂, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [survivors, Finset.mem_filter, Finset.mem_univ, true_and]
      have hre : ZMod.chineseRemainder hpq (e.symm y) = y := e.apply_symm_apply y
      rw [hre]
      exact ⟨hy.1.2, hy.1.1, hy.2.2, hy.2.1⟩
  have hS₁ : S₁.card = p - 2 := by
    have hb_mem : b ∈ (Finset.univ : Finset (ZMod p)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, ZMod.card]
    omega
  have hS₂ : S₂.card = q - 2 := by
    have hd_mem : d ∈ (Finset.univ : Finset (ZMod q)).erase c :=
      Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩
    rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, ZMod.card]
    omega
  rw [hbij, Finset.card_product, hS₁, hS₂]
