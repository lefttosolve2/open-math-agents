import OMAStatements.S_mo_472264
import Mathlib

open Module

universe u v

private theorem dimensionContradiction
    (h : type_of% @OMA.S_mo_472264.main.{u, v})
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (hr : finrank K L = 2) : False := by
  let _ : Module.Finite K L := Module.finite_of_finrank_pos (show 0 < finrank K L by omega)
  let _ := IntermediateField.isSimpleOrder_of_finrank_prime K L (hr.symm ▸ Nat.prime_two)
  have ht : finrank K (⊤ : Submodule K L) = 2 := by rw [finrank_top, hr]
  have hp : 0 < finrank K (⊤ : Submodule K L) := by omega
  have hf := Module.finite_of_finrank_pos hp
  have specialized := @h K L ‹Field K› ‹Field L› ‹Algebra K L›
  have hb := @specialized (⊤ : Submodule K L) ⊤ hf hf hp hp
    (fun _ _ M hbot htop _ => ((eq_bot_or_eq_top M).elim hbot htop).elim)
  have hd := (Submodule.finrank_le ((⊤ : Submodule K L) * ⊤)).trans_eq hr
  omega

private theorem quadraticCounterexample (h : type_of% @OMA.S_mo_472264.main.{u, v}) : False := by
  let K := ULift.{u} ℝ
  let L := ULift.{v} ℂ
  let _ : Algebra K L := (RingHom.ulift.{u, v} (algebraMap ℝ ℂ)).toAlgebra
  apply dimensionContradiction h K L
  rw [← Complex.finrank_real_complex]
  exact Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472264.main) :=
  quadraticCounterexample
