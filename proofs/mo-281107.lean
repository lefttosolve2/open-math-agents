import OMAStatements.S_mo_281107
import Mathlib
open OMA.S_mo_281107
 theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  classical
  refine ⟨1, by decide, ?_⟩
  intro r k n i B _ _ hi hir V hV M LZ LQ
  let v := fun a : Fin k => fun j : Fin n => (B a j : ℚ)
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℚ v
  letI : Finite κ := Finite.of_injective a ha
  letI := Fintype.ofFinite κ
  have hc := finrank_span_eq_card hl
  rw [hs] at hc
  change Module.finrank ℚ V = _ at hc
  rw [hV] at hc
  let f : Fin i → κ := fun x => (Fintype.equivFin κ).symm (Fin.castLE (hir.trans hc.le) x)
  have hf : Function.Injective f := (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective _)
  have hmin : minimumRadius i LZ ≤ M := by
    apply Nat.sInf_le
    refine ⟨fun x => B (a (f x)), hl.comp f hf, ?_⟩
    intro x
    refine ⟨Submodule.subset_span ⟨a (f x), rfl⟩, ?_⟩
    intro j
    exact (Finset.le_sup (f := fun j => (B (a (f x)) j).natAbs) (Finset.mem_univ j)).trans (Finset.le_sup (f := fun b => Finset.univ.sup (fun j => (B b j).natAbs)) (Finset.mem_univ _))
  simp only [one_mul]
  exact (Nat.sub_le _ _).trans (hmin.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))