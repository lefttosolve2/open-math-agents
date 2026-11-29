import OMAStatements.S_mo_357453
import Mathlib

namespace OMA.P357453

open OMA.S_mo_357453

abbrev PD : Prop := NonAbelian (DihedralGroup 4) ∧ PropP (DihedralGroup 4)

abbrev PQ : Prop := NonAbelian (QuaternionGroup 2) ∧ PropP (QuaternionGroup 2)

lemma pd : PD := by
  unfold PD NonAbelian PropP
  decide +kernel

lemma pq : PQ := by
  unfold PQ NonAbelian PropP
  decide +kernel

lemma ps_gen {α : Type} [DecidableEq α] (a b c d e : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : ¬ PropP (Equiv.Perm α) := by
  intro h
  have hx : ∃ z : Equiv.Perm α, z * Equiv.swap a b ≠ Equiv.swap a b * z := by
    refine ⟨Equiv.swap b c, fun eq => ?_⟩
    have := congrArg (fun f : Equiv.Perm α => f a) eq
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, hbc, hab.symm, hac.symm,
      hbc.symm] at this
  have hy : ∃ z : Equiv.Perm α, z * Equiv.swap c d ≠ Equiv.swap c d * z := by
    refine ⟨Equiv.swap b c, fun eq => ?_⟩
    have := congrArg (fun f : Equiv.Perm α => f c) eq
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hbc, hbd, hcd, hbc.symm, hbd.symm,
      hcd.symm] at this
  have hc : Equiv.swap c d * Equiv.swap a b = Equiv.swap a b * Equiv.swap c d :=
    (Equiv.Perm.disjoint_swap_swap (x := c) (y := d) (z := a) (t := b)
      (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
        hcd.symm])).commute
  have key := (h _ _ hx hy hc (Equiv.swap b e))
  have hz : Equiv.swap b e * Equiv.swap c d = Equiv.swap c d * Equiv.swap b e :=
    (Equiv.Perm.disjoint_swap_swap (x := b) (y := e) (z := c) (t := d)
      (by simp [hab, hac, had, hbc, hbd, hbe, hcd, hce, hde, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hbe.symm, hcd.symm, hce.symm, hde.symm])).commute
  have hzx := key.1 hz
  have := congrArg (fun f : Equiv.Perm α => f b) hzx
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hbe, hab.symm, hbe.symm,
    hae, Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm] at this

lemma ps (k : ℕ) : ¬ PropP (Equiv.Perm (Fin (k + 5))) := by
  exact ps_gen (⟨0, by omega⟩ : Fin (k + 5)) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

end OMA.P357453

theorem OMA.solution : type_of% @OMA.S_mo_357453.main := by
  refine ⟨OMA.P357453.pd, OMA.P357453.pq, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact OMA.P357453.ps k
