import OMAStatements.S_mo_190974
import Mathlib

open OMA.S_mo_190974 Equiv.Perm

private def ds (a b c d : Fin 5) := Equiv.swap a b * Equiv.swap c d

private theorem point (i : Fin 5) : ∃ d : S, d.val i = i ∧ ∀ j, d.val j = j → j = i := by
  fin_cases i
  · exact ⟨⟨ds 1 2 3 4, by rw [mem_alternatingGroup]; decide⟩, by decide⟩
  · exact ⟨⟨ds 0 2 3 4, by rw [mem_alternatingGroup]; decide⟩, by decide⟩
  · exact ⟨⟨ds 0 1 3 4, by rw [mem_alternatingGroup]; decide⟩, by decide⟩
  · exact ⟨⟨ds 0 1 2 4, by rw [mem_alternatingGroup]; decide⟩, by decide⟩
  · exact ⟨⟨ds 0 1 2 3, by rw [mem_alternatingGroup]; decide⟩, by decide⟩

private theorem conj_inj : Function.Injective OMA.S_mo_190974.conj := by
  intro s t h
  have hh : ∀ x : S, s * x.val * s⁻¹ = t * x.val * t⁻¹ := fun x => congrArg (fun f : MulAut S => (f x).val) h
  apply Equiv.ext
  intro i
  obtain ⟨d, hi, hd⟩ := point i
  have he := DFunLike.congr_fun (hh d) (s i)
  simp [mul_apply, hi] at he
  exact t.symm_apply_eq.mp (hd _ (t.symm_apply_eq.mpr he).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  let s := Equiv.swap (0 : Fin 5) 1
  have hsq : OMA.S_mo_190974.conj s ^ 2 = 1 := by
    ext x : 1
    apply Subtype.ext
    change s * (s * x.val * s⁻¹) * s⁻¹ = x.val
    simp [s, ← mul_assoc]
  have hne : OMA.S_mo_190974.conj s ≠ 1 := by
    intro h'
    have : s = 1 := conj_inj (h'.trans (by ext x : 1; apply Subtype.ext; simp [OMA.S_mo_190974.conj]))
    exact (by decide : s ≠ 1) this
  have ho : orderOf (OMA.S_mo_190974.conj s) = 2 := by
    have hd := orderOf_dvd_of_pow_eq_one hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh | hh
    · exact (hne (orderOf_eq_one_iff.mp hh)).elim
    · exact hh
  rcases h _ ho with ⟨a, ha⟩ | ha | ha
  · have he := conj_inj ha
    have hp := mem_alternatingGroup.mp a.property
    rw [← he] at hp
    exact (by decide : Equiv.Perm.sign s ≠ 1) hp
  · exact (by decide : s ≠ Equiv.swap (2 : Fin 5) 3) (conj_inj ha)
  · exact hne ha
