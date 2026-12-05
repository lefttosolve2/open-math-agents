import OMAStatements.S_mo_190974
import Mathlib

namespace OMA.D190974

open OMA.S_mo_190974

abbrev t : Equiv.Perm (Fin 5) := Equiv.swap 0 1

abbrev c1 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2

abbrev c2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3

abbrev c0 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 2 4

lemma c1_mem : c1 ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  rfl

lemma c2_mem : c2 ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  rfl

lemma c0_mem : c0 ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  rfl

lemma key : ∀ s : Equiv.Perm (Fin 5),
    t * c1 * t⁻¹ = s * c1 * s⁻¹ → t * c2 * t⁻¹ = s * c2 * s⁻¹ → s = t := by
  decide +kernel

lemma conj_val (s : Equiv.Perm (Fin 5)) (x : S) : (conj s x).val = s * x.val * s⁻¹ := rfl

lemma ord : orderOf (conj t) = 2 := by
  apply orderOf_eq_prime
  · apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rw [pow_two, MulAut.mul_apply, conj_val, conj_val, MulAut.one_apply]
    simp [mul_assoc]
  · intro h1
    have h2 := congrArg (fun φ : MulAut S => (φ ⟨c0, c0_mem⟩).val) h1
    simp only [conj_val, MulAut.one_apply] at h2
    revert h2
    decide

end OMA.D190974

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  rcases h (OMA.S_mo_190974.conj OMA.D190974.t) OMA.D190974.ord with ⟨s, hs⟩ | h2 | h3
  · have e1 := congrArg (fun φ : MulAut OMA.S_mo_190974.S =>
      (φ ⟨OMA.D190974.c1, OMA.D190974.c1_mem⟩).val) hs
    have e2 := congrArg (fun φ : MulAut OMA.S_mo_190974.S =>
      (φ ⟨OMA.D190974.c2, OMA.D190974.c2_mem⟩).val) hs
    simp only [OMA.D190974.conj_val] at e1 e2
    have hst := OMA.D190974.key s.val e1 e2
    have hsign := Equiv.Perm.mem_alternatingGroup.1 s.2
    rw [hst, Equiv.Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)
  · have e := congrArg (fun φ : MulAut OMA.S_mo_190974.S =>
      (φ ⟨OMA.D190974.c0, OMA.D190974.c0_mem⟩).val) h2
    simp only [OMA.D190974.conj_val] at e
    revert e
    decide
  · have e := congrArg (fun φ : MulAut OMA.S_mo_190974.S =>
      (φ ⟨OMA.D190974.c0, OMA.D190974.c0_mem⟩).val) h3
    simp only [OMA.D190974.conj_val, MulAut.one_apply] at e
    revert e
    decide
