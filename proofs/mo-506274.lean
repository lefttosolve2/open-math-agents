import OMAStatements.S_mo_506274
import Mathlib

namespace OMA.S_mo_506274.Aux

open Polynomial

lemma nil_eq {k : Type} [Field k] {P : k[X]} (hP : Irreducible P) {n : ℕ} (hn : n ≠ 0) :
    nilradical (k[X] ⧸ Ideal.span {P ^ n}) =
      (Ideal.span {P}).map (Ideal.Quotient.mk (Ideal.span {P ^ n})) := by
  have hprime : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP.ne_zero).mpr hP.prime
  have h1 : Ideal.comap (Ideal.Quotient.mk (Ideal.span {P ^ n})) (nilradical (k[X] ⧸ Ideal.span {P ^ n}))
      = Ideal.span {P} := by
    rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      ← Ideal.span_singleton_pow, Ideal.radical_pow _ hn, hprime.radical]
  rw [← h1, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

noncomputable def quotNil {k : Type} [Field k] {P : k[X]} (hP : Irreducible P) {n : ℕ} (hn : n ≠ 0) :
    (k[X] ⧸ Ideal.span {P ^ n}) ⧸ nilradical (k[X] ⧸ Ideal.span {P ^ n}) ≃+*
      k[X] ⧸ Ideal.span {P} :=
  (Ideal.quotEquivOfEq (nil_eq hP hn)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (by
      rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self P hn))

lemma nil_map {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    nilradical S = (nilradical R).map (e : R →+* S) := by
  rw [Ideal.map_comap_of_equiv]
  ext x
  rw [mem_nilradical, Ideal.mem_comap, mem_nilradical]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h
    exact ⟨m, by simpa using congrArg e.symm hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    simpa using congrArg e hm

end OMA.S_mo_506274.Aux

theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  open OMA.S_mo_506274.Aux in
  intro k _ P₁ P₂ n h1 h2 hn ⟨e⟩
  have hn0 : n ≠ 0 := by omega
  exact ⟨((quotNil h1 hn0).symm.trans
    ((Ideal.quotientEquiv _ _ e (nil_map e)).trans (quotNil h2 hn0)))⟩
