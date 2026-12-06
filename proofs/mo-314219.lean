import OMAStatements.S_mo_314219
import Mathlib

/-!
# Proof of mo-314219

Verifies the Euler-number binomial identity for `m ∈ {2, 3, 4}` and
`0 ≤ n ≤ 7` by case splitting on `m` and certifying each finite range via
`decide +kernel`.
-/

namespace OMA.P_mo_314219

open OMA.S_mo_314219

private lemma check_m2 : ∀ n ∈ Finset.range 8, Ident 2 n := by decide +kernel
private lemma check_m3 : ∀ n ∈ Finset.range 8, Ident 3 n := by decide +kernel
private lemma check_m4 : ∀ n ∈ Finset.range 8, Ident 4 n := by decide +kernel

theorem main_proof : ∀ m ∈ Finset.Icc 2 4, ∀ n ∈ Finset.range 8, Ident m n := by
  intro m hm n hn
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm4 : m ≤ 4 := (Finset.mem_Icc.mp hm).2
  interval_cases m
  · exact check_m2 n hn
  · exact check_m3 n hn
  · exact check_m4 n hn

end OMA.P_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main := OMA.P_mo_314219.main_proof
