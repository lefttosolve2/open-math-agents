import OMAStatements.S_mo_184948
import Mathlib

/-!
# Proof of maximal-chain count in strong Bruhat order (`mo-184948`)

Every edge in `coverGraph n` changes the inversion number by `±1`. Along any
walk from `u` to `v`, `inversions v ≤ inversions u + p.length`, with equality
if and only if every step ascends (`ascends p`). Hence when
`inversions u ≤ inversions v`, ascending walks from `u` to `v` coincide with
walks of exact length `inversions v - inversions u`, whose count is the `(u, v)`
entry of `(coverGraph n).adjMatrix ℕ ^ (inversions v - inversions u)`.
-/

namespace OMA.P_mo_184948

open OMA.S_mo_184948

private lemma adj_inv_bound {n : ℕ} {a b : Equiv.Perm (Fin n)}
    (h : (coverGraph n).Adj a b) :
    inversions b ≤ inversions a + 1 ∧ (inversions b = inversions a + 1 ↔ covers a b) := by
  rcases h with hab | hba
  · exact ⟨hab.2.le, ⟨fun _ => hab, fun _ => hab.2⟩⟩
  · have hlt : inversions a = inversions b + 1 := hba.2
    refine ⟨by omega, ⟨fun hbad => by omega, fun hab => ?_⟩⟩
    have := hab.2
    omega

private lemma walk_inv_bound {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v),
      inversions v ≤ inversions u + p.length ∧
        (inversions v = inversions u + p.length ↔ ascends p)
  | u, _, .nil => by
    simp [ascends]
  | u, v, .cons (v := w) h q => by
    obtain ⟨hw_le, hw_iff⟩ := adj_inv_bound h
    obtain ⟨hv_le, hv_iff⟩ := walk_inv_bound q
    rw [SimpleGraph.Walk.length_cons]
    refine ⟨by omega, ?_⟩
    change inversions v = inversions u + (q.length + 1) ↔ covers u w ∧ ascends q
    constructor
    · intro heq
      have hw_eq : inversions w = inversions u + 1 := by omega
      have hv_eq : inversions v = inversions w + q.length := by omega
      exact ⟨hw_iff.mp hw_eq, hv_iff.mp hv_eq⟩
    · rintro ⟨hc, ha⟩
      have hw_eq := hw_iff.mpr hc
      have hv_eq := hv_iff.mpr ha
      omega

private lemma solve_main :
    ∀ (n : ℕ) (u v : Equiv.Perm (Fin n)), inversions u ≤ inversions v →
      letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
      Nat.card {p : (coverGraph n).Walk u v // ascends p} =
        ((coverGraph n).adjMatrix ℕ ^ (inversions v - inversions u)) u v := by
  intro n u v huv
  let _ : DecidableRel (coverGraph n).Adj := Classical.decRel _
  have hequiv :
      {p : (coverGraph n).Walk u v // ascends p} ≃
        {p : (coverGraph n).Walk u v | p.length = inversions v - inversions u} :=
    Equiv.subtypeEquivRight fun p => by
      change ascends p ↔ p.length = inversions v - inversions u
      constructor
      · intro hp
        have hlen := (walk_inv_bound p).2.mpr hp
        omega
      · intro hp
        exact (walk_inv_bound p).2.mp (by omega)
  rw [Nat.card_congr hequiv, SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    Nat.card_eq_fintype_card, Nat.cast_id]

end OMA.P_mo_184948

theorem OMA.solution : type_of% @OMA.S_mo_184948.main :=
  OMA.P_mo_184948.solve_main
