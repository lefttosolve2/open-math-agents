import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-! Encode the matching containing two disjoint edges by its omitted vertex.
For each fixed edge, each colour is a near-perfect matching on the other nine vertices.
The last condition makes the colours of pairs in one matching consistent. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ B : Fin 11 → Fin 9 → Finset (Finset (Fin 12)),
    (∀ j r e, e ∈ B j r → e.card = 2 ∧ 0 ∉ e ∧ j.succ ∉ e) →
    (∀ j r i, i ≠ 0 → i ≠ j.succ → ∃! e, e ∈ B j r ∧ i ∈ e) →
    (∀ j (e : Finset (Fin 12)), e.card = 2 → 0 ∉ e → j.succ ∉ e →
      ∃! r, e ∈ B j r) →
    (∀ j k, j ≠ k → ∀ r s, (B j r ∩ B k s).card ≤ 1) →
    let edge (e : Finset (Fin 12)) := e.card = 2 ∧ 0 ∉ e
    let apart (e f : Finset (Fin 12)) := edge e ∧ edge f ∧ Disjoint e f
    ∃ c : Finset (Fin 12) → Finset (Fin 12) → Fin 11,
      (∀ e f, ¬ apart e f → c e f = 0) ∧
      (∀ e f, apart e f → c e f = c f e ∧ (c e f).succ ∉ e ∧ (c e f).succ ∉ f) ∧
      (∀ e, edge e → ∀ j : Fin 11, j.succ ∉ e → ∀ i : Fin 12, i ≠ 0 → i ∉ e → i ≠ j.succ →
        ∃! f, apart e f ∧ i ∈ f ∧ c e f = j) ∧
      (∀ e f g, apart e f → apart e g → f ≠ g → c e f = c e g → apart f g ∧ c f g = c e f)

def H2 : Prop :=
  let edge (e : Finset (Fin 12)) := e.card = 2 ∧ 0 ∉ e
  let apart (e f : Finset (Fin 12)) := edge e ∧ edge f ∧ Disjoint e f
  ¬ ∃ c : Finset (Fin 12) → Finset (Fin 12) → Fin 11,
    (∀ e f, ¬ apart e f → c e f = 0) ∧
    (∀ e f, apart e f → c e f = c f e ∧ (c e f).succ ∉ e ∧ (c e f).succ ∉ f) ∧
    (∀ e, edge e → ∀ j : Fin 11, j.succ ∉ e → ∀ i : Fin 12, i ≠ 0 → i ∉ e → i ≠ j.succ →
      ∃! f, apart e f ∧ i ∈ f ∧ c e f = j) ∧
    (∀ e f g, apart e f → apart e g → f ≠ g → c e f = c e g → apart f g ∧ c f g = c e f)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  rintro extract exclude ⟨B,he,hm,hc,ho⟩
  exact exclude (extract B he hm hc ho)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
