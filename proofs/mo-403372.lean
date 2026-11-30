import OMAStatements.S_mo_403372
import Mathlib

private lemma count_excluding_two (r : ℕ) [NeZero r]
    (a b : ZMod r) (hab : a ≠ b) :
    (Finset.univ.filter (fun x : ZMod r => x ≠ a ∧ x ≠ b)).card = r - 2 := by
  classical
  have hset :
      (Finset.univ.filter (fun x : ZMod r => x ≠ a ∧ x ≠ b)) =
        (Finset.univ : Finset (ZMod r)) \ ({a, b} : Finset (ZMod r)) := by
    ext x
    simp [not_or]
  rw [hset, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_pair hab, Finset.card_univ, ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  classical
  intro p q _ _ hpq a b c d hab hcd
  let e : ZMod (p*q) ≃ ZMod p × ZMod q :=
    (ZMod.chineseRemainder hpq).toEquiv
  let A : ZMod (p*q) → Prop := fun x =>
    let r := ZMod.chineseRemainder hpq x
    r.1 ≠ a ∧ r.1 ≠ b ∧ r.2 ≠ c ∧ r.2 ≠ d
  let B : ZMod p × ZMod q → Prop := fun r =>
    r.1 ≠ a ∧ r.1 ≠ b ∧ r.2 ≠ c ∧ r.2 ≠ d
  have hiff : ∀ x : ZMod (p*q), A x ↔ B (e x) := by
    intro x
    rfl
  have hcard :
      (Finset.univ.filter A).card = (Finset.univ.filter B).card := by
    have he := Fintype.card_congr (Equiv.subtypeEquiv e hiff)
    simpa only [Fintype.card_subtype] using he
  have hu :
      (Finset.univ : Finset (ZMod p × ZMod q)) =
        (Finset.univ : Finset (ZMod p)).product (Finset.univ : Finset (ZMod q)) := by
    simp
  calc
    (OMA.S_mo_403372.survivors p q hpq a b c d).card =
        (Finset.univ.filter A).card := rfl
    _ = (Finset.univ.filter B).card := hcard
    _ = ((Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ a ∧ x ≠ b)).card *
        ((Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ c ∧ x ≠ d)).card := by
      simp only [B]
      have hp :
          ((Finset.univ : Finset (ZMod p)).product (Finset.univ : Finset (ZMod q))).filter
            (fun r => r.1 ≠ a ∧ r.1 ≠ b ∧ r.2 ≠ c ∧ r.2 ≠ d) =
          ((Finset.univ : Finset (ZMod p)).product (Finset.univ : Finset (ZMod q))).filter
            (fun r => (r.1 ≠ a ∧ r.1 ≠ b) ∧ (r.2 ≠ c ∧ r.2 ≠ d)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hu, hp]
      have hf :
          ((Finset.univ : Finset (ZMod p)).product (Finset.univ : Finset (ZMod q))).filter
            (fun r => (r.1 ≠ a ∧ r.1 ≠ b) ∧ (r.2 ≠ c ∧ r.2 ≠ d)) =
          ((Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ a ∧ x ≠ b)).product
            ((Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ c ∧ x ≠ d)) := by
        ext r
        simp [and_assoc]
      rw [hf]
      exact Finset.card_product
        ((Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ a ∧ x ≠ b))
        ((Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ c ∧ x ≠ d))

    _ = (p - 2) * (q - 2) := by
      rw [count_excluding_two p a b hab, count_excluding_two q c d hcd]
