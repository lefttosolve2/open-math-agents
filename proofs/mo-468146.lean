import OMAStatements.S_mo_468146
import Mathlib

open OMA.S_mo_468146
open scoped BigOperators

private theorem cover_card {α : Type*} [DecidableEq α]
    (P : Finset (Finset α)) (a : α) :
    (∃! T : Finset α, T ∈ P ∧ a ∈ T) ↔ (P.filter (fun T => a ∈ T)).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨T, hT, hu⟩
    refine ⟨T, ?_⟩
    ext U
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu U h, fun h => h.symm ▸ hT⟩
  · rintro ⟨T, hT⟩
    have h (U : Finset α) : (U ∈ P ∧ a ∈ U) ↔ U = T := by
      calc
        (U ∈ P ∧ a ∈ U) ↔ U ∈ P.filter (fun V => a ∈ V) := by simp only [Finset.mem_filter]
        _ ↔ U = T := by rw [hT, Finset.mem_singleton]
    exact ⟨T, (h T).mpr rfl, fun U hU => (h U).mp hU⟩

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  let support (x : Finset α → Bool) := (columns S).filter (fun T => x T = true)
  let encode (P : Finset (Finset α)) (T : Finset α) : Bool := decide (T ∈ P)
  have em (P : Finset (Finset α)) (T : Finset α) : encode P T = true ↔ T ∈ P := by
    simp [encode]
  have col (T : Finset α) : T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
    simp [columns, Finset.nonempty_iff_ne_empty]
  have sm (x : Finset α → Bool) (T : Finset α) : T ∈ support x ↔ T ∈ columns S ∧ x T = true := by
    simp [support]
  have se (P : Finset (Finset α)) (h : P ⊆ columns S) : support (encode P) = P := by
    ext T
    rw [sm, em]
    exact ⟨And.right, fun ht => ⟨h ht, ht⟩⟩
  have inc (x : Finset α → Bool) (a : α) :
      (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) =
        ((support x).filter (fun T => a ∈ T)).card := by
    dsimp only [support]
    rw [Finset.filter_filter, Finset.card_filter]
  have cnt (x : Finset α → Bool) :
      (∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0) = (support x).card :=
    (Finset.card_filter _ _).symm
  have weight (x : Finset α → Bool) (w : Finset α → ℝ) :
      (∑ T ∈ columns S, if x T = true then w T else 0) = ∑ T ∈ support x, w T :=
    (Finset.sum_filter _ _).symm
  have ok (x : Finset α → Bool) (hx : ∀ T, x T = true → T ∈ columns S) :
      BinaryOK S g z D x ↔ PartitionOK S g z D (support x) := by
    unfold BinaryOK PartitionOK
    simp only [inc, cnt, weight, cover_card]
    constructor
    · rintro ⟨_, hB, hC, hD⟩
      exact ⟨fun T hT => (col T).mp ((sm x T).mp hT).1, hB, hC, hD⟩
    · rintro ⟨_, hB, hC, hD⟩
      exact ⟨hx, hB, hC, hD⟩
  have sub (P : {P // PartitionOK S g z D P}) : P.val ⊆ columns S :=
    fun T h => (col T).mpr (P.property.1 T h)
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := fun P => ⟨encode P.val, (ok _ (fun T ht => sub P ((em _ _).mp ht))).mpr (by
        rw [se _ (sub P)]
        exact P.property)⟩
      invFun := fun x => ⟨support x.val, (ok _ x.property.1).mp x.property⟩
      left_inv := fun P => Subtype.ext (se _ (sub P))
      right_inv := by
        intro x
        apply Subtype.ext
        funext T
        have he : encode (support x.val) T = true ↔ x.val T = true := by
          rw [em, sm]
          exact ⟨And.right, fun h => ⟨x.property.1 T h, h⟩⟩
        exact Bool.eq_iff_iff.mpr he }
  refine ⟨e, fun P => ⟨em _, ?_, ?_⟩⟩
  · change (∑ T ∈ columns S, if encode P.val T = true then z T else 0) = _
    rw [weight, se _ (sub P)]
  · change (∑ T ∈ columns S, if encode P.val T = true then u T else 0) = _
    rw [weight, se _ (sub P)]
