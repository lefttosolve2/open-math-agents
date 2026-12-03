import OMAStatements.S_mo_39156
import Mathlib.Tactic
open OMA.S_mo_39156 Finset

private lemma unionBound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset α) (s : Finset ι) (k d : ℕ) (hk : ∀ i, (A i).card = k)
    (hd : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ d) :
    s.card*k ≤ (s.biUnion A).card + s.card.choose 2*d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have overlap : (A i ∩ s.biUnion A).card ≤ s.card*d := by
      rw [inter_biUnion]
      calc
        _ ≤ ∑ j ∈ s, (A i ∩ A j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ s, d := sum_le_sum fun j hj => hd i j (by rintro rfl; exact hi hj)
        _ = _ := by simp
    have h := card_union_add_card_inter (A i) (s.biUnion A)
    rw [hk] at h
    simp only [biUnion_insert, card_insert_of_notMem hi, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_mul, one_mul]
    change s.card*k + k ≤ (A i ∪ s.biUnion A).card + (s.card*d + s.card.choose 2*d)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro m k l hl _hkl cutoff
  constructor
  · refine ⟨fun i => ({i} : Finset (Fin m)) ×ˢ (univ : Finset (Fin k)), ?_, ?_⟩
    · simp
    · intro i j hij
      have h : (({i} : Finset (Fin m)) ×ˢ (univ : Finset (Fin k))) ∩
          (({j} : Finset (Fin m)) ×ˢ univ) = ∅ := by
        ext x
        simp
        grind
      rw [h]; exact hl
  · rintro ⟨A, hk, hd⟩
    have h := unionBound A univ k (l-1) hk (fun i j hij => by have := hd i j hij; omega)
    have cap := Finset.card_le_univ (univ.biUnion A)
    simp only [card_univ, Fintype.card_fin, Fintype.card_prod, Nat.add_mul, one_mul] at h cap
    omega
