import OMAStatements.S_mo_215062
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Inclusion-exclusion over the set A of numbered coupons that are missed: the k-tuples of
-- draws avoiding A are k-tuples of N-subsets of the complement of A, C(T+S-|A|, N)^k of them.

namespace OMA.P215062

open Finset OMA.S_mo_215062

theorem count (T S N k : ℕ) :
    (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // Good T S N k x} : ℤ) =
      ∑ i ∈ Finset.range (T + 1),
        (-1 : ℤ) ^ i * (T.choose i : ℤ) * ((T - i + S).choose N : ℤ) ^ k := by
  classical
  set V : Finset (Fin k → Finset (Fin T ⊕ Fin S)) :=
    Fintype.piFinset (fun _ => (univ : Finset (Fin T ⊕ Fin S)).powersetCard N) with hV
  set Nb : Finset (Fin T ⊕ Fin S) := univ.map Function.Embedding.inl with hNb
  set missed : (Fin k → Finset (Fin T ⊕ Fin S)) → Finset (Fin T ⊕ Fin S) :=
    fun x => Nb.filter (fun j => ∀ t, j ∉ x t) with hmissed
  have h1 : Nat.card {x // Good T S N k x} = (V.filter (fun x => missed x = ∅)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    simp only [hV, Fintype.mem_piFinset, mem_powersetCard,
      subset_univ, Good, hmissed, hNb, filter_eq_empty_iff, mem_map,
      Function.Embedding.inl_apply, mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro h y ⟨a, rfl⟩ hall
      obtain ⟨t, ht⟩ := h a
      exact hall t ht
    · intro h j
      by_contra hc
      exact h ⟨j, rfl⟩ (fun t ht => hc ⟨t, ht⟩)
  have h2 : ((V.filter (fun x => missed x = ∅)).card : ℤ) =
      ∑ x ∈ V, ∑ A ∈ (missed x).powerset, (-1 : ℤ) ^ A.card := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [sum_powerset_neg_one_pow_card]
  have h3 : ∑ x ∈ V, ∑ A ∈ (missed x).powerset, (-1 : ℤ) ^ A.card =
      ∑ A ∈ Nb.powerset, ∑ x ∈ V.filter (fun x => A ⊆ missed x), (-1 : ℤ) ^ A.card := by
    refine sum_comm' fun x A => ?_
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hx, hA⟩
      exact ⟨⟨hx, hA⟩, hA.trans (filter_subset _ _)⟩
    · rintro ⟨⟨hx, hA⟩, _⟩
      exact ⟨hx, hA⟩
  have h4 : ∀ A ∈ Nb.powerset, V.filter (fun x => A ⊆ missed x) =
      Fintype.piFinset (fun _ => (univ \ A).powersetCard N) := by
    intro A hA
    rw [mem_powerset] at hA
    ext x
    simp only [mem_filter, hV, Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and,
      hmissed]
    constructor
    · rintro ⟨hc, hsub⟩ t
      refine ⟨fun j hj => ?_, hc t⟩
      rw [mem_sdiff]
      refine ⟨mem_univ _, fun hjA => ?_⟩
      exact (mem_filter.1 (hsub hjA)).2 t hj
    · intro h
      refine ⟨fun t => (h t).2, fun j hjA => mem_filter.2 ⟨hA hjA, fun t hj => ?_⟩⟩
      exact (mem_sdiff.1 ((h t).1 hj)).2 hjA
  have hcardNb : Nb.card = T := by simp [hNb]
  rw [h1, h2, h3]
  rw [sum_congr rfl (fun A hA => by rw [h4 A hA])]
  simp only [sum_const, Fintype.card_piFinset, card_powersetCard, prod_const, card_univ,
    Fintype.card_fin]
  have h5 : ∀ A ∈ Nb.powerset, (((univ \ A).card.choose N) ^ k) •
      (-1 : ℤ) ^ A.card =
      (fun i => (-1 : ℤ) ^ i * (((T + S - i).choose N : ℕ) : ℤ) ^ k) A.card := by
    intro A hA
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h6 := sum_powerset_apply_card
    (fun i => (-1 : ℤ) ^ i * (((T + S - i).choose N : ℕ) : ℤ) ^ k) (x := Nb)
  rw [sum_congr rfl h5, h6, hcardNb]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [show T + S - i = T - i + S by omega, nsmul_eq_mul]
  ring

end OMA.P215062

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := OMA.P215062.count
