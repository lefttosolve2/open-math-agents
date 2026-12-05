import OMAStatements.S_mo_409036
import Mathlib

open scoped BigOperators
open Finset Polynomial AddMonoidAlgebra

namespace OMA.P409036

open OMA.S_mo_409036

private lemma subsetProduct {G : Type*} [AddCommGroup G] (s : Finset G) :
    (∏ x ∈ s, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) =
      Polynomial.monomial s.card (AddMonoidAlgebra.single (∑ x ∈ s, x) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← AddMonoidAlgebra.one_def]
  | insert x s hx ih =>
    simp [hx, ih, Polynomial.monomial_mul_monomial, Nat.add_comm]

private lemma finiteCount (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  let cut : Finset (Finset G) := (univ : Finset G).powersetCard k
  let triples := cut ×ˢ (cut ×ˢ cut)
  let good := triples.filter (fun p => total p = 0)
  have hcuts :
      (generating (G := G)).coeff k =
        ∑ s ∈ cut, AddMonoidAlgebra.single (∑ x ∈ s, x) (1 : ℕ) := by
    unfold generating
    rw [Finset.prod_one_add (f := fun x : G =>
      Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) Finset.univ]
    simp_rw [subsetProduct, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp [cut, eq_comm]
  have hcongr : Triples G k ≃ good :=
    Equiv.subtypeEquivRight (fun p => by
      simp [good, triples, cut, and_assoc])
  rw [Nat.card_congr hcongr, Nat.card_eq_fintype_card, Fintype.card_coe, hcuts]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [triples, Finset.sum_product, pow_succ, pow_zero, one_mul, Finset.sum_mul,
    Finset.mul_sum, single_mul_single, mul_one, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, total]
  simp only [add_comm, add_left_comm]

private lemma infiniteCount (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  cases k with
  | zero =>
    rw [if_pos rfl]
    let : Nonempty (Triples G 0) := ⟨⟨(∅, ∅, ∅), by simp [total]⟩⟩
    let : Subsingleton (Triples G 0) := ⟨fun p q => by
      apply Subtype.ext
      exact Prod.ext
        ((Finset.card_eq_zero.mp p.2.1).trans (Finset.card_eq_zero.mp q.2.1).symm)
        (Prod.ext
          ((Finset.card_eq_zero.mp p.2.2.1).trans (Finset.card_eq_zero.mp q.2.2.1).symm)
          ((Finset.card_eq_zero.mp p.2.2.2.1).trans
            (Finset.card_eq_zero.mp q.2.2.2.1).symm))⟩
    exact Cardinal.mk_eq_one _
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero _)]
    apply le_antisymm
    · refine (Cardinal.mk_subtype_le _).trans_eq ?_
      simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite,
        Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
    · obtain ⟨a, ha⟩ := Infinite.exists_subset_card_eq G m
      obtain ⟨c, hc⟩ := Infinite.exists_subset_card_eq G (m + 1)
      let z : G := -(∑ x ∈ a, x) - (∑ x ∈ a, x) - ∑ x ∈ c, x
      let e : G ≃ G := (Equiv.neg G).trans (Equiv.addRight z)
      have he (x : G) : e x = -x + z := rfl
      let bad := a ∪ a.map e.symm.toEmbedding
      let make (x : ↥((bad : Set G)ᶜ)) : Triples G (m + 1) := by
        have hx : x.1 ∉ a := fun h => x.2 (mem_union_left _ h)
        have hxe : e x.1 ∉ a := fun h =>
          x.2 (mem_union_right _ (Finset.mem_map.mpr
            ⟨e x.1, h, e.symm_apply_apply x.1⟩))
        refine ⟨(insert x.1 a, insert (e x.1) a, c), ?_⟩
        refine ⟨(Finset.card_insert_of_notMem hx).trans (congrArg (· + 1) ha),
          (Finset.card_insert_of_notMem hxe).trans (congrArg (· + 1) ha), hc, ?_⟩
        change (∑ y ∈ insert x.1 a, y) + (∑ y ∈ insert (e x.1) a, y) + (∑ y ∈ c, y) = 0
        rw [Finset.sum_insert hx, Finset.sum_insert hxe, he]
        dsimp [z]
        abel
      rw [← Cardinal.mk_compl_finset_of_infinite bad]
      apply Cardinal.mk_le_of_injective (f := make)
      intro x y h
      apply Subtype.ext
      have heq := congrArg (fun p : Triples G (m + 1) => p.1.1) h
      change insert x.1 a = insert y.1 a at heq
      have hx : x.1 ∈ insert y.1 a := heq ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hx).resolve_right (fun ha => x.2 (mem_union_left _ ha))

end OMA.P409036

open OMA.P409036 in
theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨finiteCount, infiniteCount⟩
