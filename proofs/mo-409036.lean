import OMAStatements.S_mo_409036
import Mathlib

namespace OMA.X_mo_409036

open OMA.S_mo_409036 Cardinal

lemma greedy {G : Type} [AddCommGroup G] [Infinite G] [DecidableEq G] :
    ∀ k : ℕ, ∃ a b : Fin k → G, Function.Injective a ∧ Function.Injective b ∧
      Function.Injective (fun i => a i + b i) := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨a', ha'⟩ := Infinite.exists_notMem_finset (Finset.univ.image a)
    obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image b ∪ Finset.univ.image (fun i => a i + b i - a'))
    rw [Finset.mem_union, not_or] at hb'
    refine ⟨Fin.cons a' a, Fin.cons b' b, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨fun ⟨i, hi⟩ => ha' (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩), ha⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨fun ⟨i, hi⟩ => hb'.1 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩), hb⟩
    · have e : (fun i => (Fin.cons a' a : Fin (k + 1) → G) i + (Fin.cons b' b : Fin (k + 1) → G) i)
          = Fin.cons (a' + b') (fun i => a i + b i) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [e, Fin.cons_injective_iff]
      refine ⟨fun ⟨i, hi⟩ => hb'.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩), hab⟩
      simp only at hi
      rw [hi]
      abel

lemma base {G : Type} [AddCommGroup G] [Infinite G] (k : ℕ) : Nonempty (Triples G k) := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := greedy (G := G) k
  refine ⟨⟨(Finset.univ.map ⟨a, ha⟩, Finset.univ.map ⟨b, hb⟩,
    Finset.univ.map ⟨fun i => -(a i + b i), fun i j h => hab (neg_inj.1 h)⟩), ?_⟩⟩
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp only [total, Finset.sum_map]
  show (∑ x, a x) + (∑ x, b x) + (∑ x, -(a x + b x)) = 0
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  abel

lemma infinite_part (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  split_ifs with hk
  · subst hk
    rw [Cardinal.eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, base 0⟩
    have h1 := x.2.1
    have h2 := x.2.2.1
    have h3 := x.2.2.2.1
    have h1' := y.2.1
    have h2' := y.2.2.1
    have h3' := y.2.2.2.1
    rw [Finset.card_eq_zero] at h1 h2 h3 h1' h2' h3'
    exact Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm) (h3.trans h3'.symm))
  · apply le_antisymm
    · calc Cardinal.mk (Triples G k) ≤ Cardinal.mk (Finset G × Finset G × Finset G) :=
            Cardinal.mk_le_of_injective Subtype.val_injective
        _ = Cardinal.mk G := by
            simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite]
            rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G),
              Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
    · obtain ⟨T0⟩ := base (G := G) k
      obtain ⟨⟨A0, B0, C0⟩, hA0, hB0, hC0, ht0⟩ := T0
      have hne : A0.Nonempty := by
        rw [← Finset.card_pos, hA0]
        exact Nat.pos_of_ne_zero hk
      obtain ⟨a0, ha0⟩ := hne
      let f : G → Triples G k := fun g =>
        ⟨(A0.map (addLeftEmbedding (g - a0)), B0.map (addLeftEmbedding (a0 - g)), C0),
          by simp [hA0], by simp [hB0], hC0, by
            have hA : A0.card = k := hA0
            have hB : B0.card = k := hB0
            simp only [total, Finset.sum_map, addLeftEmbedding_apply]
            simp only [total] at ht0
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              hA, hB, smul_sub, smul_sub]
            calc _ = (∑ x ∈ A0, x) + (∑ x ∈ B0, x) + (∑ x ∈ C0, x) := by abel
              _ = 0 := ht0⟩
      have hfib : ∀ T : Triples G k, Cardinal.mk (f ⁻¹' {T}) ≤ (k : Cardinal) := by
        intro T
        have hsub : f ⁻¹' {T} ⊆ (T.val.1 : Set G) := by
          intro g hg
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg
          rw [← hg]
          simp only [f, Finset.coe_map, addLeftEmbedding_apply, Set.mem_image, Finset.mem_coe]
          exact ⟨a0, ha0, by abel⟩
        calc Cardinal.mk (f ⁻¹' {T}) ≤ Cardinal.mk (T.val.1 : Set G) := Cardinal.mk_le_mk_of_subset hsub
          _ = (T.val.1.card : Cardinal) := Cardinal.mk_coe_finset
          _ = k := by rw [T.2.1]
      have hle := Cardinal.mk_le_mk_mul_of_mk_preimage_le f hfib
      have hinf : ℵ₀ ≤ Cardinal.mk (Triples G k) := by
        by_contra hlt
        push Not at hlt
        have : Cardinal.mk (Triples G k) * k < ℵ₀ := Cardinal.mul_lt_aleph0 hlt (Cardinal.natCast_lt_aleph0)
        exact absurd (lt_of_le_of_lt hle this) (not_lt.2 (Cardinal.aleph0_le_mk G))
      rw [Cardinal.mul_eq_left hinf (le_trans (Cardinal.natCast_lt_aleph0).le hinf)
        (by exact_mod_cast hk)] at hle
      exact hle


lemma gen_eq (G : Type) [AddCommGroup G] [Fintype G] :
    (generating (G := G)) = ∑ t ∈ (Finset.univ : Finset G).powerset,
      Polynomial.C (AddMonoidAlgebra.single (∑ x ∈ t, x) 1) * Polynomial.X ^ t.card := by
  classical
  unfold generating
  simp_rw [add_comm (1 : Polynomial (AddMonoidAlgebra ℕ G))]
  refine (Finset.prod_add _ _ _).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one]

lemma gen_coeff (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    (generating (G := G)).coeff k = ∑ t ∈ (Finset.univ : Finset G).powersetCard k,
      AddMonoidAlgebra.single (∑ x ∈ t, x) 1 := by
  classical
  rw [gen_eq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp [eq_comm]

lemma finite_part (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  rw [gen_coeff, pow_three]
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, mul_one]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  set S := (Finset.univ : Finset G).powersetCard k with hS
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf : (Finset.univ.filter fun p : Finset G × Finset G × Finset G =>
      p.1.card = k ∧ p.2.1.card = k ∧ p.2.2.card = k ∧ total p = 0) =
      (S ×ˢ S ×ˢ S).filter (fun p => total p = 0) := by
    ext p
    simp [hS, Finset.mem_powersetCard, and_assoc]
  rw [hf, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [total]
  rw [show (∑ x ∈ c, x) + ((∑ x ∈ b, x) + ∑ x ∈ a, x) = (∑ x ∈ a, x) + (∑ x ∈ b, x) + ∑ x ∈ c, x by
    abel]
  split_ifs <;> simp_all

end OMA.X_mo_409036

theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨fun G _ _ k => OMA.X_mo_409036.finite_part G k, fun G _ _ k => OMA.X_mo_409036.infinite_part G k⟩
