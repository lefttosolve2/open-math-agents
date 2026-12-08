import OMAStatements.S_mo_389817
import Mathlib

namespace Aux389817
open OMA.S_mo_389817

lemma word_inj {m r : ℕ} (order : Fin (2^m) ≃ Point m) :
    Function.Injective (word (r:=r) order) := by
  classical
  intro a b h
  have key : ∀ s : Finset (Fin m), ∀ hs : s.card ≤ r, a ⟨s,hs⟩ = b ⟨s,hs⟩ := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      have h1 := congrFun h (order.symm (fun j => if j ∈ s then 1 else 0))
      simp only [word, Equiv.apply_symm_apply, column] at h1
      have hp : ∀ t : Monomial m r, (∏ j ∈ t.val, (if j ∈ s then (1:ZMod 2) else 0))
          = if t.val ⊆ s then 1 else 0 := by
        intro t
        rw [Finset.prod_ite_zero]
        simp [Finset.subset_iff]
      simp only [hp, mul_ite, mul_one, mul_zero] at h1
      rw [← Finset.sum_filter, ← Finset.sum_filter] at h1
      have hmem : (⟨s,hs⟩ : Monomial m r) ∈ Finset.univ.filter
          (fun t : Monomial m r => t.val ⊆ s) := by simp
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at h1
      have h2 : ∑ x ∈ (Finset.univ.filter (fun t : Monomial m r => t.val ⊆ s)).erase ⟨s,hs⟩, a x
          = ∑ x ∈ (Finset.univ.filter (fun t : Monomial m r => t.val ⊆ s)).erase ⟨s,hs⟩, b x := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_erase, Finset.mem_filter] at ht
        have := ih t.val (Finset.ssubset_iff_subset_ne.mpr ⟨ht.2.2, fun e => ht.1 (Subtype.ext e)⟩) t.property
        exact this
      rw [h2] at h1
      exact add_right_cancel h1
  funext t
  exact key t.val t.property

lemma count {m r : ℕ} (order : Fin (2^m) ≃ Point m) (T : Finset (Fin (2^m))) :
    (Finset.univ.filter (fun a : Monomial m r → ZMod 2 => ∀ i ∈ T, word order a i = 1)).card
    = 2 ^ (Fintype.card (Monomial m r) - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
    ((fun i => column (r:=r) (order i)) '' (↑T : Set (Fin (2^m)))))) := by
  classical
  let M : Matrix T (Monomial m r) (ZMod 2) := fun i s => column (order i.1) s
  have hw : ∀ (a : Monomial m r → ZMod 2) (i : T), word order a i.1 = (M.mulVecLin a) i := by
    intro a i
    simp only [word, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  let a0 : Monomial m r → ZMod 2 := fun s => if s.val = ∅ then 1 else 0
  have ha0 : ∀ i : Fin (2^m), word order a0 i = 1 := by
    intro i
    simp only [word, a0, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (⟨∅, by simp⟩ : Monomial m r)]
    · simp [column]
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (Subtype.ext h)
    · simp
  have hspan : (fun i => column (r:=r) (order i)) '' (↑T : Set (Fin (2^m))) = Set.range M.row := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Matrix.row]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
  rw [hspan, ← Matrix.rank_eq_finrank_span_row]
  have hrk : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin)
      = Fintype.card (Monomial m r) - M.rank := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    unfold Matrix.rank
    omega
  rw [← hrk]
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hc
  rw [← hc, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine ⟨fun a => ⟨a.1 - a0, ?_⟩, fun k => ⟨k.1 + a0, ?_⟩, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub]
    funext i
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [← hw, ← hw, a.2 i.1 i.2, ha0]; simp
  · intro i hi
    have := hw (k.1 + a0) ⟨i, hi⟩
    rw [map_add, Pi.add_apply, ← hw a0, ha0] at this
    have hk := congrFun (LinearMap.mem_ker.mp k.2) ⟨i, hi⟩
    rw [hk] at this
    simpa using this
  · intro a; simp
  · intro k; simp

end Aux389817

open OMA.S_mo_389817 in
theorem OMA.solution : type_of% @OMA.S_mo_389817.main := by
  classical
  intro m r order _
  have hA : ((code r order).filter (fun w => ∀ e : Edge m,
      ¬ (w e.val = 1 ∧ w (rightEnd e) = 1))).card
      = (Finset.univ.inf (fun e : Edge m => (Finset.univ.filter
        (fun a : Monomial m r → ZMod 2 => word order a e.val = 1 ∧ word order a (rightEnd e) = 1))ᶜ)).card := by
    unfold code
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Aux389817.word_inj order)]
    congr 1
    ext a
    simp [Finset.mem_inf]
  rw [hA, Finset.inclusion_exclusion_card_inf_compl, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  have hB : t.inf (fun e : Edge m => Finset.univ.filter
        (fun a : Monomial m r → ZMod 2 => word order a e.val = 1 ∧ word order a (rightEnd e) = 1))
      = Finset.univ.filter (fun a : Monomial m r → ZMod 2 =>
          ∀ i ∈ t.image Subtype.val ∪ t.image rightEnd, word order a i = 1) := by
    ext a
    simp only [Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro h i (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact (h e he).1
      · exact (h e he).2
    · intro h e he
      exact ⟨h _ (Or.inl ⟨e, he, rfl⟩), h _ (Or.inr ⟨e, he, rfl⟩)⟩
  rw [hB, Aux389817.count order]
  unfold endpointRank
  push_cast
  rfl
