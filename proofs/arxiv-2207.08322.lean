import OMAStatements.S_arxiv_2207_08322
import Mathlib

open OMA.S_arxiv_2207_08322

namespace OMA.P_arxiv_2207_08322

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem card_c (b t : F) (hb : b ≠ 0) : (univ.filter (fun c : F => b * c = t)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨t / b, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [eq_div_iff hb, mul_comm]

theorem card_N (t : F) :
    (univ.filter (fun p : F × F => p.1 * p.2 = t)).card
      = (Fintype.card F - 1) + (if t = 0 then Fintype.card F else 0) := by
  rw [card_filter, Fintype.sum_prod_type]
  have h : ∀ b : F, (∑ c : F, if b * c = t then 1 else 0)
      = (univ.filter (fun c : F => b * c = t)).card := fun b => (card_filter _ _).symm
  simp only [h]
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  have h1 : ∑ x ∈ univ.erase (0 : F), (univ.filter (fun c : F => x * c = t)).card
      = Fintype.card F - 1 := by
    rw [sum_congr rfl (fun x hx => card_c x t (ne_of_mem_erase hx)), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, mul_one]
  rw [h1]
  have h0 : (univ.filter (fun c : F => (0 : F) * c = t)).card
      = if t = 0 then Fintype.card F else 0 := by
    simp only [zero_mul]
    split_ifs with ht
    · subst ht; simp
    · simp [Ne.symm ht]
  rw [h0, add_comm]

theorem card_roots (α : F) :
    (univ.filter (fun a : F => a * (α - a) = 0)).card = if α = 0 then 1 else 2 := by
  have : univ.filter (fun a : F => a * (α - a) = 0) = {0, α} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.symm
  rw [this]
  split_ifs with h
  · subst h; simp
  · exact card_pair (Ne.symm h)

theorem count (α : F) :
    ((univ.filter (fun M : Matrix (Fin 2) (Fin 2) F => M.det ≠ 0 ∧ M.trace = α)).card : ℤ)
      = (Fintype.card F : ℤ) ^ 3 - (Fintype.card F : ℤ) ^ 2
        - (if α = 0 then 0 else (Fintype.card F : ℤ)) := by
  have hA : (univ.filter (fun M : Matrix (Fin 2) (Fin 2) F => M.det ≠ 0 ∧ M.trace = α)).card
      = (univ.filter (fun p : F × F × F => ¬ (p.2.1 * p.2.2 = p.1 * (α - p.1)))).card := by
    apply Finset.card_nbij' (fun M => (M 0 0, M 0 1, M 1 0))
      (fun p => !![p.1, p.2.1; p.2.2, α - p.1])
    · intro M hM
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
      rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hM
      intro h
      apply hM.1
      have : M 1 1 = α - M 0 0 := by rw [← hM.2]; ring
      rw [this, h]; ring
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
      refine ⟨fun h => hp ?_, by ring⟩
      linear_combination -h
    · intro M hM
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM
      rw [Matrix.trace_fin_two] at hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      rw [← hM.2]; ring
    · intro p hp
      simp
  have hB := card_filter_add_card_filter_not (s := (univ : Finset (F × F × F)))
    (fun p : F × F × F => p.2.1 * p.2.2 = p.1 * (α - p.1))
  have hC : (univ.filter (fun p : F × F × F => p.2.1 * p.2.2 = p.1 * (α - p.1))).card
      = ∑ a : F, (univ.filter (fun q : F × F => q.1 * q.2 = a * (α - a))).card := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl (fun a _ => (card_filter _ _).symm)
  simp only [card_N] at hC
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter, sum_const,
    card_roots, smul_eq_mul] at hC
  rw [card_univ, Fintype.card_prod, Fintype.card_prod] at hB
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hA]
  have hB' : ((univ.filter (fun p : F × F × F => ¬ (p.2.1 * p.2.2 = p.1 * (α - p.1)))).card : ℤ)
      = (Fintype.card F : ℤ) * (Fintype.card F * Fintype.card F)
        - (univ.filter (fun p : F × F × F => p.2.1 * p.2.2 = p.1 * (α - p.1))).card := by
    have := congrArg (Nat.cast (R := ℤ)) hB
    push_cast at this
    linarith
  rw [hB', hC]
  split_ifs with h
  · push_cast [Nat.cast_sub hq]; ring
  · push_cast [Nat.cast_sub hq]; ring

theorem card_GL (ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) :
    Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = a}
    = (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) => M.det ≠ 0 ∧ M.trace = a)).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.1.1, by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _, x.2⟩
    invFun := fun y => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero y.1 y.2.1, y.2.2⟩
    left_inv := fun x => by ext; rfl
    right_inv := fun y => rfl }

end OMA.P_arxiv_2207_08322

open OMA.P_arxiv_2207_08322 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := by
  intro ℓ hℓ _ α
  have := Fact.mk hℓ
  have key := count (F := ZMod ℓ) (α : ZMod ℓ)
  rw [ZMod.card, ← card_GL] at key
  have hz : (α : ZMod ℓ) = 0 ↔ (ℓ : ℤ) ∣ α := ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [key, if_neg (fun h' => h (hz.mp h'))]
  · rw [key, if_pos (hz.mpr h)]; ring
