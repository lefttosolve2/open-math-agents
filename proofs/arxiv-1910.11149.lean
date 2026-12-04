import OMAStatements.S_arxiv_1910_11149
import Mathlib

-- Proof against a statement another account has sent (pull request 150348); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1910_11149.main)`.

namespace OMA.S_arxiv_1910_11149
open Module

theorem e_mem_exch (m r : ℕ) : ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)) ∈ exchangedFlag m r := by
  simp only [exchangedFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and, and_true]
  exact Submodule.zero_mem _

theorem L1 (m r : ℕ) (U : Submodule ℝ (Ambient m)) (h1 : firstLine m ≤ U)
    (h2 : U ≤ lastHyperplane m) :
    U ⊓ exchangedFlag m r = (U ⊓ oppositeFlag m r) ⊔ firstLine m := by
  have he : ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)) ∈ U :=
    h1 (Submodule.mem_span_singleton_self _)
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨hvU, hvE⟩ := hv
    simp only [exchangedFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      true_and] at hvE
    rw [Submodule.mem_sup]
    refine ⟨v - v.1 • ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)), Submodule.mem_inf.2 ⟨?_, ?_⟩,
      v.1 • ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)), ?_, by abel⟩
    · exact U.sub_mem hvU (U.smul_mem _ he)
    · simp only [oppositeFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
        and_true, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        sub_self, smul_zero, sub_zero, true_and]
      exact hvE.1
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply sup_le
    · intro y hy
      rw [Submodule.mem_inf] at hy
      obtain ⟨hyU, hyO⟩ := hy
      refine Submodule.mem_inf.2 ⟨hyU, ?_⟩
      have hyH := h2 hyU
      simp only [lastHyperplane, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
        true_and] at hyH
      simp only [oppositeFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
        and_true] at hyO
      simp only [exchangedFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
      exact ⟨hyO.2, hyH⟩
    · rw [firstLine, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_inf.2 ⟨he, e_mem_exch m r⟩

theorem L2 (m r : ℕ) (U : Submodule ℝ (Ambient m)) :
    (U ⊓ oppositeFlag m r) ⊓ firstLine m = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, Submodule.mem_inf] at hv
  obtain ⟨⟨-, hvO⟩, hvL⟩ := hv
  rw [firstLine, Submodule.mem_span_singleton] at hvL
  obtain ⟨a, rfl⟩ := hvL
  simp only [oppositeFlag, Submodule.mem_prod, Submodule.mem_bot, Prod.smul_fst, smul_eq_mul,
    mul_one] at hvO
  rw [hvO.1, zero_smul]
  exact Submodule.zero_mem _

theorem finrank_line (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  rw [firstLine]
  apply finrank_span_singleton
  intro h
  have := congrArg Prod.fst h
  simp at this

theorem L3 (m r : ℕ) (U : Submodule ℝ (Ambient m)) (h1 : firstLine m ≤ U)
    (h2 : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ oppositeFlag m r) (firstLine m)
  rw [L2, finrank_bot, add_zero, finrank_line, ← L1 m r U h1 h2] at this
  exact this

theorem line_iff (m : ℕ) (U : Submodule ℝ (Ambient m)) :
    1 ≤ finrank ℝ ↥(U ⊓ firstLine m) ↔ firstLine m ≤ U := by
  constructor
  · intro h
    have heq : U ⊓ firstLine m = firstLine m := by
      apply Submodule.eq_of_le_of_finrank_le inf_le_right
      rw [finrank_line]
      exact h
    rw [← heq]
    exact inf_le_left
  · intro h
    rw [inf_eq_right.2 h, finrank_line]

theorem sol : ∀ (m t : ℕ) (I : Fin t ↪o Fin m),
    {U : Submodule ℝ (Ambient m) | finrank ℝ U = t + 1 ∧
      firstLine m ≤ U ∧ U ≤ lastHyperplane m ∧
      ∀ i : Fin t, i.val + 1 ≤ finrank ℝ ↥(U ⊓ oppositeFlag m ((I i).val + 1))} =
    {U : Submodule ℝ (Ambient m) | finrank ℝ U = t + 1 ∧
      1 ≤ finrank ℝ ↥(U ⊓ firstLine m) ∧
      ∀ i : Fin t, i.val + 2 ≤ finrank ℝ ↥(U ⊓ exchangedFlag m ((I i).val + 1))} := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq, line_iff]
  constructor
  · rintro ⟨hd, h1, h2, hi⟩
    refine ⟨hd, h1, fun i => ?_⟩
    rw [L3 m _ U h1 h2]
    have := hi i
    omega
  · rintro ⟨hd, h1, hi⟩
    have h2 : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have : U = firstLine m := by
          symm
          apply Submodule.eq_of_le_of_finrank_le h1
          rw [hd, finrank_line]
        rw [this, firstLine, Submodule.span_le, Set.singleton_subset_iff]
        simp only [lastHyperplane, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_top,
          Submodule.mem_bot, true_and]
      · obtain ⟨i, hiv⟩ : ∃ i : Fin t, i.val = t - 1 := ⟨⟨t - 1, by omega⟩, rfl⟩
        have hle : U ⊓ exchangedFlag m ((I i).val + 1) = U := by
          apply Submodule.eq_of_le_of_finrank_le inf_le_left
          have := hi i
          omega
        rw [← hle]
        refine le_trans inf_le_right ?_
        intro v hv
        simp only [exchangedFlag, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
          true_and] at hv
        simp only [lastHyperplane, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
          true_and]
        exact hv.2
    refine ⟨hd, h1, h2, fun i => ?_⟩
    have := hi i
    rw [L3 m _ U h1 h2] at this
    omega

end OMA.S_arxiv_1910_11149

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := OMA.S_arxiv_1910_11149.sol
