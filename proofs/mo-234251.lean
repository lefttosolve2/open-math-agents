import OMAStatements.S_mo_234251
import Mathlib

-- Problem: Partitions of the unit interval with large total diameter
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Take N two-point sets {l j, 1 - l j} with l j = (j + 1) / (4 N + 4), all below 1/4, and let the
-- last set be the rest of [0, 1]. Each pair has diameter at least 1/2, the rest has diameter 1.

namespace MO234251

open Set

noncomputable def l (N j : ℕ) : ℝ := ((j : ℝ) + 1) / (4 * (N : ℝ) + 4)

lemma l_pos (N j : ℕ) : 0 < l N j := by unfold l; positivity

lemma l_lt (N j : ℕ) (h : j < N) : l N j < 1 / 4 := by
  unfold l
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  linarith

lemma l_inj (N i j : ℕ) (h : l N i = l N j) : i = j := by
  unfold l at h
  have hD : (4 * (N : ℝ) + 4) ≠ 0 := by positivity
  have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 := by
    have h2 := congrArg (fun t => t * (4 * (N : ℝ) + 4)) h
    simpa [div_mul_cancel₀ _ hD] using h2
  have h3 : (i : ℝ) = j := by linarith
  exact_mod_cast h3

def S (N : ℕ) : Set ℝ := {x | ∃ j : ℕ, j < N ∧ (x = l N j ∨ x = 1 - l N j)}

noncomputable def A (N : ℕ) (i : Fin (N + 1)) : Set ℝ :=
  if (i : ℕ) < N then {l N i, 1 - l N i} else Icc 0 1 \ S N

lemma mem_A (N : ℕ) (i : Fin (N + 1)) (x : ℝ) :
    x ∈ A N i ↔ ((i : ℕ) < N ∧ (x = l N i ∨ x = 1 - l N i)) ∨
      (¬ (i : ℕ) < N ∧ x ∈ Icc (0 : ℝ) 1 ∧ x ∉ S N) := by
  unfold A
  split_ifs with h <;> simp [h]

lemma zero_not_mem (N : ℕ) : (0 : ℝ) ∉ S N := by
  rintro ⟨j, hj, h | h⟩
  · have := l_pos N j; linarith
  · have := l_lt N j hj; linarith

lemma one_not_mem (N : ℕ) : (1 : ℝ) ∉ S N := by
  rintro ⟨j, hj, h | h⟩
  · have := l_lt N j hj; linarith
  · have := l_pos N j; linarith

end MO234251

open MO234251 Set in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * |V| ≤ N := ⟨⌈2 * |V|⌉₊, Nat.le_ceil _⟩
  refine ⟨N + 1, A N, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : (i : ℕ) < N
    · exact ⟨l N i, (mem_A N i _).mpr (Or.inl ⟨h, Or.inl rfl⟩)⟩
    · exact ⟨0, (mem_A N i _).mpr (Or.inr ⟨h, ⟨le_rfl, zero_le_one⟩, zero_not_mem N⟩)⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    rw [mem_A] at hi hj
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2, hi3⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2, hj3⟩
    · have a1 := l_lt N i hi1
      have a2 := l_lt N j hj1
      have a3 := l_pos N i
      have a4 := l_pos N j
      apply hij
      apply Fin.ext
      rcases hi2 with h | h <;> rcases hj2 with h' | h'
      · exact l_inj N _ _ (h.symm.trans h')
      · linarith
      · linarith
      · exact l_inj N _ _ (by linarith)
    · exact hj3 ⟨i, hi1, hi2⟩
    · exact hi3 ⟨j, hj1, hj2⟩
    · apply hij
      apply Fin.ext
      have b1 := i.2
      have b2 := j.2
      omega
  · ext x
    simp only [mem_iUnion, mem_A]
    constructor
    · rintro ⟨i, ⟨hi1, h | h⟩ | ⟨-, hx, -⟩⟩
      · have a1 := l_lt N i hi1
        have a3 := l_pos N i
        rw [h]; constructor <;> linarith
      · have a1 := l_lt N i hi1
        have a3 := l_pos N i
        rw [h]; constructor <;> linarith
      · exact hx
    · intro hx
      by_cases hS : x ∈ S N
      · obtain ⟨j, hj, h⟩ := hS
        exact ⟨⟨j, by omega⟩, Or.inl ⟨hj, h⟩⟩
      · exact ⟨Fin.last N, Or.inr ⟨by simp, hx, hS⟩⟩
  · rw [Fin.sum_univ_castSucc]
    have hlast : sSup (A N (Fin.last N)) - sInf (A N (Fin.last N)) = 1 := by
      have hA : A N (Fin.last N) = Icc 0 1 \ S N := by
        unfold A; simp
      rw [hA]
      have h1 : IsGreatest (Icc (0 : ℝ) 1 \ S N) 1 :=
        ⟨⟨⟨zero_le_one, le_rfl⟩, one_not_mem N⟩, fun x hx => hx.1.2⟩
      have h0 : IsLeast (Icc (0 : ℝ) 1 \ S N) 0 :=
        ⟨⟨⟨le_rfl, zero_le_one⟩, zero_not_mem N⟩, fun x hx => hx.1.1⟩
      rw [h1.csSup_eq, h0.csInf_eq, sub_zero]
    have hpair : ∀ i : Fin N, (1 : ℝ) / 2 ≤
        sSup (A N (Fin.castSucc i)) - sInf (A N (Fin.castSucc i)) := by
      intro i
      have hi : ((Fin.castSucc i : Fin (N + 1)) : ℕ) < N := by simp
      have hA : A N (Fin.castSucc i) = {l N i, 1 - l N i} := by
        unfold A; simp
      have a1 := l_lt N i i.2
      have a3 := l_pos N i
      rw [hA, csSup_pair, csInf_pair, max_eq_right (by linarith), min_eq_left (by linarith)]
      linarith
    have hsum : (N : ℝ) / 2 ≤
        ∑ i : Fin N, (sSup (A N (Fin.castSucc i)) - sInf (A N (Fin.castSucc i))) := by
      calc (N : ℝ) / 2 = ∑ _i : Fin N, (1 : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => hpair i
    rw [hlast]
    have hV := le_abs_self V
    linarith
