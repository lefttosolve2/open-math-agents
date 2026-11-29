import OMAStatements.S_mo_363943
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Proof of `mo-363943`: for an `n × n` real matrix `A` with positive off-diagonal entries,
the number of non-metric off-diagonal entries is at most `n * (n - 2)`, and this bound is
attained for every `n : ℕ`.

Upper bound: for `n ≤ 1` there are no off-diagonal entries, so the count is `0`. For `n ≥ 2`,
in each row `i`, pick `j₀ ≠ i` minimizing `A i j₀`; then `(i, j₀)` cannot be non-metric since
`A i j₀ ≤ A i k < A i k + A k j₀` for every `k ≠ i, j₀`. Thus each row contributes at most
`n - 2` non-metric entries.

Tightness: for `n ≤ 1`, the zero matrix works. For `n ≥ 2`, define the cyclic distance
`dist i j ∈ {0, ..., n - 1}` and set `A i j = 3 ^ (dist i j)`. In row `i`, the cyclic
successor `succ i` has minimal off-diagonal entry `3`, so `(i, succ i)` is not non-metric,
while every other `j ≠ i, succ i` satisfies `dist (succ i) j = dist i j - 1 ≥ 1` and hence
`A i (succ i) + A (succ i) j = 3 + 3 ^ d < 3 ^ (d + 1) = A i j`.
-/

namespace OMA.P_mo_363943

open OMA.S_mo_363943

private lemma nonmetricCount_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : nonmetricCount A = 0 := by
  classical
  unfold nonmetricCount
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hnm
  exact hnm.1 (Fin.ext (by omega))

private lemma upper_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : PositiveOffDiagonal A) : nonmetricCount A ≤ n * (n - 2) := by
  classical
  by_cases hn : n ≤ 1
  · rw [nonmetricCount_eq_zero_of_le_one hn A]
    exact Nat.zero_le _
  · have h2 : 2 ≤ n := by omega
    have hrow : ∀ i : Fin n, (Finset.univ.filter (Nonmetric A i)).card ≤ n - 2 := by
      intro i
      have hne : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) (A i) hne
      have hnot : ¬ Nonmetric A i j₀ := by
        rintro ⟨_, k, hki, hkj₀, hlt⟩
        have hle : A i j₀ ≤ A i k := hmin k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
        have hpos : 0 < A k j₀ := hA k j₀ hkj₀
        linarith
      have hsub : Finset.univ.filter (Nonmetric A i) ⊆ (Finset.univ.erase i).erase j₀ := by
        intro j hj
        have hnm : Nonmetric A i j := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := Ne.symm hnm.1
        have hjj₀ : j ≠ j₀ := by
          intro heq
          exact hnot (heq ▸ hnm)
        exact Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
      calc (Finset.univ.filter (Nonmetric A i)).card
          ≤ ((Finset.univ.erase i).erase j₀).card := Finset.card_le_card hsub
        _ = (Finset.univ.erase i).card - 1 := Finset.card_erase_of_mem hj₀
        _ = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
    calc nonmetricCount A
        = ∑ i : Fin n, (Finset.univ.filter (Nonmetric A i)).card := by
            unfold nonmetricCount
            congr 1
      _ ≤ ∑ _i : Fin n, (n - 2) := Finset.sum_le_sum fun i _ => hrow i
      _ = n * (n - 2) := by simp

private lemma tightness (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, PositiveOffDiagonal A ∧ nonmetricCount A = n * (n - 2) := by
  classical
  by_cases hn : n ≤ 1
  · refine ⟨0, ?_, ?_⟩
    · intro i j hij
      exact absurd (Fin.ext (by omega)) hij
    · rw [nonmetricCount_eq_zero_of_le_one hn 0]
      have : n - 2 = 0 := by omega
      simp [this]
  · have h2 : 2 ≤ n := by omega
    let dist : Fin n → Fin n → ℕ := fun i j =>
      if i.val ≤ j.val then j.val - i.val else j.val + n - i.val
    let succ : Fin n → Fin n := fun i =>
      if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (3 : ℝ) ^ (dist i j)
    refine ⟨A, ?_, ?_⟩
    · intro i j _
      dsimp [A]
      positivity
    · have hsucc_ne : ∀ i : Fin n, succ i ≠ i := by
        intro i heq
        have hval := congrArg Fin.val heq
        dsimp [succ] at hval
        split_ifs at hval <;> simp only at hval <;> omega
      have hdist_succ : ∀ i : Fin n, dist i (succ i) = 1 := by
        intro i
        dsimp [dist, succ]
        split_ifs <;> simp only at * <;> omega
      have hdist_pos : ∀ i j : Fin n, i ≠ j → 1 ≤ dist i j := by
        intro i j hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        dsimp [dist]
        split_ifs <;> omega
      have hdist_step : ∀ i j : Fin n, i ≠ j → j ≠ succ i →
          1 ≤ dist (succ i) j ∧ dist i j = dist (succ i) j + 1 := by
        intro i j hij hjs
        have hne1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hne2 : j.val ≠ (succ i).val := fun h => hjs (Fin.ext h)
        dsimp [dist, succ] at hne2 ⊢
        split_ifs at hne2 ⊢ <;> simp only at * <;> omega
      have hrow : ∀ i : Fin n, (Finset.univ.filter (Nonmetric A i)).card = n - 2 := by
        intro i
        have hfilter : Finset.univ.filter (Nonmetric A i) = (Finset.univ.erase i).erase (succ i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hnm
            refine ⟨?_, Ne.symm hnm.1⟩
            intro heq
            subst heq
            rcases hnm.2 with ⟨k, hki, _, hlt⟩
            have hdk : 1 ≤ dist i k := hdist_pos i k (Ne.symm hki)
            have hpow : (3 : ℝ) ^ (1 : ℕ) ≤ (3 : ℝ) ^ (dist i k) :=
              pow_le_pow_right₀ (by norm_num) hdk
            have hpos : 0 < A k (succ i) := by dsimp [A]; positivity
            have his : A i (succ i) = (3 : ℝ) ^ (1 : ℕ) := by dsimp [A]; rw [hdist_succ i]
            dsimp [A] at hlt hpos his
            linarith
          · rintro ⟨hjs, hji⟩
            refine ⟨Ne.symm hji, succ i, hsucc_ne i, Ne.symm hjs, ?_⟩
            obtain ⟨hd1, hdeq⟩ := hdist_step i j (Ne.symm hji) hjs
            dsimp [A]
            rw [hdist_succ i, hdeq, pow_one, pow_succ]
            have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (dist (succ i) j) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd1
            have hpos : 0 < (3 : ℝ) ^ (dist (succ i) j) := by positivity
            linarith
        rw [hfilter, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsucc_ne i, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      calc nonmetricCount A
          = ∑ i : Fin n, (Finset.univ.filter (Nonmetric A i)).card := by
              unfold nonmetricCount
              congr 1
        _ = ∑ _i : Fin n, (n - 2) := Finset.sum_congr rfl fun i _ => hrow i
        _ = n * (n - 2) := by simp

end OMA.P_mo_363943

theorem OMA.solution : type_of% @OMA.S_mo_363943.main :=
  ⟨OMA.P_mo_363943.upper_bound, OMA.P_mo_363943.tightness⟩
