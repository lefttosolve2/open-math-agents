import OMAStatements.S_oeis_a207384
import Mathlib

open Set Finset Filter
open OMA.S_oeis_a207384

namespace RankGap
noncomputable def ratio (x : ℝ) : ℝ := x/Real.log x
lemma log_lower (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    simpa only [Real.log_exp] using h
  exact le_trans h3 (Real.log_le_log (by norm_num) hx)
lemma ratio_deriv (x : ℝ) (hx : 3 ≤ x) :
    HasDerivAt ratio ((Real.log x-1)/(Real.log x)^2) x := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := by have h := log_lower x hx; linarith
  have h := (hasDerivAt_id x).div ((hasDerivAt_id x).log hx0.ne') hlog
  apply h.congr_deriv
  dsimp only [id_eq]
  field_simp [hx0.ne', hlog]
  <;> ring
lemma ratio_mono : MonotoneOn ratio (Set.Ici (3 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (3 : ℝ))
  · intro x hx
    exact (ratio_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (ratio_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(ratio_deriv x (interior_subset hx)).deriv]
    exact div_nonneg (sub_nonneg.mpr (log_lower x (interior_subset hx))) (sq_nonneg _)
lemma rt_eq (n : ℕ) : realTerm n = (n : ℝ)+ratio ((n : ℝ)+1) := rfl
lemma rt_three : realTerm 3 = realTerm 1+2 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  norm_num [realTerm]
  rw [h4]
  field_simp [h2]
  <;> ring
lemma rt_spacing {i j : ℕ} (hi : 1 ≤ i) (hij : i+2 ≤ j) : realTerm i+2 ≤ realTerm j := by
  by_cases hi1 : i = 1
  · subst i
    have hj : 3 ≤ j := by omega
    have hjR : (3 : ℝ) ≤ j := by exact_mod_cast hj
    have hr := ratio_mono (show (4 : ℝ) ∈ Set.Ici (3 : ℝ) by norm_num)
      (show (j : ℝ)+1 ∈ Set.Ici (3 : ℝ) by change (3 : ℝ) ≤ (j : ℝ)+1; linarith)
      (show (4 : ℝ) ≤ (j : ℝ)+1 by linarith)
    have he : realTerm 3 ≤ realTerm j := by
      rw [rt_eq, rt_eq]
      norm_num only
      exact add_le_add hjR hr
    rw [← rt_three]
    exact he
  · have hi2 : 2 ≤ i := by omega
    have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi2
    have hijR : (i : ℝ)+2 ≤ j := by exact_mod_cast hij
    have hr := ratio_mono
      (show (i : ℝ)+1 ∈ Set.Ici (3 : ℝ) by change (3 : ℝ) ≤ (i : ℝ)+1; linarith)
      (show (j : ℝ)+1 ∈ Set.Ici (3 : ℝ) by change (3 : ℝ) ≤ (j : ℝ)+1; linarith)
      (show (i : ℝ)+1 ≤ (j : ℝ)+1 by linarith)
    rw [rt_eq, rt_eq]
    linarith
lemma integer_step (n : ℕ) : integerTerm (n+1) ≤ integerTerm n+2 := by
  unfold integerTerm Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split_ifs <;> omega
lemma whole : ∀ n : ℕ, 0 < n → gap n ∈ ({1,2,3} : Finset ℕ) := by
  intro n hn
  classical
  let s : Finset ℕ := (Finset.Icc 1 (integerTerm (n+1))).filter
    (fun k => (integerTerm n : ℝ) ≤ realTerm k ∧ realTerm k < integerTerm (n+1))
  have hcard : s.card ≤ 2 := by
    by_cases hne : s.Nonempty
    · let m : ℕ := s.min' hne
      have hm : m ∈ s := s.min'_mem hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmlow : (integerTerm n : ℝ) ≤ realTerm m := (Finset.mem_filter.mp hm).2.1
      have hs : s ⊆ Finset.Icc m (m+1) := by
        intro k hk
        have hmk : m ≤ k := s.min'_le k hk
        refine Finset.mem_Icc.mpr ⟨hmk, ?_⟩
        by_contra hbad
        have hmk2 : m+2 ≤ k := by omega
        have hspace := rt_spacing hm1 hmk2
        have hkup : realTerm k < (integerTerm (n+1) : ℝ) := (Finset.mem_filter.mp hk).2.2
        have hstep : (integerTerm (n+1) : ℝ) ≤ (integerTerm n : ℝ)+2 := by exact_mod_cast integer_step n
        linarith
      calc s.card ≤ (Finset.Icc m (m+1)).card := Finset.card_le_card hs
           _ = 2 := by simp <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  change 1+s.card ∈ ({1,2,3} : Finset ℕ)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
end RankGap

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := RankGap.whole
