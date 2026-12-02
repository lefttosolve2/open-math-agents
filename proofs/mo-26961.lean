import OMAStatements.S_mo_26961
import Mathlib

open Filter OMA.S_mo_26961
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm
  have hz (j : ℕ) (hj : L ≤ j) : m j = 0 := by
    have hh (n : ℕ) : visits L p n j = 0 := by
      cases n <;> simp [visits, not_lt.2 hj]
    exact tendsto_nhds_unique (hm j) (by simp_rw [hh]; exact tendsto_const_nhds)
  have hnon (n j : ℕ) : 0 ≤ visits L p n j := by
    induction n generalizing j with
    | zero => simp [visits]
    | succ n ih =>
      by_cases hj : j < L
      · have hnext : 0 ≤ (1-p (j+1))*visits L p n (j+1) := by
          by_cases hh : j+1 < L
          · exact mul_nonneg (sub_nonneg.2 (hp _ hh).2) (ih _)
          · have he : visits L p n (j+1) = 0 := by cases n <;> simp [visits, hh]
            simp [he]
        simp only [visits, if_pos hj]
        apply add_nonneg _ hnext
        by_cases h0 : j=0
        · subst j
          exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.2 (hp _ hj).2) (ih _))
        · simp only [if_neg h0]
          exact mul_nonneg (hp _ (by omega)).1.le (ih _)
      · simp [visits, hj]
  have hmp (j : ℕ) : 0 ≤ m j := ge_of_tendsto (hm j) (Eventually.of_forall fun n ↦ hnon n j)
  have he (j : ℕ) (hj : j < L) :
      m j = (if j=0 then 1+(1-p 0)*m 0 else p (j-1)*m (j-1)) + (1-p (j+1))*m (j+1) := by
    apply tendsto_nhds_unique ((hm j).comp (tendsto_add_atTop_nat 1))
    have heq : (fun n : ℕ ↦ visits L p (n+1) j) =
        fun n ↦ (if j=0 then 1+(1-p 0)*visits L p n 0 else p (j-1)*visits L p n (j-1)) +
          (1-p (j+1))*visits L p n (j+1) := by
      funext n
      simp only [visits, if_pos hj]
    change Tendsto (fun n : ℕ ↦ visits L p (n+1) j) atTop _
    rw [heq]
    apply Tendsto.add _ (tendsto_const_nhds.mul (hm _))
    by_cases h0 : j=0
    · simp only [if_pos h0]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hm _))
    · simp only [if_neg h0]
      exact tendsto_const_nhds.mul (hm _)
  have hflux (j : ℕ) (hj : j < L) : p j*m j - (1-p (j+1))*m (j+1) = 1 := by
    induction j with
    | zero =>
      have h := he 0 hj
      simp at h
      linarith only [h]
    | succ j ih =>
      have h := he (j+1) hj
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel] at h
      have hh := ih (by omega)
      linarith only [h, hh]
  intro j hj
  have hnext : 0 ≤ (1-p (j+1))*m (j+1) := by
    by_cases hh : j+1 < L
    · exact mul_nonneg (sub_nonneg.2 (hp _ hh).2) (hmp _)
    · rw [hz _ (by omega), mul_zero]
  have hf := hflux j hj
  have hne : m j ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hf
    linarith
  apply (eq_div_iff hne).2
  linarith only [hf]
