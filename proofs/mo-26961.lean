import OMAStatements.S_mo_26961
namespace PathWalkFlux
open Filter
open scoped Topology
noncomputable abbrev visits := OMA.S_mo_26961.visits

lemma recover (L : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ j < L, 0 < p j ∧ p j ≤ 1)
    (hm : ∀ j, Tendsto (fun n => visits L p n j) atTop (𝓝 (m j))) :
    ∀ j < L, p j = (1+(1-p (j+1))*m (j+1))/m j := by
  have hboundary (j : ℕ) (hj : L ≤ j) : m j=0 := by
    have hz (n : ℕ) : visits L p n j=0 := by
      cases n <;> simp [visits, OMA.S_mo_26961.visits,not_lt.mpr hj]
    exact tendsto_nhds_unique (hm j) (by simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have balance (j : ℕ) (hj : j < L) :
      m j = (if j=0 then 1+(1-p 0)*m 0 else p (j-1)*m (j-1)) + (1-p (j+1))*m (j+1) := by
    have hs := (hm j).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ =>
        (if j=0 then 1+(1-p 0)*visits L p n 0 else p (j-1)*visits L p n (j-1)) +
          (1-p (j+1))*visits L p n (j+1)) atTop
        (𝓝 ((if j=0 then 1+(1-p 0)*m 0 else p (j-1)*m (j-1)) + (1-p (j+1))*m (j+1))) := by
      split_ifs
      · exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (hm 0))).add (tendsto_const_nhds.mul (hm (j+1)))
      · exact (tendsto_const_nhds.mul (hm (j-1))).add (tendsto_const_nhds.mul (hm (j+1)))
    apply tendsto_nhds_unique hs
    convert hlim using 1 <;> ext n <;> simp [visits, OMA.S_mo_26961.visits, hj]
  have flux : ∀ j, j < L → p j*m j = 1+(1-p (j+1))*m (j+1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h := balance 0 hj
      rw [if_pos rfl] at h
      nlinarith
    | succ j ih =>
      intro hj
      have h := balance (j+1) hj
      rw [if_neg (by omega : j+1≠0)] at h
      simp only [Nat.add_sub_cancel] at h
      have hprev := ih (by omega)
      nlinarith
  have pos_aux : ∀ d j : ℕ, L ≤ j+d → j < L → 0 < m j := by
    intro d
    induction d with
    | zero => intro j h hj; omega
    | succ d ih =>
      intro j h hj
      have hnext : 0 ≤ (1-p (j+1))*m (j+1) := by
        by_cases hh : j+1 < L
        · exact mul_nonneg (sub_nonneg.mpr (hp (j+1) hh).2) (le_of_lt (ih (j+1) (by omega) hh))
        · have he : j+1=L := by omega
          simpa only [he,hboundary L le_rfl,mul_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      have he := flux j hj
      by_contra hn
      have hnonpos : p j*m j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hp j hj).1) (le_of_not_gt hn)
      linarith
  intro j hj
  apply (eq_div_iff (ne_of_gt (pos_aux L j (by omega) hj))).mpr
  exact flux j hj
end PathWalkFlux
theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  exact PathWalkFlux.recover

