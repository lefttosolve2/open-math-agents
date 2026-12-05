import OMAStatements.S_arxiv_2508_18895

namespace OMA.X_arxiv_2508_18895
open OMA.S_arxiv_2508_18895

lemma weight_iff (p q r s a b : ℤ) (hp : 0 < p) (hq : 0 < q) :
    conformalWeight p q a b = conformalWeight p q r s ↔
      (q*a-p*b)^2 = (q*r-p*s)^2 := by
  unfold conformalWeight
  have h : (4 * (p : ℚ) * (q : ℚ)) ≠ 0 := by positivity
  rw [div_left_inj' h, sub_left_inj]
  norm_cast

end OMA.X_arxiv_2508_18895

open OMA.S_arxiv_2508_18895 OMA.X_arxiv_2508_18895 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hc r s _ _
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨u,v,hu⟩ : ∃ u v : ℤ, q*u - p*v = |q*r-p*s| := by
    rcases le_or_gt 0 (q*r-p*s) with h|h
    · exact ⟨r,s,(abs_of_nonneg h).symm⟩
    · refine ⟨-r,-s,?_⟩
      rw [abs_of_neg h]; ring
  let t := (v-1)/q
  let a := u - p*t
  let b := v - q*t
  have hbEq : b = (v-1)%q + 1 := by
    have hh := Int.emod_add_mul_ediv (v-1) q
    dsimp [b,t]; omega
  have hb : 1 ≤ b ∧ b ≤ q := by
    rw [hbEq]
    have := Int.emod_nonneg (v-1) hq0.ne'
    have := Int.emod_lt_of_pos (v-1) hq0
    omega
  have hd : q*a - p*b = |q*r-p*s| := by
    calc _ = q*u - p*v := by dsimp [a,b]; ring
         _ = _ := hu
  have hd0 := abs_nonneg (q*r-p*s)
  have ha : 1 ≤ a := by
    by_contra! hh
    have hqa := mul_nonpos_of_nonneg_of_nonpos hq0.le (show a ≤ 0 by omega)
    have hpb := mul_pos hp0 (show 0 < b by omega)
    omega
  refine ⟨(a,b), ⟨ha,hb.1,hb.2,by dsimp; omega,(weight_iff _ _ _ _ _ _ hp0 hq0).2 ?_⟩, ?_⟩
  · rw [hd, sq_abs]
  · rintro ⟨a',b'⟩ ⟨_, hb1, hb2, hs, he⟩
    dsimp at hb1 hb2 hs he
    have he' := (weight_iff _ _ _ _ _ _ hp0 hq0).1 he
    have hsq : (q*a'-p*b')^2 = (q*a-p*b)^2 := by rw [hd, sq_abs]; exact he'
    have hval := (sq_eq_sq₀ (by omega : 0 ≤ q*a'-p*b') (by omega : 0 ≤ q*a-p*b)).1 hsq
    have heq : q*(a'-a) = p*(b'-b) := by linarith
    have hdiv := hc.symm.dvd_of_dvd_mul_left (show q ∣ p*(b'-b) from ⟨a'-a, heq.symm⟩)
    obtain ⟨m, hm⟩ := hdiv
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with h|h|h
      · have hh := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hq0.le
        simp at hh; omega
      · exact h
      · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hq0.le
        simp at hh; omega
    rw [hm0, mul_zero] at hm
    have hba : b' = b := by omega
    rw [hba, sub_self, mul_zero, mul_eq_zero] at heq
    exact Prod.ext (by rcases heq with h|h <;> omega) hba
