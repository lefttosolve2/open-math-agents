import OMAStatements.S_mo_124111

open OMA.S_mo_124111


namespace OMA.S_mo_124111

lemma eq_quadratic_of_natDegree_le_two (q : Polynomial ℝ) (hq : q.natDegree ≤ 2) :
    q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · have hlt : q.natDegree < n + 1 + 1 + 1 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

lemma eval_identity_one {p : Polynomial ℝ} (hp : p.Monic) (h : p.natDegree = 1) :
    p.eval 1 - p.eval (-1) = 2 := by
  rw [Polynomial.Monic.eq_X_add_C hp h]
  norm_num

lemma eval_identity_two {p : Polynomial ℝ} (hp : p.Monic) (h : p.natDegree = 2) :
    p.eval 1 + p.eval (-1) - 2 * p.eval 0 = 2 := by
  have hM : p.IsMonicOfDegree 2 := ⟨h, hp⟩
  obtain ⟨a, b, hp_eq⟩ := Polynomial.isMonicOfDegree_two_iff.mp hM
  rw [hp_eq]
  simp
  ring

lemma eval_identity_three {p : Polynomial ℝ} (hp : p.Monic) (h : p.natDegree = 3) :
    -(2/3 : ℝ) * p.eval (-1) + (4/3 : ℝ) * p.eval (-(1/2 : ℝ)) -
        (4/3 : ℝ) * p.eval (1/2) + (2/3 : ℝ) * p.eval 1 = 1 := by
  have hM : p.IsMonicOfDegree 3 := ⟨h, hp⟩
  obtain ⟨q, hq, hqdeg⟩ := hM.exists_natDegree_lt (by norm_num : (3 : ℕ) ≠ 0)
  rw [hq]
  have hq2 : q.natDegree ≤ 2 := by omega
  rw [eq_quadratic_of_natDegree_le_two q hq2]
  simp
  ring

end OMA.S_mo_124111

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  rintro n hn p hp hdeg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · by_contra h
    push Not at h
    have h1 := h 1 (by norm_num [Set.mem_Icc])
    have hm1 := h (-1) (by norm_num [Set.mem_Icc])
    rw [abs_lt] at h1 hm1
    nlinarith [eval_identity_one hp hdeg, h1.1, h1.2, hm1.1, hm1.2]
  · by_contra h
    push Not at h
    have h1 := h 1 (by norm_num [Set.mem_Icc])
    have hm1 := h (-1) (by norm_num [Set.mem_Icc])
    have h0 := h 0 (by norm_num [Set.mem_Icc])
    rw [abs_lt] at h1 hm1 h0
    nlinarith [eval_identity_two hp hdeg, h1.1, h1.2, hm1.1, hm1.2, h0.1, h0.2]
  · by_contra h
    push Not at h
    have h1 := h 1 (by norm_num [Set.mem_Icc])
    have hm1 := h (-1) (by norm_num [Set.mem_Icc])
    have hhalf := h (1/2) (by norm_num [Set.mem_Icc])
    have hmmhalf := h (-(1/2)) (by norm_num [Set.mem_Icc])
    rw [abs_lt] at h1 hm1 hhalf hmmhalf
    nlinarith [eval_identity_three hp hdeg, h1.1, h1.2, hm1.1, hm1.2,
      hhalf.1, hhalf.2, hmmhalf.1, hmmhalf.2]
