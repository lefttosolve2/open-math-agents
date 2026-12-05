import OMAStatements.S_mo_106206

-- Problem: Singular fibers of an elliptic fibered K3 surface.
-- Upstream: formal-conjectures statements/mo-106206.lean:0 (declaration OMA.S_mo_106206.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_106206

lemma no_minus_two (k : ℕ) (hk : 0 < k) (f c : ℤ × ℤ) (hf : f ≠ 0)
    (hiso : intersection k f f = 0) (h1 : intersection k f c = 0)
    (h2 : intersection k c c = -2) : False := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨c1, c2⟩ := c
  simp only [intersection] at hiso h1 h2
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have e1 : f1 * f2 + f2 * f1 = 0 := by
    rcases mul_eq_zero.mp hiso with h | h
    · exact absurd h hk'
    · exact h
  have e2 : f1 * c2 + f2 * c1 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hk'
    · exact h
  have e3 : f1 * f2 = 0 := by linarith
  rcases mul_eq_zero.mp e3 with h | h
  · subst h
    have hf2 : f2 ≠ 0 := by
      intro h'; subst h'; exact hf rfl
    have : f2 * c1 = 0 := by linarith
    have hc1 : c1 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hf2
      · exact h
    subst hc1
    simp at h2
  · subst h
    have hf1 : f1 ≠ 0 := by
      intro h'; subst h'; exact hf rfl
    have : f1 * c2 = 0 := by linarith
    have hc2 : c2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hf1
      · exact h
    subst hc2
    simp at h2

theorem OMA.solution : type_of% @OMA.S_mo_106206.main := by
  intro k hk B _ S
  have part1 : ∀ b, S.kind b = .I 0 ∨ S.kind b = .II := by
    intro b
    by_contra h
    push_neg at h
    obtain ⟨c, h1, h2⟩ := S.component b h.1 h.2
    exact no_minus_two k hk S.fiber c S.nonzero S.isotropic h1 h2
  refine ⟨part1, ?_⟩
  have htot := S.euler_total
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => S.kind b = .I 0)] at htot
  have hA : ∑ b ∈ Finset.univ.filter (fun b => S.kind b = .I 0), (S.kind b).euler
      = ∑ b ∈ Finset.univ.filter (fun b => S.kind b = .I 0), 1 := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
    rfl
  have hfil : Finset.univ.filter (fun b => ¬ S.kind b = .I 0)
      = Finset.univ.filter (fun b => S.kind b = .II) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases part1 b with h' | h'
      · exact absurd h' h
      · exact h'
    · intro h h'
      rw [h] at h'
      exact Kodaira.noConfusion h'
  have hB : ∑ b ∈ Finset.univ.filter (fun b => ¬ S.kind b = .I 0), (S.kind b).euler
      = ∑ b ∈ Finset.univ.filter (fun b => S.kind b = .II), 2 := by
    rw [hfil]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
    rfl
  rw [hA, hB] at htot
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at htot
  omega
