import OMAStatements.S_mo_262877
import Mathlib

/-!
Write `S = (1/2) (T + T*)` and `D = T - S = (1/2) (T - T*)`. For `a` in the star-closed set, `D a`
is in `K` by hypothesis and `a D` is in `K` by taking the star of `(T - T*) a*`. The three
conditions for `S = T - D` follow by expanding and using that `K` is a two-sided ideal closed
under scalars; `S` is self-adjoint, so the last condition is trivial. The claim about `γ` is the
star of the relation `γ T γ = -T`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK Aset hA ε T hT
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hhalf : ∀ x : R, (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := by
    intro x
    rw [← add_smul]
    norm_num
  have hD : T - (1 / 2 : ℂ) • (T + star T) = (1 / 2 : ℂ) • (T - star T) := by
    rw [sub_eq_iff_eq_add, ← smul_add, sub_add_add_cancel, smul_add, hhalf]
  have hDa : ∀ a ∈ Aset, (T - (1 / 2 : ℂ) • (T + star T)) * a ∈ K := by
    intro a ha
    rw [hD, smul_mul_assoc]
    exact hsm _ _ (hT a ha).2.2
  have haD : ∀ a ∈ Aset, a * (T - (1 / 2 : ℂ) • (T + star T)) ∈ K := by
    intro a ha
    have h1 := hK _ (hT (star a) (hA a ha)).2.2
    rw [star_mul, star_star, star_sub, star_star] at h1
    rw [hD, mul_smul_comm]
    apply hsm
    have h2 := K.neg_mem h1
    rwa [← mul_neg, neg_sub] at h2
  have hstarS : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  refine ⟨?_, hDa, ?_⟩
  · intro a ha
    obtain ⟨k1, k2, -⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · have e : (1 / 2 : ℂ) • (T + star T) * a - ε a • (a * ((1 / 2 : ℂ) • (T + star T)))
          = (T * a - ε a • (a * T)) - ((T - (1 / 2 : ℂ) • (T + star T)) * a
            - ε a • (a * (T - (1 / 2 : ℂ) • (T + star T)))) := by
        rw [sub_mul, mul_sub, smul_sub]
        abel
      rw [e]
      exact K.sub_mem k1 (K.sub_mem (hDa a ha) (hsm _ _ (haD a ha)))
    · have hDa' := hDa a ha
      obtain ⟨D, hDdef⟩ : ∃ D : R, D = T - (1 / 2 : ℂ) • (T + star T) := ⟨_, rfl⟩
      rw [← hDdef] at hDa'
      have hS : (1 / 2 : ℂ) • (T + star T) = T - D := by
        rw [hDdef]
        abel
      rw [hS]
      have e : ((T - D) * (T - D) - 1) * a
          = (T * T - 1) * a - T * (D * a) - D * (T * a) + D * (D * a) := by
        noncomm_ring
      rw [e]
      have hDTa : D * (T * a) ∈ K := by
        have e2 : D * (T * a) = D * (T * a - ε a • (a * T)) + ε a • (D * a * T) := by
          rw [mul_sub, mul_smul_comm, mul_assoc]
          abel
        rw [e2]
        exact K.add_mem (K.mul_mem_left _ _ k1) (hsm _ _ (K.mul_mem_right _ _ hDa'))
      exact K.add_mem (K.sub_mem (K.sub_mem k2 (K.mul_mem_left _ _ hDa')) hDTa)
        (K.mul_mem_left _ _ hDa')
    · rw [hstarS, sub_self, zero_mul]
      exact K.zero_mem
  · intro γ _ hγs hγT
    have e1 : γ * star T * γ = -star T := by
      have h := congrArg star hγT
      rw [star_mul, star_mul, hγs, star_neg, ← mul_assoc] at h
      exact h
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγT, e1, ← neg_add, smul_neg]
