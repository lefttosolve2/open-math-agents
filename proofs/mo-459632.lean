import OMAStatements.S_mo_459632
import Mathlib

open OMA.S_mo_459632 MvPolynomial

lemma OMA.aff (f : MvPolynomial (Fin 3) ℚ) (hf : f.totalDegree ≤ 1) (P : Fin 3 → ℚ) :
    eval P f = eval ![0, 0, 0] f + P 0 * (eval ![1, 0, 0] f - eval ![0, 0, 0] f) +
      P 1 * (eval ![0, 1, 0] f - eval ![0, 0, 0] f) +
      P 2 * (eval ![0, 0, 1] f - eval ![0, 0, 0] f) := by
  have key : ∀ Q : Fin 3 → ℚ, eval Q f =
      ∑ d ∈ f.support, f.coeff d * (Q 0 ^ d 0 * Q 1 ^ d 1 * Q 2 ^ d 2) := by
    intro Q
    rw [eval_eq']
    simp [Fin.prod_univ_three]
  rw [key P, key ![0, 0, 0], key ![1, 0, 0], key ![0, 1, 0], key ![0, 0, 1]]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg := (le_totalDegree hd).trans hf
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hdeg
  have hcases : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    simp [h0, h1, h2] <;> ring

lemma OMA.symEval (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric) (σ : Equiv.Perm (Fin 3))
    (P : Fin 3 → ℚ) : eval (P ∘ σ) f = eval P f := by
  conv_rhs => rw [← hf σ]
  rw [eval_rename]

lemma OMA.key (f g : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric) (hdeg : f.totalDegree = 1)
    (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) : False := by
  have h1 : eval ![0, 1, 0] f = eval ![1, 0, 0] f := by
    have h := OMA.symEval f hf (Equiv.swap 0 1) ![1, 0, 0]
    rwa [show (![1, 0, 0] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) : Fin 3 → ℚ) = ![0, 1, 0] by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]] at h
  have h2 : eval ![0, 0, 1] f = eval ![1, 0, 0] f := by
    have h := OMA.symEval f hf (Equiv.swap 0 2) ![1, 0, 0]
    rwa [show (![1, 0, 0] ∘ ⇑(Equiv.swap (0 : Fin 3) 2) : Fin 3 → ℚ) = ![0, 0, 1] by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]] at h
  have hform : ∀ x y z : ℚ, eval ![x, y, z] f = eval ![0, 0, 0] f +
      (eval ![1, 0, 0] f - eval ![0, 0, 0] f) * (x + y + z) := by
    intro x y z
    rw [OMA.aff f hdeg.le ![x, y, z], h1, h2]
    simp
    ring
  have hprod : ∀ x y z : ℚ, eval ![x, y, z] f * eval ![x, y, z] g = x ^ 3 + y ^ 3 + z ^ 3 := by
    intro x y z
    have h := congrArg (eval ![x, y, z]) hfg
    simpa using h
  have ha0 : eval ![1, 0, 0] f - eval ![0, 0, 0] f ≠ 0 := by
    intro h0
    have hfc : f = C (eval ![0, 0, 0] f) := by
      apply MvPolynomial.funext
      intro P
      have hP : P = ![P 0, P 1, P 2] := by
        funext i; fin_cases i <;> simp
      rw [hP, hform, h0]
      simp
    rw [hfc, totalDegree_C] at hdeg
    exact absurd hdeg (by norm_num)
  generalize eval ![1, 0, 0] f - eval ![0, 0, 0] f = a at hform ha0
  generalize eval ![0, 0, 0] f = b at hform
  have hb0 : b = 0 := by
    have h3 := hprod (-b / a) 0 0
    rw [hform] at h3
    have h4 : b + a * (-b / a + 0 + 0) = 0 := by
      field_simp
      ring
    rw [h4, zero_mul] at h3
    have h5 : (-b / a) ^ 3 = 0 := by linear_combination -h3
    have h6 : -b / a = 0 := (pow_eq_zero_iff (by norm_num)).mp h5
    rcases div_eq_zero_iff.mp h6 with h | h
    · exact neg_eq_zero.mp h
    · exact absurd h ha0
  have h7 := hprod 2 (-1) (-1)
  rw [hform, hb0] at h7
  norm_num at h7

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg hfg
  have hp : s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
    simp only [s3, s21, s111]
    ring
  rw [hp] at hfg
  by_contra hcon
  have hf0 : f.totalDegree ≠ 0 := fun h => hcon (Or.inl h)
  have hg0 : g.totalDegree ≠ 0 := fun h => hcon (Or.inr h)
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hf0 totalDegree_zero
  have hgne : g ≠ 0 := by
    rintro rfl
    exact hg0 totalDegree_zero
  have hdeg := totalDegree_mul_of_isDomain hfne hgne
  rw [hfg] at hdeg
  have hle : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;> simp
  have hcase : f.totalDegree = 1 ∨ g.totalDegree = 1 := by omega
  rcases hcase with h | h
  · exact OMA.key f g hf h hfg
  · exact OMA.key g f hg h (by rw [mul_comm]; exact hfg)
