import OMAStatements.S_mo_286922
open OMA.S_mo_286922
open MvPolynomial
namespace OMAAux_S_mo_286922
open MvPolynomial
theorem main_aux : ∀ n : ℕ, ∃ F : Fin 3 → Finset (MvPolynomial (Fin n) ℂ),
    (∀ i P, P ∈ F i → Irreducible P ∧ P.totalDegree ≤ 2) ∧
    (∀ P, ¬ (P ∈ F 0 ∧ P ∈ F 1 ∧ P ∈ F 2)) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ P ∈ F i, ∀ Q ∈ F j, ∃ R ∈ F k,
        ∀ x : Fin n → ℂ, eval x P = 0 → eval x Q = 0 → eval x R = 0) ∧
    ∃ x : Fin n → MvPolynomial (Fin n) ℂ,
      AlgebraicIndependent ℂ x ∧ ∀ i, ∃ j, x i ∈ F j  := by
  intro n
  let F : Fin 3 → Finset (MvPolynomial (Fin n) ℂ) :=
    fun i => if i = 0 then Finset.univ.image (fun m : Fin n => X m) else ∅
  have hF : ∀ i, i ≠ 0 → F i = ∅ := fun i hi => if_neg hi
  refine ⟨F, ?_, ?_, ?_, X, algebraicIndependent_X _ _, ?_⟩
  · intro i P hP
    by_cases hi : i = 0
    · simp only [F, if_pos hi, Finset.mem_image] at hP
      obtain ⟨m, _, rfl⟩ := hP
      exact ⟨(X_prime (R := ℂ) (i := m)).irreducible, by rw [totalDegree_X]; norm_num⟩
    · rw [hF i hi] at hP
      simp at hP
  · rintro P ⟨_, h1, _⟩
    rw [hF 1 (by decide)] at h1
    simp at h1
  · intro i j k hij hik hjk P hP Q hQ
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (by rw [hi, h])
      rw [hF j hj] at hQ
      simp at hQ
    · rw [hF i hi] at hP
      simp at hP
  · intro i
    exact ⟨0, by simp [F]⟩
end OMAAux_S_mo_286922

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by exact @OMAAux_S_mo_286922.main_aux
