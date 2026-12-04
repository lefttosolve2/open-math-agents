import OMAStatements.S_mo_186445

namespace OMA.P_mo_186445

open OMA.S_mo_186445

theorem solution : ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (-(J i j + J j i)/2) * v j) →
    (∑ i, J i i) < 0 := by
  intro J hpos
  have hdiag : ∀ k : Fin 3, J k k < 0 := by
    intro k
    have hne : (Pi.single k (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := by
      intro h
      have hk := congr_fun h k
      simp at hk
    have h := hpos (Pi.single k 1) hne
    have hval : (∑ i : Fin 3, ∑ j : Fin 3,
        (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i * (-(J i j + J j i) / 2) * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) j) = -J k k := by
      simp [Pi.single_apply]
    linarith
  have hsum : ∑ i : Fin 3, J i i = J 0 0 + J 1 1 + J 2 2 := by
    rw [Fin.sum_univ_three]
  linarith [hdiag 0, hdiag 1, hdiag 2]

end OMA.P_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := OMA.P_mo_186445.solution
