import OMAStatements.S_mo_293742

open OMA.S_mo_293742

private lemma rho_three : rho 3 = 1 := by
  have h : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [rho, h]

theorem OMA.solution : type_of% @OMA.S_mo_293742.main := by
  intro h
  refine h 3 1 (by omega) ⟨fun _ => ?_, ?_, ?_⟩
  · refine ⟨fun p => ![0, -(p.1 2), p.1 1], ?_⟩
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact (continuous_apply (2 : Fin 3)).comp continuous_subtype_val |>.neg
    · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
  · intro p i
    change form 1 p.1 ![0, -(p.1 2), p.1 1] = 0
    simp [form, Fin.sum_univ_three]
    ring
  · intro p
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hrho : rho 3 = 1 := rho_three
    have hne : (![(0 : ℝ), -(p.1 2), p.1 1] : Fin 3 → ℝ) ≠ 0 := by
      intro hz
      have h1 : p.1 1 = 0 := congrFun hz 2
      have h2 : -(p.1 2) = 0 := congrFun hz 1
      have hp : form 1 p.1 p.1 = 1 := p.2
      simp [form, Fin.sum_univ_three] at hp
      nlinarith [sq_nonneg (p.1 0)]
    have hci : c i • (![(0 : ℝ), -(p.1 2), p.1 1] : Fin 3 → ℝ) = 0 := by
      have hsum := hc
      rw [Finset.sum_eq_single i] at hsum
      · exact hsum
      · intro j _ hji
        exfalso
        exact hji (Fin.ext (by omega))
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact (smul_eq_zero.mp hci).resolve_right hne
