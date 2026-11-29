import OMAStatements.S_mo_228811

open Equiv OMA.S_mo_228811

private lemma coeffCount {n m : ℕ} (π : Fin (m + 1) → Perm (Fin n))
    (c : Fin (m + 1) → ℕ) :
    (cycleIndex π).coeff (Finsupp.equivFunOnFinite.symm c) =
      ((Finset.univ : Finset (Perm (Fin n))).filter
        (fun σ => ∀ i, cycles (σ * π i) = c i)).card := by
  classical
  simp only [cycleIndex, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Equiv.apply_eq_iff_eq]
  calc
    _ = ∑ σ : Perm (Fin n), if ∀ i, cycles (σ * π i) = c i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [funext_iff]
    _ = _ := by
      simpa only [Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun σ => ∀ i, cycles (σ * π i) = c i) Finset.univ)

theorem OMA.solution : type_of% @OMA.S_mo_228811.main := by
  classical
  constructor
  · intro n m π c
    rw [coeffCount]
    refine Finset.card_bij (fun σ _ i => σ * π i) ?_ ?_ ?_
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2, ?_⟩
      intro i
      group
    · intro σ _ τ _ h
      exact mul_right_cancel (congrFun h 0)
    · intro ρ hρ
      obtain ⟨_, hcy, hoff⟩ := Finset.mem_filter.mp hρ
      have hcalc (i : Fin (m + 1)) : (ρ 0 * (π 0)⁻¹) * π i = ρ i := by
        calc
          _ = ρ 0 * ((π 0)⁻¹ * π i) := mul_assoc ..
          _ = ρ 0 * ((ρ 0)⁻¹ * ρ i) := by rw [hoff]
          _ = ρ i := by group
      exact ⟨ρ 0 * (π 0)⁻¹, by simp [hcalc, hcy], funext hcalc⟩
  · intro n π a b
    rw [coeffCount]
    refine Finset.card_bij (fun σ _ => σ * π 0) ?_ ?_ ?_
    · intro σ hσ
      have hc := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc 0, by simpa using hc 1⟩
    · intro σ _ τ _ h
      exact mul_right_cancel h
    · intro σ hσ
      obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hσ
      refine ⟨σ * (π 0)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      intro i
      fin_cases i
      · simpa using ha
      · exact hb
