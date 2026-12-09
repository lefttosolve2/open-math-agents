import OMAStatements.S_mo_471139

open OMA.S_mo_471139

private lemma countExcedance_three_le_one : countExcedance 3 ≤ 1 := by
  dsimp only [countExcedance]
  have hsz : Nat.size 3 + 1 = 3 := by decide
  rw [hsz]
  have htarget : ((Finset.Ico 1 3).filter fun i => (3 : ℕ).testBit (i - 1)).image (fun i => 3 - i) =
      ({1, 2} : Finset ℕ) := by decide
  rw [htarget]
  refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ => ?_
  have hspec : ∀ σ : Equiv.Perm (Fin 3),
      (Finset.univ.filter fun z : Fin 3 => z < σ z).image (fun z => z.val + 1) = ({1, 2} : Finset ℕ) →
      σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by
    intro σ hσ
    have exc (z : Fin 3) (hz : z.val + 1 ∈ ({1,2} : Finset ℕ)) : z < σ z := by
      rw [← hσ, Finset.mem_image] at hz
      obtain ⟨w, hw, he⟩ := hz
      have : w = z := Fin.ext (by omega)
      subst w
      exact (Finset.mem_filter.mp hw).2
    have h0lt := exc 0 (by decide)
    have h1lt := exc 1 (by decide)
    have hs1 : σ 1 = 2 := by omega
    have hs0 : σ 0 = 1 := by
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      omega
    have hs2 : σ 2 = 0 := by
      have hne0 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      have hne1 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
      omega
    exact ⟨hs0, hs1, hs2⟩
  rw [Finset.mem_filter] at h₁ h₂
  have p₁ := hspec σ₁ h₁.2
  have p₂ := hspec σ₂ h₂.2
  ext x
  fin_cases x
  · exact congrArg Fin.val (p₁.1.trans p₂.1.symm)
  · exact congrArg Fin.val (p₁.2.1.trans p₂.2.1.symm)
  · exact congrArg Fin.val (p₁.2.2.trans p₂.2.2.symm)

private lemma countExcedance_two_pos : 0 < countExcedance 2 := by
  dsimp only [countExcedance]
  have hsz : Nat.size 2 + 1 = 3 := by decide
  rw [hsz]
  have htarget : ((Finset.Ico 1 3).filter fun i => (2 : ℕ).testBit (i - 1)).image (fun i => 3 - i) =
      ({1} : Finset ℕ) := by decide
  rw [htarget, Finset.card_pos]
  refine ⟨Equiv.swap (0 : Fin 3) 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    fin_cases z
    · simp
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
  · rintro rfl
    refine ⟨0, ?_, rfl⟩
    decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro hmain
  have h := hmain 0 1 1 1 0 (by decide) (by decide)
  norm_num [shifted, proposal, rowSum, coefficient, block, weight, Finset.sum_range_succ] at h
  have h3 : (countExcedance 3 : ℚ) ≤ 1 := by exact_mod_cast countExcedance_three_le_one
  have h2 : (1 : ℚ) ≤ countExcedance 2 := by exact_mod_cast countExcedance_two_pos
  have h1 : (0 : ℚ) ≤ countExcedance 1 := Nat.cast_nonneg _
  linarith
