import OMAStatements.S_mo_332062

namespace OMA.P_mo_332062

open OMA.S_mo_332062

private noncomputable def delta0 : lp (fun _ : ℕ => ℝ) 1 :=
  lp.single (1 : ENNReal) (0 : ℕ) (1 : ℝ)

private lemma delta0_apply (i : ℕ) : delta0 i = if i = 0 then 1 else 0 := by
  unfold delta0
  by_cases hi : i = 0
  · subst hi; simp [lp.single_apply]
  · simp [lp.single_apply, hi]

private lemma norm_delta0 : ‖delta0‖ = 1 := by
  unfold delta0
  rw [lp.norm_single (by norm_num)]
  norm_num

private lemma cutoff_delta0 : cutoff delta0 (1 / 2) = 1 := by
  unfold cutoff
  apply le_antisymm
  · apply Nat.sInf_le
    simp only [Set.mem_ofPred_eq]
    have h0 : ∀ j : ℕ, delta0 (1 + j) = 0 := fun j => by
      simp [delta0_apply]
    simp only [h0, tsum_zero]
    norm_num
  · apply le_csInf
    · refine ⟨1, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h0 : ∀ j : ℕ, delta0 (1 + j) = 0 := fun j => by simp [delta0_apply]
      simp only [h0, tsum_zero]
      norm_num
    · intro k hk
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Set.mem_ofPred_eq, zero_add] at hk
      have hsum : (∑' j : ℕ, delta0 j) = 1 := by
        rw [tsum_eq_single 0]
        · simp [delta0_apply]
        · intro i hi; simp [delta0_apply, hi]
      linarith

private lemma phi_delta0 : phi delta0 (1 / 2) = 0 := by
  unfold phi
  rw [cutoff_delta0]
  simp

private lemma kFunctional_delta0_le (t : ℝ) (ht : 0 ≤ t) : kFunctional delta0 t ≤ t := by
  unfold kFunctional
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨a, b, _, rfl⟩
    positivity
  · refine ⟨0, lp.single (2 : ENNReal) (0 : ℕ) (1 : ℝ), ?_, ?_⟩
    · intro i
      simp only [lp.coeFn_zero, Pi.zero_apply, zero_add, delta0_apply]
      by_cases hi : i = 0
      · subst hi; simp [lp.single_apply]
      · simp [lp.single_apply, hi]
    · rw [norm_zero, zero_add, lp.norm_single (by norm_num)]
      norm_num

private lemma psi_delta0_ge : (1 / 2 : ℝ) ≤ psi delta0 (1 / 2) := by
  unfold psi
  apply le_csInf
  · refine ⟨1, zero_le_one, ?_⟩
    unfold kFunctional
    apply le_csInf
    · refine ⟨1, delta0, 0, fun i => by simp, by simp [norm_delta0]⟩
    · rintro v ⟨a, b, hab, rfl⟩
      have ha : |a 0| ≤ ‖a‖ := lp.norm_apply_le_norm (by norm_num) a 0
      have hb : |b 0| ≤ ‖b‖ := lp.norm_apply_le_norm (by norm_num) b 0
      have h0 : a 0 + b 0 = 1 := by simpa [delta0_apply] using hab 0
      have htri : (1 : ℝ) ≤ |a 0| + |b 0| := by
        calc (1 : ℝ) = |a 0 + b 0| := by rw [h0]; norm_num
          _ ≤ |a 0| + |b 0| := abs_add_le _ _
      linarith
  · intro t ⟨ht0, hkt⟩
    have hle := kFunctional_delta0_le t ht0
    linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, _, hC⟩
  have hnonneg : ∀ i, 0 ≤ delta0 i := fun i => by
    simp only [delta0_apply]
    split_ifs <;> norm_num
  have hanti : Antitone delta0 := by
    intro i j hij
    simp only [delta0_apply]
    split_ifs with hj hi
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hbound := hC delta0 (1 / 2) hnonneg hanti norm_delta0 (by norm_num) (by norm_num)
  rw [phi_delta0, mul_zero] at hbound
  linarith [psi_delta0_ge]

end OMA.P_mo_332062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) :=
  OMA.P_mo_332062.disproof
