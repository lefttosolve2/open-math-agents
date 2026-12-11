import OMAStatements.S_arxiv_2608_08902

open scoped BigOperators
open OMA.S_arxiv_2608_08902

private lemma characterInversion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hω : ∀ a, ¬ IsUnit a → ω a = 0) (b : ZMod N) :
    ω b = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b := by
  classical
  have hχ (χ : DirichletCharacter ℂ N) (a : ZMod N) (ha : IsUnit a) :
      χ⁻¹ a = χ a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  have hortho (a : ZMod N) :
      (∑ χ : DirichletCharacter ℂ N, ω a * (χ⁻¹ a * χ b)) =
        if a = b then ω b * (N.totient : ℂ) else 0 := by
    by_cases ha : IsUnit a
    · simp [← Finset.mul_sum, hχ _ _ ha, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
      split_ifs with hab
      · rw [hab]
      · simp
    · by_cases hab : a = b
      · subst a
        simp [hω b ha]
      · simp [hω a ha, hab]
  simp_rw [coefficient, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [hortho]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hn : (N.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  classical
  constructor
  · intro hs
    have expandTerm (m : ℕ) :
        term c s ω m = ∑ χ : DirichletCharacter ℂ N,
          ((N.totient : ℂ)⁻¹ * coefficient ω χ) * term c s χ m := by
      unfold term
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [characterInversion ω hω (d : ZMod N)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    have hsum (χ : DirichletCharacter ℂ N) :
        Summable (fun m ↦ ((N.totient : ℂ)⁻¹ * coefficient ω χ) * term c s χ m) :=
      (hs χ).mul_left _
    refine ⟨?_, ?_⟩
    · exact (summable_sum (s := Finset.univ) (fun χ _ ↦ hsum χ)).congr
        (fun m ↦ (expandTerm m).symm)
    simp_rw [expandTerm]
    rw [Summable.tsum_finsetSum (fun χ _ ↦ hsum χ), Finset.mul_sum]
    simp_rw [tsum_mul_left, mul_assoc]
  · intro χ hparity
    have hneg (a : ZMod N) : ω (-a) * χ⁻¹ (-a) = -(ω a * χ⁻¹ a) := by
      rw [← neg_one_mul a, map_mul]
      rcases hparity with ⟨hωe, hχo⟩ | ⟨hωo, hχe⟩
      · rw [neg_one_mul, hωe a, MulChar.inv_apply_eq_inv', hχo]
        ring_nf
      · rw [neg_one_mul, hωo a, MulChar.inv_apply_eq_inv', hχe, inv_one, one_mul, neg_mul]
    have hsum := Fintype.sum_equiv (Equiv.neg (ZMod N))
      (fun a ↦ ω (-a) * χ⁻¹ (-a)) (fun a ↦ ω a * χ⁻¹ a) (fun _ ↦ rfl)
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    unfold coefficient
    linear_combination (-1 / 2 : ℂ) * hsum
