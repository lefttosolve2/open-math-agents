import OMAReductions.R_mo_478499_R1

open OMA.S_mo_478499

namespace M478

noncomputable def reg (G : Type) [Group G] (n : ℕ) (e : G ≃ Fin n) :
    Representation ℂ G (Fin n → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun i => e (g⁻¹ * e.symm i))
  map_one' := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show f (e ((1 : G)⁻¹ * e.symm i)) = f i
    rw [inv_one, one_mul, Equiv.apply_symm_apply]
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show f (e ((g * h)⁻¹ * e.symm i)) = f (e (h⁻¹ * e.symm (e (g⁻¹ * e.symm i))))
    rw [Equiv.symm_apply_apply, mul_inv_rev, mul_assoc]

lemma char_sum (G : Type) [Group G] (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)) (g : G) :
    ρ.character g = ∑ i, ρ g (Pi.single i 1) i := by
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]

end M478

theorem OMA.solution : OMA.R_mo_478499_R1.H1 := by
  classical
  intro G _ _ p hp h
  have : Fact p.Prime := ⟨hp⟩
  rcases h with h | h
  · set n := Fintype.card G with hn
    set e : G ≃ Fin n := Fintype.equivFin G with he
    refine ⟨n, M478.reg G n e, fun y => ?_⟩
    rw [M478.char_sum]
    have hval : ∀ i, M478.reg G n e y (Pi.single i 1) i = if y = 1 then (1 : ℂ) else 0 := by
      intro i
      show (Pi.single i (1 : ℂ) : Fin n → ℂ) (e (y⁻¹ * e.symm i)) = _
      rw [Pi.single_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro hh
        have := congrArg e.symm hh
        rw [Equiv.symm_apply_apply] at this
        have h2 : y⁻¹ = 1 := mul_right_cancel (this.trans (one_mul _).symm)
        exact inv_eq_one.mp h2
      · rintro rfl
        simp
    simp only [hval]
    unfold centralizerCount
    by_cases hy : y = 1
    · subst hy
      rw [orderOf_one, if_neg hp.not_dvd_one]
      simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : Nat.card {x : G // Commute x 1 ∧ ∃ k : ℕ, orderOf x = p ^ k} = Nat.card G := by
        refine Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => ⟨Commute.one_right x, ?_⟩))
        exact IsPGroup.iff_orderOf.mp h x
      rw [this, Nat.card_eq_fintype_card]
    · have hd : p ∣ orderOf y := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp h y
        rw [hk]
        refine dvd_pow_self p ?_
        intro h0
        rw [h0, pow_zero, orderOf_eq_one_iff] at hk
        exact hy hk
      rw [if_pos hd]
      simp [hy]
  · refine ⟨1, 1, fun y => ?_⟩
    rw [M478.char_sum]
    unfold centralizerCount
    have hy : ¬ p ∣ orderOf y := fun hd => h (hd.trans orderOf_dvd_card)
    rw [if_neg hy]
    have : Nat.card {x : G // Commute x y ∧ ∃ k : ℕ, orderOf x = p ^ k} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      have key : ∀ x : G, (∃ k : ℕ, orderOf x = p ^ k) → x = 1 := by
        rintro x ⟨k, hk⟩
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, pow_zero, orderOf_eq_one_iff] at hk
          exact hk
        · exact absurd ((dvd_pow_self p h0.ne').trans (hk ▸ orderOf_dvd_card)) h
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, Commute.one_left y, 0, by simp⟩⟩⟩
      rw [key a.1 a.2.2, key b.1 b.2.2]
    rw [this]
    simp
