import OMAStatements.S_arxiv_1904_00702

namespace OMA.P_arxiv_1904_00702

open OMA.S_arxiv_1904_00702 Polynomial

theorem solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  suffices h : ∀ t : ℕ, ∀ (F : ℂ[X]) (z : ℂ), F ≠ 0 → F.support.card = t → z ≠ 0 → F.IsRoot z →
      F.rootMultiplicity z ≤ t - 1 by
    intro F z hF hz hroot
    exact h F.support.card F z hF rfl hz hroot
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro F z hF hcard hz hroot
    by_cases ht1 : t ≤ 1
    · have hne : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
      have ht_pos : 0 < t := by rw [← hcard]; exact Finset.card_pos.mpr hne
      have ht_eq1 : t = 1 := by omega
      rw [ht_eq1] at hcard
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
      have hk_mem : k ∈ F.support := by rw [hk]; exact Finset.mem_singleton_self k
      have hFk : F = C (F.coeff k) * X ^ k := by
        conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
        rw [hk, Finset.sum_singleton]
      have hcoeff_ne : F.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
      have heval : F.eval z = F.coeff k * z ^ k := by
        conv_lhs => rw [hFk]
        rw [eval_mul, eval_C, eval_pow, eval_X]
      rw [IsRoot, heval] at hroot
      exact absurd hroot (mul_ne_zero hcoeff_ne (pow_ne_zero k hz))
    · let d : ℕ := F.natTrailingDegree
      let G : ℂ[X] := ∑ k ∈ F.support, C (F.coeff k) * X ^ (k - d)
      have hXG : X ^ d * G = F := by
        rw [Finset.mul_sum]
        conv_rhs => rw [F.as_sum_support_C_mul_X_pow]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hdk : d ≤ k := Polynomial.natTrailingDegree_le_of_ne_zero
          (Polynomial.mem_support_iff.mp hk)
        calc X ^ d * (C (F.coeff k) * X ^ (k - d))
            = C (F.coeff k) * (X ^ d * X ^ (k - d)) := by ring
          _ = C (F.coeff k) * X ^ (d + (k - d)) := by rw [pow_add]
          _ = C (F.coeff k) * X ^ k := by rw [Nat.add_sub_of_le hdk]
      have hG_ne : G ≠ 0 := fun h0 => hF (by rw [← hXG, h0, mul_zero])
      have hG_coeff : ∀ m : ℕ, G.coeff m = F.coeff (m + d) := by
        intro m
        have h1 := congrArg (fun p : ℂ[X] => p.coeff (m + d)) hXG
        rw [Polynomial.coeff_X_pow_mul'] at h1
        have hdm : d ≤ m + d := Nat.le_add_left d m
        simpa [hdm, Nat.add_sub_cancel] using h1
      have h0_mem : 0 ∈ G.support := by
        rw [Polynomial.mem_support_iff, hG_coeff 0, zero_add]
        exact Polynomial.coeff_natTrailingDegree_eq_zero.not.mpr hF
      have hG_card : G.support.card ≤ t := by
        rw [← hcard]
        have hsub : G.support.image (· + d) ⊆ F.support := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rw [Polynomial.mem_support_iff] at hm ⊢
          rwa [← hG_coeff m]
        calc G.support.card = (G.support.image (· + d)).card :=
              (Finset.card_image_of_injective _ (add_left_injective d)).symm
          _ ≤ F.support.card := Finset.card_le_card hsub
      have hmult_eq : F.rootMultiplicity z = G.rootMultiplicity z := by
        rw [← hXG, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) hG_ne)]
        have hX0 : (X ^ d : ℂ[X]).rootMultiplicity z = 0 := by
          apply Polynomial.rootMultiplicity_eq_zero
          simp [IsRoot, pow_ne_zero d hz]
        rw [hX0, zero_add]
      rw [hmult_eq]
      by_cases hm1 : G.rootMultiplicity z ≤ 1
      · omega
      · have hG'_ne : G.derivative ≠ 0 := by
          intro h0
          have hdeg0 : G.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
          have hGc : G = C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hGz : G.IsRoot z := by
            have := hroot
            rw [← hXG, IsRoot, eval_mul, eval_pow, eval_X] at this
            exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero d hz)
          rw [hGc, IsRoot, eval_C] at hGz
          exact (Polynomial.mem_support_iff.mp h0_mem) hGz
        have hG'_card : G.derivative.support.card ≤ t - 1 := by
          have hsub : G.derivative.support.image (· + 1) ⊆ G.support.erase 0 := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
            rw [Finset.mem_erase]
            refine ⟨Nat.succ_ne_zero m, ?_⟩
            rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hm
            rw [Polynomial.mem_support_iff]
            intro hc0
            rw [hc0, zero_mul] at hm
            exact hm rfl
          have h1 : G.derivative.support.card ≤ (G.support.erase 0).card := by
            calc G.derivative.support.card
                = (G.derivative.support.image (· + 1)).card :=
                  (Finset.card_image_of_injective _ (add_left_injective 1)).symm
              _ ≤ (G.support.erase 0).card := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem h0_mem] at h1
          omega
        have hder_mult : G.rootMultiplicity z - 1 ≤ G.derivative.rootMultiplicity z :=
          Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero G z hG'_ne
        have hG'_root : G.derivative.IsRoot z := by
          rw [← Polynomial.rootMultiplicity_pos hG'_ne]
          omega
        have hih := ih G.derivative.support.card (by omega) G.derivative z hG'_ne rfl hz hG'_root
        omega

end OMA.P_arxiv_1904_00702

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main :=
  OMA.P_arxiv_1904_00702.solution
