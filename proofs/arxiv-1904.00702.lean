import OMAStatements.S_arxiv_1904_00702

open OMA.S_arxiv_1904_00702
open Polynomial

private lemma hajos_aux (n : ℕ) : ∀ (F : ℂ[X]) (z : ℂ),
    F ≠ 0 → z ≠ 0 → F.support.card ≤ n → F.rootMultiplicity z ≤ F.support.card - 1 := by
  induction n with
  | zero =>
    intro F z hF _ hcard
    exfalso
    have hne : F.support.Nonempty := Polynomial.support_nonempty.2 hF
    have hpos : 0 < F.support.card := Finset.card_pos.2 hne
    omega
  | succ n ih =>
    intro F z hF hz hcard
    by_cases hroot : F.IsRoot z
    · set m := F.natTrailingDegree
      have hdiv : X ^ m ∣ F := Polynomial.X_pow_dvd_iff.2 fun d hd =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
      obtain ⟨G, hFG⟩ := hdiv
      have hG_ne : G ≠ 0 := fun h0 => hF (by rw [hFG, h0, mul_zero])
      have hG0 : G.coeff 0 ≠ 0 := by
        have h1 : F.coeff m = G.coeff 0 := by
          rw [hFG, Polynomial.coeff_X_pow_mul']
          simp
        rw [← h1]
        exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hF
      have hcard_G : G.support.card = F.support.card := by
        have hsup : F.support = G.support.map ⟨(· + m), add_left_injective m⟩ := by
          refine Finset.ext fun d => ?_
          rw [Polynomial.mem_support_iff, Finset.mem_map]
          constructor
          · intro hd
            have hge : m ≤ d := Polynomial.natTrailingDegree_le_of_ne_zero hd
            refine ⟨d - m, ?_, by simp [Nat.sub_add_cancel hge]⟩
            rw [Polynomial.mem_support_iff]
            rw [hFG, Polynomial.coeff_X_pow_mul'] at hd
            simpa [hge] using hd
          · rintro ⟨k, hk, hkm⟩
            have hkd : k + m = d := hkm
            rw [← hkd, hFG, Polynomial.coeff_X_pow_mul']
            rw [Polynomial.mem_support_iff] at hk
            simpa [add_comm] using hk
        rw [hsup, Finset.card_map]
      have hmult_eq : F.rootMultiplicity z = G.rootMultiplicity z := by
        rw [hFG, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m X_ne_zero) hG_ne)]
        have hXm : (X ^ m : ℂ[X]).rootMultiplicity z = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, pow_ne_zero m hz])
        rw [hXm, zero_add]
      have hGroot : G.IsRoot z := by
        rw [Polynomial.IsRoot, hFG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hroot
        exact (mul_eq_zero.1 hroot).resolve_left (pow_ne_zero m hz)
      have hcard_G_ge2 : 2 ≤ G.support.card := by
        have h0mem : 0 ∈ G.support := Polynomial.mem_support_iff.2 hG0
        by_contra hlt
        have hcard1 : G.support.card = 1 := by
          have hpos : 0 < G.support.card := Finset.card_pos.2 ⟨0, h0mem⟩
          omega
        have hsup_eq : G.support = {0} := Finset.eq_singleton_iff_unique_mem.2
          ⟨h0mem, fun d hd => by
            have := Finset.card_eq_one.1 hcard1
            rcases this with ⟨a, ha⟩
            rw [ha, Finset.mem_singleton] at h0mem hd
            omega⟩
        have hG_C : G = C (G.coeff 0) := by
          ext d
          by_cases hd : d = 0
          · subst hd; simp
          · have hnot : d ∉ G.support := by rw [hsup_eq, Finset.mem_singleton]; exact hd
            rw [Polynomial.notMem_support_iff.1 hnot, Polynomial.coeff_C_ne_zero hd]
        rw [Polynomial.IsRoot, hG_C, Polynomial.eval_C] at hGroot
        exact hG0 hGroot
      by_cases hmult1 : G.rootMultiplicity z ≤ 1
      · rw [hmult_eq, ← hcard_G]; omega
      · push_neg at hmult1
        have hder_ne : derivative G ≠ 0 := by
          intro hd0
          have hG_C : G = C (G.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hd0
          rw [Polynomial.IsRoot, hG_C, Polynomial.eval_C] at hGroot
          exact hG0 hGroot
        have hder_card : (derivative G).support.card ≤ G.support.card - 1 := by
          have hsub : (derivative G).support.map ⟨(· + 1), add_left_injective 1⟩ ⊆ G.support.erase 0 := by
            intro d hd
            rcases Finset.mem_map.1 hd with ⟨k, hk, rfl⟩
            simp only [Function.Embedding.coeFn_mk, Finset.mem_erase, ne_eq, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, not_false_eq_true, true_and, Polynomial.mem_support_iff]
            rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
            intro h0
            rw [h0, zero_mul] at hk
            exact hk rfl
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_erase_of_mem (Polynomial.mem_support_iff.2 hG0)] at hle
          exact hle
        have hmult_der : G.rootMultiplicity z - 1 ≤ (derivative G).rootMultiplicity z :=
          Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity G z
        have hih := ih (derivative G) z hder_ne hz (by omega)
        rw [hmult_eq, ← hcard_G]
        omega
    · have h0 : F.rootMultiplicity z = 0 := Polynomial.rootMultiplicity_eq_zero hroot
      omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main :=
  fun F z hF hz _ => hajos_aux F.support.card F z hF hz le_rfl
