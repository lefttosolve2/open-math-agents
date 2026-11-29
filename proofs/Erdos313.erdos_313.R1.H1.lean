import OMAReductions.R_Erdos313_erdos_313_R1

-- Credit: @Oceanswave
/-! Cleared-denominator product-identity (`m = ∏ p ∈ P, p`) and infinitude bridge
(`Erdos313.erdos_313.R1.H1`). -/

open scoped Classical

private lemma mem_erdos313Solutions_of_cleared {P : Finset ℕ} (hP2 : 2 ≤ ∏ p ∈ P, p)
    (hprime : ∀ p ∈ P, p.Prime)
    (heq : (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p) :
    (∏ p ∈ P, p, P) ∈ Erdos313.erdos313Solutions := by
  set m : ℕ := ∏ p ∈ P, p
  have hne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm1 : m = 1 := by simp [m, hemp]
    omega
  refine ⟨hP2, hne, hprime, ?_⟩
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmul : (m : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ)) = (m : ℚ) * (1 - (1 : ℚ) / (m : ℚ)) := by
    have hlhs : (m : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ)) =
        ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
      have hprod_eq : m = p * ∏ q ∈ P.erase p, q := (Finset.mul_prod_erase P id hp).symm
      rw [hprod_eq, Nat.cast_mul]
      field_simp
    have hrhs : (m : ℚ) * (1 - (1 : ℚ) / (m : ℚ)) = (m : ℚ) - 1 := by
      field_simp
    have heq_q : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) + 1 = (m : ℚ) := by
      exact_mod_cast heq
    rw [hlhs, hrhs]
    linarith
  exact mul_left_cancel₀ hm_ne hmul

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1.H1 := by
  intro h2 hfin
  have hfin_fst : (Prod.fst '' Erdos313.erdos313Solutions).Finite := hfin.image Prod.fst
  obtain ⟨B, hB⟩ := hfin_fst.bddAbove
  obtain ⟨P, hPB, hprime, heq⟩ := h2 (max (B + 1) 2)
  have hP2 : 2 ≤ ∏ p ∈ P, p := (le_max_right _ _).trans hPB
  have hmem : (∏ p ∈ P, p, P) ∈ Erdos313.erdos313Solutions :=
    mem_erdos313Solutions_of_cleared hP2 hprime heq
  have hle : ∏ p ∈ P, p ≤ B := hB ⟨(∏ p ∈ P, p, P), hmem, rfl⟩
  have hgt : B + 1 ≤ ∏ p ∈ P, p := (le_max_left _ _).trans hPB
  omega
