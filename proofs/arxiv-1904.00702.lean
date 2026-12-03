import OMAStatements.S_arxiv_1904_00702

namespace OMAAux1904

open Polynomial

theorem card_deriv (G : ℂ[X]) (h0 : G.coeff 0 ≠ 0) :
    G.derivative.support.card + 1 ≤ G.support.card := by
  have hsub : G.derivative.support.card ≤ (G.support.erase 0).card := by
    refine Finset.card_le_card_of_injOn (· + 1) ?_ ?_
    · intro d hd
      have hd' : G.derivative.coeff d ≠ 0 := mem_support_iff.1 (Finset.mem_coe.1 hd)
      rw [coeff_derivative] at hd'
      rw [Finset.mem_coe, Finset.mem_erase, mem_support_iff]
      exact ⟨Nat.succ_ne_zero d, left_ne_zero_of_mul hd'⟩
    · intro a _ b _ h
      simpa using h
  have hmem : 0 ∈ G.support := mem_support_iff.2 h0
  rw [Finset.card_erase_of_mem hmem] at hsub
  have : 1 ≤ G.support.card := Finset.card_pos.2 ⟨0, hmem⟩
  omega

theorem rm_const (G : ℂ[X]) (z : ℂ) (hd : G.derivative = 0) : G.rootMultiplicity z = 0 := by
  rw [derivative_eq_zero] at hd
  rw [eq_C_of_natDegree_eq_zero hd, rootMultiplicity_C]

theorem step (F : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (hF : F ≠ 0) :
    ∃ G : ℂ[X], G.coeff 0 ≠ 0 ∧ G.support.card ≤ F.support.card ∧
      F.rootMultiplicity z = G.rootMultiplicity z := by
  obtain ⟨G, hG⟩ := (X_pow_dvd_iff (f := F) (n := F.natTrailingDegree)).2
    (fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
  have hc : ∀ d, F.coeff (d + F.natTrailingDegree) = G.coeff d := by
    intro d
    have := coeff_X_pow_mul G F.natTrailingDegree d
    rw [← hG] at this
    exact this
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [← hc 0, zero_add]
    exact mt trailingCoeff_eq_zero.1 hF
  · refine Finset.card_le_card_of_injOn (· + F.natTrailingDegree) ?_ ?_
    · intro d hd
      rw [Finset.mem_coe, mem_support_iff] at hd ⊢
      rw [hc]; exact hd
    · intro a _ b _ h
      simpa using h
  · have hne : X ^ F.natTrailingDegree * G ≠ 0 := hG ▸ hF
    rw [hG, rootMultiplicity_mul hne, rootMultiplicity_eq_zero, zero_add]
    simp [IsRoot, hz]

end OMAAux1904

open Polynomial OMAAux1904 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  suffices H : ∀ n, ∀ F : ℂ[X], F ≠ 0 → F.support.card ≤ n + 1 →
      F.rootMultiplicity z ≤ n by
    exact H (F.support.card - 1) F hF (by omega)
  intro n
  induction n with
  | zero =>
    intro F hF hcard
    obtain ⟨G, hc0, hcard', hrm⟩ := step F z hz hF
    have := card_deriv G hc0
    have hd : G.derivative = 0 := by
      rw [← support_eq_empty, ← Finset.card_eq_zero]; omega
    rw [hrm, rm_const G z hd]
  | succ n ih =>
    intro F hF hcard
    obtain ⟨G, hc0, hcard', hrm⟩ := step F z hz hF
    have := card_deriv G hc0
    rw [hrm]
    by_cases hd : G.derivative = 0
    · rw [rm_const G z hd]; omega
    · have h1 := ih G.derivative hd (by omega)
      by_cases hr : G.IsRoot z
      · rw [derivative_rootMultiplicity_of_root hr] at h1
        omega
      · rw [rootMultiplicity_eq_zero hr]; omega
