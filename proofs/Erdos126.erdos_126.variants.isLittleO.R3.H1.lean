import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R3

-- Proof of Erdos126.erdos_126.variants.isLittleO.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos126.erdos_126.variants.isLittleO.R3.H1`

Proves:
1. `(∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors = ((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion (fun p => (p.1 + p.2).primeFactors)`
   (since `p.1 ≠ p.2` in `ℕ` implies `p.1 + p.2 ≠ 0`, and symmetry `a + b = b + a` collapses `offDiag`
   onto `{p ∈ A ×ˢ A | p.1 < p.2}`).
2. Witness-to-`isLittleO` bridge eliminating `Erdos126.IsMaximalAddFactorsCard`.
-/

namespace OMA.P_Erdos126_erdos_126_variants_isLittleO_R3_H1

open Filter Finset
open scoped Asymptotics

lemma primeFactors_prod_offDiag_eq (A : Finset ℕ) :
    (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors =
      ((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion (fun p => (p.1 + p.2).primeFactors) := by
  have hne : ∀ p ∈ A.offDiag, p.1 + p.2 ≠ 0 := by
    intro p hp h0
    have hneq : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    omega
  have hprod_ne : ∏ p ∈ A.offDiag, (p.1 + p.2) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hq, hdvd, -⟩
    obtain ⟨⟨a, b⟩, hab_mem, hqdvd⟩ := (hq.prime.dvd_finset_prod_iff _).mp hdvd
    have hne_ab := (Finset.mem_offDiag.mp hab_mem)
    have hsum_ne : a + b ≠ 0 := hne (a, b) hab_mem
    rcases lt_or_gt_of_ne hne_ab.2.2 with hlt | hgt
    · exact ⟨(a, b), ⟨⟨hne_ab.1, hne_ab.2.1⟩, hlt⟩, hq, hqdvd, hsum_ne⟩
    · exact ⟨(b, a), ⟨⟨hne_ab.2.1, hne_ab.1⟩, hgt⟩, hq, by rwa [add_comm], by omega⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, hq, hqdvd, -⟩
    refine ⟨hq, ?_, hprod_ne⟩
    have hmem : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, ne_of_lt hlt⟩
    exact hqdvd.trans (Finset.dvd_prod_of_mem (fun p : ℕ × ℕ => p.1 + p.2) hmem)

lemma witness_to_isLittleO (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f)
    (hwit : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset ℕ, A.card = n ∧
      ((((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion
        (fun p => (p.1 + p.2).primeFactors)).card : ℝ) ≤ ε * (n : ℝ) / Real.log (n : ℝ)) :
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := hwit c hc
  refine eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨A, hAcard, hAbd⟩ := hN n hnN
  have hfn_le : f n ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card :=
    (hf n).1 A hAcard
  rw [primeFactors_prod_offDiag_eq A] at hfn_le
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hden_nonneg : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hden_nonneg]
  have hfn_cast : (f n : ℝ) ≤
      ((((A ×ˢ A).filter (fun p => p.1 < p.2)).biUnion
        (fun p => (p.1 + p.2).primeFactors)).card : ℝ) := by exact_mod_cast hfn_le
  calc (f n : ℝ)
      ≤ c * (n : ℝ) / Real.log (n : ℝ) := hfn_cast.trans hAbd
    _ = c * ((n : ℝ) / Real.log (n : ℝ)) := by ring

end OMA.P_Erdos126_erdos_126_variants_isLittleO_R3_H1

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R3.H1 :=
  ⟨OMA.P_Erdos126_erdos_126_variants_isLittleO_R3_H1.primeFactors_prod_offDiag_eq,
   OMA.P_Erdos126_erdos_126_variants_isLittleO_R3_H1.witness_to_isLittleO⟩
