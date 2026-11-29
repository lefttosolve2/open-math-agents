import OMAReductions.R_Erdos889_erdos_889_R1

/-! Proof of H1 for Erdos889.erdos_889.R1. -/

open Filter
open scoped Topology

private lemma v_eq_gt_primeFactors (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p => k < p)).card := by
  unfold Erdos889.v
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hno⟩
    refine ⟨hp, ?_⟩
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n + k := Nat.dvd_of_mem_primeFactors hp
    by_contra hle
    have hpk : p ≤ k := by omega
    have hi_lt : k - p < k := by have := hp_pr.pos; omega
    have hadd : (n + (k - p)) + p = n + k := by omega
    have hdvd_i : p ∣ n + (k - p) := (Nat.dvd_add_left (dvd_refl p)).mp (hadd.symm ▸ hp_dvd)
    exact hno (k - p) hi_lt hdvd_i
  · rintro ⟨hp, hkp⟩
    refine ⟨hp, fun i hi hdvd_i => ?_⟩
    have hp_dvd : p ∣ n + k := Nat.dvd_of_mem_primeFactors hp
    have hadd : (n + i) + (k - i) = n + k := by omega
    have hdvd_d : p ∣ k - i := (Nat.dvd_add_right hdvd_i).mp (hadd.symm ▸ hp_dvd)
    have hle : p ≤ k - i := Nat.le_of_dvd (by omega) hdvd_d
    omega

theorem OMA.solution : OMA.R_Erdos889_erdos_889_R1.H1 := by
  intro h2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
  cases a with
  | top => exact absurd ha (lt_irrefl _)
  | coe M =>
    obtain ⟨N₀, hN₀⟩ := h2 (M + 1)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    obtain ⟨k, hk⟩ := hN₀ n hn
    rw [← v_eq_gt_primeFactors n k] at hk
    have hle : ((Erdos889.v n k : ℕ) : ℕ∞) ≤ Erdos889.v₀ n := le_iSup (fun j => (Erdos889.v n j : ℕ∞)) k
    have hlt : (M : ℕ∞) < (Erdos889.v n k : ℕ∞) := by exact_mod_cast (by omega : M < Erdos889.v n k)
    exact lt_of_lt_of_le hlt hle
