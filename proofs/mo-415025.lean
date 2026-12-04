import OMAStatements.S_mo_415025
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p hp
  have hbase : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hl : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase
  have hlim (f : ℕ → ℤ) (hf : ∀ n, (n.factorial : ℤ) ∣ f n) :
      Tendsto (fun n : ℕ => (f n : ℚ_[p])) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n => ha.trans_le (norm_nonneg _), ?_⟩
    intro a ha
    obtain ⟨k, hk⟩ := (hl.eventually_lt_const ha).exists
    filter_upwards [eventually_ge_atTop (p^k)] with n hn
    apply lt_of_le_of_lt _ hk
    have hd := (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (pow_pos hp.out.pos _) hn)).trans (hf n)
    have h := (Padic.norm_int_le_pow_iff_dvd (p := p) (f n) k).mpr hd
    simpa [zpow_neg, zpow_natCast, inv_pow] using h
  let F : ℕ → ℚ_[p] := fun n => (n.factorial : ℚ_[p])
  let G : ℕ → ℚ_[p] := fun n => ((n : ℚ_[p])-1) * (n.factorial : ℚ_[p])
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa [F] using hlim (fun n => (n.factorial : ℤ)) (fun n => dvd_refl _)
  have hG : Tendsto G atTop (𝓝 0) := by
    simpa [G] using hlim (fun n => ((n : ℤ)-1) * (n.factorial : ℤ))
      (fun n => dvd_mul_left _ _)
  have dF (n : ℕ) : ((n * n.factorial : ℕ) : ℚ_[p]) = F (n+1) - F n := by
    simp [F, Nat.factorial_succ]
    ring
  have dG (n : ℕ) : ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]) = G (n+1) - G n := by
    simp [G, Nat.factorial_succ]
    ring
  constructor
  · simp_rw [dF, Finset.sum_range_sub]
    simpa [F] using hF.sub_const (F 0)
  · simp_rw [dG, Finset.sum_range_sub]
    simpa [G] using hG.sub_const (G 0)
