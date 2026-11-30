import OMAStatements.S_mo_429192
import Mathlib

/-!
Write z_n = 1/(n+1)^s for the zeta terms (summable for Re s > 1). The F(s+1) term is
z_n / (n+2), summable since |1/(n+2)| <= 1, and the F(s) term is (n+1) z_n / (n+2) = z_n minus
the former, also summable. Their sum is z_n, so summing termwise gives zeta(s) = F(s) + F(s+1).
-/

theorem OMA.Q429192.ident : ∀ s : ℂ, 1 < s.re →
    riemannZeta s = OMA.S_mo_429192.F s + OMA.S_mo_429192.F (s + 1) := by
  intro s hs
  have hz : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have h1 := Complex.summable_one_div_nat_cpow.mpr hs
    have h2 := (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hn1 : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => by
    have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast Nat.succ_ne_zero n
  have hn2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
    have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast (by omega : n + 2 ≠ 0)
  have hc : ∀ n : ℕ, ((n : ℂ) + 1) ^ s ≠ 0 := fun n => Complex.natCast_add_one_cpow_ne_zero n s
  have e1 : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1)) =
      1 / ((n : ℂ) + 1) ^ s - 1 / ((n : ℂ) + 2) * (1 / ((n : ℂ) + 1) ^ s) := by
    intro n
    rw [Complex.cpow_sub _ _ (hn1 n), Complex.cpow_one]
    have := hn1 n
    have := hn2 n
    have := hc n
    field_simp
    ring
  have e2 : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1)) =
      1 / ((n : ℂ) + 2) * (1 / ((n : ℂ) + 1) ^ s) := by
    intro n
    rw [add_sub_cancel_right]
    have := hn2 n
    have := hc n
    field_simp
  have hb : ∀ n : ℕ, ‖1 / ((n : ℂ) + 2)‖ ≤ 1 := by
    intro n
    have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_natCast]
    rw [div_le_one (by positivity)]
    push_cast
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have ht2 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 2) * (1 / ((n : ℂ) + 1) ^ s)) := by
    apply Summable.of_norm_bounded hz.norm
    intro n
    rw [norm_mul]
    calc ‖1 / ((n : ℂ) + 2)‖ * ‖1 / ((n : ℂ) + 1) ^ s‖
        ≤ 1 * ‖1 / ((n : ℂ) + 1) ^ s‖ := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)
      _ = ‖1 / ((n : ℂ) + 1) ^ s‖ := one_mul _
  have ht1 : Summable (fun n : ℕ =>
      1 / ((n : ℂ) + 1) ^ s - 1 / ((n : ℂ) + 2) * (1 / ((n : ℂ) + 1) ^ s)) := hz.sub ht2
  unfold OMA.S_mo_429192.F
  rw [funext e1, funext e2, ← ht1.tsum_add ht2, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  funext n
  ring

theorem OMA.Q429192.F2 : OMA.S_mo_429192.F 2 = 1 := by
  unfold OMA.S_mo_429192.F
  have e : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ ((2 : ℂ) - 1)) =
      ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℝ) : ℂ) := by
    intro n
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
    push_cast
    ring
  rw [funext e]
  have hp : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
    simp_rw [hp]
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  rw [(Complex.hasSum_ofReal.mpr h).tsum_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_429192.main := by
  refine ⟨OMA.Q429192.ident, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [OMA.Q429192.F2]
    norm_num
  | succ n hn ih =>
    have hre : 1 < ((n : ℂ)).re := by
      simp only [Complex.natCast_re]
      exact_mod_cast (by omega : 1 < n)
    have hstep := OMA.Q429192.ident (n : ℂ) hre
    have hF : OMA.S_mo_429192.F ((n : ℂ) + 1) = riemannZeta n - OMA.S_mo_429192.F n := by
      rw [hstep]
      ring
    push_cast
    rw [hF, ih, Finset.sum_Ico_succ_top hn]
    have hs : ∑ k ∈ Finset.Ico 2 n, (-1 : ℂ) ^ (n + 1 + k + 1) * riemannZeta k =
        -∑ k ∈ Finset.Ico 2 n, (-1 : ℂ) ^ (n + k + 1) * riemannZeta k := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have h2 : (-1 : ℂ) ^ (n + 1 + n + 1) = 1 := by
      rw [show n + 1 + n + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hs, h2]
    ring
