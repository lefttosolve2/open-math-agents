import OMAStatements.S_mo_370295
import Mathlib
open OMA.S_mo_370295

theorem OMA.S_mo_370295.intPow_eq (x : ℤ) : ∀ n, intPow x n = x ^ n
  | 0 => by rw [intPow, pow_zero]
  | n + 1 => by rw [intPow, OMA.S_mo_370295.intPow_eq x n, pow_succ, mul_comm]

theorem OMA.S_mo_370295.dPow_eq (a : ℕ) (x : ℤ) : dPow a x = (a : ℤ) * x ^ (a - 1) := by
  cases a with
  | zero => simp [dPow]
  | succ k => simp [dPow, OMA.S_mo_370295.intPow_eq]

theorem OMA.S_mo_370295.G (a b c S : ℕ) (x : ℤ) (h : a + b + c = S) :
    (a : ℤ) * x ^ (a - 1) * (x ^ b * x ^ c) = (a : ℤ) * x ^ (S - 1) := by
  cases a with
  | zero => simp
  | succ k =>
    subst h
    rw [show k + 1 + b + c - 1 = k + b + c by omega, pow_add, pow_add]
    simp only [Nat.add_sub_cancel]
    ring

theorem OMA.S_mo_370295.G2 (a b S : ℕ) (x : ℤ) (h : a + b = S) :
    (a : ℤ) * x ^ (a - 1) * x ^ b = (a : ℤ) * x ^ (S - 1) := by
  have := OMA.S_mo_370295.G a b 0 S x (by omega)
  simpa using this

theorem OMA.S_mo_370295.p0 (M : Fin 3 → Fin 3 → ℕ) (u : Fin 3 → ℤ) (i : Fin 3) :
    partial3 M u i 0 = dPow (M i 0) (u 0) * intPow (u 1) (M i 1) * intPow (u 2) (M i 2) := rfl
theorem OMA.S_mo_370295.p1 (M : Fin 3 → Fin 3 → ℕ) (u : Fin 3 → ℤ) (i : Fin 3) :
    partial3 M u i 1 = intPow (u 0) (M i 0) * dPow (M i 1) (u 1) * intPow (u 2) (M i 2) := rfl
theorem OMA.S_mo_370295.p2 (M : Fin 3 → Fin 3 → ℕ) (u : Fin 3 → ℤ) (i : Fin 3) :
    partial3 M u i 2 = intPow (u 0) (M i 0) * intPow (u 1) (M i 1) * dPow (M i 2) (u 2) := rfl

theorem OMA.S_mo_370295.vecSum_eq : ∀ (r : ℕ) (v : Fin r → ℕ), vecSumNat r v = ∑ i, v i
  | 0, v => by simp [vecSumNat]
  | r + 1, v => by
    rw [vecSumNat, OMA.S_mo_370295.vecSum_eq r, Fin.sum_univ_succ]
    rfl

theorem OMA.S_mo_370295.vecDot_eq : ∀ (r : ℕ) (a b : Fin r → ℕ), vecDotNat r a b = ∑ i, a i * b i
  | 0, a, b => by simp [vecDotNat]
  | r + 1, a, b => by
    rw [vecDotNat, OMA.S_mo_370295.vecDot_eq r, Fin.sum_univ_succ]
    rfl

theorem OMA.S_mo_370295.fm_le : ∀ (N : ℕ) (f : Fin (N + 1) → ℕ) (j : Fin (N + 1)), finMinNat N f ≤ f j
  | 0, f, j => by
    have : j = 0 := Fin.ext (by omega)
    subst this; exact le_rfl
  | N + 1, f, j => by
    rw [finMinNat]
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (OMA.S_mo_370295.fm_le N _ j')

theorem OMA.S_mo_370295.fm_att : ∀ (N : ℕ) (f : Fin (N + 1) → ℕ), ∃ j, finMinNat N f = f j
  | 0, f => ⟨0, rfl⟩
  | N + 1, f => by
    rw [finMinNat]
    obtain ⟨j, hj⟩ := OMA.S_mo_370295.fm_att N (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rcases le_total (f 0) (finMinNat N (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) with h | h
    · exact ⟨0, min_eq_left h⟩
    · exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, (min_eq_right h).trans hj⟩

theorem OMA.S_mo_370295.fm_eq (N : ℕ) (f : Fin (N + 1) → ℕ) (a : Fin (N + 1))
    (h : ∀ j, f a ≤ f j) : finMinNat N f = f a := by
  obtain ⟨j, hj⟩ := OMA.S_mo_370295.fm_att N f
  exact le_antisymm (OMA.S_mo_370295.fm_le N f a) (hj ▸ h j)

theorem OMA.S_mo_370295.chartR1_00 : chartR1 0 0 = 1 := rfl
theorem OMA.S_mo_370295.chartR1_01 : chartR1 0 1 = 1 := rfl
theorem OMA.S_mo_370295.chartR1_02 : chartR1 0 2 = 2 := rfl
theorem OMA.S_mo_370295.chartR1_10 : chartR1 1 0 = 0 := rfl
theorem OMA.S_mo_370295.chartR1_11 : chartR1 1 1 = 0 := rfl
theorem OMA.S_mo_370295.chartR1_12 : chartR1 1 2 = 1 := rfl
theorem OMA.S_mo_370295.chartR1_20 : chartR1 2 0 = 0 := rfl
theorem OMA.S_mo_370295.chartR1_21 : chartR1 2 1 = 1 := rfl
theorem OMA.S_mo_370295.chartR1_22 : chartR1 2 2 = 1 := rfl
theorem OMA.S_mo_370295.chartR2_00 : chartR2 0 0 = 1 := rfl
theorem OMA.S_mo_370295.chartR2_01 : chartR2 0 1 = 0 := rfl
theorem OMA.S_mo_370295.chartR2_02 : chartR2 0 2 = 2 := rfl
theorem OMA.S_mo_370295.chartR2_10 : chartR2 1 0 = 0 := rfl
theorem OMA.S_mo_370295.chartR2_11 : chartR2 1 1 = 1 := rfl
theorem OMA.S_mo_370295.chartR2_12 : chartR2 1 2 = 1 := rfl
theorem OMA.S_mo_370295.chartR2_20 : chartR2 2 0 = 0 := rfl
theorem OMA.S_mo_370295.chartR2_21 : chartR2 2 1 = 0 := rfl
theorem OMA.S_mo_370295.chartR2_22 : chartR2 2 2 = 1 := rfl

/-- Writing dPow a x = a·x^(a−1), each Jacobian term regroups per variable into
a·x^(a+b+c−1) (zero coefficient when a = 0), giving det(M)·∏ u_k^(colsum−1); the N = 1 ray
facts are sums against basis vectors; the Newton-edge ray attains the finite minimum at both
endpoints after dividing the supporting inequality by the gcd; the benchmark charts are explicit. -/
theorem OMA.solution : type_of% @OMA.S_mo_370295.main := by
  refine ⟨fun a b c d u v hab hcd => ?_, fun M u h0 h1 h2 => ?_, fun r m k => ?_, fun r k => ?_,
    fun r m v vt h => ?_, fun N m a b hab hm hsup => ?_, ?_, ?_, ?_⟩
  · have t1 : (dPow a u * intPow v c) * (intPow u b * dPow d v) =
        ((a : ℤ) * u ^ (a - 1) * u ^ b) * ((d : ℤ) * v ^ (d - 1) * v ^ c) := by
      simp only [OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]; ring
    rw [OMA.S_mo_370295.G2 a b (a + b) u rfl, OMA.S_mo_370295.G2 d c (c + d) v (by omega)] at t1
    have t2 : (intPow u a * dPow c v) * (dPow b u * intPow v d) =
        ((b : ℤ) * u ^ (b - 1) * u ^ a) * ((c : ℤ) * v ^ (c - 1) * v ^ d) := by
      simp only [OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]; ring
    rw [OMA.S_mo_370295.G2 b a (a + b) u (by omega), OMA.S_mo_370295.G2 c d (c + d) v rfl] at t2
    simp only [jac2, det2, OMA.S_mo_370295.intPow_eq] at t1 t2 ⊢
    linear_combination t1 - t2
  · have t1 : partial3 M u 0 0 * partial3 M u 1 1 * partial3 M u 2 2 =
        ((M 0 0 : ℤ) * u 0 ^ (M 0 0 - 1) * (u 0 ^ M 1 0 * u 0 ^ M 2 0)) *
        ((M 1 1 : ℤ) * u 1 ^ (M 1 1 - 1) * (u 1 ^ M 0 1 * u 1 ^ M 2 1)) *
        ((M 2 2 : ℤ) * u 2 ^ (M 2 2 - 1) * (u 2 ^ M 0 2 * u 2 ^ M 1 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 0 0) (M 1 0) (M 2 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 1 1) (M 0 1) (M 2 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 2 2) (M 0 2) (M 1 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t1
    have t2 : partial3 M u 0 0 * partial3 M u 1 2 * partial3 M u 2 1 =
        ((M 0 0 : ℤ) * u 0 ^ (M 0 0 - 1) * (u 0 ^ M 1 0 * u 0 ^ M 2 0)) *
        ((M 2 1 : ℤ) * u 1 ^ (M 2 1 - 1) * (u 1 ^ M 0 1 * u 1 ^ M 1 1)) *
        ((M 1 2 : ℤ) * u 2 ^ (M 1 2 - 1) * (u 2 ^ M 0 2 * u 2 ^ M 2 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 0 0) (M 1 0) (M 2 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 2 1) (M 0 1) (M 1 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 1 2) (M 0 2) (M 2 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t2
    have t3 : partial3 M u 0 1 * partial3 M u 1 0 * partial3 M u 2 2 =
        ((M 1 0 : ℤ) * u 0 ^ (M 1 0 - 1) * (u 0 ^ M 0 0 * u 0 ^ M 2 0)) *
        ((M 0 1 : ℤ) * u 1 ^ (M 0 1 - 1) * (u 1 ^ M 1 1 * u 1 ^ M 2 1)) *
        ((M 2 2 : ℤ) * u 2 ^ (M 2 2 - 1) * (u 2 ^ M 0 2 * u 2 ^ M 1 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 1 0) (M 0 0) (M 2 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 0 1) (M 1 1) (M 2 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 2 2) (M 0 2) (M 1 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t3
    have t4 : partial3 M u 0 1 * partial3 M u 1 2 * partial3 M u 2 0 =
        ((M 2 0 : ℤ) * u 0 ^ (M 2 0 - 1) * (u 0 ^ M 0 0 * u 0 ^ M 1 0)) *
        ((M 0 1 : ℤ) * u 1 ^ (M 0 1 - 1) * (u 1 ^ M 1 1 * u 1 ^ M 2 1)) *
        ((M 1 2 : ℤ) * u 2 ^ (M 1 2 - 1) * (u 2 ^ M 0 2 * u 2 ^ M 2 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 2 0) (M 0 0) (M 1 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 0 1) (M 1 1) (M 2 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 1 2) (M 0 2) (M 2 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t4
    have t5 : partial3 M u 0 2 * partial3 M u 1 0 * partial3 M u 2 1 =
        ((M 1 0 : ℤ) * u 0 ^ (M 1 0 - 1) * (u 0 ^ M 0 0 * u 0 ^ M 2 0)) *
        ((M 2 1 : ℤ) * u 1 ^ (M 2 1 - 1) * (u 1 ^ M 0 1 * u 1 ^ M 1 1)) *
        ((M 0 2 : ℤ) * u 2 ^ (M 0 2 - 1) * (u 2 ^ M 1 2 * u 2 ^ M 2 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 1 0) (M 0 0) (M 2 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 2 1) (M 0 1) (M 1 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 0 2) (M 1 2) (M 2 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t5
    have t6 : partial3 M u 0 2 * partial3 M u 1 1 * partial3 M u 2 0 =
        ((M 2 0 : ℤ) * u 0 ^ (M 2 0 - 1) * (u 0 ^ M 0 0 * u 0 ^ M 1 0)) *
        ((M 1 1 : ℤ) * u 1 ^ (M 1 1 - 1) * (u 1 ^ M 0 1 * u 1 ^ M 2 1)) *
        ((M 0 2 : ℤ) * u 2 ^ (M 0 2 - 1) * (u 2 ^ M 1 2 * u 2 ^ M 2 2)) := by
      simp only [OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
        OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
      ring
    rw [OMA.S_mo_370295.G (M 2 0) (M 0 0) (M 1 0)
        (M 0 0 + M 1 0 + M 2 0) (u 0) (by omega), OMA.S_mo_370295.G (M 1 1) (M 0 1) (M 2 1)
        (M 0 1 + M 1 1 + M 2 1) (u 1) (by omega), OMA.S_mo_370295.G (M 0 2) (M 1 2) (M 2 2)
        (M 0 2 + M 1 2 + M 2 2) (u 2) (by omega)] at t6
    simp only [jac3, det3, OMA.S_mo_370295.intPow_eq]
    linear_combination t1 - t2 - t3 + t4 + t5 - t6
  · have hk : (∑ i, m i * basisVec r k i) = m k := by
      simp [basisVec]
    have hs : (∑ i, basisVec r k i) = 1 := by
      simp [basisVec]
    refine ⟨by rw [OMA.S_mo_370295.vecDot_eq, hk], ?_, fun d h1 _ => ?_, ?_⟩
    · simp only [flagSupportN1, OMA.S_mo_370295.vecDot_eq, hk, min_self]
    · simpa [basisVec] using h1
    · simp only [toricDiscrepancy, OMA.S_mo_370295.vecSum_eq, hs]
      push_cast; ring
  · have hs : (∑ i, basisVec r k i) = 1 := by
      simp [basisVec]
    simp only [toricDiscrepancy, OMA.S_mo_370295.vecSum_eq, hs]
    norm_num
  · refine ⟨by simp only [flagSupportN1, h, min_self], ?_⟩
    simp only [toricDiscrepancy, h]
  · dsimp only
    set Δ := b.val - a.val with hΔ
    set D := m a - m b with hD
    have hΔpos : 0 < Δ := by omega
    have hDpos : 0 < D := by omega
    have hg : 0 < Nat.gcd Δ D := Nat.gcd_pos_of_pos_left _ hΔpos
    have hcop0 := Nat.coprime_div_gcd_div_gcd hg
    set g := Nat.gcd Δ D with hgdef
    obtain ⟨vx, hvx⟩ : g ∣ Δ := Nat.gcd_dvd_left Δ D
    obtain ⟨vt, hvt⟩ : g ∣ D := Nat.gcd_dvd_right Δ D
    have ex : Δ / g = vx := Nat.div_eq_of_eq_mul_left hg (by linarith [hvx])
    have et : D / g = vt := Nat.div_eq_of_eq_mul_left hg (by linarith [hvt])
    rw [ex, et]
    have hvx1 : 1 ≤ vx := by
      rcases Nat.eq_zero_or_pos vx with h | h
      · rw [h, mul_zero] at hvx; omega
      · exact h
    have hvt1 : 1 ≤ vt := by
      rcases Nat.eq_zero_or_pos vt with h | h
      · rw [h, mul_zero] at hvt; omega
      · exact h
    have hcop : Nat.gcd vx vt = 1 := by
      rw [← ex, ← et]; exact hcop0
    have hmin : ∀ j : Fin (N + 1), m a * vx + a.val * vt ≤ m j * vx + j.val * vt := by
      intro j
      have := hsup j
      rw [hvx, hvt] at this
      have h' : g * (m a * vx + a.val * vt) ≤ g * (m j * vx + j.val * vt) := by
        nlinarith [this]
      exact Nat.le_of_mul_le_mul_left h' hg
    have hab' : m b * vx + b.val * vt = m a * vx + a.val * vt := by
      have e1 : g * (m b * vx + b.val * vt) = g * (m a * vx + a.val * vt) := by
        have : Δ * m b + D * b.val = Δ * m a + D * a.val := by
          zify [hab.le, hm.le] at hΔ hD ⊢
          rw [hΔ, hD]; ring
        rw [hvx, hvt] at this
        linarith [this]
      exact Nat.eq_of_mul_eq_mul_left hg e1
    have hfa := OMA.S_mo_370295.fm_eq N (fun j => m j * vx + j.val * vt) a hmin
    refine ⟨hcop, hvx1, hvt1, hfa, ?_, ?_⟩
    · rw [hab']; exact hfa
    · have : (Δ + D) / g = vx + vt := Nat.div_eq_of_eq_mul_left hg (by linarith [hvx, hvt])
      rw [this]
  · refine ⟨by decide, by norm_num, by decide, by norm_num, fun vx vy vt h1 h2 => ⟨by omega, by omega⟩⟩
  · refine ⟨by decide, fun u => ?_⟩
    dsimp only
    refine ⟨by simp only [OMA.S_mo_370295.intPow_eq]; ring, by simp only [OMA.S_mo_370295.intPow_eq]; ring,
      by simp only [OMA.S_mo_370295.intPow_eq]; ring, ?_⟩
    simp only [jac3, OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
      OMA.S_mo_370295.chartR1_00, OMA.S_mo_370295.chartR1_01, OMA.S_mo_370295.chartR1_02,
      OMA.S_mo_370295.chartR1_10, OMA.S_mo_370295.chartR1_11, OMA.S_mo_370295.chartR1_12,
      OMA.S_mo_370295.chartR1_20, OMA.S_mo_370295.chartR1_21, OMA.S_mo_370295.chartR1_22,
      OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
    norm_num
    ring
  · refine ⟨by decide, fun u => ?_⟩
    dsimp only
    refine ⟨by simp only [OMA.S_mo_370295.intPow_eq], by simp only [OMA.S_mo_370295.intPow_eq]; ring,
      by simp only [OMA.S_mo_370295.intPow_eq]; ring, ?_⟩
    simp only [jac3, OMA.S_mo_370295.p0, OMA.S_mo_370295.p1, OMA.S_mo_370295.p2,
      OMA.S_mo_370295.chartR2_00, OMA.S_mo_370295.chartR2_01, OMA.S_mo_370295.chartR2_02,
      OMA.S_mo_370295.chartR2_10, OMA.S_mo_370295.chartR2_11, OMA.S_mo_370295.chartR2_12,
      OMA.S_mo_370295.chartR2_20, OMA.S_mo_370295.chartR2_21, OMA.S_mo_370295.chartR2_22,
      OMA.S_mo_370295.dPow_eq, OMA.S_mo_370295.intPow_eq]
    norm_num
    ring
