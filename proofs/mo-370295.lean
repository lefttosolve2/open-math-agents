import OMAStatements.S_mo_370295
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_370295

theorem intPow_eq (x : Int) (n : Nat) : intPow x n = x ^ n := by
  induction n with
  | zero => simp [intPow]
  | succ n ih => simp only [intPow, ih]; ring

theorem keyPow (a b c s : Nat) (x : Int) (hs : s = a + b + c) :
    dPow a x * intPow x b * intPow x c = (a : Int) * intPow x (s - 1) := by
  cases a with
  | zero => simp [dPow]
  | succ k =>
    simp only [dPow, intPow_eq]
    have : s - 1 = k + b + c := by omega
    rw [this, pow_add, pow_add]
    ring

theorem keyPow2 (a b s : Nat) (x : Int) (hs : s = a + b) :
    dPow a x * intPow x b = (a : Int) * intPow x (s - 1) := by
  have := keyPow a b 0 s x (by omega)
  simpa [intPow] using this

theorem detAbs (D P M : Fin 3 → Fin 3 → ℤ) (U : Fin 3 → ℤ)
    (e00 : D 0 0 * P 1 0 * P 2 0 = M 0 0 * U 0)
    (e01 : D 0 1 * P 1 1 * P 2 1 = M 0 1 * U 1)
    (e02 : D 0 2 * P 1 2 * P 2 2 = M 0 2 * U 2)
    (e10 : D 1 0 * P 0 0 * P 2 0 = M 1 0 * U 0)
    (e11 : D 1 1 * P 0 1 * P 2 1 = M 1 1 * U 1)
    (e12 : D 1 2 * P 0 2 * P 2 2 = M 1 2 * U 2)
    (e20 : D 2 0 * P 0 0 * P 1 0 = M 2 0 * U 0)
    (e21 : D 2 1 * P 0 1 * P 1 1 = M 2 1 * U 1)
    (e22 : D 2 2 * P 0 2 * P 1 2 = M 2 2 * U 2) :
    (D 0 0 * P 0 1 * P 0 2) * ((P 1 0 * D 1 1 * P 1 2) * (P 2 0 * P 2 1 * D 2 2) - (P 1 0 * P 1 1 * D 1 2) * (P 2 0 * D 2 1 * P 2 2)) -
    (P 0 0 * D 0 1 * P 0 2) * ((D 1 0 * P 1 1 * P 1 2) * (P 2 0 * P 2 1 * D 2 2) - (P 1 0 * P 1 1 * D 1 2) * (D 2 0 * P 2 1 * P 2 2)) +
    (P 0 0 * P 0 1 * D 0 2) * ((D 1 0 * P 1 1 * P 1 2) * (P 2 0 * D 2 1 * P 2 2) - (P 1 0 * D 1 1 * P 1 2) * (D 2 0 * P 2 1 * P 2 2)) =
    (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)) * U 0 * U 1 * U 2 := by
  linear_combination
      ((D 1 1 * P 0 1 * P 2 1) * (D 2 2 * P 0 2 * P 1 2)) * e00
      + ((M 0 0 * U 0) * (D 2 2 * P 0 2 * P 1 2)) * e11
      + ((M 0 0 * U 0) * (M 1 1 * U 1)) * e22
      - ((D 2 1 * P 0 1 * P 1 1) * (D 1 2 * P 0 2 * P 2 2)) * e00
      - ((M 0 0 * U 0) * (D 1 2 * P 0 2 * P 2 2)) * e21
      - ((M 0 0 * U 0) * (M 2 1 * U 1)) * e12
      - ((D 0 1 * P 1 1 * P 2 1) * (D 2 2 * P 0 2 * P 1 2)) * e10
      - ((M 1 0 * U 0) * (D 2 2 * P 0 2 * P 1 2)) * e01
      - ((M 1 0 * U 0) * (M 0 1 * U 1)) * e22
      + ((D 0 1 * P 1 1 * P 2 1) * (D 1 2 * P 0 2 * P 2 2)) * e20
      + ((M 2 0 * U 0) * (D 1 2 * P 0 2 * P 2 2)) * e01
      + ((M 2 0 * U 0) * (M 0 1 * U 1)) * e12
      + ((D 2 1 * P 0 1 * P 1 1) * (D 0 2 * P 1 2 * P 2 2)) * e10
      + ((M 1 0 * U 0) * (D 0 2 * P 1 2 * P 2 2)) * e21
      + ((M 1 0 * U 0) * (M 2 1 * U 1)) * e02
      - ((D 1 1 * P 0 1 * P 2 1) * (D 0 2 * P 1 2 * P 2 2)) * e20
      - ((M 2 0 * U 0) * (D 0 2 * P 1 2 * P 2 2)) * e11
      - ((M 2 0 * U 0) * (M 1 1 * U 1)) * e02

theorem part1a (a b c d : Nat) (u v : Int) :
    jac2 a b c d u v = det2 a b c d * intPow u (a + b - 1) * intPow v (c + d - 1) := by
  have k1 := keyPow2 a b (a + b) u rfl
  have k2 := keyPow2 d c (c + d) v (by omega)
  have k3 := keyPow2 b a (a + b) u (by omega)
  have k4 := keyPow2 c d (c + d) v rfl
  simp only [jac2, det2]
  linear_combination (dPow d v * intPow v c) * k1 + ((a : Int) * intPow u (a + b - 1)) * k2
    - ((dPow c v * intPow v d) * k3 + ((b : Int) * intPow u (a + b - 1)) * k4)

theorem part1b (M : Fin 3 → Fin 3 → Nat) (u : Fin 3 → Int) :
      jac3 M u =
        det3 M *
        intPow (u 0) (M 0 0 + M 1 0 + M 2 0 - 1) *
        intPow (u 1) (M 0 1 + M 1 1 + M 2 1 - 1) *
        intPow (u 2) (M 0 2 + M 1 2 + M 2 2 - 1) := by
  have h := detAbs (fun i j => dPow (M i j) (u j)) (fun i j => intPow (u j) (M i j))
    (fun i j => (M i j : Int)) (fun j => intPow (u j) (M 0 j + M 1 j + M 2 j - 1))
    (keyPow _ _ _ _ _ rfl) (keyPow _ _ _ _ _ rfl) (keyPow _ _ _ _ _ rfl)
    (keyPow _ _ _ _ _ (by omega)) (keyPow _ _ _ _ _ (by omega)) (keyPow _ _ _ _ _ (by omega))
    (keyPow _ _ _ _ _ (by omega)) (keyPow _ _ _ _ _ (by omega)) (keyPow _ _ _ _ _ (by omega))
  exact h

theorem vecDot_zero (r : Nat) : ∀ f : Fin r → Nat, vecDotNat r f (fun _ => 0) = 0 := by
  induction r with
  | zero => intro f; rfl
  | succ r ih => intro f; simp only [vecDotNat, mul_zero, zero_add]; exact ih _

theorem vecDot_basis (r : Nat) (m : Fin r → Nat) (k : Fin r) :
    vecDotNat r m (basisVec r k) = m k := by
  induction r with
  | zero => exact k.elim0
  | succ r ih =>
    simp only [vecDotNat]
    rcases Fin.eq_zero_or_eq_succ k with hk | ⟨k', rfl⟩
    · subst hk
      have : vecDotNat r (fun i => m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i => basisVec (r + 1) 0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
        have h0 : (fun i : Fin r => basisVec (r + 1) 0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            fun _ => 0 := by
          funext i; simp [basisVec, Fin.ext_iff]
        rw [h0]
        exact vecDot_zero r _
      rw [this]; simp [basisVec]
    · have h1 : (fun i : Fin r => basisVec (r + 1) k'.succ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          basisVec r k' := by
        funext i; simp [basisVec, Fin.ext_iff]
      rw [h1, ih]
      simp [basisVec, Fin.ext_iff]
      rfl

theorem vecSum_basis (r : Nat) (k : Fin r) : vecSumNat r (basisVec r k) = 1 := by
  induction r with
  | zero => exact k.elim0
  | succ r ih =>
    simp only [vecSumNat]
    rcases Fin.eq_zero_or_eq_succ k with hk | ⟨k', rfl⟩
    · subst hk
      have h0 : (fun i : Fin r => basisVec (r + 1) 0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          fun _ => 0 := by
        funext i; simp [basisVec, Fin.ext_iff]
      rw [h0]
      have : ∀ r, vecSumNat r (fun _ => 0) = 0 := by
        intro r; induction r with
        | zero => rfl
        | succ r ih2 => simpa [vecSumNat] using ih2
      rw [this]; simp [basisVec]
    · have h1 : (fun i : Fin r => basisVec (r + 1) k'.succ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          basisVec r k' := by
        funext i; simp [basisVec, Fin.ext_iff]
      rw [h1, ih]
      simp [basisVec, Fin.ext_iff]

theorem finMin_le (N : Nat) (f : Fin (N + 1) → Nat) (j : Fin (N + 1)) : finMinNat N f ≤ f j := by
  induction N with
  | zero =>
    simp only [finMinNat]
    obtain ⟨j, hj⟩ := j
    have : j = 0 := by omega
    subst this; exact le_refl _
  | succ N ih =>
    simp only [finMinNat]
    rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j', rfl⟩
    · subst hj; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih _ j')

theorem finMin_mem (N : Nat) (f : Fin (N + 1) → Nat) : ∃ j, finMinNat N f = f j := by
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ N ih =>
    simp only [finMinNat]
    obtain ⟨j, hj⟩ := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rcases le_total (f 0) (finMinNat N (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) with h | h
    · exact ⟨0, min_eq_left h⟩
    · exact ⟨j.succ, by rw [min_eq_right h, hj]; rfl⟩

theorem finMin_eq (N : Nat) (f : Fin (N + 1) → Nat) (j0 : Fin (N + 1))
    (h : ∀ j, f j0 ≤ f j) : finMinNat N f = f j0 := by
  obtain ⟨j, hj⟩ := finMin_mem N f
  exact le_antisymm (finMin_le N f j0) (hj ▸ h j)

theorem part3 (N : Nat) (m : Fin (N + 1) → Nat) (a b : Fin (N + 1))
    (hab : a.val < b.val) (hm : m b < m a)
    (hj : ∀ j : Fin (N + 1),
        (b.val - a.val) * m a + (m a - m b) * a.val ≤
          (b.val - a.val) * m j + (m a - m b) * j.val) :
      let g := Nat.gcd (b.val - a.val) (m a - m b)
      let vx := (b.val - a.val) / g
      let vt := (m a - m b) / g
      Nat.gcd vx vt = 1 ∧
      1 ≤ vx ∧ 1 ≤ vt ∧
      flagSupportR1 N m vx vt = m a * vx + a.val * vt ∧
      flagSupportR1 N m vx vt = m b * vx + b.val * vt ∧
      ((vx + vt : Nat) : Int) - 1 = (((b.val - a.val) + (m a - m b)) / g : Nat) - 1 := by
  intro g vx vt
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgx : g ∣ b.val - a.val := Nat.gcd_dvd_left _ _
  have hgt : g ∣ m a - m b := Nat.gcd_dvd_right _ _
  obtain ⟨X, hX⟩ := hgx
  obtain ⟨T, hT⟩ := hgt
  have hvx : vx = X := by
    show (b.val - a.val) / g = X
    rw [hX, Nat.mul_div_cancel_left _ hg]
  have hvt : vt = T := by
    show (m a - m b) / g = T
    rw [hT, Nat.mul_div_cancel_left _ hg]
  have hsum : ((b.val - a.val) + (m a - m b)) / g = X + T := by
    rw [hX, hT, ← Nat.mul_add, Nat.mul_div_cancel_left _ hg]
  have hcop : Nat.gcd vx vt = 1 := Nat.coprime_div_gcd_div_gcd hg
  rw [hvx, hvt] at hcop ⊢
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h, mul_zero] at hX; omega
    · exact h
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, mul_zero] at hT; omega
    · exact h
  have hmin : ∀ j : Fin (N + 1), m a * X + a.val * T ≤ m j * X + j.val * T := by
    intro j
    have h1 := hj j
    rw [hX, hT] at h1
    have h2 : g * (m a * X + a.val * T) ≤ g * (m j * X + j.val * T) := by
      have e1 : g * (m a * X + a.val * T) = g * X * m a + g * T * a.val := by ring
      have e2 : g * (m j * X + j.val * T) = g * X * m j + g * T * j.val := by ring
      rw [e1, e2]; exact h1
    exact Nat.le_of_mul_le_mul_left h2 hg
  have hab' : m b * X + b.val * T = m a * X + a.val * T := by
    have e : g * (m b * X + b.val * T) = g * (m a * X + a.val * T) := by
      have hb : b.val = a.val + g * X := by omega
      have hmb : m a = m b + g * T := by omega
      rw [hb, hmb]; ring
    exact Nat.eq_of_mul_eq_mul_left hg e
  have hfs : flagSupportR1 N m X T = m a * X + a.val * T :=
    finMin_eq N (fun j => m j * X + j.val * T) a hmin
  refine ⟨hcop, hX1, hT1, hfs, hfs.trans hab'.symm, ?_⟩
  rw [hsum]

theorem chartR1_jac (u : Fin 3 → Int) : jac3 chartR1 u = - (u 1 * intPow (u 2) 3) := by
  rw [part1b]
  have : det3 chartR1 = -1 := by decide
  rw [this, show chartR1 0 0 + chartR1 1 0 + chartR1 2 0 - 1 = 0 from rfl,
    show chartR1 0 1 + chartR1 1 1 + chartR1 2 1 - 1 = 1 from rfl,
    show chartR1 0 2 + chartR1 1 2 + chartR1 2 2 - 1 = 3 from rfl]
  simp only [intPow]; ring

theorem chartR2_jac (u : Fin 3 → Int) : jac3 chartR2 u = intPow (u 2) 3 := by
  rw [part1b]
  have : det3 chartR2 = 1 := by decide
  rw [this, show chartR2 0 0 + chartR2 1 0 + chartR2 2 0 - 1 = 0 from rfl,
    show chartR2 0 1 + chartR2 1 1 + chartR2 2 1 - 1 = 0 from rfl,
    show chartR2 0 2 + chartR2 1 2 + chartR2 2 2 - 1 = 3 from rfl]
  simp only [intPow]; ring

end OMA.S_mo_370295

open OMA.S_mo_370295 in
theorem OMA.solution : type_of% @OMA.S_mo_370295.main := by
  refine ⟨fun a b c d u v _ _ => part1a a b c d u v, fun M u _ _ _ => part1b M u, ?_, ?_, ?_,
    fun N m a b hab hm hj => part3 N m a b hab hm hj, ?_, ?_, ?_⟩
  · intro r m k
    refine ⟨vecDot_basis r m k, ?_, ?_, ?_⟩
    · simp [flagSupportN1, vecDot_basis]
    · intro d hd _
      simpa [basisVec] using hd
    · simp [toricDiscrepancy, vecSum_basis]
  · intro r k
    simp [toricDiscrepancy, vecSum_basis]
  · intro r m v vt h
    refine ⟨?_, ?_⟩
    · simp [flagSupportN1, h]
    · simp [toricDiscrepancy, h]
  · refine ⟨by decide, by norm_num, by decide, by norm_num, ?_⟩
    intro vx vy vt h1 h2; omega
  · refine ⟨by decide, fun u => ?_⟩
    refine ⟨?_, ?_, ?_, chartR1_jac u⟩ <;> simp [intPow] <;> ring
  · refine ⟨by decide, fun u => ?_⟩
    refine ⟨?_, ?_, ?_, chartR2_jac u⟩ <;> simp [intPow] <;> ring
