import OMAStatements.S_mo_212062
import Mathlib

namespace OMA.X_mo_212062

open Filter Nat

def S (M n : ℕ) : ℕ := ∑ k ∈ Finset.range M, k ! * (n / 2 ^ k)

def a (n : ℕ) : ℕ := n + S n n

theorem S_extend (n d : ℕ) : S (n + d) n = S n n := by
  unfold S
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range d, (n + x)! * (n / 2 ^ (n + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have : n < 2 ^ (n + x) :=
      lt_of_lt_of_le n.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt this, mul_zero]
  rw [this, add_zero]

theorem S_mono (M : ℕ) {n m : ℕ} (h : n ≤ m) : S M n ≤ S M m :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

theorem a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold a
  have h1 := S_extend n 1
  have h2 := S_mono (n + 1) (Nat.le_add_right n 1)
  omega

theorem term_mod (p : ℕ) (hp : p.Prime) (n k : ℕ) :
    (k ! * ((n + p * 2 ^ p) / 2 ^ k)) % p = (k ! * (n / 2 ^ k)) % p := by
  by_cases hk : p ≤ k
  · have hd : p ∣ k ! := Nat.dvd_factorial hp.pos hk
    rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, zero_mul, Nat.zero_mod, Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd hd, zero_mul, Nat.zero_mod]
  · push_neg at hk
    have e : n + p * 2 ^ p = n + (p * 2 ^ (p - k)) * 2 ^ k := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]
    rw [e, Nat.add_mul_div_right _ _ (by positivity), mul_add,
      show k ! * (p * 2 ^ (p - k)) = p * (k ! * 2 ^ (p - k)) by ring, Nat.add_mul_mod_self_left]

theorem a_periodic (p : ℕ) (hp : p.Prime) (n : ℕ) : a (n + p * 2 ^ p) ≡ a n [MOD p] := by
  unfold a
  have e1 : S (n + p * 2 ^ p) n = S n n := S_extend n _
  rw [← e1]
  have h1 : n + p * 2 ^ p ≡ n [MOD p] := Nat.add_mul_mod_self_left n p (2 ^ p)
  have hS : S (n + p * 2 ^ p) (n + p * 2 ^ p) ≡ S (n + p * 2 ^ p) n [MOD p] := by
    unfold S Nat.ModEq
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (Finset.range (n + p * 2 ^ p)) p
      (fun k => k ! * (n / 2 ^ k))]
    congr 1
    exact Finset.sum_congr rfl fun k _ => term_mod p hp n k
  exact h1.add hS

theorem factorial_ge (L M : ℕ) (h : M ≤ L) : (M + 1) ^ (L - M) ≤ L ! := by
  have h1 := Nat.pow_sub_le_descFactorial L (L - M)
  rw [show L + 1 - (L - M) = M + 1 by omega] at h1
  have h2 := Nat.factorial_mul_descFactorial (show L - M ≤ L by omega)
  have h3 : L.descFactorial (L - M) ≤ L ! := by
    rw [← h2]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact h1.trans h3

theorem a_ge_log (n : ℕ) (hn : n ≠ 0) : (Nat.log 2 n) ! ≤ a n := by
  set L := Nat.log 2 n
  have hL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn
  have hLn : L < n := lt_of_lt_of_le L.lt_two_pow_self hL
  have h0 : L ! * (n / 2 ^ L) ≤ S n n := by
    unfold S
    exact Finset.single_le_sum (f := fun k => k ! * (n / 2 ^ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hLn)
  have h1 : 1 ≤ n / 2 ^ L := (Nat.one_le_div_iff (by positivity)).mpr hL
  have h2 : L ! ≤ L ! * (n / 2 ^ L) := Nat.le_mul_of_pos_right _ h1
  unfold a
  omega

theorem superpoly (K : ℕ) : ∀ᶠ n in atTop, n ^ K < a n := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [pow_zero]
    unfold a
    omega
  set M0 := 2 ^ (2 * K) with hM0
  filter_upwards [eventually_ge_atTop (2 ^ (2 * M0 + 1))] with n hn
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (2 * M0 + 1) := by positivity
    omega
  have hL : 2 * M0 + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : n ^ K < 2 ^ ((Nat.log 2 n + 1) * K) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hlt hK.ne'
  have h2 : 2 ^ ((Nat.log 2 n + 1) * K) ≤ M0 ^ (Nat.log 2 n - M0) := by
    rw [hM0, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have : Nat.log 2 n + 1 ≤ 2 * (Nat.log 2 n - M0) := by omega
    calc (Nat.log 2 n + 1) * K ≤ 2 * (Nat.log 2 n - M0) * K := Nat.mul_le_mul_right K this
      _ = 2 * K * (Nat.log 2 n - M0) := by ring
  have h3 : M0 ^ (Nat.log 2 n - M0) ≤ (M0 + 1) ^ (Nat.log 2 n - M0) :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  have h4 := factorial_ge (Nat.log 2 n) M0 (by omega)
  have h5 := a_ge_log n hn0
  exact h1.trans_le (h2.trans (h3.trans (h4.trans h5)))

theorem a_le (n : ℕ) (hn : n ≠ 0) :
    a n ≤ 2 ^ (Nat.log 2 n * Nat.log 2 n + 2 * Nat.log 2 n + 3) := by
  set L := Nat.log 2 n
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hterm : ∀ k, k ! * (n / 2 ^ k) ≤ 2 ^ (L * L) * n := by
    intro k
    by_cases hk : k ≤ L
    · have f1 : k ! ≤ L ! := Nat.factorial_le hk
      have f2 : L ! ≤ L ^ L := Nat.factorial_le_pow L
      have f3 : L ^ L ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left L.lt_two_pow_self.le L
      have f4 : n / 2 ^ k ≤ n := Nat.div_le_self _ _
      rw [← pow_mul] at f3
      exact Nat.mul_le_mul (f1.trans (f2.trans f3)) f4
    · have : n < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.div_eq_of_lt this, mul_zero]; exact Nat.zero_le _
  have hS : S n n ≤ n * (2 ^ (L * L) * n) := by
    unfold S
    calc ∑ k ∈ Finset.range n, k ! * (n / 2 ^ k) ≤ ∑ _k ∈ Finset.range n, 2 ^ (L * L) * n :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = n * (2 ^ (L * L) * n) := by simp
  set X := 2 ^ (L + 1)
  set Y := 2 ^ (L * L)
  have hY : 1 ≤ Y := Nat.one_le_two_pow
  have hX : n ≤ X := hlt.le
  have hfin : 2 ^ (L * L + 2 * L + 3) = 2 * X * X * Y := by
    simp only [X, Y]; ring
  rw [hfin]
  unfold a
  have e1 : n * (Y * n) ≤ X * (Y * X) := Nat.mul_le_mul hX (Nat.mul_le_mul_left _ hX)
  have e2 : X ≤ X * (Y * X) := by
    have : 1 ≤ Y * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  nlinarith

theorem eventually_exp (ε : ℝ) (hε : 0 < ε) : ∃ L0 : ℕ, ∀ L ≥ L0,
    (2 : ℝ) ^ (L * L + 2 * L + 3) < (1 + ε) ^ (2 ^ L) := by
  have hc : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (r := 2) (by norm_num)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < Real.log (1 + ε) / (6 * Real.log 2) by
    positivity)))
  rw [eventually_atTop] at hev
  obtain ⟨L1, hL1⟩ := hev
  refine ⟨max L1 1, fun L hL => ?_⟩
  have h1 := hL1 L (le_of_max_le_left hL)
  have hL1' : 1 ≤ L := le_of_max_le_right hL
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have hQ : ((L * L + 2 * L + 3 : ℕ) : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
    push_cast; nlinarith
  have key : ((L * L + 2 * L + 3 : ℕ) : ℝ) * Real.log 2 < ((2 ^ L : ℕ) : ℝ) * Real.log (1 + ε) := by
    have e : (Real.log (1 + ε) / (6 * Real.log 2)) * (2 : ℝ) ^ L * (6 * Real.log 2) =
        (2 : ℝ) ^ L * Real.log (1 + ε) := by field_simp
    push_cast at hQ ⊢
    calc ((L : ℝ) * L + 2 * L + 3) * Real.log 2 ≤ 6 * (L : ℝ) ^ 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right hQ hl2.le
      _ = (L : ℝ) ^ 2 * (6 * Real.log 2) := by ring
      _ < (Real.log (1 + ε) / (6 * Real.log 2)) * (2 : ℝ) ^ L * (6 * Real.log 2) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (2 : ℝ) ^ L * Real.log (1 + ε) := e
  have l1 : (2 : ℝ) ^ (L * L + 2 * L + 3) =
      Real.exp (((L * L + 2 * L + 3 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have l2 : (1 + ε) ^ (2 ^ L) = Real.exp (((2 ^ L : ℕ) : ℝ) * Real.log (1 + ε)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [l1, l2]
  exact Real.exp_lt_exp.mpr key

theorem subexp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n := by
  obtain ⟨L0, hL0⟩ := eventually_exp ε hε
  filter_upwards [eventually_ge_atTop (2 ^ L0)] with n hn
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ L0 := by positivity
    omega
  have hL : L0 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 := a_le n hn0
  have h2 := hL0 (Nat.log 2 n) hL
  have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h4 : (1 + ε) ^ (2 ^ Nat.log 2 n) ≤ (1 + ε) ^ n :=
    pow_le_pow_right₀ (by linarith) h3
  have h1' : (a n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n * Nat.log 2 n + 2 * Nat.log 2 n + 3) := by
    exact_mod_cast h1
  linarith

end OMA.X_mo_212062

open OMA.X_mo_212062 in
theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  refine ⟨a, a_strictMono, superpoly, subexp, 0, fun p _ hp => ⟨p * 2 ^ p, ?_, a_periodic p hp⟩⟩
  exact Nat.mul_pos hp.pos (by positivity)
