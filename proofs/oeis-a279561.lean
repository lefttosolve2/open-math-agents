import OMAStatements.S_oeis_a279561
import Mathlib

set_option maxHeartbeats 1000000
namespace N279
open Finset

def Q (ρ m k : ℕ) : ℕ := ∑ j ∈ range (k+1), if (k - j) % 3 = ρ then m.choose j else 0
def SS (n x : ℕ) (f : ℕ → ℕ) : ℕ := ∑ y ∈ range (n+1), if 1 ≤ y ∧ y ≤ x then f y else 0
def TT (n x : ℕ) (f : ℕ → ℕ) : ℕ := ∑ y ∈ range (n+1), if y ≤ x then f y else 0
def Bd (n x : ℕ) : ℕ := if x = 0 then 0 else (n+x).choose (x-1)

theorem p2 (e e' : ℕ) (h : e' = e+1) : 2^e' = 2 * 2^e := by subst h; ring
theorem chs (n n' k : ℕ) (h : n' = n+1) : n'.choose (k+1) = n.choose k + n.choose (k+1) := by
  subst h; exact Nat.choose_succ_succ n k

theorem Q_pascal (ρ m m' k : ℕ) (hm : m' = m+1) : Q ρ m' (k+1) = Q ρ m (k+1) + Q ρ m k := by
  subst hm
  unfold Q
  rw [Finset.sum_range_succ' _ (k+1), Finset.sum_range_succ' _ (k+1)]
  have h : ∀ j ∈ range (k+1), (if (k+1-(j+1)) % 3 = ρ then (m+1).choose (j+1) else 0)
      = (if (k+1-(j+1)) % 3 = ρ then m.choose (j+1) else 0) + (if (k - j) % 3 = ρ then m.choose j else 0) := by
    intro j _
    have e : k + 1 - (j + 1) = k - j := by omega
    rw [e, chs m (m+1) j rfl]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right]
  ring

theorem Q_shift (ρ σ m k : ℕ) (hρ : ρ < 3) (hσ : σ = (ρ+1)%3) :
    Q σ m (k+1) = Q ρ m k + (if ρ = 2 then m.choose (k+1) else 0) := by
  subst hσ
  unfold Q
  rw [Finset.sum_range_succ _ (k+1)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e : ((k + 1 - j) % 3 = (ρ+1)%3) = ((k - j) % 3 = ρ) := by
      apply propext; omega
    simp only [e]
  · have e : ((k + 1 - (k + 1)) % 3 = (ρ+1)%3) = (ρ = 2) := by
      apply propext; omega
    simp only [e]

theorem sh0 (m k : ℕ) : Q 1 m (k+1) = Q 0 m k := by
  simpa using Q_shift 0 1 m k (by norm_num) (by norm_num)
theorem sh1 (m k : ℕ) : Q 2 m (k+1) = Q 1 m k := by
  simpa using Q_shift 1 2 m k (by norm_num) (by norm_num)
theorem sh2 (m k : ℕ) : Q 0 m (k+1) = Q 2 m k + m.choose (k+1) := by
  simpa using Q_shift 2 0 m k (by norm_num) (by norm_num)

theorem Q00 (m : ℕ) : Q 0 m 0 = 1 := by simp [Q]
theorem Q10 (m : ℕ) : Q 1 m 0 = 0 := by simp [Q]
theorem Q20 (m : ℕ) : Q 2 m 0 = 0 := by simp [Q]

theorem Q0up (m m' k : ℕ) (h : m' = m+1) : Q 0 m' k = Q 0 m k + Q 1 m k := by
  cases k with
  | zero => rw [Q00, Q00, Q10]
  | succ k => rw [Q_pascal 0 m m' k h, sh0]

theorem Q1up (m m' k : ℕ) (h : m' = m+1) : Q 1 m' k = Q 1 m k + Q 2 m k := by
  cases k with
  | zero => rw [Q10, Q10, Q20]
  | succ k => rw [Q_pascal 1 m m' k h, sh1]

theorem Q_total (m k : ℕ) : Q 0 m k + Q 1 m k + Q 2 m k = ∑ j ∈ range (k+1), m.choose j := by
  unfold Q
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : (k - j) % 3 = 0 ∨ (k - j) % 3 = 1 ∨ (k - j) % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem Q2up (m m' k : ℕ) (h : m' = m+1) : Q 2 m' k + m.choose k = Q 2 m k + Q 0 m k := by
  cases k with
  | zero => rw [Q20, Q20, Q00, Nat.choose_zero_right]
  | succ k =>
    have a := Q_pascal 2 m m' k h
    have b := sh2 m k
    omega

theorem half_symm (n M : ℕ) (h : M = 2*n+1) : M.choose (n+1) = M.choose n := by
  subst h; exact Nat.choose_symm_half n

theorem tot (n : ℕ) : ∀ M, M = 2*n+1 → Q 0 M n + Q 1 M n + Q 2 M n = 4^n := by
  induction n with
  | zero => intro M _; rw [Q00, Q10, Q20]; norm_num
  | succ n ih =>
    intro M hM
    have i := ih (2*n+1) rfl
    have a0 := Q_pascal 0 (2*n+2) M n (by omega)
    have a1 := Q_pascal 1 (2*n+2) M n (by omega)
    have a2 := Q_pascal 2 (2*n+2) M n (by omega)
    have b0 := Q_pascal 0 (2*n+1) (2*n+2) n rfl
    have b1 := Q_pascal 1 (2*n+1) (2*n+2) n rfl
    have b2 := Q_pascal 2 (2*n+1) (2*n+2) n rfl
    have c0 := sh0 (2*n+1) n
    have c1 := sh1 (2*n+1) n
    have c2 := sh2 (2*n+1) n
    have d0 := Q0up (2*n+1) (2*n+2) n rfl
    have d1 := Q1up (2*n+1) (2*n+2) n rfl
    have d2 := Q2up (2*n+1) (2*n+2) n rfl
    have hs := half_symm n (2*n+1) rfl
    have a5 : 4^(n+1) = 4 * 4^n := by ring
    omega

theorem p1 (n : ℕ) : ∀ M, M = 2*n+1 → 3 * Q 1 M n + 1 = 4^n := by
  induction n with
  | zero => intro M _; rw [Q10]; norm_num
  | succ n ih =>
    intro M hM
    have i := ih (2*n+1) rfl
    have t := tot n (2*n+1) rfl
    have a1 := Q_pascal 1 (2*n+2) M n (by omega)
    have a2 := Q_pascal 1 (2*n+1) (2*n+2) n (by omega)
    have a3 := sh0 (2*n+1) n
    have a4 := Q1up (2*n+1) (2*n+2) n (by omega)
    have a5 : 4^(n+1) = 4 * 4^n := by ring
    omega

theorem two_four (n M : ℕ) (h : M = 2*n+1) : 2^M = 2 * 4^n := by
  subst h; rw [pow_succ, pow_mul]; norm_num; ring

theorem SS_zero (n : ℕ) (f : ℕ → ℕ) : SS n 0 f = 0 := by
  unfold SS
  apply Finset.sum_eq_zero
  intro y _
  rw [if_neg (by omega)]

theorem SS_succ (n x : ℕ) (f : ℕ → ℕ) :
    SS n (x+1) f = SS n x f + (if x+1 ≤ n then f (x+1) else 0) := by
  unfold SS
  have h : ∀ y ∈ range (n+1), (if 1 ≤ y ∧ y ≤ x+1 then f y else 0)
      = (if 1 ≤ y ∧ y ≤ x then f y else 0) + (if y = x+1 then f y else 0) := by
    intro y _
    by_cases h1 : y = x+1
    · subst h1
      rw [if_pos (show 1 ≤ x+1 ∧ x+1 ≤ x+1 by omega), if_neg (show ¬ (1 ≤ x+1 ∧ x+1 ≤ x) by omega),
        if_pos rfl, Nat.zero_add]
    · by_cases h2 : 1 ≤ y ∧ y ≤ x
      · have h3 : 1 ≤ y ∧ y ≤ x+1 := ⟨h2.1, by omega⟩
        rw [if_pos h3, if_pos h2, if_neg h1, Nat.add_zero]
      · have h3 : ¬ (1 ≤ y ∧ y ≤ x+1) := by omega
        rw [if_neg h3, if_neg h2, if_neg h1]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hx : x+1 ≤ n
  · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hx]
  · rw [if_neg (fun hh => hx (by have := Finset.mem_range.mp hh; omega)), if_neg hx]

theorem TT_zero (n : ℕ) (f : ℕ → ℕ) : TT n 0 f = f 0 := by
  unfold TT
  have h : ∀ y ∈ range (n+1), (if y ≤ 0 then f y else 0) = (if y = 0 then f y else 0) := by
    intro y _
    by_cases h1 : y = 0
    · subst h1; rw [if_pos (le_refl 0), if_pos rfl]
    · rw [if_neg (by omega), if_neg h1]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

theorem TT_succ (n x : ℕ) (f : ℕ → ℕ) :
    TT n (x+1) f = TT n x f + (if x+1 ≤ n then f (x+1) else 0) := by
  unfold TT
  have h : ∀ y ∈ range (n+1), (if y ≤ x+1 then f y else 0)
      = (if y ≤ x then f y else 0) + (if y = x+1 then f y else 0) := by
    intro y _
    by_cases h1 : y = x+1
    · subst h1
      rw [if_pos (le_refl _), if_neg (show ¬ (x+1 ≤ x) by omega), if_pos rfl, Nat.zero_add]
    · by_cases h2 : y ≤ x
      · rw [if_pos (show y ≤ x+1 by omega), if_pos h2, if_neg h1, Nat.add_zero]
      · rw [if_neg (show ¬ (y ≤ x+1) by omega), if_neg h2, if_neg h1]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hx : x+1 ≤ n
  · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hx]
  · rw [if_neg (fun hh => hx (by have := Finset.mem_range.mp hh; omega)), if_neg hx]

theorem Bd_succ (n x : ℕ) : Bd n (x+1) = (n+x+1).choose x := by
  unfold Bd; rw [if_neg (Nat.succ_ne_zero x)]; rfl

theorem Bpas (n x K : ℕ) (hK : K = n + x) : (K+2).choose x = Bd (n+1) x + (K+1).choose x := by
  subst hK
  cases x with
  | zero => simp [Bd]
  | succ x =>
    rw [Bd_succ, chs (n+1+x+1) (n+(x+1)+2) x (by omega), show n+(x+1)+1 = n+1+x+1 by omega]

section
variable (E Z Ub Pw : ℕ → ℕ → ℕ) (a : ℕ → ℕ)

theorem E_closed (hE0 : ∀ y, E 0 y = 1)
    (hE : ∀ n y, 1 ≤ y → E (n+1) y = E n y + (if y ≤ n then E n y else 0)) :
    ∀ n y, 1 ≤ y → E n y = 2^(n-y) := by
  intro n
  induction n with
  | zero => intro y _; rw [hE0]; simp
  | succ n ih =>
    intro y hy
    rw [hE n y hy, ih y hy]
    by_cases h : y ≤ n
    · rw [if_pos h]
      have e : n+1-y = (n-y)+1 := by omega
      rw [e, pow_succ]; ring
    · rw [if_neg h]
      have e1 : n - y = 0 := by omega
      have e2 : n+1-y = 0 := by omega
      simp [e1, e2]

theorem SSE (n : ℕ) (hEc : ∀ y, 1 ≤ y → E n y = 2^(n-y)) :
    ∀ x, SS n x (E n) + 2^(n - min x n) = 2^n := by
  intro x
  induction x with
  | zero => rw [SS_zero]; simp
  | succ x ih =>
    rw [SS_succ]
    by_cases h : x+1 ≤ n
    · rw [if_pos h, hEc (x+1) (by omega)]
      have e1 : min x n = x := by omega
      have e2 : min (x+1) n = x+1 := by omega
      rw [e1] at ih; rw [e2]
      have e3 : n - x = (n-(x+1))+1 := by omega
      rw [e3, pow_succ] at ih
      omega
    · rw [if_neg h]
      have e1 : min x n = n := by omega
      have e2 : min (x+1) n = n := by omega
      rw [e1] at ih; rw [e2]
      omega

theorem Zc (hE0 : ∀ y, E 0 y = 1)
    (hE : ∀ n y, 1 ≤ y → E (n+1) y = E n y + (if y ≤ n then E n y else 0))
    (hZ0 : ∀ x, Z 0 x = 1) (hZ : ∀ n x, Z (n+1) x = Z n x + SS n x (E n)) :
    ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n := by
  intro n
  induction n with
  | zero =>
    intro x
    have e : min x 0 = 0 := by omega
    rw [hZ0, e]; norm_num
  | succ n ih =>
    intro x
    rw [hZ]
    have h1 := ih x
    have h2 := SSE E n (E_closed E hE0 hE n) x
    by_cases h : x ≤ n
    · have e1 : min x n = x := by omega
      have e2 : min x (n+1) = x := by omega
      rw [e1] at h1 h2; rw [e2]
      have e3 : n+1-x = (n-x)+1 := by omega
      have e4 := p2 (n-x) (n+1-x) e3
      have e5 := p2 n (n+1) rfl
      omega
    · have e1 : min x n = n := by omega
      have e2 : min x (n+1) = n+1 := by omega
      rw [e1] at h1 h2; rw [e2]
      have e4 : n - n = 0 := Nat.sub_self n
      have e5 : n+1-(n+1) = 0 := Nat.sub_self (n+1)
      have e6 := p2 n (n+1) rfl
      rw [e4] at h1 h2; rw [e5]
      simp only [pow_zero] at h1 h2 ⊢
      omega

theorem Zc' (hZc : ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n) (n x : ℕ) (h : x ≤ n) :
    Z n x + 2^(n-x) + x = 1 + 2^n := by
  have h1 := hZc n x
  have e1 : min x n = x := by omega
  rw [e1] at h1; exact h1

theorem Zconst (hZc : ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n) (n x : ℕ) (h : n ≤ x) :
    Z n x = Z n n := by
  have h1 := hZc n x
  have h2 := hZc n n
  have e1 : min x n = n := by omega
  have e2 : min n n = n := by omega
  rw [e1] at h1; rw [e2] at h2; omega

theorem PwC (hP0 : ∀ x, Pw 0 x = 1) (hP : ∀ n x, Pw (n+1) x = TT n x (Pw n)) :
    ∀ n x, x ≤ n → Pw n x + Bd n x = (n+x).choose x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain rfl : x = 0 := by omega
    rw [hP0]; simp [Bd]
  | succ n ih =>
    intro x
    induction x with
    | zero =>
      intro _
      rw [hP, TT_zero]
      have := ih 0 (by omega)
      simp [Bd] at this ⊢
      exact this
    | succ x ihx =>
      intro hx
      have A1 := ihx (by omega)
      obtain ⟨K, hK⟩ : ∃ K, K = n + x := ⟨_, rfl⟩
      have A2 := Bpas n x K hK
      have A3 := chs (K+1) (K+2) x rfl
      have r1 := hP n (x+1)
      have r2 := hP n x
      have r3 := TT_succ n x (Pw n)
      have k1 : n+1+x = K+1 := by omega
      have k3 : n+1+(x+1) = K+2 := by omega
      rw [k1] at A1
      rw [Bd_succ, show n+1+x+1 = K+2 by omega, k3]
      by_cases h : x+1 ≤ n
      · rw [if_pos h] at r3
        have A4 := ih (x+1) h
        rw [Bd_succ, show n+x+1 = K+1 by omega, show n+(x+1) = K+1 by omega] at A4
        omega
      · rw [if_neg h] at r3
        have A5 := half_symm n (K+1) (by omega)
        obtain rfl : x = n := by omega
        omega

theorem Uconst (hZc : ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n)
    (hU : ∀ n x, Ub (n+1) x = Z n x + SS n x (Ub n)) (n : ℕ) :
    Ub (n+1) (n+1) = Ub (n+1) n := by
  rw [hU n (n+1), hU n n, SS_succ, if_neg (by omega), Zconst Z hZc n (n+1) (by omega)]
  rfl

theorem CF (hZc : ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n)
    (hZ0 : ∀ x, Z 0 x = 1)
    (hU : ∀ n x, Ub (n+1) x = Z n x + SS n x (Ub n)) :
    ∀ m x n M D, n = m+1 → x ≤ m → M = n + x → x + D = n →
      3 * Ub n x + 2^D + 3*(Q 0 M x + Q 1 M x) = 3 + 2^M + 3 * M.choose x := by
  intro m
  induction m with
  | zero =>
    intro x n M D hn hx hM hD
    obtain rfl : x = 0 := by omega
    subst hn; subst hM
    obtain rfl : D = 1 := by omega
    rw [hU 0 0, hZ0, SS_zero, Q00, Q10]
    norm_num
  | succ m ih =>
    intro x
    induction x with
    | zero =>
      intro n M D hn _ hM hD
      subst hn
      obtain rfl : M = m+1+1 := by omega
      obtain rfl : D = m+1+1 := by omega
      have z := Zc' Z hZc (m+1) 0 (by omega)
      rw [Nat.sub_zero] at z
      rw [hU (m+1) 0, SS_zero, Q00, Q10, Nat.choose_zero_right]
      omega
    | succ x ihx =>
      intro n M D hn hx hM hD
      subst hn
      obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      obtain ⟨K, hK⟩ : ∃ K, K = m + x := ⟨_, rfl⟩
      obtain rfl : M = K + 3 := by omega
      have u1 := hU (m+1) (x+1)
      have u2 := hU (m+1) x
      have u3 := SS_succ (m+1) x (Ub (m+1))
      rw [if_pos hx] at u3
      have z1 := Zc' Z hZc (m+1) (x+1) hx
      have z2 := Zc' Z hZc (m+1) x (by omega)
      rw [show m+1-(x+1) = d by omega] at z1
      rw [show m+1-x = d+1 by omega] at z2
      have q0 := Q_pascal 0 (K+2) (K+3) x rfl
      have q1 := Q_pascal 1 (K+2) (K+3) x rfl
      have c1 := chs (K+2) (K+3) x rfl
      have w1 := p2 (K+2) (K+3) rfl
      have w2 := p2 d (d+1) rfl
      have w3 := p2 (d+1) (d+2) rfl
      by_cases h : x+1 ≤ m
      · have I1 := ihx (m+1+1) (K+2) (d+2) rfl (by omega) (by omega) (by omega)
        have I2 := ih (x+1) (m+1) (K+2) d rfl h (by omega) (by omega)
        omega
      · obtain rfl : x = m := by omega
        have hd : d = 0 := by omega
        have t0 : 2^d = 1 := by rw [hd, pow_zero]
        have I1 := ihx (x+1+1) (K+2) (d+2) rfl (by omega) (by omega) (by omega)
        have I2 := ih x (x+1) (K+1) (d+1) rfl (le_refl x) (by omega) (by omega)
        have uc := Uconst Z Ub hZc hU x
        have q0' := Q_pascal 0 (K+1) (K+2) x rfl
        have q1' := Q_pascal 1 (K+1) (K+2) x rfl
        have s0 := sh2 (K+1) x
        have s1 := sh0 (K+1) x
        have t := tot x (K+1) (by omega)
        have p := p1 x (K+1) (by omega)
        have c2 := chs (K+1) (K+2) x rfl
        have c3 := half_symm x (K+1) (by omega)
        have w4 := p2 (K+1) (K+2) rfl
        have w5 := two_four x (K+1) (by omega)
        omega

theorem Key (hZc : ∀ n x, Z n x + 2^(n - min x n) + min x n = 1 + 2^n)
    (hZ0 : ∀ x, Z 0 x = 1)
    (hU : ∀ n x, Ub (n+1) x = Z n x + SS n x (Ub n)) (k : ℕ) :
    Ub (k+1+1) k = (2*k+2).choose k := by
  have c := CF Z Ub hZc hZ0 hU (k+1) k (k+1+1) (2*k+2) 2 rfl (by omega) (by omega) (by omega)
  have q0 := Q0up (2*k+1) (2*k+2) k rfl
  have q1 := Q1up (2*k+1) (2*k+2) k rfl
  have t := tot k (2*k+1) rfl
  have p := p1 k (2*k+1) rfl
  have w := two_four k (2*k+1) rfl
  have w' := p2 (2*k+1) (2*k+2) rfl
  omega

theorem numeric
    (hE0 : ∀ y, E 0 y = 1)
    (hE : ∀ n y, 1 ≤ y → E (n+1) y = E n y + (if y ≤ n then E n y else 0))
    (hZ0 : ∀ x, Z 0 x = 1)
    (hZ : ∀ n x, Z (n+1) x = Z n x + SS n x (E n))
    (hU0 : ∀ x, Ub 0 x = 1)
    (hU : ∀ n x, Ub (n+1) x = Z n x + SS n x (Ub n))
    (hP0 : ∀ x, Pw 0 x = 1)
    (hP : ∀ n x, Pw (n+1) x = TT n x (Pw n))
    (ha0 : a 0 = 1) (ha : ∀ n, a (n+1) = a n + n * Pw n n) : ∀ n, a n = Ub n n := by
  have hZc := Zc E Z hE0 hE hZ0 hZ
  intro n
  induction n with
  | zero => rw [ha0, hU0]
  | succ n ih =>
    rw [ha n, ih]
    cases n with
    | zero =>
      rw [hU 0 1, hU0, hZ0]
      simp [SS]
    | succ k =>
      have u1 := hU (k+1) (k+1+1)
      have u2 := hU (k+1) k
      have s1 := SS_succ (k+1) (k+1) (Ub (k+1))
      have s2 := SS_succ (k+1) k (Ub (k+1))
      rw [if_neg (by omega)] at s1
      rw [if_pos (by omega)] at s2
      have z1 := Zconst Z hZc (k+1) (k+1+1) (by omega)
      have z2 := hZc (k+1) k
      have z3 := hZc (k+1) (k+1)
      rw [show min k (k+1) = k by omega, show k+1-k = 1 by omega] at z2
      rw [show min (k+1) (k+1) = k+1 by omega, show k+1-(k+1) = 0 by omega] at z3
      have ky := Key Z Ub hZc hZ0 hU k
      have b := PwC Pw hP0 hP (k+1) (k+1) (le_refl _)
      rw [Bd_succ, show k+1+k+1 = 2*k+2 by omega, show k+1+(k+1) = 2*k+2 by omega] at b
      have cs := Nat.choose_succ_right_eq (2*k+2) k
      rw [show 2*k+2-k = k+2 by omega] at cs
      have h3 : (k+1) * Pw (k+1) (k+1) + (k+1) * (2*k+2).choose k = (2*k+2).choose (k+1) * (k+1) := by
        rw [← Nat.mul_add, b, Nat.mul_comm]
      have h4 : (2*k+2).choose k * (k+2) = (k+1) * (2*k+2).choose k + (2*k+2).choose k := by ring
      norm_num at z2 z3
      omega
end
end N279

namespace C279
open OMA.S_oeis_a279561

def sn {n : ℕ} (e : Fin n → ℕ) (y : ℕ) : Fin (n+1) → ℕ :=
  fun i => if h : i.val < n then e ⟨i.val, h⟩ else y

theorem sn_cast {n : ℕ} (e : Fin n → ℕ) (y : ℕ) (i : Fin n) : sn e y i.castSucc = e i := by
  have h : (i.castSucc).val < n := i.isLt
  exact (dif_pos h).trans rfl

theorem sn_last {n : ℕ} (e : Fin n → ℕ) (y : ℕ) : sn e y (Fin.last n) = y :=
  dif_neg (Nat.lt_irrefl n)

theorem sn_init {n : ℕ} (e' : Fin (n+1) → ℕ) :
    sn (fun i : Fin n => e' i.castSucc) (e' (Fin.last n)) = e' := by
  funext i
  by_cases h : i.val < n
  · exact (dif_pos h).trans (congrArg e' (Fin.ext rfl))
  · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; show i.val = n; omega)
    subst hi
    exact dif_neg h

theorem ccs {n : ℕ} {i j : Fin n} : i.castSucc < j.castSucc ↔ i < j := Iff.rfl

theorem cl {n : ℕ} (i : Fin n) : i.castSucc < Fin.last n := by
  rw [Fin.lt_def]; exact i.isLt

theorem lower {n : ℕ} (i : Fin (n+1)) (h : i.val < n) : ∃ i' : Fin n, i = i'.castSucc :=
  ⟨⟨i.val, h⟩, Fin.ext rfl⟩

theorem toplast {n : ℕ} (i : Fin (n+1)) (h : ¬ i.val < n) : i = Fin.last n :=
  Fin.ext (by have := i.isLt; show i.val = n; omega)

theorem mem_inv {n : ℕ} (e : Fin n → ℕ) : e ∈ invSeq n ↔ ∀ i : Fin n, e i ≤ i.val := by
  unfold invSeq
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    have := Finset.mem_range.mp (h i)
    omega
  · intro h i
    exact Finset.mem_range.mpr (by have := h i; omega)

theorem mem_sn {n : ℕ} (e : Fin n → ℕ) (y : ℕ) : sn e y ∈ invSeq (n+1) ↔ e ∈ invSeq n ∧ y ≤ n := by
  rw [mem_inv, mem_inv]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      rw [sn_cast] at this
      exact this
    · have := h (Fin.last n)
      rw [sn_last] at this
      exact this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < n
    · obtain ⟨i', rfl⟩ := lower i hi
      rw [sn_cast]
      exact h1 i'
    · have := toplast i hi
      subst this
      rw [sn_last]
      exact h2

open Classical in
noncomputable def cnt (n : ℕ) (P : (Fin n → ℕ) → Prop) : ℕ :=
  ∑ e ∈ invSeq n, if P e then 1 else 0

theorem cnt_eq (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P] :
    ((invSeq n).filter P).card = cnt n P := by
  unfold cnt
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hp : P e
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]

theorem cnt_congr {n : ℕ} {P Q : (Fin n → ℕ) → Prop} (h : ∀ e ∈ invSeq n, (P e ↔ Q e)) :
    cnt n P = cnt n Q := by
  unfold cnt
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : P e
  · rw [if_pos hp, if_pos ((h e he).mp hp)]
  · rw [if_neg hp, if_neg (fun q => hp ((h e he).mpr q))]

theorem cnt_false {n : ℕ} {P : (Fin n → ℕ) → Prop} (h : ∀ e ∈ invSeq n, ¬ P e) : cnt n P = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro e he
  rw [if_neg (h e he)]

theorem cnt_zero (P : (Fin 0 → ℕ) → Prop) (h : ∀ e, P e) : cnt 0 P = 1 := by
  unfold cnt
  refine (Finset.sum_congr rfl (fun e _ => if_pos (h e))).trans ?_
  simp [invSeq, Fintype.card_piFinset]

theorem cnt_snoc (n : ℕ) (P : (Fin (n+1) → ℕ) → Prop) :
    cnt (n+1) P = ∑ y ∈ Finset.range (n+1), cnt n (fun e => P (sn e y)) := by
  classical
  have h1 : ∑ e' ∈ invSeq (n+1), (if P e' then 1 else 0)
      = ∑ p ∈ invSeq n ×ˢ Finset.range (n+1), (if P (sn p.1 p.2) then 1 else 0) := by
    refine Finset.sum_nbij' (fun e' => ((fun i : Fin n => e' i.castSucc), e' (Fin.last n)))
      (fun p => sn p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro e' he'
      have h := (mem_sn (fun i : Fin n => e' i.castSucc) (e' (Fin.last n))).mp
        (by rw [sn_init]; exact he')
      exact Finset.mem_product.mpr ⟨h.1, Finset.mem_range.mpr (by have := h.2; omega)⟩
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      exact (mem_sn p.1 p.2).mpr ⟨hp'.1, by have := Finset.mem_range.mp hp'.2; omega⟩
    · intro e' _
      exact sn_init e'
    · intro p _
      exact Prod.ext (funext fun i => sn_cast p.1 p.2 i) (sn_last p.1 p.2)
    · intro e' _
      show (if P e' then 1 else 0)
        = (if P (sn (fun i : Fin n => e' i.castSucc) (e' (Fin.last n))) then 1 else 0)
      rw [sn_init]
  exact h1.trans (Finset.sum_product_right _ _ _)

abbrev PA {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e j < e i ∧ e j ≠ e k
abbrev PB {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i < e j ∧ e k < e j ∧ e i ≠ e k
abbrev Mono {n : ℕ} (e : Fin n → ℕ) : Prop := ∀ i j : Fin n, i < j → e i ≤ e j
abbrev Le {n : ℕ} (x : ℕ) (e : Fin n → ℕ) : Prop := ∀ i : Fin n, e i ≤ x
abbrev Two {n : ℕ} (y : ℕ) (e : Fin n → ℕ) : Prop := ∀ i : Fin n, e i = 0 ∨ e i = y
abbrev NZ {n : ℕ} (e : Fin n → ℕ) : Prop := ∀ i j : Fin n, e i ≠ 0 → e j ≠ 0 → e i = e j

theorem trip {n : ℕ} (e : Fin n → ℕ) (y : ℕ) (R : ℕ → ℕ → ℕ → Prop) :
    (∃ i j k : Fin (n+1), i < j ∧ j < k ∧ R (sn e y i) (sn e y j) (sn e y k))
      ↔ ((∃ i j k : Fin n, i < j ∧ j < k ∧ R (e i) (e j) (e k))
          ∨ (∃ i j : Fin n, i < j ∧ R (e i) (e j) y)) := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hR⟩
    have hj : j.val < n := by
      have h1 := k.isLt
      have h2 := Fin.lt_def.mp hjk
      omega
    have hi : i.val < n := by
      have h2 := Fin.lt_def.mp hij
      omega
    obtain ⟨i', rfl⟩ := lower i hi
    obtain ⟨j', rfl⟩ := lower j hj
    by_cases hk : k.val < n
    · obtain ⟨k', rfl⟩ := lower k hk
      simp only [sn_cast] at hR
      exact Or.inl ⟨i', j', k', ccs.mp hij, ccs.mp hjk, hR⟩
    · have hk' := toplast k hk
      subst hk'
      simp only [sn_cast, sn_last] at hR
      exact Or.inr ⟨i', j', ccs.mp hij, hR⟩
  · rintro (⟨i, j, k, hij, hjk, hR⟩ | ⟨i, j, hij, hR⟩)
    · refine ⟨i.castSucc, j.castSucc, k.castSucc, ccs.mpr hij, ccs.mpr hjk, ?_⟩
      simp only [sn_cast]
      exact hR
    · refine ⟨i.castSucc, j.castSucc, Fin.last n, ccs.mpr hij, cl j, ?_⟩
      simp only [sn_cast, sn_last]
      exact hR

theorem PA_sn {n : ℕ} {e : Fin n → ℕ} {y : ℕ} :
    PA (sn e y) ↔ PA e ∧ ¬ ∃ i j : Fin n, i < j ∧ e j < e i ∧ e j ≠ y :=
  (not_congr (trip e y (fun a b c => b < a ∧ b ≠ c))).trans not_or

theorem PB_sn {n : ℕ} {e : Fin n → ℕ} {y : ℕ} :
    PB (sn e y) ↔ PB e ∧ ¬ ∃ i j : Fin n, i < j ∧ e i < e j ∧ y < e j ∧ e i ≠ y :=
  (not_congr (trip e y (fun a b c => a < b ∧ c < b ∧ a ≠ c))).trans not_or

theorem Le_sn {n : ℕ} {e : Fin n → ℕ} {x y : ℕ} : Le x (sn e y) ↔ Le x e ∧ y ≤ x := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      rw [sn_cast] at this
      exact this
    · have := h (Fin.last n)
      rw [sn_last] at this
      exact this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < n
    · obtain ⟨i', rfl⟩ := lower i hi
      rw [sn_cast]
      exact h1 i'
    · have := toplast i hi
      subst this
      rw [sn_last]
      exact h2

theorem Two_sn {n : ℕ} {e : Fin n → ℕ} {c y : ℕ} : Two c (sn e y) ↔ Two c e ∧ (y = 0 ∨ y = c) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      rw [sn_cast] at this
      exact this
    · have := h (Fin.last n)
      rw [sn_last] at this
      exact this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < n
    · obtain ⟨i', rfl⟩ := lower i hi
      rw [sn_cast]
      exact h1 i'
    · have := toplast i hi
      subst this
      rw [sn_last]
      exact h2

theorem Mono_sn {n : ℕ} {e : Fin n → ℕ} {y : ℕ} : Mono (sn e y) ↔ Mono e ∧ Le y e := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h i.castSucc j.castSucc (ccs.mpr hij)
      simp only [sn_cast] at this
      exact this
    · have := h i.castSucc (Fin.last n) (cl i)
      simp only [sn_cast, sn_last] at this
      exact this
  · rintro ⟨h1, h2⟩ i j hij
    have hi : i.val < n := by
      have h1 := j.isLt
      have h2 := Fin.lt_def.mp hij
      omega
    obtain ⟨i', rfl⟩ := lower i hi
    by_cases hj : j.val < n
    · obtain ⟨j', rfl⟩ := lower j hj
      simp only [sn_cast]
      exact h1 i' j' (ccs.mp hij)
    · have := toplast j hj
      subst this
      simp only [sn_cast, sn_last]
      exact h2 i'

theorem NZ_sn {n : ℕ} {e : Fin n → ℕ} {y : ℕ} :
    NZ (sn e y) ↔ NZ e ∧ (y = 0 ∨ Two y e) := by
  constructor
  · intro h
    refine ⟨fun i j a b => ?_, ?_⟩
    · have := h i.castSucc j.castSucc
      simp only [sn_cast] at this
      exact this a b
    · by_cases hy : y = 0
      · exact Or.inl hy
      · refine Or.inr (fun i => ?_)
        by_cases hi : e i = 0
        · exact Or.inl hi
        · have := h i.castSucc (Fin.last n)
          simp only [sn_cast, sn_last] at this
          exact Or.inr (this hi hy)
  · rintro ⟨h1, h2⟩ i j
    by_cases hi : i.val < n
    · obtain ⟨i', rfl⟩ := lower i hi
      by_cases hj : j.val < n
      · obtain ⟨j', rfl⟩ := lower j hj
        simp only [sn_cast]
        exact h1 i' j'
      · have := toplast j hj
        subst this
        simp only [sn_cast, sn_last]
        intro a b
        rcases h2 with h2 | h2
        · exact absurd h2 b
        · rcases h2 i' with h | h
          · exact absurd h a
          · exact h
    · have := toplast i hi
      subst this
      by_cases hj : j.val < n
      · obtain ⟨j', rfl⟩ := lower j hj
        simp only [sn_cast, sn_last]
        intro a b
        rcases h2 with h2 | h2
        · exact absurd h2 a
        · rcases h2 j' with h | h
          · exact absurd h b
          · exact h.symm
      · have := toplast j hj
        subst this
        intro _ _
        rfl

theorem Two_NZ {n : ℕ} {e : Fin n → ℕ} {y : ℕ} (hT : Two y e) : NZ e := by
  intro i j hi hj
  rcases hT i with a | a
  · exact absurd a hi
  · rcases hT j with b | b
    · exact absurd b hj
    · rw [a, b]

theorem NZ_PB {n : ℕ} {e : Fin n → ℕ} (hN : NZ e) : PB e := by
  rintro ⟨i, j, k, _, _, h1, h2, h3⟩
  by_cases hk : e k = 0
  · by_cases hi : e i = 0
    · exact h3 (hi.trans hk.symm)
    · have := hN i j hi (by omega)
      omega
  · have := hN j k (by omega) hk
    omega

theorem NZ_no {n : ℕ} {e : Fin n → ℕ} (hN : NZ e) :
    ¬ ∃ i j : Fin n, i < j ∧ e i < e j ∧ 0 < e j ∧ e i ≠ 0 := by
  rintro ⟨i, j, _, h1, h2, h3⟩
  have := hN i j h3 (by omega)
  omega

theorem zero_first {n : ℕ} {e : Fin n → ℕ} (he : e ∈ invSeq n) (p : Fin n) :
    ∃ o : Fin n, e o = 0 ∧ (0 < p.val → o < p) := by
  refine ⟨⟨0, by have := p.isLt; omega⟩, ?_, ?_⟩
  · have := (mem_inv e).mp he ⟨0, by have := p.isLt; omega⟩
    exact Nat.le_zero.mp this
  · intro hp
    exact Fin.lt_def.mpr hp

theorem no_NZ {n : ℕ} {e : Fin n → ℕ} (he : e ∈ invSeq n) (hB : PB e)
    (hno : ¬ ∃ i j : Fin n, i < j ∧ e i < e j ∧ 0 < e j ∧ e i ≠ 0) : NZ e := by
  have aux : ∀ p q : Fin n, p < q → e p ≠ 0 → e q ≠ 0 → e p = e q := by
    intro p q hpq hp hq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact hno ⟨p, q, hpq, h1, by omega, hp⟩
    · obtain ⟨o, ho, hop⟩ := zero_first he p
      have hpv := (mem_inv e).mp he p
      exact hB ⟨o, p, q, hop (by omega), hpq, by omega, h1, by omega⟩
  intro i j hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact aux i j h hi hj
  · rw [h]
  · exact (aux j i h hj hi).symm

theorem no_Le {n : ℕ} {e : Fin n → ℕ} {y : ℕ} (he : e ∈ invSeq n) (hy : 1 ≤ y)
    (hno : ¬ ∃ i j : Fin n, i < j ∧ e i < e j ∧ y < e j ∧ e i ≠ y) : Le y e := by
  intro j
  by_contra hj
  obtain ⟨o, ho, hoj⟩ := zero_first he j
  have hjv := (mem_inv e).mp he j
  exact hno ⟨o, j, hoj (by omega), by omega, by omega, by omega⟩

theorem Le_no {n : ℕ} {e : Fin n → ℕ} {y : ℕ} (hL : Le y e) :
    ¬ ∃ i j : Fin n, i < j ∧ e i < e j ∧ y < e j ∧ e i ≠ y := by
  rintro ⟨i, j, _, _, h2, _⟩
  have := hL j
  omega

theorem inv_Le {n : ℕ} {e : Fin n → ℕ} (he : e ∈ invSeq n) : Le n e := by
  intro i
  have := (mem_inv e).mp he i
  have := i.isLt
  omega

theorem Mono_PA {n : ℕ} {e : Fin n → ℕ} (hM : Mono e) : PA e := by
  rintro ⟨i, j, k, hij, _, h, _⟩
  have := hM i j hij
  omega

theorem Mono_no {n : ℕ} {e : Fin n → ℕ} (hM : Mono e) (y : ℕ) :
    ¬ ∃ i j : Fin n, i < j ∧ e j < e i ∧ e j ≠ y := by
  rintro ⟨i, j, hij, h, _⟩
  have := hM i j hij
  omega

theorem desc_val {n : ℕ} {e : Fin n → ℕ} (he : e ∈ invSeq n) (hA : PA e) (hM : ¬ Mono e) :
    ∃ v : ℕ, v ≤ n ∧ ∀ y : ℕ, (¬ ∃ i j : Fin n, i < j ∧ e j < e i ∧ e j ≠ y) ↔ y = v := by
  have hM' : ∃ i j : Fin n, i < j ∧ e j < e i := by
    by_contra hc
    apply hM
    intro i j hij
    by_contra hle
    exact hc ⟨i, j, hij, by omega⟩
  obtain ⟨i, j, hij, hlt⟩ := hM'
  refine ⟨e j, ?_, fun y => ⟨fun hno => ?_, fun hy => ?_⟩⟩
  · have := (mem_inv e).mp he j
    have := j.isLt
    omega
  · by_contra hne
    exact hno ⟨i, j, hij, hlt, fun h => hne h.symm⟩
  · subst hy
    rintro ⟨i', j', hij', hlt', hne'⟩
    rcases lt_trichotomy j j' with h | h | h
    · exact hA ⟨i, j, j', hij, h, hlt, fun h' => hne' h'.symm⟩
    · subst h
      exact hne' rfl
    · exact hA ⟨i', j', j, hij', h, hlt', hne'⟩

/-! The recurrences. -/

theorem E_rec (n c : ℕ) (hc : 1 ≤ c) :
    cnt (n+1) (Two c) = cnt n (Two c) + (if c ≤ n then cnt n (Two c) else 0) := by
  have hper : ∀ y ∈ Finset.range (n+1), cnt n (fun e => Two c (sn e y))
      = (if y = 0 then cnt n (Two c) else 0) + (if y = c then cnt n (Two c) else 0) := by
    intro y _
    by_cases h0 : y = 0
    · subst h0
      rw [if_pos rfl, if_neg (by omega)]
      refine Eq.trans ?_ (Nat.add_zero _).symm
      exact cnt_congr (fun e _ => Two_sn.trans ⟨fun h => h.1, fun h => ⟨h, Or.inl rfl⟩⟩)
    · by_cases hyc : y = c
      · subst hyc
        rw [if_neg h0, if_pos rfl, Nat.zero_add]
        exact cnt_congr (fun e _ => Two_sn.trans ⟨fun h => h.1, fun h => ⟨h, Or.inr rfl⟩⟩)
      · rw [if_neg h0, if_neg hyc]
        refine cnt_false (fun e _ h => ?_)
        rcases (Two_sn.mp h).2 with h' | h'
        · exact h0 h'
        · exact hyc h'
  refine (cnt_snoc n _).trans ?_
  refine (Finset.sum_congr rfl hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (Nat.succ_pos n))]
  by_cases h : c ≤ n
  · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos h]
  · rw [if_neg (fun hh => h (by have := Finset.mem_range.mp hh; omega)), if_neg h]

theorem Z_rec (n x : ℕ) :
    cnt (n+1) (fun e => NZ e ∧ Le x e)
      = cnt n (fun e => NZ e ∧ Le x e) + N279.SS n x (fun y => cnt n (Two y)) := by
  have hper : ∀ y ∈ Finset.range (n+1), cnt n (fun e => NZ (sn e y) ∧ Le x (sn e y))
      = (if y = 0 then cnt n (fun e => NZ e ∧ Le x e) else 0)
        + (if 1 ≤ y ∧ y ≤ x then cnt n (Two y) else 0) := by
    intro y _
    by_cases h0 : y = 0
    · subst h0
      rw [if_pos rfl, if_neg (by omega)]
      refine Eq.trans ?_ (Nat.add_zero _).symm
      refine cnt_congr (fun e _ => ⟨?_, ?_⟩)
      · rintro ⟨h1, h2⟩
        exact ⟨(NZ_sn.mp h1).1, (Le_sn.mp h2).1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨NZ_sn.mpr ⟨h1, Or.inl rfl⟩, Le_sn.mpr ⟨h2, Nat.zero_le x⟩⟩
    · by_cases hyx : y ≤ x
      · rw [if_neg h0, if_pos ⟨by omega, hyx⟩, Nat.zero_add]
        refine cnt_congr (fun e _ => ⟨?_, ?_⟩)
        · rintro ⟨h1, _⟩
          rcases (NZ_sn.mp h1).2 with h | h
          · exact absurd h h0
          · exact h
        · intro hT
          refine ⟨NZ_sn.mpr ⟨Two_NZ hT, Or.inr hT⟩, Le_sn.mpr ⟨fun i => ?_, hyx⟩⟩
          rcases hT i with h | h <;> omega
      · rw [if_neg h0, if_neg (fun h => hyx h.2)]
        refine cnt_false (fun e _ h => ?_)
        exact hyx (Le_sn.mp h.2).2
  refine (cnt_snoc n _).trans ?_
  refine (Finset.sum_congr rfl hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.succ_pos n))]
  rfl

theorem U_rec (n x : ℕ) :
    cnt (n+1) (fun e => PB e ∧ Le x e)
      = cnt n (fun e => NZ e ∧ Le x e) + N279.SS n x (fun y => cnt n (fun e => PB e ∧ Le y e)) := by
  have hper : ∀ y ∈ Finset.range (n+1), cnt n (fun e => PB (sn e y) ∧ Le x (sn e y))
      = (if y = 0 then cnt n (fun e => NZ e ∧ Le x e) else 0)
        + (if 1 ≤ y ∧ y ≤ x then cnt n (fun e => PB e ∧ Le y e) else 0) := by
    intro y _
    by_cases h0 : y = 0
    · subst h0
      rw [if_pos rfl, if_neg (by omega)]
      refine Eq.trans ?_ (Nat.add_zero _).symm
      refine cnt_congr (fun e he => ⟨?_, ?_⟩)
      · rintro ⟨h1, h2⟩
        obtain ⟨hB, hno⟩ := PB_sn.mp h1
        exact ⟨no_NZ he hB hno, (Le_sn.mp h2).1⟩
      · rintro ⟨hN, hL⟩
        exact ⟨PB_sn.mpr ⟨NZ_PB hN, NZ_no hN⟩, Le_sn.mpr ⟨hL, Nat.zero_le x⟩⟩
    · by_cases hyx : y ≤ x
      · rw [if_neg h0, if_pos ⟨by omega, hyx⟩, Nat.zero_add]
        refine cnt_congr (fun e he => ⟨?_, ?_⟩)
        · rintro ⟨h1, _⟩
          obtain ⟨hB, hno⟩ := PB_sn.mp h1
          exact ⟨hB, no_Le he (by omega) hno⟩
        · rintro ⟨hB, hL⟩
          exact ⟨PB_sn.mpr ⟨hB, Le_no hL⟩, Le_sn.mpr ⟨fun i => le_trans (hL i) hyx, hyx⟩⟩
      · rw [if_neg h0, if_neg (fun h => hyx h.2)]
        refine cnt_false (fun e _ h => ?_)
        exact hyx (Le_sn.mp h.2).2
  refine (cnt_snoc n _).trans ?_
  refine (Finset.sum_congr rfl hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.succ_pos n))]
  rfl

theorem P_rec (n x : ℕ) :
    cnt (n+1) (fun e => Mono e ∧ Le x e)
      = N279.TT n x (fun y => cnt n (fun e => Mono e ∧ Le y e)) := by
  have hper : ∀ y ∈ Finset.range (n+1), cnt n (fun e => Mono (sn e y) ∧ Le x (sn e y))
      = (if y ≤ x then cnt n (fun e => Mono e ∧ Le y e) else 0) := by
    intro y _
    by_cases hyx : y ≤ x
    · rw [if_pos hyx]
      refine cnt_congr (fun e _ => ⟨?_, ?_⟩)
      · rintro ⟨h1, _⟩
        exact Mono_sn.mp h1
      · rintro ⟨hM, hL⟩
        exact ⟨Mono_sn.mpr ⟨hM, hL⟩, Le_sn.mpr ⟨fun i => le_trans (hL i) hyx, hyx⟩⟩
    · rw [if_neg hyx]
      refine cnt_false (fun e _ h => ?_)
      exact hyx (Le_sn.mp h.2).2
  refine (cnt_snoc n _).trans ?_
  exact Finset.sum_congr rfl hper

theorem A_rec (n : ℕ) :
    cnt (n+1) PA = cnt n PA + n * cnt n (fun e => Mono e ∧ Le n e) := by
  classical
  have h1 : ∀ y ∈ Finset.range (n+1), cnt n (fun e => PA (sn e y))
      = ∑ e ∈ invSeq n,
          (if (PA e ∧ ¬ ∃ i j : Fin n, i < j ∧ e j < e i ∧ e j ≠ y) then 1 else 0) := by
    intro y _
    unfold cnt
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : PA (sn e y)
    · rw [if_pos h, if_pos (PA_sn.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (PA_sn.mpr h'))]
  refine (cnt_snoc n _).trans ?_
  refine (Finset.sum_congr rfl h1).trans ?_
  rw [Finset.sum_comm]
  unfold cnt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hA : PA e
  · by_cases hM : Mono e
    · refine (Finset.sum_congr rfl (fun y _ => if_pos ⟨hA, Mono_no hM y⟩)).trans ?_
      rw [if_pos hA, if_pos ⟨hM, inv_Le he⟩, Finset.sum_const, Finset.card_range] <;> simp <;> omega
    · obtain ⟨v, hv, hiff⟩ := desc_val he hA hM
      refine (Finset.sum_congr rfl (g := fun y => if y = v then 1 else 0) (fun y _ => ?_)).trans ?_
      · show (if _ then 1 else 0) = (if y = v then 1 else 0)
        by_cases hy : y = v
        · rw [if_pos hy, if_pos ⟨hA, (hiff y).mpr hy⟩]
        · rw [if_neg hy, if_neg (fun h => hy ((hiff y).mp h.2))]
      · rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)), if_pos hA,
          if_neg (fun h => hM h.1)] <;> omega
  · refine (Finset.sum_congr rfl (fun y _ => if_neg (fun h => hA h.1))).trans ?_
    rw [if_neg hA, if_neg (fun h => hA (Mono_PA h.1)), Finset.sum_const] <;> simp

theorem a_eq (n : ℕ) : a n = cnt n PA := by
  unfold a
  exact cnt_eq n _

theorem b_eq (n : ℕ) : b n = cnt n (fun e => PB e ∧ Le n e) := by
  unfold b
  refine (cnt_eq n _).trans ?_
  exact cnt_congr (fun e he => ⟨fun h => ⟨h, inv_Le he⟩, fun h => h.1⟩)

theorem main' : ∀ n : ℕ, a n = b n := by
  intro n
  have h := N279.numeric
    (fun n y => cnt n (Two y))
    (fun n x => cnt n (fun e => NZ e ∧ Le x e))
    (fun n x => cnt n (fun e => PB e ∧ Le x e))
    (fun n x => cnt n (fun e => Mono e ∧ Le x e))
    (fun n => cnt n PA)
    (fun y => cnt_zero _ (fun e i => i.elim0))
    (fun n y hy => E_rec n y hy)
    (fun x => cnt_zero _ (fun e => ⟨fun i => i.elim0, fun i => i.elim0⟩))
    (fun n x => Z_rec n x)
    (fun x => cnt_zero _ (fun e => ⟨fun ⟨i, _⟩ => i.elim0, fun i => i.elim0⟩))
    (fun n x => U_rec n x)
    (fun x => cnt_zero _ (fun e => ⟨fun i => i.elim0, fun i => i.elim0⟩))
    (fun n x => P_rec n x)
    (cnt_zero _ (fun e => fun ⟨i, _⟩ => i.elim0))
    (fun n => A_rec n) n
  rw [a_eq, b_eq]
  exact h

end C279

theorem OMA.solution : type_of% @OMA.S_oeis_a279561.main := C279.main'
