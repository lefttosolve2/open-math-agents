import OMAStatements.S_mo_409374
import Mathlib

namespace W271A

open OMA.S_mo_409374

def e (d : ℤ) : ℤ → ℝ := fun y => if y = d then 1 else 0

theorem adv_apply (a b c : ℝ) (f : ℤ → ℝ) (z : ℤ) :
    advance a b c f z = a * f (z + 1) + b * f (z - 1) + c * f z := rfl

theorem e_eq (d : ℤ) : e d d = 1 := by simp [e]
theorem e_ne (d y : ℤ) (h : y ≠ d) : e d y = 0 := by simp [e, h]
theorem sp (z : ℤ) (h : 0 < z) : score z = 1 := by simp [score, h]
theorem sn (z : ℤ) (h : z < 0) : score z = -1 := by
  simp [score, h, show ¬ (0 < z) by omega]
theorem s0 : score 0 = 0 := by simp [score]

theorem shift (a b c : ℝ) : ∀ (n : ℕ) (f : ℤ → ℝ) (z : ℤ),
    ((advance a b c) ^ n) f z = ((advance a b c) ^ n) (fun y => f (y + z)) 0 := by
  intro n
  induction n with
  | zero => intro f z; simp
  | succ n ih =>
    intro f z
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    have : (fun y => advance a b c f (y + z)) = advance a b c (fun y => f (y + z)) := by
      funext y
      rw [adv_apply, adv_apply]
      ring_nf
    rw [this]

theorem nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : ∀ (n : ℕ) (f : ℤ → ℝ),
    (∀ z, 0 ≤ f z) → ∀ z, 0 ≤ ((advance a b c) ^ n) f z := by
  intro n
  induction n with
  | zero => intro f hf z; simpa using hf z
  | succ n ih =>
    intro f hf z
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    intro y
    rw [adv_apply]
    have := hf (y + 1); have := hf (y - 1); have := hf y
    positivity

noncomputable def V (a b c : ℝ) (n : ℕ) (d : ℤ) : ℝ := ((advance a b c) ^ n) (e d) 0

theorem V_succ (a b c : ℝ) (n : ℕ) (d : ℤ) :
    V a b c (n + 1) d = a * V a b c n (d - 1) + b * V a b c n (d + 1) + c * V a b c n d := by
  unfold V
  rw [pow_succ', Module.End.mul_apply]
  rw [adv_apply, shift a b c n (e d) (0 + 1), shift a b c n (e d) (0 - 1)]
  have h1 : (fun y => e d (y + (0 + 1))) = e (d - 1) := by
    funext y; simp only [e]; congr 1; apply propext; constructor <;> intro h <;> omega
  have h2 : (fun y => e d (y + (0 - 1))) = e (d + 1) := by
    funext y; simp only [e]; congr 1; apply propext; constructor <;> intro h <;> omega
  rw [h1, h2]

theorem V_symm (a b c : ℝ) : ∀ (n : ℕ) (j : ℕ),
    b ^ j * V a b c n j = a ^ j * V a b c n (-(j : ℤ)) := by
  intro n
  induction n with
  | zero =>
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · simp only [V, pow_zero, Module.End.one_apply, e]
      have h1 : (0 : ℤ) ≠ (j : ℤ) := by omega
      have h2 : (0 : ℤ) ≠ -(j : ℤ) := by omega
      simp [h1, h2]
  | succ n ih =>
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · rw [V_succ, V_succ]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e1 := ih i
      have e2 := ih (i + 2)
      have e3 := ih (i + 1)
      have r1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
      have r2 : ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) := by push_cast; ring
      have r3 : -((i + 1 : ℕ) : ℤ) - 1 = -((i + 2 : ℕ) : ℤ) := by push_cast; ring
      have r4 : -((i + 1 : ℕ) : ℤ) + 1 = -((i : ℕ) : ℤ) := by push_cast; ring
      rw [r1, r2, r3, r4]
      have : b ^ (i + 1) * (a * V a b c n i + b * V a b c n ((i + 2 : ℕ) : ℤ)
          + c * V a b c n ((i + 1 : ℕ) : ℤ))
          = a * b * (b ^ i * V a b c n i) + b ^ (i + 2) * V a b c n ((i + 2 : ℕ) : ℤ)
          + c * (b ^ (i + 1) * V a b c n ((i + 1 : ℕ) : ℤ)) := by ring
      rw [this, e1, e2, e3]
      ring

end W271A

open OMA.S_mo_409374 W271A in
theorem OMA.solution : type_of% @OMA.S_mo_409374.main := by
  intro p q k hq hqp hp hk
  set a := p * (1 - q) with ha
  set b := (1 - p) * q with hb
  set c := p * q + (1 - p) * (1 - q) with hc
  have a0 : 0 ≤ a := mul_nonneg (by linarith) (by linarith)
  have b0 : 0 ≤ b := mul_nonneg (by linarith) (by linarith)
  have c0 : 0 ≤ c := by
    have : 0 ≤ p * q := mul_nonneg (by linarith) hq
    have : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
    linarith
  have habc : a + b + c = 1 := by rw [ha, hb, hc]; ring
  have hab : a - b = p - q := by rw [ha, hb]; ring
  set T := advance a b c with hT
  have hTs : T score = score + ((-b) • e 1 + (a - b) • e 0 + a • e (-1)) := by
    funext z
    rw [hT, adv_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy z 0 with h | h | h
    · rcases lt_or_eq_of_le (show z ≤ -1 by omega) with h' | h'
      · rw [sn (z + 1) (by omega), sn (z - 1) (by omega), sn z h, e_ne _ _ (by omega),
          e_ne _ _ (by omega), e_ne _ _ (by omega)]
        linarith
      · subst h'
        rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) - 1 = -2 by norm_num, s0,
          sn (-2) (by norm_num), sn (-1) (by norm_num), e_ne _ _ (by norm_num),
          e_ne _ _ (by norm_num), e_eq]
        linarith
    · subst h
      rw [show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num, s0,
        sp 1 (by norm_num), sn (-1) (by norm_num), e_ne 1 0 (by norm_num),
        e_ne (-1) 0 (by norm_num), e_eq]
      ring
    · rcases lt_or_eq_of_le (show 1 ≤ z by omega) with h' | h'
      · rw [sp (z + 1) (by omega), sp (z - 1) (by omega), sp z h, e_ne _ _ (by omega),
          e_ne _ _ (by omega), e_ne _ _ (by omega)]
        linarith
      · subst h'
        rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num, s0,
          sp 1 (by norm_num), sp 2 (by norm_num), e_eq, e_ne _ _ (by norm_num),
          e_ne _ _ (by norm_num)]
        linarith
  have step : ∀ n : ℕ, (T ^ n) score 0 ≤ (T ^ (n + 1)) score 0 := by
    intro n
    rw [pow_succ, Module.End.mul_apply, hTs, map_add, map_add, map_add, map_smul, map_smul,
      map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have s1 := V_symm a b c n 1
    simp only [pow_one, Nat.cast_one] at s1
    have v0 : 0 ≤ V a b c n 0 := nonneg a b c a0 b0 c0 n (e 0)
      (by intro z; simp only [e]; split_ifs <;> norm_num) 0
    have hv : ∀ d, (T ^ n) (e d) 0 = V a b c n d := fun d => rfl
    rw [hv, hv, hv]
    nlinarith [mul_nonneg (show 0 ≤ a - b by linarith) v0]
  have base : (T ^ 1) score 0 = a - b := by
    rw [pow_one, hTs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [s0, e_eq, e_ne _ _ (by norm_num), e_ne _ _ (by norm_num)]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  show p - q ≤ (T ^ (m + 1)) score 0
  induction m with
  | zero => rw [base, hab]
  | succ m ih =>
    have := step (m + 1)
    have := ih (by omega)
    linarith
