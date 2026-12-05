import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1
import Mathlib

-- READY step oeis-a352057.R1.H1.R1.H3.R1.H1 | PR 129703 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a352057
open OMA.S_oeis_a352057

theorem kbound (k : ℕ) (hk : 21 ≤ k) : 320 * 10^(k+7) + 1 < (5^(k+1)-1)^2 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h5 : 0 < 5^(k+1) := by positivity
    have e : 5^(k+1+1) = 5 * 5^(k+1) := by rw [pow_succ]; ring
    have e2 : 10^(k+1+7) = 10 * 10^(k+7) := by rw [show k+1+7 = (k+7)+1 by omega, pow_succ]; ring
    have h1 : 5 * (5^(k+1)-1) ≤ 5^(k+1+1) - 1 := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : (5 * (5^(k+1)-1))^2 = 25 * (5^(k+1)-1)^2 := by ring
    rw [e2]
    omega

theorem peel {u : ℕ} (hd : NonzeroDigitsAre u 3) :
    (u % 10 = 0 ∨ u % 10 = 3) ∧ NonzeroDigitsAre (u/10) 3 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [NonzeroDigitsAre]
  · have hdig : Nat.digits 10 u = u % 10 :: Nat.digits 10 (u/10) :=
      Nat.digits_def' (by norm_num) hu
    unfold NonzeroDigitsAre at hd ⊢
    refine ⟨?_, fun x hx => hd x (by rw [hdig]; exact List.mem_cons_of_mem _ hx)⟩
    have := hd (u % 10) (by rw [hdig]; exact List.mem_cons_self)
    omega

def gen : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (gen n).flatMap (fun v => [10*v, 10*v+3])

theorem mem_gen (n : ℕ) : ∀ w : ℕ, w < 10^n → NonzeroDigitsAre w 3 → w ∈ gen n := by
  induction n with
  | zero => intro w hw _; simp [gen]; omega
  | succ n ih =>
    intro w hw hd
    obtain ⟨h1, h2⟩ := peel hd
    have hlt : w / 10 < 10^n := by rw [pow_succ] at hw; omega
    have := ih (w/10) hlt h2
    simp only [gen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨w/10, this, ?_⟩
    omega

theorem notsq {N : ℕ} (h : Nat.sqrt N * Nat.sqrt N ≠ N) : ∀ y : ℕ, y^2 ≠ N := by
  intro y hy
  apply h
  have : Nat.sqrt N = y := by
    rw [← hy, pow_two]; exact Nat.sqrt_eq y
  rw [this, ← hy, pow_two]

theorem check : ((gen 6).all fun w => (List.range 21).all fun k =>
    decide (10^k * (10*w+3) < 1000) ||
    (Nat.sqrt (320 * (10^k * (10*w+3)) + 1) * Nat.sqrt (320 * (10^k * (10*w+3)) + 1)
      != 320 * (10^k * (10*w+3)) + 1)) = true := by
  decide +kernel

theorem H1 : OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H1 := by
  intro k u hu h3 hd h1000 y hy
  have hupos : 0 < u := by omega
  have hw : u / 10 < 10^6 := by omega
  have hmem := mem_gen 6 (u/10) hw (peel hd).2
  have hk : k < 21 := by
    by_contra hk
    have h1 := OMA.R_oeis_a352057_R1_H1_R1_H3_R1.five_gap hupos hy
    have h2 := kbound k (by omega)
    have h4 : 10^k * u ≤ 10^k * 10^7 := Nat.mul_le_mul_left _ hu.le
    have h5 : 10^(k+7) = 10^k * 10^7 := pow_add _ _ _
    omega
  have hu' : u = 10 * (u/10) + 3 := by omega
  have := List.all_eq_true.mp check (u/10) hmem
  have := List.all_eq_true.mp this k (List.mem_range.mpr hk)
  rw [← hu'] at this
  have hne : Nat.sqrt (320 * (10^k * u) + 1) * Nat.sqrt (320 * (10^k * u) + 1) ≠ 320 * (10^k * u) + 1 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · omega
    · exact h
  exact notsq hne y hy

end LB5a352057
theorem OMA.solution : OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H1 := LB5a352057.H1
