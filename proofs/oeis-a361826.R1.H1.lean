import OMAReductions.R_oeis_a361826_R1
import Mathlib

/-! H1 of oeis-a361826.R1: on an arc around c = 2 pi k with c < n^2 there are exactly two roots.

On the arc cos x is nonnegative, so n cos x = sqrt x is equivalent to n^2 cos^2 x = x, that is
N cos (2 (x - c)) = 2 x - N with N = n^2. Put T = 2 c - N.
* Right half x = c + u/2, u in [0, pi]: the equation is N cos u - u = T; the left side is strictly
  decreasing, so there is exactly one solution (intermediate value theorem).
* Left half x = c - u/2: the equation is N cos u + u = T. Two solutions a < b are impossible:
  both in [0, pi/2] contradicts strict concavity of cos (chord through 0), both in [pi/2, pi]
  contradicts it at pi - a and 0, and a <= pi/2 <= b contradicts the Jordan bounds
  cos a >= 1 - 2a/pi, cos b <= 1 - 2b/pi because N > pi/2.
-/
namespace A361826H1
open Real

lemma jordan_lo {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) : 1 - 2 / π * a ≤ cos a := by
  have hpi := pi_pos
  have h := Real.mul_le_sin (x := π / 2 - a) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at h
  have e : 2 / π * (π / 2 - a) = 1 - 2 / π * a := by field_simp
  linarith

lemma jordan_hi {b : ℝ} (h0 : π / 2 ≤ b) (h1 : b ≤ π) : cos b ≤ 1 - 2 / π * b := by
  have hpi := pi_pos
  have h := Real.mul_le_sin (x := b - π / 2) (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two] at h
  have e : 2 / π * (b - π / 2) = 2 / π * b - 1 := by field_simp
  linarith

lemma chord1 {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) :
    b - a + a * cos b < b * cos a := by
  have hpi := pi_pos
  have hb0 : 0 < b := by linarith
  have h := strictConcaveOn_cos_Icc.2 (x := 0) (y := b)
    ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ (by linarith)
    (show 0 < (b - a) / b by apply div_pos <;> linarith) (show 0 < a / b by positivity)
    (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, cos_zero, mul_one] at h
  rw [div_mul_cancel₀ a hb0.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h hb0
  have e : b * ((b - a) / b + a / b * cos b) = b - a + a * cos b := by field_simp
  linarith

lemma chord2 {a b : ℝ} (ha : π / 2 ≤ a) (hab : a < b) (hb : b < π) :
    (π - a) * cos b < (π - b) * cos a - (b - a) := by
  have hpi := pi_pos
  have hpa : 0 < π - a := by linarith
  have h := strictConcaveOn_cos_Icc.2 (x := π - a) (y := 0)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    (show 0 < (π - b) / (π - a) by apply div_pos <;> linarith)
    (show 0 < (b - a) / (π - a) by apply div_pos <;> linarith)
    (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, cos_zero, mul_one] at h
  rw [div_mul_cancel₀ _ hpa.ne', Real.cos_pi_sub, Real.cos_pi_sub] at h
  have h2 := mul_lt_mul_of_pos_left h hpa
  have e : (π - a) * ((π - b) / (π - a) * -cos a + (b - a) / (π - a))
      = -((π - b) * cos a) + (b - a) := by field_simp
  linarith

theorem h1 : OMA.R_oeis_a361826_R1.H1 := by
  intro n k hn hk hlt
  have hpi := pi_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := 2 * π * ((k : ℕ) : ℝ) with hc
  set N : ℝ := (n : ℝ) ^ 2 with hN
  set T : ℝ := 2 * c - N with hT
  have hc2 : 2 * π ≤ c := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- reduce the equation on the arc to `N cos (2 (x - c)) = 2 x - N`
  have hcos2 : ∀ x : ℝ, cos (2 * x) = cos (2 * (x - c)) := by
    intro x
    have := Real.cos_add_nat_mul_two_pi (2 * (x - c)) (2 * k)
    rw [← this]; congr 1; rw [hc]; push_cast; ring
  have key : ∀ x ∈ Set.Icc (c - π / 2) (c + π / 2),
      ((n : ℝ) * cos x = √x ↔ N * cos (2 * (x - c)) = 2 * x - N) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hcx : 0 ≤ cos x := by
      have := Real.cos_add_nat_mul_two_pi (x - c) k
      have e : x - c + k * (2 * π) = x := by rw [hc]; ring
      rw [e] at this
      rw [this]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : ((n : ℝ) * cos x) ^ 2 = N / 2 + N * cos (2 * (x - c)) / 2 := by
      rw [mul_pow, Real.cos_sq x, hcos2]; ring
    constructor
    · intro h
      have : ((n : ℝ) * cos x) ^ 2 = x := by rw [h, Real.sq_sqrt hx0]
      linarith
    · intro h
      have h2 : ((n : ℝ) * cos x) ^ 2 = x := by linarith
      calc (n : ℝ) * cos x = √(((n : ℝ) * cos x) ^ 2) := (Real.sqrt_sq (mul_nonneg hn0 hcx)).symm
        _ = √x := by rw [h2]
  -- the two auxiliary functions on [0, π]
  have hNT : T < N := by linarith
  have hTpi : π - N < T := by linarith
  have hNbig : π / 2 < N := by linarith
  -- left half
  have contL : ContinuousOn (fun u => N * cos u + u) (Set.Icc 0 π) :=
    ((continuous_const.mul continuous_cos).add continuous_id).continuousOn
  obtain ⟨uL, huL, huLe⟩ := intermediate_value_Icc' hpi.le contL
    (show T ∈ Set.Icc (N * cos π + π) (N * cos 0 + 0) from
      ⟨by rw [cos_pi]; linarith, by rw [cos_zero]; linarith⟩)
  simp only at huLe
  have uniqL : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ π →
      N * cos a + a = T → N * cos b + b = T → False := by
    intro a b ha hab hb hea heb
    have ha0 : 0 < a := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · subst h; simp at hea; linarith
    have hbpi : b < π := by
      rcases hb.lt_or_eq with h | h
      · exact h
      · subst h; simp at heb; linarith
    by_cases h1 : b ≤ π / 2
    · have h := chord1 ha0 hab h1
      have hNp : 0 < N := by linarith
      have := mul_lt_mul_of_pos_left h hNp
      nlinarith
    by_cases h2 : π / 2 ≤ a
    · have h := chord2 h2 hab hbpi
      have hNp : 0 < N := by linarith
      have := mul_lt_mul_of_pos_left h hNp
      nlinarith
    push Not at h1 h2
    have hlo := jordan_lo ha h2.le
    have hhi := jordan_hi h1.le hbpi.le
    have hNp : 0 < N := by linarith
    have e1 := mul_le_mul_of_nonneg_left hlo hNp.le
    have e2 := mul_le_mul_of_nonneg_left hhi hNp.le
    have hba : 0 < b - a := by linarith
    have : 2 / π * N * (b - a) ≤ b - a := by nlinarith
    have : 2 / π * N ≤ 1 := by
      by_contra hc'; push Not at hc'; nlinarith
    have : N ≤ π / 2 := by
      have := (div_mul_eq_mul_div 2 π N) ▸ this
      rw [div_le_one hpi] at this; linarith
    linarith
  -- right half
  have contR : ContinuousOn (fun u => N * cos u - u) (Set.Icc 0 π) :=
    ((continuous_const.mul continuous_cos).sub continuous_id).continuousOn
  obtain ⟨uR, huR, huRe⟩ := intermediate_value_Icc' hpi.le contR
    (show T ∈ Set.Icc (N * cos π - π) (N * cos 0 - 0) from
      ⟨by rw [cos_pi]; linarith, by rw [cos_zero]; linarith⟩)
  simp only at huRe
  have uniqR : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ π →
      N * cos a - a = T → N * cos b - b = T → False := by
    intro a b ha hab hb hea heb
    have hcab : cos b < cos a := Real.strictAntiOn_cos ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab
    have hNp : 0 < N := by linarith
    have := mul_lt_mul_of_pos_left hcab hNp
    linarith
  have huL0 : 0 < uL := by
    rcases huL.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at huLe; simp at huLe; linarith
  have huR0 : 0 < uR := by
    rcases huR.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at huRe; simp at huRe; linarith
  have hset : ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩
      Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2))
      = {c - uL / 2, c + uR / 2} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, he⟩, hx⟩
      have he' := (key x hx).1 he
      rcases le_or_gt x c with hxc | hxc
      · left
        set u := 2 * (c - x) with hu
        have hu0 : 0 ≤ u := by linarith
        have huπ : u ≤ π := by linarith [hx.1]
        have hcu : cos (2 * (x - c)) = cos u := by
          rw [hu, ← Real.cos_neg]; ring_nf
        have heu : N * cos u + u = T := by rw [← hcu]; linarith
        have : u = uL := by
          rcases lt_trichotomy u uL with h | h | h
          · exact (uniqL u uL hu0 h huL.2 heu huLe).elim
          · exact h
          · exact (uniqL uL u huL.1 h huπ huLe heu).elim
        linarith
      · right
        set u := 2 * (x - c) with hu
        have hu0 : 0 ≤ u := by linarith
        have huπ : u ≤ π := by linarith [hx.2]
        have heu : N * cos u - u = T := by linarith
        have : u = uR := by
          rcases lt_trichotomy u uR with h | h | h
          · exact (uniqR u uR hu0 h huR.2 heu huRe).elim
          · exact h
          · exact (uniqR uR u huR.1 h huπ huRe heu).elim
        linarith
    · rintro (rfl | rfl)
      · have hx : c - uL / 2 ∈ Set.Icc (c - π / 2) (c + π / 2) :=
          ⟨by linarith [huL.2], by linarith⟩
        refine ⟨⟨by linarith [huL.2], (key _ hx).2 ?_⟩, hx⟩
        have e : 2 * (c - uL / 2 - c) = -uL := by ring
        rw [e, Real.cos_neg]; linarith
      · have hx : c + uR / 2 ∈ Set.Icc (c - π / 2) (c + π / 2) :=
          ⟨by linarith, by linarith [huR.2]⟩
        refine ⟨⟨by linarith, (key _ hx).2 ?_⟩, hx⟩
        have e : 2 * (c + uR / 2 - c) = uR := by ring
        rw [e]; linarith
  rw [hset, Set.ncard_pair (by intro h; linarith)]

end A361826H1

theorem OMA.solution : OMA.R_oeis_a361826_R1.H1 := A361826H1.h1
