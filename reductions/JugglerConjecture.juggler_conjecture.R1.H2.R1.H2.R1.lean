import OMAReductions.R_JugglerConjecture_juggler_conjecture_R1_H2_R1

-- Credit: @ledester
/- Cut a putative cycle at its minimum. The last value must lie in
the even part of a square interval. Split on the third parity bit.
The odd step estimate follows the argument of JugglerW.up in the
upstream proof of JugglerConjecture.juggler_conjecture.R2.H2.R1.H1. -/
namespace OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H2_R1
open JugglerConjecture

def H1 : Prop := ∀ n t : ℕ, 3 ≤ n → Odd n → Odd (jugglerStep n) →
    Even (jugglerStep (jugglerStep n)) → 2 ≤ t →
    (∀ i ≤ t, n ≤ jugglerStep^[i] n) →
    Even (jugglerStep^[t] n) → n^2 ≤ jugglerStep^[t] n → (n+1)^2 ≤ jugglerStep^[t] n

def H2 : Prop := ∀ n t : ℕ, 3 ≤ n → Odd n → Odd (jugglerStep n) →
    Odd (jugglerStep (jugglerStep n)) → 3 ≤ t →
    (∀ i ≤ t, n ≤ jugglerStep^[i] n) →
    Even (jugglerStep^[t] n) → n^2 ≤ jugglerStep^[t] n → (n+1)^2 ≤ jugglerStep^[t] n

section Proof

private theorem jump {x : ℕ} (hx : 3 ≤ x) (ho : Odd x) :
    x < jugglerStep x ∧ jugglerStep x < x^2 := by
  have h : (3:ℝ) ≤ x := by exact_mod_cast hx
  have pos : (0:ℝ) < x := by linarith
  have lo : (3/2:ℝ) < Real.sqrt x := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hi : Real.sqrt x < x := Real.sqrt_lt_self_iff.mpr (by linarith)
  unfold jugglerStep
  rw [if_neg (Nat.not_even_iff_odd.mpr ho), show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow]
  constructor
  · apply Nat.le_floor
    push_cast
    nlinarith
  · rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith

private theorem landing {x : ℕ} (he : Even x) :
    (jugglerStep x)^2 ≤ x ∧ x < (jugglerStep x + 1)^2 := by
  unfold jugglerStep
  rw [if_pos he,← Real.sqrt_eq_rpow]
  have a := Nat.floor_le (Real.sqrt_nonneg (x:ℝ))
  have b := Nat.lt_floor_add_one (Real.sqrt (x:ℝ))
  have e := Real.sq_sqrt (show (0:ℝ) ≤ x by positivity)
  constructor
  · exact_mod_cast (pow_le_pow_left₀ (by positivity) a 2).trans_eq e
  · have h := pow_lt_pow_left₀ b (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [e] at h
    exact_mod_cast h

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1.H2 := by
  intro A B n p hn ho hp eq
  have h3 : 3 ≤ n := by obtain ⟨k,h⟩ := ho; omega
  cases p with
  | zero => omega
  | succ t =>
    by_contra! no
    rw [Function.iterate_succ_apply'] at eq
    have minval : ∀ i ≤ t, n ≤ jugglerStep^[i] n := fun i hi => no i (by omega)
    have last : Even (jugglerStep^[t] n) := by
      by_contra h
      have := minval t le_rfl
      have hlt := (jump (by omega : 3 ≤ jugglerStep^[t] n) (Nat.not_even_iff_odd.mp h)).1
      omega
    have band := landing last
    rw [eq] at band
    have init := jump h3 ho
    have ht : 2 ≤ t := by
      by_contra! h
      interval_cases t
      · exact (Nat.not_even_iff_odd.mpr ho) last
      · exact init.2.not_ge band.1
    have second : Odd (jugglerStep n) := by
      by_contra h
      have b := (landing (Nat.not_odd_iff_even.mp h)).1
      have c : n ≤ jugglerStep (jugglerStep n) := minval 2 ht
      exact init.2.not_ge ((Nat.pow_le_pow_left c 2).trans b)
    apply band.2.not_ge
    rcases Nat.even_or_odd (jugglerStep (jugglerStep n)) with e|e
    · exact A n t h3 ho second e ht minval last band.1
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have : t = 2 := by omega
        subst t
        exact Nat.not_even_iff_odd.mpr e last
      exact B n t h3 ho second e ht3 minval last band.1

end Proof
end OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H2_R1
