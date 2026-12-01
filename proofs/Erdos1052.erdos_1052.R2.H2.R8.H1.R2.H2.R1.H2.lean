import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1

/-! For a multiset of positive denominators, compare the product of the successors
with the product of the denominators. The error estimate bounds the least
denominator; cancelling its factor reduces the number of remaining factors. -/

namespace DenominatorBound
open Multiset

private def up (s : Multiset ℕ) : ℕ := (s.map (1 + ·)).prod

private theorem estimates (s : Multiset ℕ) (m : ℕ)
    (hpos : ∀ d ∈ s, 0 < d) (hm : ∀ d ∈ s, m ≤ d) :
    s.prod ≤ up s ∧ up s ≤ 2 ^ s.card * s.prod ∧
    m * up s ≤ (m + 2 ^ s.card) * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [up]
  | @cons d s ih =>
    have hd := hpos d (mem_cons_self _ _)
    have hmd := hm d (mem_cons_self _ _)
    obtain ⟨lo,hi,err⟩ := ih (fun q h => hpos q (mem_cons_of_mem h)) (fun q h => hm q (mem_cons_of_mem h))
    have step : up (d ::ₘ s) = (1+d)*up s := by simp [up]
    rw [step, prod_cons, card_cons, pow_succ]
    constructor
    · exact Nat.mul_le_mul (by omega) lo
    constructor
    · calc
        (1+d)*up s ≤ (2*d)*(2^s.card*s.prod) := Nat.mul_le_mul (by omega) hi
        _ = _ := by ring
    · calc
        m * ((1+d)*up s) = d*(m*up s) + m*up s := by ring
        _ ≤ d*((m+2^s.card)*s.prod) + d*(2^s.card*s.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ err) (Nat.mul_le_mul hmd hi)
        _ = _ := by ring

private theorem bounded (k : ℕ) : ∀ U V : ℕ, 0 < U → 0 < V →
    ∃ B : ℕ, ∀ s : Multiset ℕ, s.card ≤ k → (∀ d ∈ s, 0 < d) →
      U * up s = V * s.prod → ∀ q ∈ s, q ≤ B := by
  induction k with
  | zero =>
    intro U V _ _
    refine ⟨0, ?_⟩
    intro s hs
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst s
    simp
  | succ k ih =>
    intro U V hU hV
    let M := U * 2^(k+1)
    have sub (d : ℕ) : ∃ B : ℕ, ∀ s : Multiset ℕ, s.card ≤ k → (∀ z ∈ s, 0 < z) →
        (U*(1+d))*up s = (V*d)*s.prod → ∀ q ∈ s, q ≤ B := by
      by_cases hd : 0 < d
      · exact ih _ _ (by positivity) (by positivity)
      · have hd0 : d = 0 := by omega
        subst d
        refine ⟨0, ?_⟩
        intro s _ hp eqn
        have hp' := Multiset.prod_pos hp
        have lo := (estimates s 0 hp (by simp)).1
        simp at eqn
        rcases eqn with h | h <;> omega
    let B := fun d => Classical.choose (sub d)
    have hB := fun d => Classical.choose_spec (sub d)
    refine ⟨max M ((Finset.range (M+1)).sup B), ?_⟩
    intro s hk hp eqn q hq
    have small : ∃ d ∈ s, d ≤ M := by
      by_contra! bad
      obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hq
      have less : s.prod < up s := by
        subst s
        have hrp : ∀ z ∈ r, 0 < z := fun z h => hp z (mem_cons_of_mem h)
        have pos := Multiset.prod_pos hrp
        have lo := (estimates r 0 hrp (by simp)).1
        have step : up (q ::ₘ r) = (1+q)*up r := by simp [up]
        rw [step, prod_cons]
        nlinarith [Nat.mul_le_mul_left q lo]
      have uv : U < V := by
        by_contra! le
        have a := Nat.mul_lt_mul_of_pos_left less hU
        have b := Nat.mul_le_mul_right s.prod le
        omega
      have err := (estimates s (M+1) hp (by intro z hz; have := bad z hz; omega)).2.2
      have lifted := Nat.mul_le_mul_left U err
      have powb : (2:ℕ)^s.card ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) hk
      have ub := Nat.mul_le_mul_left U powb
      change U * 2^s.card ≤ M at ub
      have big : U * (M+1+2^s.card) < (M+1)*V := by
        nlinarith [Nat.mul_le_mul_left (M+1) (show U+1 ≤ V by omega)]
      have absurd := Nat.mul_lt_mul_of_pos_right big (Multiset.prod_pos hp)
      apply (Nat.lt_irrefl ((M+1)*V*s.prod))
      calc
        (M+1)*V*s.prod = (M+1)*(V*s.prod) := by ring
        _ = (M+1)*(U*up s) := by rw [eqn]
        _ = U*((M+1)*up s) := by ring
        _ ≤ U*((M+1+2^s.card)*s.prod) := lifted
        _ = U*(M+1+2^s.card)*s.prod := by ring
        _ < (M+1)*V*s.prod := absurd
    obtain ⟨d,hd,hle⟩ := small
    obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hd
    subst s
    have step : up (d ::ₘ r) = (1+d)*up r := by simp [up]
    rw [step, prod_cons] at eqn
    rcases Multiset.mem_cons.mp hq with h | h
    · subst q
      exact le_trans hle (le_max_left _ _)
    · apply le_trans (hB d r (by simpa using hk) (fun z h => hp z (mem_cons_of_mem h)) (by simpa [Nat.mul_assoc] using eqn) q h)
      exact le_trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega : d < M+1))) (le_max_right _ _)

end DenominatorBound

open Multiset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1.H2 := by
  intro U V k hU hV
  obtain ⟨B, hb⟩ := DenominatorBound.bounded (k+1) U V hU hV
  refine ⟨B, ?_⟩
  intro x S hx hp hk eqn q hq
  apply hb (x ::ₘ S.val) (by simp only [Multiset.card_cons, Finset.card_val]; omega) _ _ q (Multiset.mem_cons_of_mem hq)
  · intro d hd
    rcases Multiset.mem_cons.mp hd with h | h
    · simpa [h] using hx
    · exact hp d h
  · simpa [DenominatorBound.up, Multiset.map_cons, Multiset.prod_cons,
      ← Finset.prod_eq_multiset_prod, Finset.prod_val, id, Nat.add_comm, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using eqn
