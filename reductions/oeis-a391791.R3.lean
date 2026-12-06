import OMAStatements.S_oeis_a391791
import Mathlib

/-!
Quantitative near-optimality of the conjectured opening on every even board.
H1 rules out all positive improvements larger than a concrete bound.
H2 asks whether a rival can make one of the remaining small gains.
H3 is the odd-board problem. Payoffs below are in original coin units.
Credit: @thesky1231, with OpenAI Codex assistance.
-/

open Finset OMA.S_oeis_a391791
namespace OMA.R_oeis_a391791_R3

def H1 : Prop := ∀ v c : ℕ, 0<v → c ∈ Icc 1 (2*v) →
  let g := ((U (2*v-1) ((Icc 1 (2*v)).erase (c)) (c) 0:ℚ) / 2^(2*v-1)) - ((U (2*v-1) ((Icc 1 (2*v)).erase ((2*v+3)/2)) ((2*v+3)/2) 0:ℚ) / 2^(2*v-1))
  (max 0 g)^2 ≤ (v:ℚ)^3/2

def H2 : Prop := ∀ v c : ℕ, 9<2*v → c ∈ Icc 1 (2*v) →
  let g := ((U (2*v-1) ((Icc 1 (2*v)).erase (c)) (c) 0:ℚ) / 2^(2*v-1)) - ((U (2*v-1) ((Icc 1 (2*v)).erase ((2*v+3)/2)) ((2*v+3)/2) 0:ℚ) / 2^(2*v-1))
  0<g → (v:ℚ)^3/2 < g^2

def H3 : Prop := ∀ v c : ℕ, 9<2*v+1 → c ∈ Icc 1 (2*v+1) →
  U (2*v+1-1) ((Icc 1 (2*v+1)).erase (c)) (c) 0 ≤ U (2*v+1-1) ((Icc 1 (2*v+1)).erase ((2*v+1+3)/2)) ((2*v+1+3)/2) 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391791.main := by
  intro small noSmall odd n hn c hc
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨v,hv⟩ := he
    have eqn : n=2*v := by omega
    rw [eqn] at hn hc ⊢
    by_contra! bad
    have pos : 0 < ((U (2*v-1) ((Icc 1 (2*v)).erase (c)) (c) 0:ℚ) / 2^(2*v-1)) - ((U (2*v-1) ((Icc 1 (2*v)).erase ((2*v+3)/2)) ((2*v+3)/2) 0:ℚ) / 2^(2*v-1)) := by
      apply sub_pos.mpr
      apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
      exact_mod_cast bad
    have h := small v c (by omega) hc
    dsimp only at h
    rw [max_eq_right pos.le] at h
    exact (not_lt_of_ge h) (noSmall v c hn hc pos)
  · obtain ⟨v,hv⟩ := ho
    have eqn : n=2*v+1 := by omega
    rw [eqn] at hn hc ⊢
    exact odd v c hn hc

end OMA.R_oeis_a391791_R3
