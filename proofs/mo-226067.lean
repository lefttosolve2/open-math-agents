import OMAStatements.S_mo_226067
import Mathlib

/-!
The character is `χ(n) = 0` for even `n`, `1` for `n ≡ 1` and `-1` for `n ≡ 3 (mod 4)`, so the
partial sum up to `N` equals the Leibniz partial sum `∑_{i < N/2} (-1)^i / (2i + 1)`, which tends
to `π / 4` (Mathlib's `Real.tendsto_sum_pi_div_four`). Since `π / 4 ≠ π / (2√2)`, the claimed
value is not the limit. This is the correction made in a comment on the question.
-/

namespace OMA.P226067

open OMA.S_mo_226067 Filter Topology

/-- Leibniz partial sums in `ℂ`. -/
noncomputable def Lc (k : ℕ) : ℂ := ∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / (2 * i + 1))

lemma Lc_tendsto : Tendsto Lc atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_sum_pi_div_four
  refine h.congr fun k => ?_
  simp [Lc, Function.comp]

variable (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1)
include hχ

lemma chi_even (j : ℕ) : χ ((j + j : ℕ) : ZMod 4) = 0 := by
  apply MulChar.map_nonunit
  intro hu
  have : IsUnit ((2 : ℕ) : ZMod 4) := by
    have h2 : ((j + j : ℕ) : ZMod 4) = ((2 : ℕ) : ZMod 4) * (j : ZMod 4) := by push_cast; ring
    rw [h2] at hu
    exact isUnit_of_mul_isUnit_left hu
  revert this; decide

lemma chi_odd (j : ℕ) : χ ((2 * j + 1 : ℕ) : ZMod 4) = (-1) ^ j := by
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have : ((2 * (i + i) + 1 : ℕ) : ZMod 4) = 1 := by
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (i : ZMod 4) * h4
    rw [this, MulChar.map_one, ← two_mul, pow_mul]; simp
  · have : ((2 * (2 * i + 1) + 1 : ℕ) : ZMod 4) = -1 := by
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination ((i : ZMod 4) + 1) * h4
    rw [this, hχ, pow_succ, pow_mul]; simp

lemma partial_eq (N : ℕ) : partialL χ N = Lc (N / 2) := by
  induction N with
  | zero => simp [partialL, Lc]
  | succ N ih =>
    rw [partialL, Finset.sum_range_succ, ← partialL, ih]
    rcases Nat.even_or_odd N with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [chi_even χ hχ j, zero_div, add_zero]
      congr 1; omega
    · rw [chi_odd χ hχ j, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        show (2 * j + 1) / 2 = j by omega, Lc, Lc, Finset.sum_range_succ]
      push_cast; ring

lemma tendsto_partial : Tendsto (partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hg : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  exact (Lc_tendsto.comp hg).congr fun N => (partial_eq χ hχ N).symm

end OMA.P226067

open OMA.P226067 in
theorem OMA.solution : type_of% @OMA.S_mo_226067.main := by
  intro χ hχ
  refine ⟨tendsto_partial χ hχ, fun h => ?_⟩
  have he := tendsto_nhds_unique (tendsto_partial χ hχ) h
  have he' : Real.pi / 4 = Real.pi / (2 * Real.sqrt 2) := by exact_mod_cast he
  have hs : Real.sqrt 2 = 2 := by
    have hpi := Real.pi_pos
    have hs0 : 0 < Real.sqrt 2 := by positivity
    field_simp at he'
    nlinarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [hs] at this
  norm_num at this
