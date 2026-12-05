import OMAStatements.S_mo_225648
import Mathlib

/-!
Take the kernel laws `(1, 0, 0)` and `(0, 1/2, 1/2)` and the output law `(1/3, 1/2, 1/6)`,
with rational entries cast to the reals. For each of the eight events the mass of the output law
lies between the masses of the two kernel laws, a finite check over the rationals. Every mixture
of the two kernel laws gives equal mass to the last two states, which the output law does not.
-/

def mo_225648_K : Fin 2 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1 / 2, 1 / 2]]

def mo_225648_N : Fin 3 → ℚ := ![1 / 3, 1 / 2, 1 / 6]

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  have hK : ∀ x, (∀ i, 0 ≤ mo_225648_K x i) ∧ ∑ i, mo_225648_K x i = 1 := by decide +kernel
  have hN : (∀ i, 0 ≤ mo_225648_N i) ∧ ∑ i, mo_225648_N i = 1 := by decide +kernel
  have hE : ∀ E : Finset (Fin 3),
      (∃ x, ∑ j ∈ E, mo_225648_K x j ≤ ∑ j ∈ E, mo_225648_N j) ∧
      (∃ x, ∑ j ∈ E, mo_225648_N j ≤ ∑ j ∈ E, mo_225648_K x j) := by decide +kernel
  have a1 : mo_225648_N 1 = 1 / 2 := by decide +kernel
  have a2 : mo_225648_N 2 = 1 / 6 := by decide +kernel
  have b01 : mo_225648_K 0 1 = 0 := by decide +kernel
  have b11 : mo_225648_K 1 1 = 1 / 2 := by decide +kernel
  have b02 : mo_225648_K 0 2 = 0 := by decide +kernel
  have b12 : mo_225648_K 1 2 = 1 / 2 := by decide +kernel
  refine ⟨fun x j => ((mo_225648_K x j : ℚ) : ℝ), fun j => ((mo_225648_N j : ℚ) : ℝ),
    ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun i => ?_, ?_⟩
    · beta_reduce
      exact_mod_cast (hK x).1 i
    · beta_reduce
      exact_mod_cast (hK x).2
  · refine ⟨fun i => ?_, ?_⟩
    · beta_reduce
      exact_mod_cast hN.1 i
    · beta_reduce
      exact_mod_cast hN.2
  · intro E
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hE E
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · beta_reduce
      exact_mod_cast hx
    · beta_reduce
      exact_mod_cast hy
  · rintro ⟨μ, -, h⟩
    have h1 := h 1
    have h2 := h 2
    simp only [Fin.sum_univ_two, a1, b01, b11] at h1
    simp only [Fin.sum_univ_two, a2, b02, b12] at h2
    push_cast at h1 h2
    linarith
