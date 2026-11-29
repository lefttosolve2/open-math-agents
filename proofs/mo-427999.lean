import OMAStatements.S_mo_427999
import Mathlib

/-!
Disproof: the answer is no already for `n = 2`.

The set `A0` below has one element from each of 12 of the pairs `{x, -x}` of nonzero vectors of
`𝔽₅²`, so `A0 ∩ (-A0) = ∅`. Its zero-sum triples (components may repeat, e.g. `(a, a, 3a)`)
admit no 2-colouring without a monochromatic triple: the case tree below (found by a small
DPLL search) splits on membership in `A'` and closes every branch with one zero-sum triple whose
three components all lie in `A'` or all lie outside it.
-/

namespace OMA.MO427999Disproof

def e0 : Fin 2 → ZMod 5 := ![0, 1]
def e1 : Fin 2 → ZMod 5 := ![0, 2]
def e2 : Fin 2 → ZMod 5 := ![1, 0]
def e3 : Fin 2 → ZMod 5 := ![1, 1]
def e4 : Fin 2 → ZMod 5 := ![1, 2]
def e5 : Fin 2 → ZMod 5 := ![1, 3]
def e6 : Fin 2 → ZMod 5 := ![1, 4]
def e7 : Fin 2 → ZMod 5 := ![2, 0]
def e8 : Fin 2 → ZMod 5 := ![2, 1]
def e9 : Fin 2 → ZMod 5 := ![2, 2]
def e10 : Fin 2 → ZMod 5 := ![2, 3]
def e11 : Fin 2 → ZMod 5 := ![3, 1]

def A0 : Finset (Fin 2 → ZMod 5) := {e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11}


theorem hneg : ∀ a ∈ A0, -a ∉ A0 := by decide

theorem disproof_main : ¬ (∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 5), (∀ a ∈ A, -a ∉ A) →
    ∃ A' ⊆ A, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
      (a ∈ A' ∨ b ∈ A' ∨ c ∈ A') ∧ ¬ (a ∈ A' ∧ b ∈ A' ∧ c ∈ A')) := by
  intro h
  obtain ⟨A', -, hA⟩ := h 2 A0 hneg
  by_cases h10 : e10 ∈ A'
  ·
    by_cases h6 : e6 ∈ A'
    ·
      have t := hA e6 (by decide) e10 (by decide) e10 (by decide) (by decide)
      tauto
    ·
      by_cases h11 : e11 ∈ A'
      ·
        by_cases h0 : e0 ∈ A'
        ·
          have t := hA e0 (by decide) e10 (by decide) e11 (by decide) (by decide)
          tauto
        ·
          by_cases h1 : e1 ∈ A'
          ·
            by_cases h9 : e9 ∈ A'
            ·
              have t := hA e1 (by decide) e9 (by decide) e11 (by decide) (by decide)
              tauto
            ·
              by_cases h3 : e3 ∈ A'
              ·
                by_cases h5 : e5 ∈ A'
                ·
                  have t := hA e3 (by decide) e5 (by decide) e11 (by decide) (by decide)
                  tauto
                ·
                  by_cases h8 : e8 ∈ A'
                  ·
                    have t := hA e3 (by decide) e8 (by decide) e10 (by decide) (by decide)
                    tauto
                  ·
                    have t := hA e5 (by decide) e8 (by decide) e8 (by decide) (by decide)
                    tauto
              ·
                have t := hA e3 (by decide) e9 (by decide) e9 (by decide) (by decide)
                tauto
          ·
            have t := hA e0 (by decide) e1 (by decide) e1 (by decide) (by decide)
            tauto
      ·
        by_cases h2 : e2 ∈ A'
        ·
          by_cases h7 : e7 ∈ A'
          ·
            have t := hA e2 (by decide) e7 (by decide) e7 (by decide) (by decide)
            tauto
          ·
            by_cases h9 : e9 ∈ A'
            ·
              have t := hA e2 (by decide) e9 (by decide) e10 (by decide) (by decide)
              tauto
            ·
              by_cases h1 : e1 ∈ A'
              ·
                by_cases h0 : e0 ∈ A'
                ·
                  have t := hA e0 (by decide) e1 (by decide) e1 (by decide) (by decide)
                  tauto
                ·
                  by_cases h3 : e3 ∈ A'
                  ·
                    by_cases h8 : e8 ∈ A'
                    ·
                      have t := hA e3 (by decide) e8 (by decide) e10 (by decide) (by decide)
                      tauto
                    ·
                      have t := hA e6 (by decide) e7 (by decide) e8 (by decide) (by decide)
                      tauto
                  ·
                    have t := hA e3 (by decide) e9 (by decide) e9 (by decide) (by decide)
                    tauto
              ·
                have t := hA e1 (by decide) e9 (by decide) e11 (by decide) (by decide)
                tauto
        ·
          have t := hA e2 (by decide) e6 (by decide) e11 (by decide) (by decide)
          tauto
  ·
    by_cases h6 : e6 ∈ A'
    ·
      by_cases h11 : e11 ∈ A'
      ·
        by_cases h2 : e2 ∈ A'
        ·
          have t := hA e2 (by decide) e6 (by decide) e11 (by decide) (by decide)
          tauto
        ·
          by_cases h7 : e7 ∈ A'
          ·
            by_cases h9 : e9 ∈ A'
            ·
              by_cases h1 : e1 ∈ A'
              ·
                have t := hA e1 (by decide) e9 (by decide) e11 (by decide) (by decide)
                tauto
              ·
                by_cases h0 : e0 ∈ A'
                ·
                  by_cases h3 : e3 ∈ A'
                  ·
                    have t := hA e3 (by decide) e9 (by decide) e9 (by decide) (by decide)
                    tauto
                  ·
                    by_cases h8 : e8 ∈ A'
                    ·
                      have t := hA e6 (by decide) e7 (by decide) e8 (by decide) (by decide)
                      tauto
                    ·
                      have t := hA e3 (by decide) e8 (by decide) e10 (by decide) (by decide)
                      tauto
                ·
                  have t := hA e0 (by decide) e1 (by decide) e1 (by decide) (by decide)
                  tauto
            ·
              have t := hA e2 (by decide) e9 (by decide) e10 (by decide) (by decide)
              tauto
          ·
            have t := hA e2 (by decide) e7 (by decide) e7 (by decide) (by decide)
            tauto
      ·
        by_cases h0 : e0 ∈ A'
        ·
          by_cases h1 : e1 ∈ A'
          ·
            have t := hA e0 (by decide) e1 (by decide) e1 (by decide) (by decide)
            tauto
          ·
            by_cases h9 : e9 ∈ A'
            ·
              by_cases h3 : e3 ∈ A'
              ·
                have t := hA e3 (by decide) e9 (by decide) e9 (by decide) (by decide)
                tauto
              ·
                by_cases h5 : e5 ∈ A'
                ·
                  by_cases h8 : e8 ∈ A'
                  ·
                    have t := hA e5 (by decide) e8 (by decide) e8 (by decide) (by decide)
                    tauto
                  ·
                    have t := hA e3 (by decide) e8 (by decide) e10 (by decide) (by decide)
                    tauto
                ·
                  have t := hA e3 (by decide) e5 (by decide) e11 (by decide) (by decide)
                  tauto
            ·
              have t := hA e1 (by decide) e9 (by decide) e11 (by decide) (by decide)
              tauto
        ·
          have t := hA e0 (by decide) e10 (by decide) e11 (by decide) (by decide)
          tauto
    ·
      have t := hA e6 (by decide) e10 (by decide) e10 (by decide) (by decide)
      tauto

end OMA.MO427999Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427999.main) := OMA.MO427999Disproof.disproof_main
