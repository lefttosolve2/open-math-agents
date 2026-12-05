import OMAStatements.S_mo_384758
import Mathlib

open Set MvPolynomial OMA.S_mo_384758
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  have hline (Z : Set (Fin 2 → ℂ)) (v : ℂ → (Fin 2 → ℂ)) (hv : Continuous v)
      (hz : v 0 = 0) (hm : ∀ t : ℂ, t ≠ 0 → v t ∈ Z \ Y) : (0 : Fin 2 → ℂ) ∈ zcl (Z \ Y) := by
    intro f hf
    have hcont : Continuous (fun t => eval (v t) f) := (MvPolynomial.continuous_eval f).comp hv
    have hmem : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by simp [closure_compl_singleton]
    have hclosed : IsClosed {t : ℂ | eval (v t) f = 0} :=
      isClosed_eq hcont continuous_const
    have hzero := closure_minimal (show ({0}ᶜ : Set ℂ) ⊆ _ from fun t ht => hf _ (hm t ht))
      hclosed hmem
    change eval (v 0) f = 0 at hzero
    rwa [hz] at hzero
  have hleft : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) := by
    apply hline Z₁ (fun t => ![0, t])
    · fun_prop
    · ext i
      fin_cases i <;> rfl
    · intro t ht
      exact ⟨rfl, ht⟩
  have hright : (0 : Fin 2 → ℂ) ∈ zcl (Z₂ \ Y) := by
    apply hline Z₂ (fun t => ![t, t])
    · fun_prop
    · ext i
      fin_cases i <;> rfl
    · intro t ht
      exact ⟨rfl, ht⟩
  intro h
  have hm : (0 : Fin 2 → ℂ) ∈ zcl ((Z₁ ∩ Z₂) \ Y) := h ▸ ⟨hleft, hright⟩
  have hempty (p : Fin 2 → ℂ) (hp : p ∈ (Z₁ ∩ Z₂) \ Y) : False := by
    exact hp.2 (hp.1.2.symm.trans hp.1.1)
  have hzero := hm 1 (fun p hp => (hempty p hp).elim)
  simpa using hzero
