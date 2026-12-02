import OMAStatements.S_arxiv_2005_08617
import Mathlib

namespace W298A

noncomputable def pull {K : Type*} [Field K] {n : ℕ} (W : Submodule K (Fin n → K))
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin (Module.finrank K W)) K :=
  MvPolynomial.aeval (fun i : Fin n => ∑ j, MvPolynomial.C
    (((Module.finBasis K W) j : Fin n → K) i) * MvPolynomial.X j) f

lemma eval_pull {K : Type*} [Field K] {n : ℕ} (W : Submodule K (Fin n → K))
    (f : MvPolynomial (Fin n) K) (y : Fin (Module.finrank K W) → K) :
    MvPolynomial.eval y (pull W f) =
      MvPolynomial.eval (((∑ j, y j • (Module.finBasis K W) j : W)) : Fin n → K) f := by
  unfold pull
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc]
  refine congrArg (fun g => MvPolynomial.eval g f) ?_
  funext i
  simp [Finset.sum_apply, mul_comm]

lemma pull_eq_zero {K : Type*} [Field K] [Infinite K] {n : ℕ} (W : Submodule K (Fin n → K))
    (f : MvPolynomial (Fin n) K) :
    (∀ x ∈ W, MvPolynomial.eval x f = 0) ↔ pull W f = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [eval_pull, map_zero]
    exact h _ (Submodule.coe_mem _)
  · intro h x hx
    have hs := (Module.finBasis K W).sum_repr ⟨x, hx⟩
    have := eval_pull W f (fun j => (Module.finBasis K W).repr ⟨x, hx⟩ j)
    rw [hs, h, map_zero] at this
    exact this.symm

end W298A

open W298A in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08617.main := by
  intro K _ _ n p q hp hq
  classical
  have hne : ∀ f : MvPolynomial (Fin n) K, MvPolynomial.eval 0 f = 0 →
      ∃ r, r ∈ OMA.S_arxiv_2005_08617.vanishingCodimensions f := by
    intro f hf
    refine ⟨_, ⊥, ?_, rfl⟩
    intro x hx
    rw [Submodule.mem_bot] at hx
    subst hx
    exact hf
  refine ⟨Nat.find (hne p hp), Nat.find (hne q hq), ⟨Nat.find_spec (hne p hp),
    fun r hr => Nat.find_min' _ hr⟩, ⟨Nat.find_spec (hne q hq), fun r hr => Nat.find_min' _ hr⟩,
    ?_, ?_⟩
  · rcases min_choice (Nat.find (hne p hp)) (Nat.find (hne q hq)) with h | h
    · rw [h]
      obtain ⟨W, hW, hr⟩ := Nat.find_spec (hne p hp)
      exact ⟨W, fun x hx => by rw [map_mul, hW x hx, zero_mul], hr⟩
    · rw [h]
      obtain ⟨W, hW, hr⟩ := Nat.find_spec (hne q hq)
      exact ⟨W, fun x hx => by rw [map_mul, hW x hx, mul_zero], hr⟩
  · rintro r ⟨W, hW, rfl⟩
    rw [pull_eq_zero] at hW
    unfold pull at hW
    rw [map_mul, mul_eq_zero] at hW
    rcases hW with h | h
    · refine le_trans (min_le_left _ _) (Nat.find_min' _ ⟨W, ?_, rfl⟩)
      rw [pull_eq_zero]; exact h
    · refine le_trans (min_le_right _ _) (Nat.find_min' _ ⟨W, ?_, rfl⟩)
      rw [pull_eq_zero]; exact h
