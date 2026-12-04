import OMAStatements.S_mo_404602

open OMA.S_mo_404602

namespace OMA.X_mo_404602

def E (b : Fin 4 → Fin 3 → Bool) : Fin 4 → Fin 4 → ℤ :=
  fun i j => Fin.cases 1 (fun k => if b i k then 1 else -1) j

set_option maxRecDepth 200000 in
theorem finite_check' : ∀ r0 r1 r2 r3 : Fin 3 → Bool,
    (∀ i j, i ≠ j → ∑ k, E ![r0, r1, r2, r3] i k * E ![r0, r1, r2, r3] j k = 0) →
    Finset.univ.image (E ![r0, r1, r2, r3]) = rows₁ ∨
      Finset.univ.image (E ![r0, r1, r2, r3]) = rows₂ := by
  decide +kernel

theorem finite_check (b : Fin 4 → Fin 3 → Bool)
    (h : ∀ i j, i ≠ j → ∑ k, E b i k * E b j k = 0) :
    Finset.univ.image (E b) = rows₁ ∨ Finset.univ.image (E b) = rows₂ := by
  have hb : b = ![b 0, b 1, b 2, b 3] := by
    funext i; fin_cases i <;> rfl
  rw [hb] at h ⊢
  exact finite_check' _ _ _ _ h

end OMA.X_mo_404602

open OMA.X_mo_404602 in
theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hpm h0 horth
  let b : Fin 4 → Fin 3 → Bool := fun i k => decide (X i k.succ = 1)
  have hX : X = E b := by
    funext i j
    induction j using Fin.cases with
    | zero => simp [E, h0 i]
    | succ k =>
      simp only [E, Fin.cases_succ, b]
      rcases hpm i k.succ with h | h <;> simp [h]
  rw [hX] at horth ⊢
  exact finite_check b horth
