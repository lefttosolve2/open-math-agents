import OMAStatements.S_mo_356819
import Mathlib

namespace OMA.S_mo_356819

lemma aux (p : ℕ) (a b c : ZMod p) (k : ℕ) :
    ∃ x : ZMod p, upper p a b c ^ k = !![a ^ k, x; 0, b ^ k] ∧
      (a - b) * x = c * (a ^ k - b ^ k) := by
  induction k with
  | zero => exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp, by ring⟩
  | succ n ih =>
    obtain ⟨x, hx, hx2⟩ := ih
    refine ⟨a ^ n * c + x * b, ?_, ?_⟩
    · have hu : upper p a b c = !![a, c; 0, b] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [pow_succ, hx, hu, Matrix.mul_fin_two]
      simp [pow_succ]
    · calc (a - b) * (a ^ n * c + x * b) = (a - b) * a ^ n * c + b * ((a - b) * x) := by ring
        _ = _ := by rw [hx2]; ring

end OMA.S_mo_356819

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  obtain ⟨x, hx, hx2⟩ := OMA.S_mo_356819.aux p a b c k
  rw [hx]
  exact ⟨by simp, by simpa using hx2⟩
