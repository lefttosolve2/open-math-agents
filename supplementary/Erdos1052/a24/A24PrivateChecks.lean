import A24Private
import A24Numerals

/-! Kernel checks of the modular obstructions for the high exponent classes. -/
namespace Erdos1052.Fifth73.PrivateFactor
set_option maxRecDepth 40000
private theorem same_seed : seed = Raw.seed := by funext i; fin_cases i <;> rfl

private theorem same_iter (m a k : ℕ) : squareIter m a k = Raw.squareIter m a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [squareIter,Raw.squareIter,ih]

theorem nonzero_high (i : Fin 5) (k : Fin 12) :
    squareIter (dyadicPart i (k.val+5)) (forbidden i) 20 ≠ 0 := by
  have samePart : dyadicPart i (k.val+5) = Raw.dyadicPart i (k.val+5) := by
    simp only [dyadicPart,Raw.dyadicPart,same_seed]
  have sameBad : forbidden i = Raw.forbidden i := by
    have hw : wheel=Raw.wheel := by decide +kernel
    have hl : labels.prod=Raw.labels.prod := by decide +kernel
    have ht := congrArg (fun f : Fin 5 → ℕ =>
      (((List.finRange 5).filter (· != i)).map (fun t => f t^131072-1)).prod) same_seed
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hw hl) ht
  rw [samePart,sameBad,same_iter]
  exact Raw.all_high_residues i k

end Erdos1052.Fifth73.PrivateFactor
