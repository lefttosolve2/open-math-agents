import A24Tables

/-! Numeric high-exponent certificates, using only the standard Lean runtime. -/
namespace Erdos1052.Fifth73.Raw
set_option maxRecDepth 150000
set_option maxHeartbeats 6000000

theorem all_high_residues : ∀ (i : Fin 5) (k : Fin 12),
    squareIter (dyadicPart i (k.val+5)) (forbidden i) 20 ≠ 0 := by decide +kernel

end Erdos1052.Fifth73.Raw
