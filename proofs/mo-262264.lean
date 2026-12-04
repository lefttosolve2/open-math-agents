import OMAStatements.S_mo_262264

namespace OMA.P_mo_262264

open OMA.S_mo_262264

theorem solution : ∀ (q : ℕ) (φ : ℕ → ℝ),
    ‖∑ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
      Complex.exp ((φ x : ℂ)*Complex.I)‖ ≤
      ((Finset.Icc 1 q).filter (fun x => Nat.Coprime x q)).card := by
  intro q φ
  calc
    ‖∑ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
        Complex.exp ((φ x : ℂ) * Complex.I)‖
        ≤ ∑ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
            ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ _x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => Complex.norm_exp_ofReal_mul_I (φ x)
    _ = ((Finset.Icc 1 q).filter (fun x => Nat.Coprime x q)).card := by simp

end OMA.P_mo_262264

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := OMA.P_mo_262264.solution
