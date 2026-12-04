import OMAStatements.S_mo_368321

namespace OMA.P_mo_368321

open OMA.S_mo_368321

theorem solution : ∀ (f g T : ℝ → ℝ) (x t b : ℝ),
    (∀ y, HasDerivAt f (g y) y) → HasDerivAt g b x →
    T t = f x → HasDerivAt T (b + (g x)^2) t →
    HasDerivAt (fun s => Real.exp (T s)) (Real.exp (f x) * (b + (g x)^2)) t ∧
    HasDerivAt (fun y => Real.exp (f y) * g y) (Real.exp (f x) * (b + (g x)^2)) x := by
  intro f g T x t b hf hg hT hTd
  constructor
  · have h := hTd.exp
    rw [hT] at h
    exact h
  · have hexp : HasDerivAt (fun y => Real.exp (f y)) (Real.exp (f x) * g x) x := (hf x).exp
    refine (hexp.mul hg).congr_deriv ?_
    ring

end OMA.P_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := OMA.P_mo_368321.solution
