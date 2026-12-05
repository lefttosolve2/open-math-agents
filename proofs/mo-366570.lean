import OMAStatements.S_mo_366570
open OMA.S_mo_366570
namespace OMAAux_S_mo_366570

theorem main_aux : ∀ (n : ℕ) (b c : Bil n) (x y z : V n),
  HasDerivAt (fun t => jac b c t x y z)
    (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
      b z (c x y) + c z (b x y)) 0  := by
  intro n b c x y z
  have key : ∀ u v w : V n, HasDerivAt (fun t => deform b c t u (deform b c t v w))
      (b u (c v w) + c u (b v w)) 0 := by
    intro u v w
    have e : (fun t => deform b c t u (deform b c t v w)) = fun t : ℝ =>
        b u (b v w) + t • (b u (c v w) + c u (b v w)) + (t^2) • c u (c v w) := by
      funext t
      simp only [deform, map_add, map_smul]
      module
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => t • (b u (c v w) + c u (b v w)))
        (b u (c v w) + c u (b v w)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (b u (c v w) + c u (b v w))
    have h2 : HasDerivAt (fun t : ℝ => (t^2) • c u (c v w)) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0:ℝ)).smul_const (c u (c v w))
    have h3 := (h1.const_add (b u (b v w))).add h2
    rw [add_zero] at h3
    exact h3
  have h := ((key x y z).add (key y z x)).add (key z x y)
  refine h.congr_deriv ?_
  abel
end OMAAux_S_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by exact @OMAAux_S_mo_366570.main_aux
