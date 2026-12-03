import OMAStatements.S_mo_417156

namespace OMA.P_mo_417156
open OMA.S_mo_417156

theorem solution : ∀ (x y : ℝ → ℝ) (t dx dy : ℝ),
  HasDerivAt x dx t → HasDerivAt y dy t → 0 < (x t)^2+(y t)^2 →
  let r := Real.sqrt ((x t)^2+(y t)^2)
  let dr := (2*x t*dx+2*y t*dy)/(2*r)
  HasDerivAt (fun s => x s / Real.sqrt ((x s)^2+(y s)^2)) ((dx*r-x t*dr)/r^2) t ∧
  HasDerivAt (fun s => y s / Real.sqrt ((x s)^2+(y s)^2)) ((dy*r-y t*dr)/r^2) t ∧
  (x t/r)^2+(y t/r)^2=1 := by
  intro x y t dx dy hx hy hpos
  dsimp only
  have hsum : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) (2 * x t * dx + 2 * y t * dy) t := by
    have h1 := hx.pow 2
    have h2 := hy.pow 2
    have h3 := h1.add h2
    have hval : (2 : ℕ) * x t ^ (2 - 1) * dx + (2 : ℕ) * y t ^ (2 - 1) * dy =
        2 * x t * dx + 2 * y t * dy := by norm_num
    rwa [hval] at h3
  have hr : HasDerivAt (fun s => Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
      ((2 * x t * dx + 2 * y t * dy) / (2 * Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) t :=
    hsum.sqrt (ne_of_gt hpos)
  have hrne : Real.sqrt ((x t) ^ 2 + (y t) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  refine ⟨hx.div hr hrne, hy.div hr hrne, ?_⟩
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]

end OMA.P_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := OMA.P_mo_417156.solution
