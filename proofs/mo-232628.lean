import OMAStatements.S_mo_232628

namespace OMA.P_mo_232628

open OMA.S_mo_232628

theorem solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hbdd s t θ hθ0 hθ1
  dsimp only [dual]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hs : sInf (Set.range fun y => f y + s * h y) ≤ f x + s * h x :=
    csInf_le (hbdd s) ⟨x, rfl⟩
  have ht : sInf (Set.range fun y => f y + t * h y) ≤ f x + t * h x :=
    csInf_le (hbdd t) ⟨x, rfl⟩
  have h1 : (1 - θ) * sInf (Set.range fun y => f y + s * h y) ≤ (1 - θ) * (f x + s * h x) :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have h2 : θ * sInf (Set.range fun y => f y + t * h y) ≤ θ * (f x + t * h x) :=
    mul_le_mul_of_nonneg_left ht hθ0
  linarith

end OMA.P_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main :=
  OMA.P_mo_232628.solution
