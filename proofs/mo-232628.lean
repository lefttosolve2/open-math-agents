import OMAStatements.S_mo_232628

open OMA.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X inst f h hb s t θ hθ hθ1
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro y ⟨x,rfl⟩
  have hs : sInf (Set.range fun x => f x+s*h x) ≤ f x+s*h x := csInf_le (hb s) ⟨x,rfl⟩
  have ht : sInf (Set.range fun x => f x+t*h x) ≤ f x+t*h x := csInf_le (hb t) ⟨x,rfl⟩
  have h1 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hθ1)
  have h2 := mul_le_mul_of_nonneg_left ht hθ
  nlinarith