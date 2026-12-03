import OMAStatements.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have h1 : HasDerivAt (fun w : ℂ => w - 2 * w ^ 2) (1 - 4 * z) z := by
    have ha : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hb : HasDerivAt (fun w : ℂ => 2 * w ^ 2) (2 * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul 2
    have hsub : HasDerivAt (fun w : ℂ => w - 2 * w ^ 2) (1 - 2 * (2 * z ^ 1)) z := ha.sub hb
    convert hsub using 1
    ring
  have h2 : HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2))
      (-Complex.I * (1 + 4 * z)) z := by
    have ha : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hb : HasDerivAt (fun w : ℂ => 2 * w ^ 2) (2 * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul 2
    have hadd : HasDerivAt (fun w : ℂ => w + 2 * w ^ 2) (1 + 2 * (2 * z ^ 1)) z := ha.add hb
    have hmul : HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2))
        (-Complex.I * (1 + 2 * (2 * z ^ 1))) z := hadd.const_mul (-Complex.I)
    convert hmul using 1
    ring
  have h3 : HasDerivAt (fun w : ℂ => -2 * Complex.I * w ^ 3)
      (-6 * Complex.I * z ^ 2) z := by
    have hmul : HasDerivAt (fun w : ℂ => -2 * Complex.I * w ^ 3)
        (-2 * Complex.I * (3 * z ^ 2)) z := (hasDerivAt_pow 3 z).const_mul (-2 * Complex.I)
    convert hmul using 1
    ring
  refine ⟨?_, ?_⟩
  · rw [h1.deriv, h2.deriv, h3.deriv]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((1 + 4 * z) ^ 2 + 36 * z ^ 4) * hi2
  · norm_num
