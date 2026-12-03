import OMAStatements.S_mo_410566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  have top : ∀ (w : Fin m ⊕ Unit → ℝ) (i : Fin m),
      (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec w (Sum.inl i) =
        (A11.mulVec (w ∘ Sum.inl)) i + a12 i * w (Sum.inr ()) := by
    intro w i
    simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.replicateCol]
  have bot : ∀ (w : Fin m ⊕ Unit → ℝ),
      (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec w (Sum.inr ()) =
        dotProduct a21 (w ∘ Sum.inl) + α * w (Sum.inr ()) := by
    intro w
    simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.replicateRow]
  constructor
  · intro h
    ext i
    have := congrFun h (Sum.inl i)
    rw [top] at this
    simpa using this
  · intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hwtop : ∀ i, (A11.mulVec (w ∘ Sum.inl)) i + a12 i * w (Sum.inr ()) = 0 := by
      intro i; rw [← top]; exact congrFun hw (Sum.inl i)
    have hwbot : dotProduct a21 (w ∘ Sum.inl) + α * w (Sum.inr ()) = 0 := by
      rw [← bot]; exact congrFun hw (Sum.inr ())
    have ht : w (Sum.inr ()) ≠ 0 := by
      intro ht
      apply hw0
      have h1 : A11.mulVec (w ∘ Sum.inl) = 0 := by
        ext i; have := hwtop i; rw [ht, mul_zero, add_zero] at this; simpa using this
      have h2 : w ∘ Sum.inl = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA h1
      ext j
      rcases j with i | u
      · exact congrFun h2 i
      · cases u; simpa using ht
    set t := w (Sum.inr ()) with htdef
    have hv : v1 = t⁻¹ • (w ∘ Sum.inl) := by
      apply eq_of_sub_eq_zero
      apply Matrix.eq_zero_of_mulVec_eq_zero hA
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      ext i
      have h3 := congrFun h i
      have h4 := hwtop i
      simp only [Pi.add_apply, Pi.zero_apply] at h3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have : (A11.mulVec (w ∘ Sum.inl)) i = -(a12 i * t) := by linarith
      rw [this]
      field_simp
      linarith
    funext j
    rcases j with i | u
    · rw [top]; simpa using congrFun h i
    · cases u
      rw [bot, Pi.zero_apply]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, mul_one]
      have e : dotProduct a21 v1 = t⁻¹ * dotProduct a21 (w ∘ Sum.inl) := by
        rw [hv, dotProduct_smul, smul_eq_mul]
      have e2 : dotProduct a21 (w ∘ Sum.inl) = -(α * t) := by linarith
      have e3 : (fun x => v1 x) = v1 := rfl
      rw [e3, e, e2]
      field_simp
      ring
