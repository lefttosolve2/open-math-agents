import OMAStatements.S_mo_482185

namespace OMA.P_mo_482185

open MvPolynomial OMA.S_mo_482185

/-- Evaluation at the point `(y, y') = (1, i)`, composed with base change `ℝ → ℂ`. -/
noncomputable def ev : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ →+* ℂ :=
  (eval (fun s => Sum.elim (fun _ => 1) (fun _ => Complex.I) s)).comp
    (map (algebraMap ℝ ℂ))

end OMA.P_mo_482185

open MvPolynomial OMA.S_mo_482185 OMA.P_mo_482185 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482185.main) := by
  intro h
  have a : Complex.I ∉ (algebraMap ℝ ℂ).range := by
    rintro ⟨r, hr⟩
    simp [Complex.ext_iff] at hr
  have b : Complex.conjAe ≠ 1 := by
    intro e
    have := congrArg (fun s : ℂ ≃ₐ[ℝ] ℂ => (s Complex.I).im) e
    simp at this
    norm_num at this
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have : Normal ℝ ℂ := IsAlgClosure.normal ℝ ℂ
  have : IsGalois ℝ ℂ := {}
  have k := h ℝ ℂ Complex.finrank_real_complex Complex.conjAe b Complex.I a 1 1
    (fun _ => X 0)
  have m : (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ∈
      weilRestriction Complex.I (Ideal.span (Set.range fun _ : Fin 1 => X 0)) := by
    refine Ideal.subset_span ⟨X 0, Ideal.subset_span ⟨0, rfl⟩, X (Sum.inl 0), X (Sum.inr 0), ?_, Or.inl rfl⟩
    simp [subst]
  rw [k] at m
  have l : normIdeal Complex.conjAe Complex.I (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) ℂ))
      ≤ RingHom.ker ev := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨i, hg⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, ev, RingHom.comp_apply]
    rw [hg]
    simp [subst]
  have := l m
  simp [RingHom.mem_ker, ev] at this
