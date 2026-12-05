import OMAStatements.S_mo_230176

open Cardinal

private structure KernelCarrier where
  val : ℝ

private theorem linearFromReal (A : Type) [AddCommGroup A] [Module ℚ A] (e : A ≃ ℝ) :
    Nonempty (ℝ ≃ₗ[ℚ] A) := by
  letI : Module.Free ℚ ℝ := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ ℝ)
  letI : Module.Free ℚ A := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ A)
  have hc : Cardinal.mk ℚ < Cardinal.mk ℝ :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt
      (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum)
  have hA : Cardinal.mk ℚ < Cardinal.mk A := by rwa [e.cardinal_eq]
  have h₁ : Module.rank ℚ ℝ = Cardinal.mk ℝ := by
    simpa using (Module.Free.rank_eq_mk_of_infinite_lt (R := ℚ) (M := ℝ) (by simpa using hc))
  have h₂ : Module.rank ℚ A = Cardinal.mk A := by
    simpa using (Module.Free.rank_eq_mk_of_infinite_lt (R := ℚ) (M := A) (by simpa using hA))
  exact Module.nonempty_linearEquiv_iff_rank_eq.mpr (h₁.trans (e.cardinal_eq.symm.trans h₂.symm))

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, h⟩
    refine ⟨f.symm.addCommGroup, ?_, ⟨f.symm.module ℚ⟩⟩
    intro x y
    change f (f.symm x + f.symm y) = U x y
    simpa using h (f.symm x) (f.symm y)
  · rintro ⟨G, h, ⟨M⟩⟩
    let v : KernelCarrier ≃ ℝ := ⟨KernelCarrier.val, KernelCarrier.mk,
      fun x => by cases x; rfl, fun _ => rfl⟩
    letI : AddCommGroup KernelCarrier := @Equiv.addCommGroup KernelCarrier ℝ v G
    letI : Module ℚ KernelCarrier := @Equiv.module ℚ KernelCarrier ℝ _ v G.toAddCommMonoid M
    obtain ⟨E⟩ := linearFromReal KernelCarrier v
    refine ⟨E.toEquiv.trans v, ?_⟩
    intro x y
    change v (E (x + y)) = U (v (E x)) (v (E y))
    rw [map_add]
    exact h _ _
