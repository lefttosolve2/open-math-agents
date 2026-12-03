import OMAStatements.S_mo_230176

namespace OMA.X_mo_230176
open Cardinal

structure Carrier (_ : AddCommGroup ℝ) where
  val : ℝ

def forget (G : AddCommGroup ℝ) : Carrier G ≃ ℝ :=
  ⟨Carrier.val, Carrier.mk, fun x => by cases x; rfl, fun _ => rfl⟩

instance carrierGroup (G : AddCommGroup ℝ) : AddCommGroup (Carrier G) :=
  @Equiv.addCommGroup (Carrier G) ℝ (forget G) G

lemma forget_add (G : AddCommGroup ℝ) (x y : Carrier G) :
    forget G (x + y) = G.add (forget G x) (forget G y) := rfl

lemma forward (U : ℝ → ℝ → ℝ) (f : ℝ ≃ ℝ)
    (hf : ∀ x y : ℝ, f (x + y) = U (f x) (f y)) :
    ∃ G : AddCommGroup ℝ, (∀ x y, G.add x y = U x y) ∧
      Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid) := by
  refine ⟨f.symm.addCommGroup, ?_, ⟨f.symm.module ℚ⟩⟩
  intro x y
  change f (f.symm x + f.symm y) = U x y
  simpa using hf (f.symm x) (f.symm y)

lemma matching_coordinates (X : Type) [AddCommGroup X] [Module ℚ X]
    (he : #X = #ℝ) : Nonempty (ℝ ≃ₗ[ℚ] X) := by
  have hrank : Module.rank ℚ X = Module.rank ℚ ℝ := by
    rw [Module.Free.rank_eq_mk_of_infinite_lt ℚ X, he, Cardinal.mk_real, Real.rank_rat_real]
    simpa [he, Cardinal.mk_real] using Cardinal.aleph0_lt_continuum
  exact Module.nonempty_linearEquiv_iff_rank_eq.mpr hrank.symm

lemma backward (U : ℝ → ℝ → ℝ) (G : AddCommGroup ℝ)
    (hG : ∀ x y, G.add x y = U x y)
    (m : @Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid) :
    ∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y) := by
  letI : Module ℚ (Carrier G) :=
    @Equiv.module ℚ (Carrier G) ℝ _ (forget G) G.toAddCommMonoid m
  obtain ⟨e⟩ := matching_coordinates (Carrier G) (Cardinal.mk_congr (forget G))
  let f : ℝ ≃ ℝ := e.toEquiv.trans (forget G)
  refine ⟨f, fun x y => ?_⟩
  change forget G (e (x + y)) = U (forget G (e x)) (forget G (e y))
  rw [map_add, forget_add, hG]

end OMA.X_mo_230176

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    exact OMA.X_mo_230176.forward U f hf
  · rintro ⟨G, hG, ⟨m⟩⟩
    exact OMA.X_mo_230176.backward U G hG m
