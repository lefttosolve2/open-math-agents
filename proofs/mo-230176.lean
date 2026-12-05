import OMAStatements.S_mo_230176
open OMA.S_mo_230176
namespace OMAAux_S_mo_230176
def W := ℝ

lemma key (V : Type) [AddCommGroup V] [Module ℚ V] (hV : Cardinal.mk V = Cardinal.continuum) :
    ∃ e : ℝ ≃ V, ∀ x y : ℝ, e (x + y) = e x + e y := by
  have inf : Infinite V := Cardinal.infinite_iff.mpr (hV ▸ Cardinal.aleph0_le_continuum)
  have rk : Module.rank ℚ V = Cardinal.continuum := by
    rw [← hV]
    apply Module.Free.rank_eq_mk_of_infinite_lt
    rw [Cardinal.mkRat, Cardinal.lift_aleph0, hV, Cardinal.lift_continuum]
    exact Cardinal.aleph0_lt_continuum
  have e : Nonempty (ℝ ≃ₗ[ℚ] V) := by
    apply nonempty_linearEquiv_of_lift_rank_eq
    rw [Real.rank_rat_real, rk]
  obtain ⟨e⟩ := e
  exact ⟨e.toEquiv, fun x y => map_add e x y⟩
theorem main_aux : ∀ U : ℝ → ℝ → ℝ,
    (∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y)) ↔
    (∃ G : AddCommGroup ℝ,
      (∀ x y, G.add x y = U x y) ∧
      Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid))  := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.addCommGroup, fun x y => ?_, ⟨?_⟩⟩
    · show f (f.symm x + f.symm y) = U x y
      rw [hf, f.apply_symm_apply, f.apply_symm_apply]
    · letI := f.symm.addCommGroup
      exact f.symm.module ℚ
  · rintro ⟨G, hG, ⟨M⟩⟩
    have card : Cardinal.mk W = Cardinal.continuum := Cardinal.mk_real
    obtain ⟨e, he⟩ := @key W G M card
    refine ⟨e, fun x y => ?_⟩
    exact (he x y).trans (hG (e x) (e y))
end OMAAux_S_mo_230176

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by exact @OMAAux_S_mo_230176.main_aux
