import OMAStatements.S_mo_236445
import Mathlib

/-!
A relation of `G` eventually holds in the approximating groups, hence eventually lies in the
subgroups, hence holds in `A`. So the marking of `A` factors through the marking of `G`, and the
induced map is surjective. Its kernel is described by the eventual membership hypothesis.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have h3 : ∀ᶠ _ in (atTop : Filter ℕ), a w = 1 := by
      filter_upwards [h1 w, h2 w] with i hi1 hi2
      refine hi2.mp ?_
      rw [hi1.mpr hw]
      exact (Ki i).one_mem
    exact eventually_const.mp h3
  have hri : Function.RightInverse (Function.surjInv hg) g := Function.rightInverse_surjInv hg
  obtain ⟨φ, hφ⟩ : ∃ φ : G →* A, ∀ w, φ (g w) = a w :=
    ⟨g.liftOfRightInverse (Function.surjInv hg) hri ⟨a, hker⟩,
      fun w => g.liftOfRightInverse_comp_apply (Function.surjInv hg) hri ⟨a, hker⟩ w⟩
  refine ⟨φ, ?_, MonoidHom.ext hφ, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha y
    exact ⟨g w, hφ w⟩
  · intro w
    rw [MonoidHom.mem_ker, hφ w]
    constructor
    · intro haw
      filter_upwards [h2 w] with i hi
      exact hi.mpr haw
    · intro hev
      have h3 : ∀ᶠ _ in (atTop : Filter ℕ), a w = 1 := by
        filter_upwards [h2 w, hev] with i hi hk
        exact hi.mp hk
      exact eventually_const.mp h3
