import OMAStatements.S_mo_470893
import Mathlib

/-!
# Crossed homomorphisms as sections of the semidirect product (MathOverflow 470893)

Shows that `f : G → A` is an `α`-crossed homomorphism if and only if `g ↦ (ofAdd (f g), g)`
defines the unique group-homomorphism section `s : G →* Multiplicative A ⋊[α] G` with
`(s g).left.toAdd = f g`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have hf1 : f 1 = 0 := by
      have h := hf 1 1
      simp only [mul_one, map_one, MulAut.one_apply, toAdd_ofAdd] at h
      exact (add_left_cancel (by simpa using h.symm : f 1 + f 1 = f 1 + 0))
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by
          ext
          · simpa [SemidirectProduct.one_left] using hf1
          · rfl
        map_mul' := fun g h => by
          ext
          · simp [SemidirectProduct.mul_left, hf g h]
          · rfl }
    refine ⟨s, ⟨by ext g; rfl, fun g => rfl⟩, ?_⟩
    rintro s' ⟨hr, hl⟩
    ext g
    · simpa [s] using hl g
    · exact DFunLike.congr_fun hr g
  · rintro ⟨s, ⟨hr, hl⟩, _⟩ g h
    have hmul := congrArg (fun x : Multiplicative A ⋊[α] G => x.left.toAdd) (s.map_mul g h)
    have hrg : (s g).right = g := DFunLike.congr_fun hr g
    rw [← hl (g * h), hmul, SemidirectProduct.mul_left, toAdd_mul, hrg, hl g]
    have hof : Multiplicative.ofAdd (f h) = (s h).left := by
      rw [← hl h]
      exact ofAdd_toAdd (s h).left
    rw [hof]
