import OMAStatements.S_mo_284165
import Mathlib

abbrev OMA.G := Multiplicative (ℤ × ℤ)

theorem OMA.notFree : ¬ IsFreeGroup OMA.G := by
  intro hF
  classical
  by_cases h : ∃ x y : IsFreeGroup.Generators OMA.G, x ≠ y
  · obtain ⟨x, y, hxy⟩ := h
    let φ : OMA.G →* Equiv.Perm (Fin 3) := IsFreeGroup.lift
      (fun z => if z = x then Equiv.swap 0 1 else Equiv.swap 1 2)
    have := congrArg φ (mul_comm (IsFreeGroup.of x) (IsFreeGroup.of y))
    simp only [φ, map_mul, IsFreeGroup.lift_of, if_neg (Ne.symm hxy)] at this
    revert this
    decide
  · simp only [not_exists, not_not] at h
    let h1 : OMA.G →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicative
      ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ))
    let h2 : OMA.G →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicative
      ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ))
    have triv : ∀ f : OMA.G →* Multiplicative (ZMod 2),
        (∀ z, f (IsFreeGroup.of z) = 1) → f = 1 := fun f hf =>
      IsFreeGroup.ext_hom (f := f) (g := 1) (fun z => by simp [hf])
    have n1 : h1 ≠ 1 := by
      intro e
      have := DFunLike.congr_fun e (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
      revert this
      simp [h1]

    have n2 : h2 ≠ 1 := by
      intro e
      have := DFunLike.congr_fun e (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))
      revert this
      simp [h2]

    have n3 : h1 * h2 ≠ 1 := by
      intro e
      have := DFunLike.congr_fun e (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
      revert this
      simp [h1, h2]

    rcases isEmpty_or_nonempty (IsFreeGroup.Generators OMA.G) with hE | ⟨⟨x⟩⟩
    · exact n1 (triv h1 (fun z => isEmptyElim z))
    · have a1 : h1 (IsFreeGroup.of x) ≠ 1 := fun e => n1 (triv h1 (fun z => by rw [h z x]; exact e))
      have a2 : h2 (IsFreeGroup.of x) ≠ 1 := fun e => n2 (triv h2 (fun z => by rw [h z x]; exact e))
      have key : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
      exact n3 (triv _ (fun z => by rw [h z x, MonoidHom.mul_apply]; exact key _ _ a1 a2))

theorem OMA.solution : type_of% @OMA.S_mo_284165.main := by
  refine ⟨OMA.G, OMA.G, inferInstance,
    PartialOrder.lift (fun g : OMA.G => toLex (Multiplicative.toAdd g)) (fun a b h => by simpa using h),
    inferInstance, ⟨1⟩, ⟨?_, ?_⟩, ?_, ?_, OMA.notFree⟩
  · intro t u v _ _
    show toLex (Multiplicative.toAdd u) ≤ toLex (Multiplicative.toAdd v) ∨
      toLex (Multiplicative.toAdd v) ≤ toLex (Multiplicative.toAdd u)
    exact le_total _ _
  · intro u v
    rcases le_total (toLex (Multiplicative.toAdd u)) (toLex (Multiplicative.toAdd v)) with h | h
    · exact ⟨u, le_refl (toLex (Multiplicative.toAdd u)), h⟩
    · exact ⟨v, h, le_refl (toLex (Multiplicative.toAdd v))⟩
  · intro g u v
    show toLex (Multiplicative.toAdd u) ≤ toLex (Multiplicative.toAdd v) ↔
      toLex (Multiplicative.toAdd (g * u)) ≤ toLex (Multiplicative.toAdd (g * v))
    simp only [toAdd_mul, Prod.Lex.toLex_le_toLex, Prod.fst_add, Prod.snd_add]
    omega
  · intro g t h
    exact mul_eq_right.mp h
