import OMAStatements.S_mo_416122

/-!
Disproof. In the locally discrete 2-category of nonempty sets the three hypotheses hold,
but the conclusion fails, so the implication is false.

* `Products`: the set of sections `∀ i, D i` is nonempty (choice) and is the product.
* `Split`: an idempotent `e` on `X` splits through its fixed-point set
  `{x // e x = x}`, nonempty since `e x₀` is fixed.
* `ArrowLimits`: the lax limit of `f : A → B` is `A` itself with `p = id`, `q = f`.
* `PairLimits` fails: for `id, not : Bool → Bool` any cone `p : L → Bool` with
  `id ∘ p = not ∘ p` would need a point `x` with `p x = !p x`, but `L` is nonempty.
-/

open OMA.S_mo_416122

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416122.main) := by
  intro hmain
  have hP : Products := by
    intro I D
    refine ⟨⟨∀ i, D i, ⟨fun i => Classical.choice (D i).inhabited'⟩⟩, fun i x => x i, ?_⟩
    intro X a
    refine ⟨fun x i => a i x, fun i => rfl, ?_⟩
    intro u hu
    funext x i
    exact congrFun (hu i) x
  have hS : Split := by
    intro X e he
    obtain ⟨x0⟩ := X.inhabited'
    refine ⟨⟨{x // e x = x}, ⟨⟨e x0, congrFun he x0⟩⟩⟩, Subtype.val,
      fun x => ⟨e x, congrFun he x⟩, rfl, ?_⟩
    funext y
    exact Subtype.ext y.2
  have hA : ArrowLimits := by
    intro A B f
    refine ⟨A, id, f, rfl, ?_⟩
    intro X a b hab
    refine ⟨a, ⟨rfl, hab⟩, ?_⟩
    intro u hu
    exact hu.1
  have hPL := hmain hP hS hA
  obtain ⟨L, p, hp, _⟩ := hPL ⟨Bool, ⟨true⟩⟩ ⟨Bool, ⟨true⟩⟩ id not
  obtain ⟨x⟩ := L.inhabited'
  have hx := congrFun hp x
  simp at hx
