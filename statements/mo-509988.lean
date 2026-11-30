import Mathlib

/-!
# Set-theoretic Yang-Baxter solutions and finite racks

Source: https://mathoverflow.net/questions/509988
-- Credit: @max-otc

Claim (the question, "does there exist ..."): for every finite set-theoretic solution `(X, r)`
of the Yang-Baxter equation there is a finite rack `Y` such that, for all `n`, every element
of the braid group `B_n` that acts trivially on `Y^n` (with the action induced by
`r_Y(a, b) = (b ◁ a, b)`) also acts trivially on `X^n`.

The source text is cut off after "also acts"; it is read as "also acts trivially on `X^n`".

Conventions:
* A solution is a bijection `r : X × X ≃ X × X` with
  `(id × r)(r × id)(id × r) = (r × id)(id × r)(r × id)`.
* The generator `σ_i` (`0 ≤ i < n - 1`) of `B_n` acts on `X^n = Fin n → X` by applying `r` to
  coordinates `i` and `i + 1`; `σ_i⁻¹` acts by `r⁻¹`.
* Every element of `B_n` is a word in the `σ_i^{±1}`, and the action is well defined on `B_n`
  because `r` satisfies the Yang-Baxter equation (for racks too). So quantifying over words
  `List (ℕ × Bool)` (`true` is `σ_i`, `false` is `σ_i⁻¹`) is the same as quantifying over
  elements of `B_n`.
* A rack is `(Y, ◁)` with `a ◁ (b ◁ c) = (a ◁ b) ◁ (a ◁ c)` and `c ↦ a ◁ c` bijective for each
  `a`. Bijectivity is expressed by an explicit two-sided inverse `inv a`.
  Then `r_Y(a, b) = (b ◁ a, b)` and `r_Y⁻¹(a, b) = (inv b a, b)`.
-/

namespace OMA.S_mo_509988

/-- Action of one generator at position `i` on `Fin n → Z`: apply `h` to coordinates `i`, `i+1`.
If `i + 1 ≥ n` it does nothing. -/
def step {Z : Type} (n : ℕ) (h : Z × Z → Z × Z) (i : ℕ) (x : Fin n → Z) : Fin n → Z :=
  if hi : i + 1 < n then
    let p := h (x ⟨i, by omega⟩, x ⟨i + 1, hi⟩)
    Function.update (Function.update x ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2
  else x

/-- Action of a braid word on `Fin n → Z`. Here `f` is the action of `σ_i`, `g` that of `σ_i⁻¹`,
and the letter `(i, true)` is `σ_i`, `(i, false)` is `σ_i⁻¹`. -/
def act {Z : Type} (f g : Z × Z → Z × Z) (n : ℕ) : List (ℕ × Bool) → (Fin n → Z) → (Fin n → Z)
  | [], x => x
  | (i, b) :: w, x => step n (if b then f else g) i (act f g n w x)

/-- `r` satisfies the Yang-Baxter equation
`(id × r)(r × id)(id × r) = (r × id)(id × r)(r × id)`. -/
def YBE {X : Type} (r : X × X → X × X) : Prop :=
  ∀ t : X × X × X,
    (fun u : X × X × X => ((u.1, r (u.2.1, u.2.2)).1, (r (u.2.1, u.2.2)).1, (r (u.2.1, u.2.2)).2))
      ((fun u : X × X × X => ((r (u.1, u.2.1)).1, (r (u.1, u.2.1)).2, u.2.2))
        ((fun u : X × X × X => (u.1, (r (u.2.1, u.2.2)).1, (r (u.2.1, u.2.2)).2)) t)) =
    (fun u : X × X × X => ((r (u.1, u.2.1)).1, (r (u.1, u.2.1)).2, u.2.2))
      ((fun u : X × X × X => (u.1, (r (u.2.1, u.2.2)).1, (r (u.2.1, u.2.2)).2))
        ((fun u : X × X × X => ((r (u.1, u.2.1)).1, (r (u.1, u.2.1)).2, u.2.2)) t))

theorem main :
    ∀ (X : Type) [Finite X] (r : X × X ≃ X × X), YBE r →
      ∃ Y : Type, Finite Y ∧ ∃ op inv : Y → Y → Y,
        (∀ a b c, op a (op b c) = op (op a b) (op a c)) ∧
        (∀ a b, op a (inv a b) = b ∧ inv a (op a b) = b) ∧
        ∀ (n : ℕ) (w : List (ℕ × Bool)), (∀ p ∈ w, p.1 + 1 < n) →
          (∀ y : Fin n → Y,
            act (fun p : Y × Y => (op p.2 p.1, p.2)) (fun p : Y × Y => (inv p.2 p.1, p.2))
              n w y = y) →
          ∀ x : Fin n → X, act (fun p => r p) (fun p => r.symm p) n w x = x := by
  sorry

end OMA.S_mo_509988
