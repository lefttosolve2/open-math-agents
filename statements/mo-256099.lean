import Mathlib

/-!
# Is "Determinant" a Hochschild coboundary?

Source: https://mathoverflow.net/questions/256099
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_256099

abbrev V (n : ℕ) := Fin n → ℂ

/-- Associative unital complex-algebra multiplication on the fixed vector space `ℂⁿ`. -/
def IsAlgebraMultiplication {n : ℕ} (m : V n → V n → V n) (one : V n) : Prop :=
  (∀ a b c, m (m a b) c = m a (m b c)) ∧
  (∀ a, m one a = a ∧ m a one = a) ∧
  (∀ (c : ℂ) a b, m (c • a) b = c • m a b ∧ m a (c • b) = c • m a b) ∧
  (∀ a b c, m (a + b) c = m a c + m b c ∧ m a (b + c) = m a b + m a c)

/-- The Hochschild differential with coefficients in the dual bimodule `A*`.
An `(n-1)`-linear scalar map is regarded as an `(n-2)`-cochain with values in
`A*` by currying its last argument. This is the coefficient convention stated
by the author in the source comments. -/
def differential {n : ℕ} (m : V n → V n → V n)
    (β : MultilinearMap ℂ (fun _ : Fin (n - 1) => V n) ℂ) (hn : 2 < n)
    (v : Fin n → V n) : ℂ :=
  let snoc : (Fin (n - 2) → V n) → V n → Fin (n - 1) → V n :=
    fun f x i => @Fin.snoc (n - 2) (fun _ => V n) f x
      (Fin.cast (by omega : n - 1 = n - 2 + 1) i)
  let v' : Fin (n - 2 + 1 + 1) → V n := fun i => v (Fin.cast (by omega) i)
  β (snoc (fun i : Fin (n - 2) => v' i.succ.castSucc)
      (m (v' (Fin.cast (by omega) (Fin.last (n - 1)))) (v ⟨0, by omega⟩))) +
    ∑ j : Fin (n - 2), (-1 : ℂ) ^ (j.val + 1) *
      β (snoc
        (fun i : Fin (n - 2) =>
          if i.val = j.val then m (v' j.castSucc.castSucc) (v' j.succ.castSucc)
          else if i.val < j.val then v' i.castSucc.castSucc else v' i.succ.castSucc)
        (v' (Fin.cast (by omega) (Fin.last (n - 1))))) +
    (-1 : ℂ) ^ (n - 1) *
      β (snoc (fun i : Fin (n - 2) => v' i.castSucc.castSucc)
        (m (v' (Fin.last (n - 2)).castSucc)
          (v' (Fin.cast (by omega) (Fin.last (n - 1))))))

/-- The source's first, associative and unital question. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 < n),
      ∃ (m : V n → V n → V n) (one : V n), IsAlgebraMultiplication m one ∧
        ∃ β : MultilinearMap ℂ (fun _ : Fin (n - 1) => V n) ℂ,
          ∀ v : Fin n → V n,
            differential m β hn v = (Matrix.of (fun i j => v i j)).det := by
  sorry

end OMA.S_mo_256099
