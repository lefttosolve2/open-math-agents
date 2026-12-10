import Mathlib

/-!
# Ultrapowers and complemented subspaces

Source: https://mathoverflow.net/questions/161863
Credit: @moopmopper

The question (paraphrased). Let `Y` be a closed subspace of a Banach space `X` and let `U` be a
nontrivial (that is, non-principal) ultrafilter on `ℕ`. If `Y` is complemented in `X`, then the
natural copy of the ultrapower `Y_U` in `X_U` is complemented. The source asks two questions:
`Q1`: is the converse implication true? `Q2`: is `(c_0)_U` complemented in `(ℓ_∞)_U`?

Formalized here: `Q2`, in its positive form: for every non-principal ultrafilter `U` on `ℕ`,
the natural copy of `(c_0)_U` in `(ℓ_∞)_U` is complemented. The source does not say which answer
it expects; a proof of `main` answers `Q2` positively, a disproof (a non-principal `U` for which
the copy is not complemented) answers it negatively. Since `c_0` is not complemented in `ℓ_∞`
(Phillips), a positive answer to `Q2` would also answer `Q1` negatively. `Q1` itself is not
formalized.

Conventions:
* Scalars are real (the source does not specify the field; real Banach spaces are used).
* `ℓ_∞` is `lp (fun _ : ℕ => ℝ) ⊤` (bounded real sequences, sup norm) and `c_0` is its subspace
  of sequences tending to `0`.
* The ultrapower of a Banach space `E` along `U` is, as usual, the quotient of the space
  `lp (fun _ : ℕ => E) ⊤` of bounded sequences in `E` by the subspace of sequences `x` with
  `‖x i‖ → 0` along `U`, with the quotient norm (which equals `lim_U ‖x i‖`). Here `E = ℓ_∞`,
  the bounded sequences in `ℓ_∞` form `V`, the null subspace is `nullSub U`, and `(ℓ_∞)_U` is the
  quotient module `V ⧸ nullSub U`, which carries the quotient topology (Mathlib's instance for
  quotients of topological modules); this is the topology of the quotient norm.
* The natural copy of `(c_0)_U` in `(ℓ_∞)_U` is the image under the quotient map of the
  bounded sequences in `ℓ_∞` all of whose terms lie in `c_0` (`c0Seq`).
* Both subspaces are written as `Submodule.span` of the corresponding sets; each of these sets is
  already a linear subspace, so the span is the set itself (this only avoids writing the
  closure proofs).
* Complemented means: there is a bounded (continuous) linear projection onto the subspace,
  i.e. Mathlib's `Submodule.ClosedComplemented` (a continuous linear map from the whole space
  onto the subspace that fixes every vector of the subspace).
* Non-principal is written `(U : Filter ℕ) ≤ Filter.cofinite`: every cofinite set belongs
  to `U`, equivalently `U` contains no finite set.
-/

-- Credit: @moopmopper

namespace OMA.S_mo_161863

open Filter Topology

/-- `ℓ_∞`: bounded real sequences with the sup norm. -/
abbrev Linf : Type := lp (fun _ : ℕ => ℝ) ⊤

/-- Bounded sequences of elements of `ℓ_∞`; the ultrapower `(ℓ_∞)_U` is a quotient of this space. -/
abbrev V : Type := lp (fun _ : ℕ => Linf) ⊤

/-- The subspace of `V` of sequences whose norms tend to `0` along `U`. -/
noncomputable def nullSub (U : Ultrafilter ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | Tendsto (fun i => ‖x i‖) (U : Filter ℕ) (𝓝 0)}

/-- The bounded sequences in `ℓ_∞` all of whose terms lie in `c_0`. -/
noncomputable def c0Seq : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∀ i : ℕ, Tendsto (fun n => (x i : ℕ → ℝ) n) atTop (𝓝 0)}

/-- `Q2` of the source, positive form: for every non-principal ultrafilter `U` on `ℕ`, the natural
copy of `(c_0)_U` in `(ℓ_∞)_U = V ⧸ nullSub U` is complemented. -/
theorem main : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    (Submodule.map (nullSub U).mkQ c0Seq).ClosedComplemented := by
  sorry

end OMA.S_mo_161863
