import Mathlib

/-!
# Does there exist a leaf of this holomorphic foliation with non trivial holonomy? (first question)

Source: https://mathoverflow.net/questions/302853
Credit: @isaiahadams7

The post asks:
'Let's $\mathcal{F}$ be the holomorphic foliation of $\mathbb{C}^2$ tangent to the kernel of
$\alpha=(sin x) dx -(cos x)dy$. Are all leaves of $\mathcal{F}$ simply connected? If the answer is
no, does there exist a leaf with non trivial holonomy?'

`main` states that not every leaf of the foliation is simply connected (as a topological
subspace of `ℂ × ℂ`). The second question, about holonomy, is NOT covered.

Reading choices:
* Points of `ℂ^2` are pairs `(x, y) : ℂ × ℂ`, with `sin`, `cos`, `exp` the complex functions.
* The function `f (x, y) = exp y * cos x` satisfies `d f = - exp y * α`, and `α` vanishes
  nowhere (`sin x` and `cos x` have no common zero). So `ker α = ker d f` and `f` is a
  submersion; the leaves of the foliation are exactly the connected components of the level
  sets of `f`. We define the leaf through `p` as `connectedComponentIn (f ⁻¹' {f p}) p`.
* Leaves carry the subspace topology from `ℂ × ℂ`; for the fibres of a submersion this agrees
  with the leaf topology. Simple connectivity is Mathlib's `SimplyConnectedSpace`.
* The answer is read as no: `main` is the claim that some leaf is not simply connected.

Disclosure: in the comments, Tom Goodwillie answers 'No and no', notes that the leaves are the
level sets of $e^ycosx$, and describes the leaves with $c \neq 0$ as infinite cyclic covers of
the set where $cos x \neq 0$. There are no answers on the page as of the dump.
-/

namespace OMA.S_mo_302853

/-- The first integral `f (x, y) = exp y * cos x` of the foliation `ker ((sin x) dx - (cos x) dy)`. -/
noncomputable def firstIntegral (p : ℂ × ℂ) : ℂ := Complex.exp p.2 * Complex.cos p.1

/-- The leaf of the foliation through `p`: the connected component of `p` in its level set of
the first integral. -/
def leaf (p : ℂ × ℂ) : Set (ℂ × ℂ) :=
  connectedComponentIn (firstIntegral ⁻¹' {firstIntegral p}) p

/-- Not every leaf of the foliation is simply connected. -/
theorem main : ¬ ∀ p : ℂ × ℂ, SimplyConnectedSpace (leaf p) := by
  sorry

end OMA.S_mo_302853
