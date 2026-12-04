import Mathlib

/-!
# Polynomial function from $S^3$ to $S^3$ and quaternions

Source: https://mathoverflow.net/questions/84877
Credit: @bufoproover

Let $S^3$ be the Euclidean unit sphere in $\mathbb{R}^4$, identified with the
real quaternions of squared norm one. The coordinates in the basis $1,i,j,k$
are indexed by `Fin 4`: indices 0 through 3 correspond to the source indices
1 through 4, for both the variables and the output coordinates.

A function $g : S^3 \to S^3$ is polynomial if there are four real polynomials
in four variables whose evaluations give the four coordinates of $g(x)$
at every $x \in S^3$. The polynomials define a map on all of $\mathbb{R}^4$,
but agreement with $g$ is required only on $S^3$.

Let $F$ be the smallest set of self-maps of $S^3$ containing all constant
self-maps, the identity, and all isometries for the distance inherited from
$\mathbb{R}^4$. Whenever $f,g \in F$, the map $x \mapsto \overline{f(x)}$,
the composition $f \circ g$, and the map $x \mapsto f(x)g(x)$ belong to $F$.
The bar is quaternion conjugation, and the product is quaternion
multiplication in the displayed order.

Does every polynomial self-map of $S^3$ belong to $F$, as an exact equality
of functions with a map obtained by finitely many applications of these rules?
-/

namespace OMA.S_mo_84877

abbrev S3 := {q : Quaternion ℝ // Quaternion.normSq q = 1}

def coordinates (q : Quaternion ℝ) : Fin 4 → ℝ :=
  ![q.re, q.imI, q.imJ, q.imK]

def IsPolynomial (g : S3 → S3) : Prop :=
  ∃ p : Fin 4 → MvPolynomial (Fin 4) ℝ,
    ∀ (x : S3) (i : Fin 4),
      MvPolynomial.eval (coordinates x.val) (p i) = coordinates (g x).val i

noncomputable def sphereConj (q : S3) : S3 :=
  ⟨star q.val, by
    change Quaternion.normSq (star q.val) = 1
    simpa only [Quaternion.normSq_eq_norm_mul_self, Quaternion.norm_star] using q.property⟩

noncomputable def sphereMul (p q : S3) : S3 :=
  ⟨p.val * q.val, by
    change Quaternion.normSq (p.val * q.val) = 1
    calc
      Quaternion.normSq (p.val * q.val) =
          (‖p.val‖ * ‖p.val‖) * (‖q.val‖ * ‖q.val‖) := by
        rw [Quaternion.normSq_eq_norm_mul_self, norm_mul]
        ring
      _ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self p.val,
          ← Quaternion.normSq_eq_norm_mul_self q.val, p.property, q.property, one_mul]⟩

def F : Set (S3 → S3) :=
  Set.sInter {A : Set (S3 → S3) |
    (∀ c : S3, Function.const S3 c ∈ A) ∧
    (id ∈ A) ∧
    (∀ f : S3 → S3, Isometry f → f ∈ A) ∧
    (∀ f g : S3 → S3, f ∈ A → g ∈ A →
      (sphereConj ∘ f) ∈ A ∧
      (f ∘ g) ∈ A ∧
      (fun x => sphereMul (f x) (g x)) ∈ A)}

theorem main : ∀ g : S3 → S3, IsPolynomial g → g ∈ F := by
  sorry

end OMA.S_mo_84877
