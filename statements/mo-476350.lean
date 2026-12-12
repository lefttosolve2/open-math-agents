import Mathlib

/-!
# An exact coefficient test for the higher Dirichlet estimate

Lozio
Source https://mathoverflow.net/questions/476350 by MathsGoose.

We answer the question about the weakest conditions by a necessary
and sufficient approximation test on the coefficients. It is an infinite test and need not be quick
to verify. It works at each order m with exactly the same bound in both
directions. The test only uses the coefficients on smooth probes, finite
linear combinations, and distances in a product of L² spaces. It does
not require finding weak solutions. Geometry is held fixed as in the
question. Read the first-order term as b·∇u.

On a smooth bounded domain, use the weak derivative characterization:
a distributional derivative is in L² with norm at most M precisely when
its action on compactly supported smooth tests is bounded by M times
their L² norm. This is the Riesz characterization, by density.
We use the maximum of these norms up through order m+2 on the left,
and the Hilbert sum of ‖u‖₂ and the H^m norm of f on the right. Ordered
coordinate words may repeat mixed partials. These are equivalent choices
of norms for the estimate in the question.

A state stores u, the derivatives of f through order m (including f),
and the gradient of u, all as independent L² slots. The rows below
impose in order:
* that the stored gradient differentiates the zero extension of u
  (test on the whole space, giving the H¹₀ condition on smooth domains),
* that the stored derivatives of f are correct on the open set,
* the weak divergence equation on the open set.

A probe stores the actual L² classes of the restricted ordinary
derivatives of a compactly supported smooth function. The coefficient
maps are multiplication on L² by aᵢⱼ, bⱼ and c for bounded measurable
coefficients. The criterion even permits arbitrary bounded operators
in those slots, without ellipticity. The approximation condition asks
to subtract from each derivative row a bounded data term so the remainder
can be approximated arbitrarily well by the explicitly generated rows.
-/

namespace OMA.S_mo_476350

open MeasureTheory Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
noncomputable section

abbrev E (d : ℕ) := Fin d → ℝ
abbrev V {d : ℕ} (U : Set (E d)) := ↥(Lp ℝ 2 (volume.restrict U))
abbrev Word (d m : ℕ) := Σ k : Fin (m+1), Fin k.val → Fin d
abbrev ArrayL2 {d : ℕ} (U : Set (E d)) (m : ℕ) :=
  PiLp 2 (fun _ : Word d m => V U)
abbrev Data {d : ℕ} (U : Set (E d)) (m : ℕ) := WithLp 2 (V U × ArrayL2 U m)
abbrev State {d : ℕ} (U : Set (E d)) (m : ℕ) :=
  WithLp 2 (Data U m × PiLp 2 (fun _ : Fin d => V U))

variable {d m : ℕ} {U : Set (E d)}

structure Probe (U : Set (E d)) where
  φ : E d → ℝ
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  jet : ∀ k : ℕ, (Fin k → Fin d) → V U
  agree : ∀ k w, (jet k w : E d → ℝ) =ᵐ[volume.restrict U]
    fun x => iteratedFDeriv ℝ k φ x (fun i => Pi.single (w i) 1)

def Probe.base (p : Probe U) := p.jet 0 Fin.elim0
def Probe.grad (p : Probe U) (i : Fin d) := p.jet 1 (fun _ => i)
def Probe.deriv (p : Probe U) (w : Word d m) :=
  ((-1:ℝ)^w.1.val) • p.jet w.1.val w.2

structure Coeff (U : Set (E d)) where
  a : Fin d → Fin d → (V U →L[ℝ] V U)
  b : Fin d → (V U →L[ℝ] V U)
  c : V U →L[ℝ] V U

def datum : State U m →L[ℝ] Data U m := WithLp.fstL 2 ℝ _ _
def value : State U m →L[ℝ] V U := (WithLp.fstL 2 ℝ _ _).comp datum
def rhs (w : Word d m) : State U m →L[ℝ] V U :=
  (PiLp.proj 2 (fun _ : Word d m => V U) w).comp ((WithLp.sndL 2 ℝ _ _).comp datum)
def grad (i : Fin d) : State U m →L[ℝ] V U :=
  (PiLp.proj 2 (fun _ : Fin d => V U) i).comp (WithLp.sndL 2 ℝ _ _)

def row (x : V U) (A : State U m →L[ℝ] V U) : State U m :=
  ContinuousLinearMap.adjoint A x

def emptyWord (d m : ℕ) : Word d m := ⟨0, Fin.elim0⟩

def rows (m : ℕ) (L : Coeff U) : Set (State U m) :=
  {r | (∃ (p : Probe U) (i : Fin d), r = row p.base (grad i) + row (p.grad i) value) ∨
    (∃ (p : Probe U) (w : Word d m), tsupport p.φ ⊆ U ∧
      r = row p.base (rhs w) - row (p.deriv w) (rhs (emptyWord d m))) ∨
    (∃ p : Probe U, tsupport p.φ ⊆ U ∧
      r = (∑ j, (row p.base ((L.b j).comp (grad j)) -
            ∑ i, row (p.grad i) ((L.a i j).comp (grad j)))) +
        row p.base (L.c.comp value) - row p.base (rhs (emptyWord d m)))}

def Weak (L : Coeff U) (z : State U m) : Prop :=
  (∀ (p : Probe U) (i : Fin d), ⟪p.base,grad i z⟫ + ⟪p.grad i,value z⟫ = 0) ∧
  (∀ (p : Probe U) (w : Word d m), tsupport p.φ ⊆ U →
    ⟪p.base,rhs w z⟫ = ⟪p.deriv w,rhs (emptyWord d m) z⟫) ∧
  (∀ p : Probe U, tsupport p.φ ⊆ U →
    (∑ j, (⟪p.base,L.b j (grad j z)⟫ -
      ∑ i, ⟪p.grad i,L.a i j (grad j z)⟫)) +
      ⟪p.base,L.c (value z)⟫ = ⟪p.base,rhs (emptyWord d m) z⟫)

def Estimate (m : ℕ) (L : Coeff U) (C : ℝ) : Prop :=
  ∀ z : State U m, Weak L z →
    ∀ w : Word d (m+2), ∃ g : V U, ‖g‖ ≤ C * ‖datum z‖ ∧
      ∀ p : Probe U, tsupport p.φ ⊆ U → ⟪p.base,g⟫ = ⟪p.deriv w,value z⟫

def Test (m : ℕ) (L : Coeff U) (C : ℝ) : Prop :=
  ∀ (p : Probe U), tsupport p.φ ⊆ U → ∀ w : Word d (m+2),
    ∃ y : Data U m, ‖y‖ ≤ C * ‖p.base‖ ∧
      ∀ ε : ℝ, 0 < ε → ∃ r ∈ Submodule.span ℝ (rows m L),
        ‖row (p.deriv w) value - ContinuousLinearMap.adjoint datum y - r‖ < ε

theorem main : ∀ (d m : ℕ) (U : Set (E d)) (L : Coeff U) (C : ℝ),
    0 ≤ C → (Estimate m L C ↔ Test m L C) := by
  sorry

end
end OMA.S_mo_476350
