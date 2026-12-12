import OMAStatements.S_mo_462984
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## Interpretation for a smooth finite rank bundle on a real smooth manifold

See A. Schenkel, Module parallel transports in fuzzy gauge theory, Appendix A,
https://arxiv.org/abs/1201.4785 for the section-operator viewpoint (complex
bundles there). The conventions below are for pushforward along the flow.

Here is how to instantiate the general calculation proved below. Let V be
smooth sections and C the families f for which (s,x) ↦ f(s)(x) is smooth.
Take T to consist of scalar components of finite-order linear differential
operators evaluated at individual points in local frames. Order zero tests
alone separate sections. Finite jets are a convenient way of keeping track
of derivatives, even though only pointwise convergence is requested.

Write φ for the base flow and A(t,x) for parallel transport from x to φ(t,x).
In frames, P(t)u at x is A(t,φ(-t,x)) u(φ(-t,x)). This is linear and reverses
by reversing the curve. For small times the matrix A depends smoothly on
time and starting point by the smooth linear ODE for parallel transport.
Locally along a longer segment use a finite composition. If only a uniform
interval of times around zero is given, precompose time by a smooth odd
cutoff into that interval, equal to t near zero. Neither a global group
law nor any commutation is used.

The displayed local formula is smooth also for u=f(s) with independent s.
Fixed-time pullback with smooth coefficients sends jets at x to linear
functionals of jets at φ(-t,x), by the ordinary chain rule. Likewise a
covariant derivative is first order with smooth coefficients. This gives
all fixedTest, spaceTest, curve and joint hypotheses. In a local frame
A'(0,x) = -Γ_x(X_x) by the parallel ODE, and D_x A(0,x) = 0 since A(0,x)=I.
Differentiating gives -Γ(X)u - du(X) = -∇_X u. Commuting the time derivative
with finite spatial partial derivatives gives timeDeriv for every test.
These geometric facts explain the hypotheses and are not part of the Lean
calculation. The result with the first two flows holds without the third.
Take the third field to be the bracket for the curvature identity. More
generally the formula holds with any third field. Joint smoothness after
point evaluation also allows reversal of the order of mixed partials.

Pointwise limits alone do not justify a moving-operator product rule. The
lemma along derives precisely the required rule from a two-variable real
derivative on smooth families. This avoids differentiating composition on
an ambient topological space of endomorphisms.
-/
namespace OMA.S_mo_462984
variable {V : Type} [AddCommGroup V] [Module ℝ V]

variable {T : Set (V →ₗ[ℝ] ℝ)} {C : Set (ℝ → V)}
  {P : ℝ → V →ₗ[ℝ] V} {X : V →ₗ[ℝ] V}
  {f : ℝ → V} {v : V}

private lemma along (g : ℝ × ℝ → ℝ) (u v a : ℝ)
    (hg : DifferentiableAt ℝ g (0,0))
    (h₁ : HasDerivAt (fun s => g (s,0)) u 0)
    (h₂ : HasDerivAt (fun s => g (0,s)) v 0) :
    HasDerivAt (fun s => g (a*s,s)) (a*u + v) 0 := by
  let L := fderiv ℝ g (0,0)
  have hL : HasFDerivAt g L (0,0) := hg.hasFDerivAt
  have I : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' 0
  have O := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have e₁ : L (1,0) = u := (hL.comp_hasDerivAt (f := fun s => (s,0)) 0 (I.prodMk O)).unique h₁
  have e₂ : L (0,1) = v := (hL.comp_hasDerivAt 0 (O.prodMk I)).unique h₂
  have h : HasFDerivAt g L (a*0,0) := by simpa using hL
  have d : HasDerivAt (fun s : ℝ => a*s) a 0 := by simpa using I.const_mul a
  have e : L (a,1) = a*u + v := by
    rw [show (a,(1:ℝ)) = a • ((1:ℝ),(0:ℝ)) + (0,1) by ext <;> simp]
    rw [map_add, map_smul, e₁, e₂, smul_eq_mul]
  rw [← e]
  exact h.comp_hasDerivAt (f := fun s => (a*s,s)) 0 (d.prodMk I)

private lemma moving (h : Flow T C P X) (hf : f ∈ C) (df : Vel T f v) (a : ℝ) :
    Vel T (fun s => P (a*s) (f s)) (a • (-X (f 0)) + v) := by
  intro l hl
  rw [map_add, map_smul, smul_eq_mul]
  apply along (fun z => l (P z.1 (f z.2))) _ _ a (h.joint f hf l hl)
  · exact h.timeDeriv (f 0) l hl
  · simpa only [h.atZero] using df l hl

private lemma fixed (h : Flow T C P X) (df : Vel T f v) (t : ℝ) :
    Vel T (fun s => P t (f s)) (P t v) :=
  fun l hl => df (l.comp (P t)) (h.fixedTest l hl t)
end OMA.S_mo_462984
open OMA.S_mo_462984
theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  intro V _ _ T C hc _ P Q X Y p q u
  have co : Vel T (fun _ => u) 0 := by
    intro l _
    simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (l u)
  have cu : (fun t => P t u) ∈ C := by simpa using p.diagCurve _ (hc u) 1
  have cv : (fun s => Q s u) ∈ C := by simpa using q.diagCurve _ (hc u) 1
  let A := fun t s => P (-t) (Q (-s) (P t (Q s u)))
  let b := fun t => P (-t) (Y (P t u)) - Y u
  have d₁ (t : ℝ) : Vel T (A t) (b t) := by
    have h := moving q (p.fixedCurve _ cv t) (fixed p (q.timeDeriv u) t) (-1)
    simpa only [A, b, neg_one_mul, neg_one_smul, neg_neg, q.atZero, map_add,
      map_neg, p.inverse, sub_eq_add_neg] using fixed p h (-t)
  have c₁ (t : ℝ) : A t ∈ C := by
    simpa only [A, neg_one_mul] using
      p.fixedCurve _ (q.diagCurve _ (p.fixedCurve _ cv t) (-1)) (-t)
  have d₂ : Vel T b (X (Y u) - Y (X u)) := by
    have dy : Vel T (fun t => Y (P t u)) (Y (-X u)) :=
      fun l hl => p.timeDeriv u (l.comp Y) (q.spaceTest l hl)
    have h := moving p (q.spaceCurve _ cu) dy (-1)
    intro l hl
    simpa only [b, neg_one_mul, neg_one_smul, neg_neg, p.atZero, map_neg,
      map_sub, sub_eq_add_neg, map_add] using (h l hl).sub_const (l (Y u))
  refine ⟨?_, ⟨b, d₁, d₂⟩, ?_⟩
  · simpa using moving p (hc u) co (-1)
  · intro R Z r
    refine ⟨fun t => b t - t • Z u, ?_, ?_⟩
    · intro t
      have e : A t 0 = u := by simp only [A, q.atZero, neg_zero, p.inverse]
      simpa only [e, smul_neg, sub_eq_add_neg, add_comm] using moving r (c₁ t) (d₁ t) t
    · intro l hl
      have h := (hasDerivAt_id' (0 : ℝ)).mul_const (l (Z u))
      simpa only [map_sub, map_smul, smul_eq_mul, one_mul] using (d₂ l hl).fun_sub h
