import OMAStatements.S_mo_503383
import Mathlib

private structure J {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (f g h : ℝ → A) : Prop where
  d : ∀ t, HasDerivAt f (g t) t
  dd : ∀ t, HasDerivAt g (h t) t

private lemma jm {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g h u v w : ℝ → A} (a : J f g h) (b : J u v w) : J (f*u) (g*u+f*v) ((h*u+g*v)+(g*v+f*w)) :=
  ⟨fun t => (a.d t).mul (b.d t), fun t => ((a.dd t).mul (b.d t)).add ((a.d t).mul (b.dd t))⟩

private lemma je {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) : J (fun t : ℝ => NormedSpace.exp (t • x)) (fun t => NormedSpace.exp (t • x) * x) (fun t => NormedSpace.exp (t • x) * x * x) :=
  ⟨hasDerivAt_exp_smul_const x, fun t => (hasDerivAt_exp_smul_const x t).mul_const x⟩

private lemma jval {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g h : ℝ → A} (a : J f g h) : iteratedDeriv 2 f 0 = h 0 := by
  have e : deriv f = g := funext fun t => (a.d t).deriv
  simpa [iteratedDeriv_succ, e] using (a.dd 0).deriv

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  have k := jval (jm (jm (jm (je X) (je Y)) (je (-X))) (je (-Y)))
  simp at k
  have hk : iteratedDeriv 2 (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * NormedSpace.exp (-t • X) * NormedSpace.exp (-t • Y)) 0 =
      X * X + X * Y + (X * Y + Y * Y) + -((X + Y) * X) + (-((X + Y) * X) + X * X) + -(Y * Y) := by
    rw [← k]
    aesop
  rw [hk]
  noncomm_ring
  norm_cast
  grind
