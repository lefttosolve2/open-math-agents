import OMAStatements.S_mo_201589
import Mathlib

/-!
Counterexample: two lines meeting in a point. Over R = ℂ[X], take A the subalgebra of R × R of
pairs (f, g) with f(0) = g(0) (torsion free, hence flat over the PID R), I the kernel of the second
projection and J the kernel of the first. Then I ⊓ J = 0, A/I ≅ A/J ≅ R, and X = (X, 0) + (0, X)
lies in I + J, but A/(I + J) ≅ ℂ is killed by X and nonzero, hence not flat.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra (Polynomial ℂ) (Polynomial ℂ × Polynomial ℂ),
      ∀ p, p ∈ S ↔ p.1.eval 0 = p.2.eval 0 :=
    ⟨{ carrier := {p | p.1.eval 0 = p.2.eval 0}
       mul_mem' := fun {a b} (ha : a.1.eval 0 = a.2.eval 0) (hb : b.1.eval 0 = b.2.eval 0) =>
         show (a * b).1.eval 0 = (a * b).2.eval 0 by simp [ha, hb]
       add_mem' := fun {a b} (ha : a.1.eval 0 = a.2.eval 0) (hb : b.1.eval 0 = b.2.eval 0) =>
         show (a + b).1.eval 0 = (a + b).2.eval 0 by simp [ha, hb]
       algebraMap_mem' := fun _ => rfl }, fun _ => Iff.rfl⟩
  have hmem : ∀ x : S, x.1.1.eval 0 = x.1.2.eval 0 := fun x => (hS x.1).1 x.2
  let π₁ : S →ₐ[Polynomial ℂ] Polynomial ℂ :=
    (AlgHom.fst (Polynomial ℂ) (Polynomial ℂ) (Polynomial ℂ)).comp S.val
  let π₂ : S →ₐ[Polynomial ℂ] Polynomial ℂ :=
    (AlgHom.snd (Polynomial ℂ) (Polynomial ℂ) (Polynomial ℂ)).comp S.val
  have hdiag : ∀ g : Polynomial ℂ, (g, g) ∈ S := fun g => (hS _).2 rfl
  have hs₁ : Function.Surjective π₁ := fun g => ⟨⟨(g, g), hdiag g⟩, rfl⟩
  have hs₂ : Function.Surjective π₂ := fun g => ⟨⟨(g, g), hdiag g⟩, rfl⟩
  have hnoeth : IsNoetherian (Polynomial ℂ) S :=
    isNoetherian_submodule' (Subalgebra.toSubmodule S)
  have hflatA : Module.Flat (Polynomial ℂ) S := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨r, hr⟩, hx⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have h1 : r • x.1.1 = 0 := congrArg (fun y : S => y.1.1) hx
    have h2 : r • x.1.2 = 0 := congrArg (fun y : S => y.1.2) hx
    exact (Submodule.mem_bot _).2
      (Subtype.ext (Prod.ext ((smul_eq_zero.1 h1).resolve_left hr0)
        ((smul_eq_zero.1 h2).resolve_left hr0)))
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) S) := fun a b hab =>
    congrArg (fun y : S => y.1.1) hab
  let I : Ideal S := RingHom.ker π₂
  let J : Ideal S := RingHom.ker π₁
  have hIJ : I ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker] at hx
    exact (Ideal.mem_bot).2 (Subtype.ext (Prod.ext hx.2 hx.1))
  let e₁ := Ideal.quotientKerAlgEquivOfSurjective hs₁
  let e₂ := Ideal.quotientKerAlgEquivOfSurjective hs₂
  have hflatI : Module.Flat (Polynomial ℂ) (S ⧸ I) := Module.Flat.of_linearEquiv e₂.toLinearEquiv
  have hflatJ : Module.Flat (Polynomial ℂ) (S ⧸ J) := Module.Flat.of_linearEquiv e₁.toLinearEquiv
  have hinjI : Function.Injective (algebraMap (Polynomial ℂ) (S ⧸ I)) := by
    intro a b hab
    have := congrArg e₂ hab
    rw [AlgEquiv.commutes, AlgEquiv.commutes] at this
    exact this
  have hinjJ : Function.Injective (algebraMap (Polynomial ℂ) (S ⧸ J)) := by
    intro a b hab
    have := congrArg e₁ hab
    rw [AlgEquiv.commutes, AlgEquiv.commutes] at this
    exact this
  have hX : algebraMap (Polynomial ℂ) S Polynomial.X ∈ I ⊔ J := by
    have ha : (Polynomial.X, (0 : Polynomial ℂ)) ∈ S := (hS _).2 (by simp)
    have hb : ((0 : Polynomial ℂ), Polynomial.X) ∈ S := (hS _).2 (by simp)
    refine Submodule.mem_sup.2 ⟨⟨_, ha⟩, (RingHom.mem_ker).2 rfl, ⟨_, hb⟩, (RingHom.mem_ker).2 rfl, ?_⟩
    exact Subtype.ext (Prod.ext (show Polynomial.X + 0 = Polynomial.X from add_zero _)
      (show 0 + Polynomial.X = Polynomial.X from zero_add _))
  have hnot : ¬ Module.Flat (Polynomial ℂ) (S ⧸ (I ⊔ J)) := by
    intro hfl
    let ev : S →+* ℂ := (Polynomial.evalRingHom 0).comp (π₁ : S →+* Polynomial ℂ)
    have hle : I ⊔ J ≤ RingHom.ker ev := by
      refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · rw [RingHom.mem_ker]
        change x.1.1.eval 0 = 0
        rw [hmem x]
        change x.1.2 = 0 at hx
        rw [hx, Polynomial.eval_zero]
      · rw [RingHom.mem_ker]
        change x.1.1.eval 0 = 0
        change x.1.1 = 0 at hx
        rw [hx, Polynomial.eval_zero]
    have h1 : (1 : S ⧸ (I ⊔ J)) ≠ 0 := by
      intro h0
      rw [← map_one (Ideal.Quotient.mk (I ⊔ J)), Ideal.Quotient.eq_zero_iff_mem] at h0
      have := hle h0
      rw [RingHom.mem_ker, map_one] at this
      exact one_ne_zero this
    have hXm : (Polynomial.X : Polynomial ℂ) • (1 : S ⧸ (I ⊔ J)) = 0 := by
      rw [Algebra.smul_def, mul_one, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hX
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S ⧸ (I ⊔ J))
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0))
    exact h1 (hreg (hXm.trans (smul_zero _).symm))
  exact hnot (h S I J hinj hIJ hinjI hinjJ hflatI hflatJ ⟨Polynomial.X, Polynomial.X_ne_zero, hX⟩)
