import OMAStatements.S_mo_358999
import Mathlib

/-!
Proof for MathOverflow 358999 (normal matrices lift along surjective *-homomorphisms).

The spectrum of the normal matrix `y` is finite. Choose `q` mapping it injectively to positive
reals and a polynomial `p` with `p 0 = 0` and `p (q z) = z` on the spectrum (Lagrange
interpolation). Then `s = q(y)` (continuous functional calculus, with the C*-norm on matrices)
is self-adjoint and `p(s) = y`. Lift `s` to `x`, take the self-adjoint `t = (x + x⋆)/2`, and
`b = p(t)` (non-unital functional calculus in `B`) is normal with `φ b = p(s) = y`.
-/

open scoped Matrix.Norms.L2Operator CStarAlgebra
open Polynomial

universe u

private theorem final358999 : ∀ (n : ℕ) (B : Type u) [NonUnitalCStarAlgebra B]
    (φ : B →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) ℂ), Function.Surjective φ →
    ∀ y : Matrix (Fin n) (Fin n) ℂ, IsStarNormal y → ∃ b : B, IsStarNormal b ∧ φ b = y := by
  intro n B _ φ hφ y hy
  classical
  set σ := spectrum ℂ y
  have hσ : σ.Finite := Matrix.finite_spectrum y
  -- an injection of the spectrum into the positive integers
  obtain ⟨e, he⟩ : ∃ e : ℂ → ℕ, Set.InjOn e σ := by
    have := hσ.fintype
    refine ⟨fun z => if h : z ∈ σ then (Fintype.equivFin σ ⟨z, h⟩ : ℕ) else 0, ?_⟩
    intro z hz w hw hzw
    simp only [hz, hw, dif_pos] at hzw
    have := (Fintype.equivFin σ).injective (Fin.ext hzw)
    simpa using congrArg Subtype.val this
  set q : ℂ → ℂ := fun z => ((e z : ℝ) + 1 : ℝ)
  have hq_inj : Set.InjOn q σ := by
    intro z hz w hw h
    apply he hz hw
    simp only [q, Complex.ofReal_inj] at h
    exact_mod_cast (add_right_cancel h)
  have hq0 : ∀ z, q z ≠ 0 := by
    intro z h
    simp only [q, Complex.ofReal_eq_zero] at h
    have : (0 : ℝ) ≤ e z := Nat.cast_nonneg _
    linarith
  -- the interpolating polynomial `p` with `p 0 = 0` and `p (q z) = z` on the spectrum
  set nodes : Finset ℂ := insert 0 (hσ.toFinset.image q)
  set r : ℂ → ℂ := fun w => if h : ∃ z ∈ σ, q z = w then h.choose else 0
  have hr : ∀ z ∈ σ, r (q z) = z := by
    intro z hz
    have h : ∃ z' ∈ σ, q z' = q z := ⟨z, hz, rfl⟩
    simp only [r, dif_pos h]
    exact hq_inj h.choose_spec.1 hz h.choose_spec.2
  have hr0 : r 0 = 0 := by
    simp only [r]
    rw [dif_neg]
    rintro ⟨z, _, hz⟩
    exact hq0 z hz
  set p : ℂ[X] := Lagrange.interpolate nodes id r
  have hp : ∀ w ∈ nodes, p.eval w = r w := fun w hw =>
    Lagrange.eval_interpolate_at_node (r := r) (Set.injOn_id _) hw
  have hp0 : p.eval 0 = 0 := by rw [hp 0 (Finset.mem_insert_self _ _), hr0]
  have hpq : ∀ z ∈ σ, p.eval (q z) = z := by
    intro z hz
    rw [hp _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hσ.mem_toFinset.2 hz, rfl⟩)),
      hr z hz]
  -- the self-adjoint matrix `s = q(y)`
  set s := cfc q y
  have hqc : ContinuousOn q σ := hσ.continuousOn _
  have hs : IsSelfAdjoint s := by
    show star s = s
    rw [← cfc_star]
    refine cfc_congr fun z _ => ?_
    simp [q]
  have hys : cfc (fun w => p.eval w) s = y := by
    rw [← cfc_comp (fun w => p.eval w) q y (hg := (Polynomial.continuous _).continuousOn)]
    conv_rhs => rw [← cfc_id ℂ y]
    exact cfc_congr fun z hz => hpq z hz
  -- a self-adjoint lift `t` of `s`
  obtain ⟨x, hx⟩ := hφ s
  set t : B := (1 / 2 : ℂ) • (x + star x)
  have ht : IsSelfAdjoint t := by
    show star t = t
    simp [t, star_smul, add_comm]
  have hφt : φ t = s := by
    simp only [t, map_smul, map_add, map_star, hx, hs.star_eq]
    rw [← two_smul ℂ s, smul_smul]
    norm_num
  refine ⟨cfcₙ (fun w => p.eval w) t, inferInstance, ?_⟩
  rw [φ.map_cfcₙ (fun w => p.eval w) t (hf₀ := hp0)]
  rw [hφt, cfcₙ_eq_cfc (hf0 := hp0)]
  exact hys

theorem OMA.solution : type_of% @OMA.S_mo_358999.main := final358999
