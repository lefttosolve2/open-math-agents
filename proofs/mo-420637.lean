import OMAStatements.S_mo_420637
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to MathOverflow 420637

For `GL₂(ℂ)` acting on `M₂(ℂ)` by left multiplication, the orbit of the identity matrix is
`GL₂(ℂ)` itself. We show its Zariski closure is all of `M₂(ℂ)`: for any `v ∈ M₂(ℂ)` and any
polynomial `f` vanishing on `GL₂(ℂ)`, the univariate polynomial `p(z) = f(v + z I)` vanishes at
every `z ∈ ℂ` where `det(v + z I) ≠ 0`, hence vanishes identically since `ℂ` is infinite and
`det(v + z I)` is a nonzero quadratic polynomial. In particular `f(v) = p(0) = 0`.

Consequently `0` and the one-parameter family `v(t) = !![1, t; 0, 0]` all lie in the Zariski
closure of `orbit 1`, and comparing the first row of `g * v(s) = v(t)` shows the orbits of `v(t)`
are pairwise distinct.
-/

namespace OMA.S_mo_420637

private lemma mem_zariskiClosure_orbit_one (v : Mat) : v ∈ zariskiClosure (orbit 1) := by
  intro f hf
  let φ : Fin 2 × Fin 2 → Polynomial ℂ :=
    fun ij => Polynomial.C (v ij.1 ij.2) + if ij.1 = ij.2 then Polynomial.X else 0
  let p : Polynomial ℂ := f.eval₂ Polynomial.C φ
  have hp_eval : ∀ z : ℂ,
      p.eval z = MvPolynomial.eval (fun ij => (v + z • (1 : Mat)) ij.1 ij.2) f := by
    intro z
    change (Polynomial.evalRingHom z) (f.eval₂ Polynomial.C φ) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      exact Polynomial.eval_C
    rw [hcomp]
    change MvPolynomial.eval (fun ij => Polynomial.eval z (φ ij)) f = _
    refine congrArg (fun g => MvPolynomial.eval g f) ?_
    ext ij
    by_cases h : ij.1 = ij.2 <;> simp [φ, h]
  let q : Polynomial ℂ :=
    (Polynomial.X + Polynomial.C (v 0 0)) * (Polynomial.X + Polynomial.C (v 1 1)) -
      Polynomial.C (v 0 1 * v 1 0)
  have hq_eval : ∀ z : ℂ, q.eval z = (v + z • (1 : Mat)).det := by
    intro z
    rw [Matrix.det_fin_two]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, ite_true,
      if_neg (show (0 : Fin 2) ≠ 1 by decide), if_neg (show (1 : Fin 2) ≠ 0 by decide),
      mul_one, mul_zero, add_zero]
    ring
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 : q.eval 0 = 0 := by rw [hq0, Polynomial.eval_zero]
    have h1 : q.eval 1 = 0 := by rw [hq0, Polynomial.eval_zero]
    have h2 : q.eval 2 = 0 := by rw [hq0, Polynomial.eval_zero]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at h0 h1 h2
    have htwo : (2 : ℂ) = 0 := by linear_combination h0 - 2 * h1 + h2
    norm_num at htwo
  have hp_zero : p = 0 := by
    by_contra hp_ne
    classical
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (p.roots.toFinset ∪ q.roots.toFinset)
    have hzp : z ∉ p.roots := fun h => hz (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have hzq : z ∉ q.roots := fun h => hz (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    have hq_nz : q.eval z ≠ 0 := fun h => hzq ((Polynomial.mem_roots hq_ne).mpr h)
    have hdet_nz : (v + z • (1 : Mat)).det ≠ 0 := by rwa [← hq_eval z]
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_nz)
    have hmem : v + z • (1 : Mat) ∈ orbit 1 := ⟨g, by dsimp only; rw [mul_one, hg]⟩
    have hp_z : p.eval z = 0 := by
      rw [hp_eval z]
      exact hf (v + z • (1 : Mat)) hmem
    exact hzp ((Polynomial.mem_roots hp_ne).mpr hp_z)
  have h0 := hp_eval 0
  rw [hp_zero, Polynomial.eval_zero, zero_smul, add_zero] at h0
  exact h0.symm

private theorem main_proved :
    (0 : Mat) ∈ zariskiClosure (orbit 1) ∧
    ∃ v : ℂ → Mat, (∀ t, v t ∈ zariskiClosure (orbit 1)) ∧
      ∀ s t, v t ∈ orbit (v s) → s = t := by
  refine ⟨mem_zariskiClosure_orbit_one 0, fun t => !![(1 : ℂ), t; 0, 0],
    fun t => mem_zariskiClosure_orbit_one _, ?_⟩
  intro s t ⟨g, hg⟩
  have h00 := congr_fun (congr_fun hg 0) 0
  have h01 := congr_fun (congr_fun hg 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  change (g : Mat) 0 0 * 1 + (g : Mat) 0 1 * 0 = 1 at h00
  change (g : Mat) 0 0 * s + (g : Mat) 0 1 * 0 = t at h01
  linear_combination -s * h00 + h01

end OMA.S_mo_420637

/-- Direct proof of MathOverflow 420637. -/
theorem OMA.solution : type_of% @OMA.S_mo_420637.main :=
  OMA.S_mo_420637.main_proved
