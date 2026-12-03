import OMAStatements.S_mo_495297
import Mathlib

/-!
Counterexample `p = X²`, base point `b = 1`.

* The only finite critical value is `0`, so `1` is a regular value. The fibre is `{1, -1}`.
* The loop `t ↦ exp(2πit)` avoids `0`. From `±1`, its lift is `t ↦ ±exp(πit)`, which ends at `∓1`.
  So the transposition of the fibre is a monodromy permutation, and the monodromy group is
  nontrivial.
* `X²` splits over `ℚ`, so `Gal(X²)` is trivial (`uniqueGalXPow`). The two groups cannot be
  isomorphic.
-/

open OMA.S_mo_495297 Polynomial

namespace OMA.P495297

lemma pc_X2 : pc (X ^ 2 : ℚ[X]) = X ^ 2 := by simp [pc]

lemma eval_pc (z : ℂ) : (pc (X ^ 2 : ℚ[X])).eval z = z ^ 2 := by simp [pc_X2]

lemma crit_zero {w : ℂ} (hw : w ∈ critVal (X ^ 2 : ℚ[X])) : w = 0 := by
  obtain ⟨z, hd, hv⟩ := hw
  rw [pc_X2] at hd hv
  simp at hd
  subst hd
  simpa using hv.symm

/-- The loop `t ↦ exp(2πit)` at `1`. -/
noncomputable def loop : Path (1 : ℂ) 1 where
  toFun t := Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The half-turn `t ↦ s exp(πit)` from `s` to `-s`. -/
noncomputable def half (s : ℂ) : Path s (-s) where
  toFun t := s * Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_pi_mul_I]

noncomputable def a : Fiber (X ^ 2 : ℚ[X]) 1 := ⟨1, by simp [eval_pc]⟩
noncomputable def b : Fiber (X ^ 2 : ℚ[X]) 1 := ⟨-1, by simp [eval_pc]⟩

lemma a_ne_b : a ≠ b := by
  intro h
  have := congrArg Subtype.val h
  simp [a, b] at this
  norm_num at this

lemma fiber_val (z : Fiber (X ^ 2 : ℚ[X]) 1) : z.1 = 1 ∨ z.1 = -1 := by
  have hz : z.1 ^ 2 = 1 := by have := z.2; rwa [eval_pc] at this
  have : (z.1 - 1) * (z.1 + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- The transposition of the fibre. -/
noncomputable def σ : Equiv.Perm (Fiber (X ^ 2 : ℚ[X]) 1) := Equiv.swap a b

lemma σ_val (z : Fiber (X ^ 2 : ℚ[X]) 1) : (σ z).1 = -z.1 := by
  rcases fiber_val z with h | h
  · have : z = a := Subtype.ext (by simp [a, h])
    subst this
    simp [σ, Equiv.swap_apply_left, a, b]
  · have : z = b := Subtype.ext (by simp [b, h])
    subst this
    simp [σ, Equiv.swap_apply_right, a, b]

lemma isMonodromy_σ : IsMonodromy (X ^ 2 : ℚ[X]) 1 σ := by
  refine ⟨loop, fun t h => ?_, fun z => ⟨(half z.1).cast rfl (σ_val z), fun t => ?_⟩⟩
  · have := crit_zero h
    exact Complex.exp_ne_zero _ this
  · have hz : z.1 ^ 2 = 1 := by have := z.2; rwa [eval_pc] at this
    rw [eval_pc]
    show (z.1 * Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ))) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
    rw [mul_pow, hz, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

end OMA.P495297

open OMA.P495297 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro h
  have hcrit : (1 : ℂ) ∉ critVal (X ^ 2 : ℚ[X]) := fun h1 => by
    have := crit_zero h1
    norm_num at this
  obtain ⟨e⟩ := h (X ^ 2) (by simp) 1 hcrit
  have hmem : σ ∈ monodromyGroup (X ^ 2 : ℚ[X]) 1 := Subgroup.subset_closure isMonodromy_σ
  have h1 : (⟨σ, hmem⟩ : monodromyGroup (X ^ 2 : ℚ[X]) 1) = 1 :=
    e.injective (Subsingleton.elim _ _)
  have h2 : σ = 1 := congrArg Subtype.val h1
  have h3 : σ a = a := by rw [h2]; rfl
  rw [σ, Equiv.swap_apply_left] at h3
  exact a_ne_b h3.symm
