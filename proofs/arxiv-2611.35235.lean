import OMAStatements.S_arxiv_2611_35235
import Mathlib

/-!
arxiv-2611.35235: `U_N ⊆ D_N`, the polygons of roots of unity lie in the eigenvalue region of
doubly stochastic matrices (arXiv 2611.35235, Section 2.1; the easy direction of the
Karpelevich / Perfect–Mirsky picture).

Fix `1 ≤ k ≤ N`, `ω = exp(2πi/k)` and the vector `v_i = ω^i` for `i < k`, `v_i = 0` otherwise.
The set `T` of `w` for which some doubly stochastic `A` has `A v = w v` is convex (convex
combinations of doubly stochastic matrices are doubly stochastic), and it contains every `k`-th
root of unity `ω^j`: take the permutation matrix of the cyclic shift by `j` on the first `k`
coordinates, identity elsewhere. Hence `T` contains the convex hull `Π_k`.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_35235 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_35235.main := by
  intro N z hz
  simp only [unionPolygons, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hz
  obtain ⟨k, ⟨hk1, hkN⟩, hz⟩ := hz
  have hkpos : 0 < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hDS : ∀ A : Matrix (Fin N) (Fin N) ℝ,
      ((∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)) →
      IsDoublyStochastic A := fun A h => h
  obtain ⟨ω, hprim⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω k :=
    ⟨_, Complex.isPrimitiveRoot_exp k (by omega)⟩
  have hmod : ∀ n : ℕ, ω ^ (n % k) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  let v : Fin N → ℂ := fun i => if (i : ℕ) < k then ω ^ (i : ℕ) else 0
  let T : Set ℂ := {w | ∃ A : Matrix (Fin N) (Fin N) ℝ, IsDoublyStochastic A ∧
    ∀ i, ∑ j, (A i j : ℂ) * v j = w * v i}
  have hroots : {w : ℂ | w ^ k = 1} ⊆ T := by
    intro w hw
    obtain ⟨j, hjk, rfl⟩ := hprim.eq_pow_of_pow_eq_one hw
    let σ : Fin N → Fin N := fun i =>
      if h : (i : ℕ) < k then ⟨((i : ℕ) + j) % k, lt_of_lt_of_le (Nat.mod_lt _ hkpos) hkN⟩ else i
    have hσv : ∀ i : Fin N, (i : ℕ) < k → ((σ i : Fin N) : ℕ) = ((i : ℕ) + j) % k := by
      intro i h
      simp only [σ, dif_pos h]
    have hσn : ∀ i : Fin N, ¬ (i : ℕ) < k → σ i = i := by
      intro i h
      simp only [σ, dif_neg h]
    have hσinj : Function.Injective σ := by
      intro a b hab
      by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
      · have h1 : ((a : ℕ) + j) % k = ((b : ℕ) + j) % k := by
          rw [← hσv a ha, ← hσv b hb, hab]
        have h2 : (a : ℕ) % k = (b : ℕ) % k := Nat.ModEq.add_right_cancel' j h1
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
        exact Fin.ext h2
      · exfalso
        have h1 := hσv a ha
        rw [hab, hσn b hb] at h1
        have := Nat.mod_lt ((a : ℕ) + j) hkpos
        omega
      · exfalso
        have h1 := hσv b hb
        rw [← hab, hσn a ha] at h1
        have := Nat.mod_lt ((b : ℕ) + j) hkpos
        omega
      · rw [hσn a ha, hσn b hb] at hab
        exact hab
    let e : Fin N ≃ Fin N := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj)
    refine ⟨fun i i' => if i' = σ i then 1 else 0, hDS _ ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i i'
      split_ifs <;> norm_num
    · intro i
      simp
    · intro i'
      have h := Equiv.sum_comp e (fun x => if i' = x then (1 : ℝ) else 0)
      simp only [e, Equiv.ofBijective_apply] at h
      rw [h]
      simp
    · intro i
      have h1 : ∀ x : Fin N, (((if x = σ i then (1 : ℝ) else 0 : ℝ)) : ℂ) * v x =
          if x = σ i then v x else 0 := by
        intro x
        split_ifs <;> simp
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h : (i : ℕ) < k
      · have hlt : ((σ i : Fin N) : ℕ) < k := by
          rw [hσv i h]; exact Nat.mod_lt _ hkpos
        show (if ((σ i : Fin N) : ℕ) < k then ω ^ ((σ i : Fin N) : ℕ) else 0) =
          ω ^ j * (if (i : ℕ) < k then ω ^ (i : ℕ) else 0)
        rw [if_pos hlt, if_pos h, hσv i h, hmod, pow_add, mul_comm]
      · show (if ((σ i : Fin N) : ℕ) < k then ω ^ ((σ i : Fin N) : ℕ) else 0) =
          ω ^ j * (if (i : ℕ) < k then ω ^ (i : ℕ) else 0)
        rw [hσn i h, if_neg h, mul_zero]
  have hconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    obtain ⟨A, ⟨hA0, hAr, hAc⟩, hA⟩ := hx
    obtain ⟨B, ⟨hB0, hBr, hBc⟩, hB⟩ := hy
    refine ⟨fun i j => a * A i j + b * B i j, hDS _ ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      exact add_nonneg (mul_nonneg ha (hA0 i j)) (mul_nonneg hb (hB0 i j))
    · intro i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hAr, hBr]
      linarith
    · intro j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hAc, hBc]
      linarith
    · intro i
      have h1 : ∀ j : Fin N, ((a * A i j + b * B i j : ℝ) : ℂ) * v j =
          (a : ℂ) * ((A i j : ℂ) * v j) + (b : ℂ) * ((B i j : ℂ) * v j) := by
        intro j
        push_cast
        ring
      simp only [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA, hB,
        Complex.real_smul, Complex.real_smul]
      ring
  obtain ⟨A, hA, hAv⟩ := convexHull_min hroots hconv hz
  show ∃ A : Matrix (Fin N) (Fin N) ℝ, IsDoublyStochastic A ∧
    ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (fun x : ℝ => (x : ℂ))).mulVec v = z • v
  refine ⟨A, hA, v, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨0, by omega⟩
    simp [v, hkpos] at h1
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    exact hAv i
