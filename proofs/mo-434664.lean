import OMAStatements.S_mo_434664
import Mathlib

/-!
Part 1 is rewriting with the group and involution axioms (after deriving `inv one = one`
and `σ one = one`). Part 2: the concrete sum is the `Finset` sum, the inner sum is constant
equal to `d` times its value, and `(q d)⁻¹ d = q⁻¹`. Part 3 is a finite check on
`D_3 = Fin 3 × Bool` and on the Eisenstein characters, done by kernel evaluation.
-/

open OMA.S_mo_434664 in
theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  have hsum : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i := by
    intro n
    induction n with
    | zero => intro f; simp [finSumQ]
    | succ n ih => intro f; rw [finSumQ, ih, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro G mul one inv σ hassoc hone hmul1 hinv hinv' hσmul hσinv hσσ
    have io : inv one = one := by
      have h := hinv one
      rw [hmul1] at h
      exact h
    have so : σ one = one := by
      have h := hσmul one one
      rw [hone] at h
      have h2 : mul (inv (σ one)) (σ one) = mul (inv (σ one)) (mul (σ one) (σ one)) :=
        congrArg (mul (inv (σ one))) h
      rw [← hassoc, hinv, hone] at h2
      exact h2.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      show mul one (σ (mul (inv one) h)) = σ h
      rw [hone, io, hone]
    · intro g
      show mul g (σ (mul (inv g) g)) = g
      rw [hinv, so, hmul1]
    · intro g h
      show mul g (σ (mul (inv g) (mul g (σ (mul (inv g) h))))) = h
      rw [← hassoc (inv g), hinv, hone, hσσ, ← hassoc, hinv', hone]
    · intro g h
      show mul g (σ (mul (inv g) (mul one (σ (mul (inv one) h))))) =
        mul (mul g (inv (σ g))) h
      rw [io, hone, hone, hσmul, hσσ, hσinv, hassoc]
    · intro g g' h
      show mul g (σ (mul (inv g) (mul g' (σ (mul (inv g') h))))) =
        mul (mul (mul g (inv (σ g))) (mul (σ g') (inv g'))) h
      rw [hσmul, hσmul, hσσ, hσinv]
      simp only [hassoc]
  · intro G H mulG mulH π q d Kbar Klift barPhi _ hd hπ hK x y
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hsum, hπ, hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc, ← mul_assoc ((d : ℚ)⁻¹),
      inv_mul_cancel₀ hd', one_mul]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
