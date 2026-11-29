import OMAStatements.S_mo_413334

/-!
# Proof of mo-413334

We characterize rings `A` satisfying `HasProduct A` as those in which every unit is central,
i.e., `u * b * u⁻¹ = b` for all `u : Aˣ` and `b : A`.

- Necessity follows by specializing the conjugation relation at `(b, u)` itself, which is fixed
  by conjugation by `w = e (b, u)`.
- Sufficiency is witnessed by the product monoid `Multiplicative A × A` via the natural bijection
  `Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl A)`.
- For `Matrix (Fin 2) (Fin 2) ℝ`, conjugating the elementary matrix `E₀₀` by the swap matrix
  yields `E₁₁ ≠ E₀₀`, so `¬ HasProduct (Matrix (Fin 2) (Fin 2) ℝ)`.
-/

open OMA.S_mo_413334

private lemma hasProduct_iff (A : Type) [Ring A] :
    HasProduct A ↔ ∀ (u : Aˣ) (b : A), (u : A) * b * ((u⁻¹ : Aˣ) : A) = b := by
  constructor
  · rintro ⟨M, _, e, h⟩ u b
    obtain ⟨w, hw, hconj⟩ := h b u
    obtain ⟨z, hz⟩ := hconj b (u : A)
    have hfix : (w : M) * e (b, (u : A)) * ((w⁻¹ : Mˣ) : M) = e (b, (u : A)) := by
      rw [← hw, mul_assoc, Units.mul_inv, mul_one]
    exact ((Prod.mk.inj (e.injective (hfix.symm.trans hz))).1).symm
  · intro hcomm
    refine ⟨Multiplicative A × A, inferInstance,
      Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl A), ?_⟩
    intro a u
    let w : (Multiplicative A × A)ˣ :=
      { val := (Multiplicative.ofAdd a, (u : A))
        inv := (Multiplicative.ofAdd (-a), ((u⁻¹ : Aˣ) : A))
        val_inv := by
          ext
          · change a + -a = 0
            exact add_neg_cancel a
          · exact u.mul_inv
        inv_val := by
          ext
          · change -a + a = 0
            exact neg_add_cancel a
          · exact u.inv_mul }
    refine ⟨w, rfl, fun b v => ⟨(u : A) * v * ((u⁻¹ : Aˣ) : A), ?_⟩⟩
    rw [hcomm u b]
    ext
    · change a + b + -a = b
      abel
    · rfl

private lemma not_hasProduct_matrix : ¬ HasProduct (Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [hasProduct_iff]
  intro hcomm
  let s : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  have hs : s * s = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [s]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨s, s, hs, hs⟩
  let b : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  have h00 : (s * b * s) 0 0 = b 0 0 := congr_fun (congr_fun (hcomm u b) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp [s, b] at h00

theorem OMA.solution : type_of% @OMA.S_mo_413334.main :=
  ⟨fun _ A _ _ _ => hasProduct_iff A, not_hasProduct_matrix⟩
