import OMAStatements.S_mo_268475

/-!
# Proof for MathOverflow 268475

Over any field `k` of characteristic `2`, the middle-coefficient projection `φ f = f 1` on
`S² V ≃ Fin 3 → k` is nonzero, `k`-linear, and `SL₂(k)`-invariant: for `g ∈ SL₂(k)`,
evaluating `quad f' x = quad f (gᵀ x)` at `![1, 1]`, `![1, 0]`, `![0, 1]` yields
`f' 1 = 2 * a * c * f 0 + (a * d + b * c) * f 1 + 2 * b * d * f 2 = (a * d - b * c) * f 1 = f 1`.
-/

/-- Proof of `OMA.S_mo_268475.main`: in characteristic `2`, the linear functional extracting the
`e₀ e₁`-coefficient of `S² V` is nonzero and `SL₂(k)`-invariant. -/
theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  let φ : (Fin 3 → k) →ₗ[k] k :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro hzero
    have h1 := DFunLike.congr_fun hzero ![0, 1, 0]
    simp [φ] at h1
  · intro g f f' hq
    have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
      rw [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) k)]
      exact g.2
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    calc
      φ f' = f' 1 := rfl
      _ = OMA.S_mo_268475.quad f' ![1, 1] - OMA.S_mo_268475.quad f' ![1, 0] -
            OMA.S_mo_268475.quad f' ![0, 1] := by
          simp [OMA.S_mo_268475.quad]
          ring
      _ = OMA.S_mo_268475.quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![1, 1]) -
            OMA.S_mo_268475.quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![1, 0]) -
            OMA.S_mo_268475.quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![0, 1]) := by
          rw [hq ![1, 1], hq ![1, 0], hq ![0, 1]]
      _ = f 1 := by
          simp only [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.transpose_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add]
          linear_combination
            f 1 * hdet +
              (f 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 +
                f 1 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 +
                f 2 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 1) *
                h2
