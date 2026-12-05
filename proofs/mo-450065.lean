import OMAStatements.S_mo_450065

/-!
Proof of `OMA.S_mo_450065.main`:
For `X t = 1/2 - (9/4) * t` and any `t ∈ [0, 1]`, we have `max (t - 1) 0 = 0`, so
`X (max (t - 1) 0) = 1/2`, the right-hand side `(1/2) * (1 - 1/2) * (-9)` evaluates to `-9/4`,
and `X` has derivative `-9/4` everywhere on `ℝ`.
-/

namespace OMA.Proof_mo_450065

open Set

theorem main :
    let X : ℝ → ℝ := fun t => (1/2:ℝ) - (9/4:ℝ)*t
    X 0 = 1/2 ∧ X 1 < 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      X (max (t-1) 0) = 1/2 ∧
      HasDerivAt X (X (max (t-1) 0)*(1-X (max (t-1) 0))*(-9)) t := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht
  have hmax : max (t - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr ht.2)
  have hX0 : (1 / 2 : ℝ) - (9 / 4 : ℝ) * max (t - 1) 0 = 1 / 2 := by
    rw [hmax]
    norm_num
  refine ⟨hX0, ?_⟩
  rw [hX0]
  have hd : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) - (9 / 4 : ℝ) * s) (0 - (9 / 4 : ℝ) * 1) t :=
    (hasDerivAt_const t (1 / 2 : ℝ)).sub ((hasDerivAt_id' t).const_mul (9 / 4 : ℝ))
  have hrhs : (0 - (9 / 4 : ℝ) * 1) = (1 / 2 : ℝ) * (1 - 1 / 2) * (-9) := by norm_num
  rwa [← hrhs]

end OMA.Proof_mo_450065

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := OMA.Proof_mo_450065.main
