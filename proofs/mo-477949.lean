import OMAStatements.S_mo_477949
open OMA.S_mo_477949
namespace OMAAux_S_mo_477949

theorem main_aux :
    ∀ (g B p : ℕ), 0 < B →
      ∀ (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
        (e : Fin g × Fin B ≃ Fin (g * B)),
        cost x w e = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j  := by
  intro g B p hB x w e
  have B0 : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold cost
  rw [← Equiv.sum_comp e (fun i => ∑ j : Fin p, w j * x i j), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum]
  field_simp
end OMAAux_S_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by exact @OMAAux_S_mo_477949.main_aux
