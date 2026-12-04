import OMAStatements.S_mo_477949

namespace OMA.P_mo_477949

open OMA.S_mo_477949

theorem solution :
    ∀ (g B p : ℕ), 0 < B →
      ∀ (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
        (e : Fin g × Fin B ≃ Fin (g * B)),
        cost x w e = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j := by
  intro g B p hB x w e
  unfold cost
  have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hinner : ∀ s : Fin g,
      (∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / B)) =
      ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have hterm : ∀ j : Fin p,
        (B : ℝ) * (w j * ((∑ k : Fin B, x (e (s, k)) j) / B)) =
        ∑ k : Fin B, w j * x (e (s, k)) j := by
      intro j
      rw [← Finset.mul_sum]
      field_simp [hB_ne]
    simp_rw [hterm]
    exact Finset.sum_comm
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun i => ∑ j : Fin p, w j * x i j)

end OMA.P_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := OMA.P_mo_477949.solution
