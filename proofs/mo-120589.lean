import OMAStatements.S_mo_120589
import Mathlib

open Polynomial

lemma OMA.finAux (N : ℤ) (hN : N ≠ 0) (S : Set ℕ) (h : ∀ p ∈ S, (p : ℤ) ∣ N) : S.Finite := by
  refine (Set.finite_Iic N.natAbs).subset fun p hp => ?_
  have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp (h p hp)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hna
  by_cases hm : f.natDegree = 0
  · have hc : f.coeff 0 ≠ 0 := fun h => hf.ne_zero (by rw [eq_C_of_natDegree_eq_zero hm, h, C_0])
    refine OMA.finAux _ hc _ ?_
    rintro p ⟨-, k, h1, -⟩
    rw [eq_C_of_natDegree_eq_zero hm, eval_C] at h1
    exact h1
  by_cases hn : g.natDegree = 0
  · have hc : g.coeff 0 ≠ 0 := fun h => hg.ne_zero (by rw [eq_C_of_natDegree_eq_zero hn, h, C_0])
    refine OMA.finAux _ hc _ ?_
    rintro p ⟨-, k, -, h2⟩
    rw [eq_C_of_natDegree_eq_zero hn, eval_C] at h2
    exact h2
  have hfp : f.IsPrimitive := hf.isPrimitive hm
  have hinj : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  have hF : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).1 hf
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    rw [hF.coprime_iff_not_dvd]
    intro hd
    exact hna (hf.associated_of_dvd hg
      ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp).2 hd))
  have hR : f.resultant g f.natDegree g.natDegree ≠ 0 := by
    intro h0
    have h1 : (f.map (Int.castRingHom ℚ)).resultant (g.map (Int.castRingHom ℚ))
        (f.map (Int.castRingHom ℚ)).natDegree (g.map (Int.castRingHom ℚ)).natDegree = 0 := by
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map, h0, map_zero]
    exact (resultant_eq_zero_iff.1 h1).2 hcop
  obtain ⟨u, v, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hm)
  refine OMA.finAux _ hR _ ?_
  rintro p ⟨-, k, h1, h2⟩
  have e2 := congrArg (Polynomial.eval k) e
  simp only [eval_add, eval_mul, eval_C] at e2
  rw [← e2]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
