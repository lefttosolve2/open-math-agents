import OMAStatements.S_mo_434664
import Mathlib
namespace OMA.S_mo_434664

theorem finSumQ_eq : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i
  | 0, f => by simp [finSumQ]
  | n + 1, f => by rw [finSumQ, finSumQ_eq n, Fin.sum_univ_succ]

end OMA.S_mo_434664

open OMA.S_mo_434664 in
/-- Group-law rewriting for the symmetric-space identities, averaging a sum constant in the inner index, and finite case checks for D3. -/
theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul one inv σ hassoc hone_mul hmul_one hinv_mul hmul_inv hσ hσinv hσσ
    have c1 : ∀ a b, mul (inv a) (mul a b) = b := by
      intro a b; rw [← hassoc, hinv_mul, hone_mul]
    have c2 : ∀ a b, mul a (mul (inv a) b) = b := by
      intro a b; rw [← hassoc, hmul_inv, hone_mul]
    have σone : σ one = one := by
      have h : σ one = mul (σ one) (σ one) := by rw [← hσ, hone_mul]
      calc σ one = mul (inv (σ one)) (mul (σ one) (σ one)) := (c1 _ _).symm
        _ = mul (inv (σ one)) (σ one) := by rw [← h]
        _ = one := hinv_mul _
    have invone : inv one = one := by
      calc inv one = mul (inv one) one := (hmul_one _).symm
        _ = one := hinv_mul _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp only [geoSym, invone, hone_mul]
    · intro g; simp only [geoSym, hinv_mul, σone, hmul_one]
    · intro g h; simp only [geoSym, hσ, hσσ, hσinv, c1, c2]
    · intro g h; simp only [geoSym, invone, hone_mul, hσ, hσσ, hσinv, hassoc]
    · intro g g' h; simp only [geoSym, hσ, hσσ, hσinv, hassoc]
  · intro G H mulG mulH π q d Kbar Klift barPhi hq hd hπ hK x y
    simp only [finSumQ_eq, hπ, hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
  · have n1 : (-1 : Fin 3) = 2 := by decide
    have n2 : (-2 : Fin 3) = 1 := by decide
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [d3Psi]
    · rintro ⟨a, b⟩
      fin_cases a <;> cases b <;> simp [d3Psi, d3Mul, n1, n2] <;> norm_num
    · rintro ⟨a, b⟩ ⟨c, e⟩
      fin_cases a <;> cases b <;> fin_cases c <;> cases e <;> simp [d3Psi, d3Mul, n1, n2] <;> norm_num
    · simp [d3Psi, d3Mul, n1, n2]; norm_num
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [eisMul, chi1, n1, n2] <;> norm_num
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [eisMul, chi2, chi1, n1, n2] <;> norm_num
    · simp [chi1, n1, n2]
    · intro r
      fin_cases r <;> simp [chi1, chi2, d3Psi, n1, n2] <;> norm_num
