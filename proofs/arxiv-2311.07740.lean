import OMAStatements.S_arxiv_2311_07740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h₁ _ P _ hA hB
  set f := WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h₁
  have hc : Nat.Coprime (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hA' : (n₂ / Nat.gcd n₁ n₂) • P ∈ f.range := hA
  have hB' : (n₁ / Nat.gcd n₁ n₂) • P ∈ f.range := hB
  have key := Nat.gcd_eq_gcd_ab (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂)
  rw [hc.gcd_eq_one, Nat.cast_one] at key
  have hP : P = (Nat.gcdA (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂)) •
      ((n₁ / Nat.gcd n₁ n₂) • P) +
      (Nat.gcdB (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂)) • ((n₂ / Nat.gcd n₁ n₂) • P) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_zsmul, mul_comm,
      mul_comm (Nat.gcdB _ _), ← key, one_zsmul]
  show P ∈ (f.range : Set _)
  rw [hP]
  exact f.range.add_mem (f.range.zsmul_mem hB' _) (f.range.zsmul_mem hA' _)
