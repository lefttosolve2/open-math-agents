import OMAStatements.S_arxiv_2311_07740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h1 _ P _ ha hb
  set f := WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)
    with hf
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h1
  set a := n₂ / Nat.gcd n₁ n₂ with ha_def
  set b := n₁ / Nat.gcd n₁ n₂ with hb_def
  have hcop : Nat.gcd a b = 1 := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
    have := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at this
    exact_mod_cast this
  have haP : a • P ∈ f.range := AddMonoidHom.mem_range.2 ha
  have hbP : b • P ∈ f.range := AddMonoidHom.mem_range.2 hb
  have hP : P = (Nat.gcdA a b) • (a • P) + (Nat.gcdB a b) • (b • P) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_zsmul,
      show (Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ)) = 1 by linarith, one_zsmul]
  have : P ∈ f.range := by
    rw [hP]
    exact f.range.add_mem (f.range.zsmul_mem haP _) (f.range.zsmul_mem hbP _)
  exact AddMonoidHom.mem_range.1 this
