import OMAStatements.S_arxiv_2311_07740
import Mathlib

open OMA.S_arxiv_2311_07740

namespace OMA.P_arxiv_2311_07740

/-- If `n₁' • P` and `n₂' • P` lie in an additive subgroup and `n₁', n₂'` are coprime, then `P`
lies in it (Bezout). -/
theorem mem_of_coprime {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (a b : ℕ)
    (hab : Nat.Coprime a b) (P : G) (ha : a • P ∈ H) (hb : b • P ∈ H) : P ∈ H := by
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hab, Nat.cast_one] at hbez
  have key : P = (Nat.gcdA a b) • (a • P) + (Nat.gcdB a b) • (b • P) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_zsmul]
    have h1 : Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ) = 1 := by linarith [hbez]
    rw [h1, one_zsmul]
  rw [key]
  exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)

end OMA.P_arxiv_2311_07740

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h₁ _ P _ hA hB
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h₁
  have hcop : Nat.Coprime (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂) :=
    Nat.coprime_div_gcd_div_gcd hg
  exact OMA.P_arxiv_2311_07740.mem_of_coprime
    (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)).range
    _ _ hcop P hB hA
