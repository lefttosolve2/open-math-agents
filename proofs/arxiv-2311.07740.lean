import OMAStatements.S_arxiv_2311_07740
import Mathlib

namespace OMA.S_arxiv_2311_07740

private theorem main_proof : ∀ (F : Type) [Field F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (E : WeierstrassCurve F) [E.IsElliptic] (n₁ n₂ : ℕ),
    0 < n₁ → 0 < n₂ →
    ∀ P : (E.baseChange (AlgebraicClosure F)).toAffine.Point,
      addOrderOf P = Nat.lcm n₁ n₂ →
      (n₂ / Nat.gcd n₁ n₂) • P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) →
      (n₁ / Nat.gcd n₁ n₂) • P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) →
      P ∈ Set.range
        (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)) := by
  intro F _ _ _ E _ n₁ n₂ hn₁ hn₂ P _ ⟨Q₂, hQ₂⟩ ⟨Q₁, hQ₁⟩
  set g := Nat.gcd n₁ n₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n₂ hn₁
  have hcop : Nat.Coprime (n₁ / g) (n₂ / g) := Nat.coprime_div_gcd_div_gcd hg
  let a : ℤ := Nat.gcdA (n₁ / g) (n₂ / g)
  let b : ℤ := Nat.gcdB (n₁ / g) (n₂ / g)
  have hbez : ((n₁ / g : ℕ) : ℤ) * a + ((n₂ / g : ℕ) : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab (n₁ / g) (n₂ / g)
    rw [hcop.gcd_eq_one] at h
    simpa only [Nat.cast_one, a, b] using h.symm
  refine ⟨a • Q₁ + b • Q₂, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hQ₁, hQ₂, ← natCast_zsmul, ← natCast_zsmul,
    ← mul_zsmul, ← mul_zsmul, ← add_zsmul, mul_comm a, mul_comm b, hbez, one_zsmul]

end OMA.S_arxiv_2311_07740

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := OMA.S_arxiv_2311_07740.main_proof
