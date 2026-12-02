import OMAStatements.S_arxiv_2311_07740
import Mathlib

-- Problem: a torsion point is rational when two complementary multiples are (arXiv 2311.07740)
-- Upstream: formal-conjectures statements/arxiv-2311.07740.lean (declaration
-- OMA.S_arxiv_2311_07740.main)
-- n₁' = n₁/g and n₂' = n₂/g are coprime, so u n₁' + v n₂' = 1 for integers u, v and
-- P = u (n₁' P) + v (n₂' P) lies in the image of E(F), which is a subgroup.

open OMA.S_arxiv_2311_07740 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h₁ h₂ P _ hb ha
  set φ := WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)
  have hco : Nat.Coprime (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₁)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hco
  have hrange : ∀ Q, Q ∈ Set.range φ ↔ Q ∈ φ.range := fun Q => by
    rw [AddMonoidHom.mem_range, Set.mem_range]
  rw [hrange] at ha hb ⊢
  have e : P = u • ((n₁ / Nat.gcd n₁ n₂) • P) + v • ((n₂ / Nat.gcd n₁ n₂) • P) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_zsmul, huv, one_zsmul]
  rw [e]
  exact add_mem (zsmul_mem ha u) (zsmul_mem hb v)
