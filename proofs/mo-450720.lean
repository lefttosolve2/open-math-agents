import OMAStatements.S_mo_450720

/-!
# Proof for MathOverflow 450720

Proves `OMA.S_mo_450720.main`: the map `φ (t + xi + yj + zk) = t - xi + yj + zk` on `ℍ[ℝ]`
is an `ℝ`-linear anti-automorphism of order `2` and equals `q ↦ i * star q * i⁻¹`.

Verification reduces each coordinate via `Quaternion.ext` and component projections of `φ`, `qi`,
and `star`, together with `qi⁻¹ = -qi` from `qi * (-qi) = 1`.
-/

namespace OMA.P_mo_450720

open Quaternion OMA.S_mo_450720

private lemma re_phi (q : ℍ[ℝ]) : (φ q).re = q.re := rfl
private lemma imI_phi (q : ℍ[ℝ]) : (φ q).imI = -q.imI := rfl
private lemma imJ_phi (q : ℍ[ℝ]) : (φ q).imJ = q.imJ := rfl
private lemma imK_phi (q : ℍ[ℝ]) : (φ q).imK = q.imK := rfl

private lemma re_qi : qi.re = 0 := rfl
private lemma imI_qi : qi.imI = 1 := rfl
private lemma imJ_qi : qi.imJ = 0 := rfl
private lemma imK_qi : qi.imK = 0 := rfl

private lemma qi_inv : qi⁻¹ = -qi := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext <;> simp [re_qi, imI_qi, imJ_qi, imK_qi]

theorem solution_main : type_of% @OMA.S_mo_450720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi]; ring
  · intro r q; ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi]
  · ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi]
  · intro p q; ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi] <;> ring
  · intro q; ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi]
  · intro q
    rw [qi_inv]
    ext <;> simp [re_phi, imI_phi, imJ_phi, imK_phi, re_qi, imI_qi, imJ_qi, imK_qi]

end OMA.P_mo_450720

theorem OMA.solution : type_of% @OMA.S_mo_450720.main :=
  OMA.P_mo_450720.solution_main
