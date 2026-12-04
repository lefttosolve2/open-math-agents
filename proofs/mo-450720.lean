import OMAStatements.S_mo_450720
import Mathlib

open Quaternion OMA.S_mo_450720

lemma OMA.mo450720_phi_re (q : ℍ[ℝ]) : (φ q).re = q.re := rfl
lemma OMA.mo450720_phi_imI (q : ℍ[ℝ]) : (φ q).imI = -q.imI := rfl
lemma OMA.mo450720_phi_imJ (q : ℍ[ℝ]) : (φ q).imJ = q.imJ := rfl
lemma OMA.mo450720_phi_imK (q : ℍ[ℝ]) : (φ q).imK = q.imK := rfl

lemma OMA.mo450720_qi_re : (qi : ℍ[ℝ]).re = 0 := rfl
lemma OMA.mo450720_qi_imI : (qi : ℍ[ℝ]).imI = 1 := rfl
lemma OMA.mo450720_qi_imJ : (qi : ℍ[ℝ]).imJ = 0 := rfl
lemma OMA.mo450720_qi_imK : (qi : ℍ[ℝ]).imK = 0 := rfl

/-- The candidate inverse of `qi`, namely `-i`. -/
def OMA.mo450720_qin : ℍ[ℝ] := ⟨0, -1, 0, 0⟩

lemma OMA.mo450720_qin_re : (OMA.mo450720_qin : ℍ[ℝ]).re = 0 := rfl
lemma OMA.mo450720_qin_imI : (OMA.mo450720_qin : ℍ[ℝ]).imI = -1 := rfl
lemma OMA.mo450720_qin_imJ : (OMA.mo450720_qin : ℍ[ℝ]).imJ = 0 := rfl
lemma OMA.mo450720_qin_imK : (OMA.mo450720_qin : ℍ[ℝ]).imK = 0 := rfl

lemma OMA.mo450720_qi_inv : (qi : ℍ[ℝ])⁻¹ = OMA.mo450720_qin := by
  apply inv_eq_of_mul_eq_one_right
  ext <;>
    simp [OMA.mo450720_qi_re, OMA.mo450720_qi_imI, OMA.mo450720_qi_imJ, OMA.mo450720_qi_imK,
      OMA.mo450720_qin_re, OMA.mo450720_qin_imI, OMA.mo450720_qin_imJ, OMA.mo450720_qin_imK]

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK] <;> ring
  · intro r q
    ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK]
  · ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK]
  · intro p q
    ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK] <;> ring
  · intro q
    ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK]
  · intro q
    rw [OMA.mo450720_qi_inv]
    ext <;>
      simp [OMA.mo450720_phi_re, OMA.mo450720_phi_imI, OMA.mo450720_phi_imJ,
        OMA.mo450720_phi_imK, OMA.mo450720_qi_re, OMA.mo450720_qi_imI, OMA.mo450720_qi_imJ,
        OMA.mo450720_qi_imK, OMA.mo450720_qin_re, OMA.mo450720_qin_imI, OMA.mo450720_qin_imJ,
        OMA.mo450720_qin_imK]
