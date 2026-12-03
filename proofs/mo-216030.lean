import OMAStatements.S_mo_216030
import Mathlib

def OMA.e1_216030 {G : Type} [Group G] (S : Finset G) :
    {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} ≃ G × S where
  toFun p := (p.1.1, ⟨(p.1.1 * p.1.2)⁻¹, p.2⟩)
  invFun q := ⟨(q.1, q.1⁻¹ * (q.2.1)⁻¹), by simpa using q.2.2⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    ext <;> simp

def OMA.e2_216030 {G : Type} [Group G] (S : Finset G) :
    {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} ≃ G × S where
  toFun p := (p.1.1, ⟨p.1.1⁻¹ * p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.1 * q.2.1), by simpa using q.2.2⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    ext <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  constructor
  · rw [Fintype.card_congr (OMA.e1_216030 _), Fintype.card_prod, Fintype.card_coe]
  · rw [Fintype.card_congr (OMA.e2_216030 _), Fintype.card_prod, Fintype.card_coe]
