import OMAStatements.S_arxiv_2108_03049

namespace OMA.X_arxiv_2108_03049

open Module

theorem result : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨k,l,hkl,eo,g,a,ha⟩ :=
    G.exists_smith_normal_form_of_le b (⊤ : Submodule ℤ F) le_top
  let e : Basis (Fin l) ℤ F := eo.map (LinearEquiv.ofTop _ rfl)
  have hl : l = m := by simpa using Fintype.card_congr (e.indexEquiv b)
  subst l
  let sign (i : Fin k) : ℤˣ := if 0 ≤ a i then 1 else -1
  have ha₀ (i : Fin k) : a i ≠ 0 := by
    intro hz
    have h := ha i
    rw [hz, zero_smul] at h
    exact g.ne_zero i (Subtype.ext h)
  have hs (i : Fin k) : (sign i : ℤ) * a i = ((a i).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 (a i) with h | h
    · simp [sign, h, abs_of_nonneg h]
    · simp [sign, not_le.mpr h, abs_of_neg h]
  refine ⟨k,hkl,e,g.unitsSMul sign,fun i => (a i).natAbs,
    fun i => Int.natAbs_pos.mpr (ha₀ i),?_⟩
  intro i
  rw [Basis.unitsSMul_apply]
  change (sign i : ℤ) • (g i : F) = _
  rw [ha i, smul_smul, hs]
  rfl

end OMA.X_arxiv_2108_03049

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := OMA.X_arxiv_2108_03049.result
