import OMAStatements.S_arxiv_2410_18776
import Mathlib

open OMA.S_arxiv_2410_18776 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have h1 : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
    ext ⟨a, b⟩
    simp only [radial, Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, r, hr, h⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at h
      exact ⟨⟨y', hy', r, hr, h.1⟩, ⟨z', hz', r, hr, h.2⟩⟩
    · rintro ⟨⟨y', hy', r1, hr1, rfl⟩, ⟨z', hz', r2, hr2, rfl⟩⟩
      have hr : 0 < r1 + r2 + 1 := by linarith
      refine ⟨(y + (r1 / (r1 + r2 + 1)) • (y' - y), z + (r2 / (r1 + r2 + 1)) • (z' - z)),
        ⟨?_, ?_⟩, r1 + r2 + 1, hr.le, ?_⟩
      · exact hK.add_smul_sub_mem hy hy' ⟨by positivity, by rw [div_le_one hr]; linarith⟩
      · exact hL.add_smul_sub_mem hz hz' ⟨by positivity, by rw [div_le_one hr]; linarith⟩
      · simp only [Prod.mk_sub_mk, Prod.smul_mk, add_sub_cancel_left, smul_smul, Prod.mk.injEq]
        constructor <;> congr 1 <;> field_simp
  refine ⟨h1, by rw [h1, closure_prod_eq], ?_⟩
  intro μ
  simp only [normal, Set.mem_setOf_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  constructor
  · intro h
    refine ⟨fun y' hy' => ?_, fun z' hz' => ?_⟩
    · have := h (y', z) (Set.mk_mem_prod hy' hz)
      simpa using this
    · have := h (y, z') (Set.mk_mem_prod hy hz')
      simpa using this
  · rintro ⟨ha, hb⟩ ⟨y', z'⟩ ⟨hy', hz'⟩
    have e : ((y', z') : Y × Z) - (y, z) = (y' - y, 0) + (0, z' - z) := by simp
    rw [e, map_add]
    exact add_nonpos (ha y' hy') (hb z' hz')
