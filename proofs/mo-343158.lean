import OMAStatements.S_mo_343158
import Mathlib.Tactic.FinCases

open QuaternionGroup

theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  let Z := Subgroup.center (QuaternionGroup 2)
  let q := QuotientGroup.mk' Z
  have hz : (a 2 : QuaternionGroup 2) ∈ Z := by
    apply Subgroup.mem_center_iff.mpr
    rintro (i | i) <;> fin_cases i <;> decide
  have hs (x : QuaternionGroup 2) (h : x^2 = 1) : x = 1 ∨ x = a 2 := by
    cases x with
    | a i =>
      fin_cases i
      · exact Or.inl rfl
      · exact False.elim ((by decide : (a 1 : QuaternionGroup 2)^2 ≠ 1) h)
      · exact Or.inr rfl
      · exact False.elim ((by decide : (a 3 : QuaternionGroup 2)^2 ≠ 1) h)
    | xa i => rw [xa_sq] at h; exact False.elim ((by decide : (a 2 : QuaternionGroup 2) ≠ 1) h)
  have ha : q (a 1) ≠ 1 := by
    intro h
    have hh := (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp h)) (xa 0)
    exact (by decide : (xa 0 : QuaternionGroup 2) * a 1 ≠ a 1 * xa 0) hh
  have hb (i : ZMod 4) : (xa i : QuaternionGroup 2) ∉ Z := by
    intro h
    have hh := Subgroup.mem_center_iff.mp h (a 1)
    fin_cases i <;> exact (by decide : ¬ (_ = _)) hh
  have he : q (a 1) ≠ q (xa 0) := by
    intro h
    have hh : q ((xa 0 : QuaternionGroup 2)⁻¹ * a 1) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have hc := (QuotientGroup.eq_one_iff _).mp hh
    exact hb 3 hc
  rintro ⟨f,hf⟩
  have hsq (x : QuaternionGroup 2) (hx : x^2 ∈ Z) : (f (q x))^2 = 1 := by
    have h : q (x^2) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    rw [← map_pow, ← map_pow, h, map_one]
  have hfa := hs (f (q (a 1))) (hsq _ (by simpa using hz))
  have hfb := hs (f (q (xa 0))) (hsq _ (by simpa using hz))
  have hn (x : QuaternionGroup 2) : q x ≠ 1 → f (q x) ≠ 1 :=
    fun hx h => hx (hf (h.trans f.map_one.symm))
  have hqa : f (q (a 1)) = a 2 := hfa.resolve_left (hn _ ha)
  have hqb : f (q (xa 0)) = a 2 := hfb.resolve_left (hn _ fun h => hb 0 ((QuotientGroup.eq_one_iff _).mp h))
  exact he (hf (hqa.trans hqb.symm))
