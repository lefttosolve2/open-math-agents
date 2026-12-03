import OMAStatements.S_mo_385743

namespace OMA.P_mo_385743

theorem solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := fun g => match g with
        | DihedralGroup.r z => DihedralGroup.r (m * z)
        | DihedralGroup.sr z => DihedralGroup.sr (m * z)
      map_one' := by
        show DihedralGroup.r (m * 0) = DihedralGroup.r 0
        simp
      map_mul' := fun a b => by
        cases a <;> cases b <;>
          simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  intro a b hab
  cases a with
  | r x =>
    cases b with
    | r y =>
      have hxy : m * x = m * y := DihedralGroup.r.inj hab
      exact congrArg DihedralGroup.r (mul_left_cancel₀ hm hxy)
    | sr y => cases hab
  | sr x =>
    cases b with
    | r y => cases hab
    | sr y =>
      have hxy : m * x = m * y := DihedralGroup.sr.inj hab
      exact congrArg DihedralGroup.sr (mul_left_cancel₀ hm hxy)

end OMA.P_mo_385743

theorem OMA.solution : type_of% @OMA.S_mo_385743.main :=
  OMA.P_mo_385743.solution
