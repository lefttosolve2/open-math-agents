import OMAStatements.S_mo_444969

open scoped TensorProduct

universe u

private theorem counterexample : ¬ (type_of% @OMA.S_mo_444969.main.{u}) := by
  intro h
  let K := ULift.{u} ℚ
  let P := PowerSeries K
  let L := LaurentSeries K
  -- The span of one is the power series submodule of the Laurent series field.
  let U : Submodule P L := Submodule.span P {1}
  let oneU : U := ⟨1, Submodule.mem_span_singleton_self 1⟩
  let t : L := HahnSeries.single (-1 : ℤ) 1
  have hfg : U.FG := Submodule.fg_span_singleton 1
  have heq := h K L L U U hfg hfg
  have hs : (1 : L) ⊗ₜ[P] t = t ⊗ₜ[P] (1 : L) :=
    (Algebra.isEpi_iff_forall_one_tmul_eq P L).mp inferInstance t
  have hin : t ⊗ₜ[P] (1 : L) ∈
      (U.subtype.lTensor L).range ⊓ (U.subtype.rTensor L).range := by
    constructor
    · exact ⟨t ⊗ₜ[P] oneU, by simp [oneU]⟩
    · exact ⟨oneU ⊗ₜ[P] t, by simpa [oneU] using hs⟩
  rw [heq] at hin
  obtain ⟨z, hz⟩ := hin
  -- Multiplication sends the image of the small tensor product into power series.
  let m : L ⊗[P] L →ₗ[P] L := TensorProduct.lift (LinearMap.mul P L)
  have hscalar (x : U) : ∃ p : P, algebraMap P L p = x := by
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨p, by simpa [Algebra.smul_def] using hp⟩
  have hpow (w : U ⊗[P] U) : ∃ p : P, algebraMap P L p = m (TensorProduct.mapIncl U U w) := by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨p, hp⟩ := hscalar x
      obtain ⟨q, hq⟩ := hscalar y
      exact ⟨p * q, by simp [m, TensorProduct.mapIncl, hp, hq]⟩
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by simp [hp, hq]⟩
  obtain ⟨p, hp⟩ := hpow z
  have he : algebraMap P L p = t := by simpa [hz, m] using hp
  have hc := congrArg (fun x : L => x.coeff (-1)) he
  change ((p : PowerSeries K) : LaurentSeries K).coeff (-1) = _ at hc
  norm_num [PowerSeries.coeff_coe, t, HahnSeries.coeff_single] at hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444969.main) := counterexample
