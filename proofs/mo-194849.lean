import OMAStatements.S_mo_194849
import Mathlib
open OMA.S_mo_194849 in
theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨fun g h => ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [rho, rhoFun, toAdd_mul] <;> ring
  · apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [rho, rhoFun]
  · intro heq
    have h1 : Module.finrank ℝ (invariants rho) ≤ 1 := by
      have hle : invariants rho ≤ Submodule.span ℝ {(Pi.single 0 1 : V)} := by
        intro v hv
        rw [invariants, Submodule.mem_iInf] at hv
        have ha := hv (Multiplicative.ofAdd (1, 0))
        have hb := hv (Multiplicative.ofAdd (0, 1))
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at ha hb
        have ha0 := congrFun ha 0
        have hb0 := congrFun hb 0
        simp [rho, rhoFun] at ha0 hb0
        rw [Submodule.mem_span_singleton]
        refine ⟨v 0, ?_⟩
        funext i
        fin_cases i <;> simp [ha0, hb0]
      calc Module.finrank ℝ (invariants rho)
          ≤ Module.finrank ℝ (Submodule.span ℝ {(Pi.single 0 1 : V)}) := Submodule.finrank_mono hle
        _ ≤ 1 := by
          have := finrank_span_le_card (R := ℝ) ({(Pi.single 0 1 : V)} : Set V)
          simpa using this
    have h2 : 2 ≤ Module.finrank ℝ (dualInvariants rho) := by
      let φ1 : Module.Dual ℝ V := LinearMap.proj 1
      let φ2 : Module.Dual ℝ V := LinearMap.proj 2
      have hli : LinearIndependent ℝ ![φ1, φ2] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        have e1 := LinearMap.congr_fun hst (Pi.single 1 1)
        have e2 := LinearMap.congr_fun hst (Pi.single 2 1)
        simp [φ1, φ2] at e1 e2
        exact ⟨e1, e2⟩
      have hle : Submodule.span ℝ (Set.range ![φ1, φ2]) ≤ dualInvariants rho := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, dualInvariants, Submodule.mem_iInf]
        intro g
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        apply LinearMap.ext; intro v
        fin_cases i <;> simp [dualMap, rho, rhoFun, φ1, φ2]
      have := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hli] at this
      simpa using this
    omega
