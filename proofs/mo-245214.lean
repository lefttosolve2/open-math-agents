import OMAStatements.S_mo_245214

/-!
Disproof of OMA.S_mo_245214.main.

Counterexample: `Ω = Bool` with the uniform measure and `T = not` (ergodic: the only
`not`-invariant sets are `∅` and `univ`), `X_k = T^k` (values in `Bool`), `A = {false}`, and
`v_k(true) = 2k + 2`, `v_k(false) = 2k + 3`. Since `v_k ≥ 2`, `v_k` is determined by
`X_1 = not ω`. Then `T^{v_k ω} ω = true ∉ A` for every `ω`, so every `P(T^{v_k} A) = 0` and
the limsup is `0`, although `P(A) = 1/2`.
-/

open MeasureTheory

namespace OMA.P_mo_245214

lemma not_iter_even (m : ℕ) (b : Bool) : (not)^[2 * m] b = b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Function.iterate_add_apply]
    simpa using ih

end OMA.P_mo_245214

open OMA.P_mo_245214 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  let P : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hmeas : Measurable not := Measurable.of_discrete
  have hmp : MeasurePreserving not P P := by
    refine ⟨hmeas, ?_⟩
    simp only [P, Measure.map_smul, Measure.map_add _ _ hmeas, Measure.map_dirac' hmeas,
      Bool.not_true, Bool.not_false]
    rw [add_comm]
  have herg : Ergodic not P := by
    refine ⟨hmp, ⟨fun s _ hs => ?_⟩⟩
    rw [Filter.eventuallyConst_set]
    by_cases ht : true ∈ s
    · left
      have hf : false ∈ s := by
        have : (false : Bool) ∈ not ⁻¹' s := by simpa using ht
        rwa [hs] at this
      refine Filter.Eventually.of_forall fun x => ?_
      cases x <;> assumption
    · right
      have hf : false ∉ s := by
        intro hf
        have : (true : Bool) ∈ not ⁻¹' s := by simpa using hf
        rw [hs] at this; exact ht this
      refine Filter.Eventually.of_forall fun x => ?_
      cases x <;> assumption
  have key := @h Bool _ P hP not Bool _ (fun k ω => (not)^[k] ω)
    (fun k ω => if ω then 2 * k + 2 else 2 * k + 3) {false} herg
    (fun k => Measurable.of_discrete)
    (fun k ω => Function.iterate_succ_apply _ _ _)
    (fun k => Measurable.of_discrete)
    (fun k ω => by split_ifs <;> omega)
    (fun k ω => by split_ifs <;> omega)
    (fun k ω ω' hag => by
      have h1 := hag 1 le_rfl (by split_ifs <;> omega)
      simp only [Function.iterate_one] at h1
      have : ω = ω' := by cases ω <;> cases ω' <;> simp_all
      rw [this])
    (measurableSet_singleton false)
    (by simp [P])
  have hempty : ∀ k, {ω : Bool | (not)^[if ω then 2 * k + 2 else 2 * k + 3] ω ∈ ({false} : Set Bool)} = ∅ := by
    intro k
    ext ω
    cases ω
    · simp only [Set.mem_ofPred_eq, Bool.false_eq_true, if_false, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, Function.iterate_add_apply, not_iter_even]
      simp
    · simp only [Set.mem_ofPred_eq, if_true, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, not_iter_even]
      simp
  simp only [hempty, measure_empty, Filter.limsup_const] at key
  exact lt_irrefl _ key
