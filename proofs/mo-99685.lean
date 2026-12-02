import OMAStatements.S_mo_99685

-- An idempotent `e` takes only the values `0` and `1`, so `e⁻¹' {1}` is clopen; conversely the
-- indicator function of a clopen set is a continuous idempotent.

namespace OMA.P_mo_99685

theorem idem_val {X : Type*} [TopologicalSpace X] (e : C(X, ℝ)) (he : e * e = e) (x : X) :
    e x = 0 ∨ e x = 1 := by
  have h := congrArg (fun f : C(X, ℝ) => f x) he
  simp only [ContinuousMap.mul_apply] at h
  have : e x * (e x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem forward {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (e : C(X, ℝ))
    (he : e * e = e) : e = 0 ∨ e = 1 := by
  have hc : IsClopen (e ⁻¹' {1}) := by
    refine ⟨isClosed_singleton.preimage e.continuous, ?_⟩
    have : (e ⁻¹' {1})ᶜ = e ⁻¹' {0} := by
      ext x
      rcases idem_val e he x with h | h <;> simp [h]
    rw [← isClosed_compl_iff, this]
    exact isClosed_singleton.preimage e.continuous
  rcases isClopen_iff.1 hc with h | h
  · left
    ext x
    have hx : x ∉ e ⁻¹' {1} := by rw [h]; exact Set.notMem_empty x
    rcases idem_val e he x with h' | h'
    · simpa using h'
    · exact absurd h' hx
  · right
    ext x
    have hx : x ∈ e ⁻¹' {1} := by rw [h]; exact Set.mem_univ x
    simpa using hx

theorem backward {X : Type*} [TopologicalSpace X]
    (h : ∀ e : C(X, ℝ), e * e = e → e = 0 ∨ e = 1) : PreconnectedSpace X := by
  classical
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  let e : C(X, ℝ) := ⟨s.indicator 1, hs.continuous_indicator continuous_const⟩
  have he : e * e = e := by
    ext x
    by_cases hx : x ∈ s <;> simp [e, hx]
  rcases h e he with h0 | h1
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have := congrArg (fun f : C(X, ℝ) => f x) h0
    simp [e, hx] at this
  · right
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have := congrArg (fun f : C(X, ℝ) => f x) h1
    simp [e, hx] at this

end OMA.P_mo_99685

open OMA.P_mo_99685 in
theorem OMA.solution : type_of% @OMA.S_mo_99685.main :=
  fun X _ => ⟨fun _ e he => forward e he, backward⟩
