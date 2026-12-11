import OMAStatements.S_mo_33417

open OMA.S_mo_33417
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_33417.main := by
  have hXconv : (X : P) ∈ conv := by
    apply Subring.subset_closure
    refine ⟨1, zero_lt_one, ?_⟩
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [coeff_X, hn]
  let x : A := ⟨((X : P), (0 : P)), by
    exact ⟨hXconv, conv.zero_mem, by simp⟩⟩
  let y : A := ⟨((0 : P), (X : P)), by
    exact ⟨conv.zero_mem, hXconv, by simp⟩⟩
  let z : A := ⟨((X : P), (X : P)), by
    exact ⟨hXconv, hXconv, rfl⟩⟩
  let ω : forms x y := Submodule.Quotient.mk (y, (0 : A))
  refine ⟨x, y, rfl, rfl, z, ?_, ω, ?_, ?_⟩
  · intro b hb
    have h1 : (X : P) * b.val.1 = 0 := by
      have h := congrArg (fun c : A => c.val.1) hb
      simpa [z] using h
    have h2 : (X : P) * b.val.2 = 0 := by
      have h := congrArg (fun c : A => c.val.2) hb
      simpa [z] using h
    have hb1 : b.val.1 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (by simp)
    have hb2 : b.val.2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by simp)
    apply Subtype.ext
    apply Prod.ext
    · simpa using hb1
    · simpa using hb2
  · intro hω
    have hmem : (y, (0 : A)) ∈ Submodule.span A ({(y, x)} : Set (A × A)) := by
      change (Submodule.Quotient.mk (y, (0 : A)) : forms x y) = 0 at hω
      exact (Submodule.Quotient.mk_eq_zero _).mp hω
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
    have hfirst : b * y = y := by
      have h := congrArg Prod.fst hb
      simpa using h
    have hsnd : b * x = 0 := by
      have h := congrArg Prod.snd hb
      simpa using h
    have hzero : b.val.1 * (X : P) = 0 := by
      have h := congrArg (fun c : A => c.val.1) hsnd
      simpa [x] using h
    have hb1 : b.val.1 = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (by simp)
    have hone : b.val.2 * (X : P) = X := by
      have h := congrArg (fun c : A => c.val.2) hfirst
      simpa [y] using h
    have hb2 : b.val.2 = 1 := by
      have h : b.val.2 * (X : P) = 1 * X := by
        simpa using hone
      exact mul_right_cancel₀ (by simp : (X : P) ≠ 0) h
    have hc : (0 : ℂ) = 1 := by
      simpa [hb1, hb2] using b.property.2.2
    exact zero_ne_one hc
  · change z • (Submodule.Quotient.mk (y, (0 : A)) : forms x y) = 0
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have heq : z • (y, (0 : A)) = y • (y, x) := by
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> simp [z, y]
      · apply Subtype.ext
        apply Prod.ext <;> simp [z, y, x]
    rw [heq]
    exact Submodule.smul_mem _ y (Submodule.subset_span (by simp))
