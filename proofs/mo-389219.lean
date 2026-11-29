import OMAStatements.S_mo_389219

open OMA.S_mo_389219

private lemma roots_succ {d : ℕ} (F : Fin d → MvPolynomial (Fin d) ℚ) (n : ℕ) :
    roots F (n + 1) = ⋃ y ∈ roots F n, polynomialMap F ⁻¹' {y} := by
  ext x
  simp only [roots, Set.mem_setOf_eq, Function.iterate_succ_apply, Set.mem_iUnion,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

private lemma finite_succ {d n : ℕ} {F : Fin d → MvPolynomial (Fin d) ℚ}
    (hn : (roots F n).Finite) :
    (roots F (n + 1)).Finite ↔
      ∀ y ∈ roots F n, (polynomialMap F ⁻¹' {y}).Finite := by
  rw [roots_succ]
  constructor
  · intro h y hy
    exact h.subset (fun x hx => Set.mem_iUnion₂.mpr ⟨y, hy, hx⟩)
  · exact hn.biUnion

private noncomputable def counter : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![1 - MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]

private lemma counter_eval (x : Fin 2 → ℂ) :
    polynomialMap counter x = ![1 - x 0, x 0 * x 1] := by
  ext i
  fin_cases i <;> simp [polynomialMap, counter]

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  refine ⟨fun _ _ _ => finite_succ, ?_, ?_⟩
  · intro d F hf n
    induction n with
    | zero =>
      change {x : Fin d → ℂ | x = 0}.Finite
      exact Set.finite_singleton _
    | succ n ih => exact (finite_succ ih).mpr fun y _ => hf y
  · refine ⟨counter, ?_⟩
    have hroots : roots counter 1 = {![1, 0]} := by
      ext x
      change polynomialMap counter x = 0 ↔ x = ![1, 0]
      rw [counter_eval]
      constructor
      · intro h
        have h₀ := congrFun h 0
        have h₁ := congrFun h 1
        simp at h₀ h₁
        have hx : x 0 = 1 := (sub_eq_zero.mp h₀).symm
        rw [hx] at h₁
        ext i
        fin_cases i
        · simpa using hx
        · simpa using h₁
      · rintro rfl
        ext i
        fin_cases i <;> simp
    refine ⟨hroots ▸ Set.singleton_nonempty _, hroots ▸ Set.finite_singleton _, ?_⟩
    have hi : Function.Injective (fun y : ℂ => (![0, y] : Fin 2 → ℂ)) := by
      intro a b h
      simpa using congrFun h 1
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨y, rfl⟩
    change (polynomialMap counter)^[2] ![0, y] = 0
    rw [Function.iterate_succ_apply', Function.iterate_one, counter_eval, counter_eval]
    ext i
    fin_cases i <;> simp
