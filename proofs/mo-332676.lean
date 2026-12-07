import OMAStatements.S_mo_332676

namespace OMA.S_mo_332676_Proof

private lemma polar_eq (x y : OMA.S_mo_332676.V) :
    OMA.S_mo_332676.q (x + y) - OMA.S_mo_332676.q x - OMA.S_mo_332676.q y =
      x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
  unfold OMA.S_mo_332676.q
  simp only [Pi.add_apply]
  ring

private lemma hyper_eq (h x : OMA.S_mo_332676.V) :
    OMA.S_mo_332676.hyper h x =
      h 0 * x 0 + h 1 * x 1 + h 2 * x 2 + h 3 * x 3 + h 4 * x 4 := by
  unfold OMA.S_mo_332676.hyper
  simp [Fin.sum_univ_five]

private theorem main_proof :
    (∀ x, OMA.S_mo_332676.singularOn Set.univ x ↔ x ≠ 0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∧
    (∀ h : OMA.S_mo_332676.V, h ≠ 0 → ∃ x, OMA.S_mo_332676.singularOn {v | OMA.S_mo_332676.hyper h v = 0} x) ∧
    (∀ h : OMA.S_mo_332676.V, h 4 ≠ 0 → ∃ p : OMA.S_mo_332676.V, p ≠ 0 ∧
      ∀ x, OMA.S_mo_332676.singularOn {v | OMA.S_mo_332676.hyper h v = 0} x ↔ ∃ c : ℂ, c ≠ 0 ∧ x = c • p) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Sing Q is the vertex line x₀ = x₁ = x₂ = 0
    intro x
    unfold OMA.S_mo_332676.singularOn
    constructor
    · rintro ⟨hne, _, _, hpol⟩
      have h0 := hpol ![0, 1, 0, 0, 0] (Set.mem_univ _)
      have h1 := hpol ![1, 0, 0, 0, 0] (Set.mem_univ _)
      have h2 := hpol ![0, 0, 1, 0, 0] (Set.mem_univ _)
      rw [polar_eq] at h0 h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      refine ⟨hne, ?_, ?_, ?_⟩
      · linear_combination h0
      · linear_combination h1
      · have h2' : -2 * x 2 = 0 := by linear_combination h2
        have h2ne : (-2 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp h2').resolve_left h2ne
    · rintro ⟨hne, hx0, hx1, hx2⟩
      refine ⟨hne, Set.mem_univ x, ?_, ?_⟩
      · unfold OMA.S_mo_332676.q
        simp [hx0, hx1, hx2]
      · intro y _
        rw [polar_eq, hx0, hx1, hx2]
        ring
  · -- Part 2: Every hyperplane section is singular
    intro h _
    by_cases h34 : h 3 = 0 ∧ h 4 = 0
    · refine ⟨![0, 0, 0, 1, 0], ?_, ?_, ?_, ?_⟩
      · intro hzero
        have := congrFun hzero 3
        simp at this
      · show OMA.S_mo_332676.hyper h ![0, 0, 0, 1, 0] = 0
        rw [hyper_eq, h34.1, h34.2]
        simp
      · unfold OMA.S_mo_332676.q; simp
      · intro y _
        rw [polar_eq]
        simp
    · refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_, ?_, ?_⟩
      · intro hzero
        have h30 : h 4 = 0 := by simpa using congrFun hzero 3
        have h40 : -h 3 = 0 := by simpa using congrFun hzero 4
        exact h34 ⟨by linear_combination -h40, h30⟩
      · show OMA.S_mo_332676.hyper h ![0, 0, 0, h 4, -h 3] = 0
        rw [hyper_eq]
        simp
        ring
      · unfold OMA.S_mo_332676.q; simp
      · intro y _
        rw [polar_eq]
        simp
  · -- Part 3: For h 4 ≠ 0, Sing(Q ∩ H) is a single projective point
    intro h hh4
    let p : OMA.S_mo_332676.V := ![0, 0, 0, h 4, -h 3]
    have hp_ne : p ≠ 0 := by
      intro h0
      have := congrFun h0 3
      simp [p] at this
      exact hh4 this
    refine ⟨p, hp_ne, fun x => ?_⟩
    unfold OMA.S_mo_332676.singularOn
    constructor
    · rintro ⟨hne, hxH, _, hpol⟩
      have hxH' : OMA.S_mo_332676.hyper h x = 0 := hxH
      let y0 : OMA.S_mo_332676.V := ![h 4, 0, 0, 0, -h 0]
      let y1 : OMA.S_mo_332676.V := ![0, h 4, 0, 0, -h 1]
      let y2 : OMA.S_mo_332676.V := ![0, 0, h 4, 0, -h 2]
      have hy0 : OMA.S_mo_332676.hyper h y0 = 0 := by
        rw [hyper_eq]; simp [y0]; ring
      have hy1 : OMA.S_mo_332676.hyper h y1 = 0 := by
        rw [hyper_eq]; simp [y1]; ring
      have hy2 : OMA.S_mo_332676.hyper h y2 = 0 := by
        rw [hyper_eq]; simp [y2]; ring
      have hp0 := hpol y0 hy0
      have hp1 := hpol y1 hy1
      have hp2 := hpol y2 hy2
      rw [polar_eq] at hp0 hp1 hp2
      simp only [y0, y1, y2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2
      have hx1 : x 1 = 0 := by
        have hmul : x 1 * h 4 = 0 := by linear_combination hp0
        exact (mul_eq_zero.mp hmul).resolve_right hh4
      have hx0 : x 0 = 0 := by
        have hmul : x 0 * h 4 = 0 := by linear_combination hp1
        exact (mul_eq_zero.mp hmul).resolve_right hh4
      have hx2 : x 2 = 0 := by
        have hmul : (-2 * h 4) * x 2 = 0 := by linear_combination hp2
        have hne24 : (-2 : ℂ) * h 4 ≠ 0 := mul_ne_zero (by norm_num) hh4
        exact (mul_eq_zero.mp hmul).resolve_left hne24
      rw [hyper_eq, hx0, hx1, hx2] at hxH'
      have hx34 : h 3 * x 3 + h 4 * x 4 = 0 := by linear_combination hxH'
      let c : ℂ := x 3 / h 4
      have hx_eq : x = c • p := by
        ext i
        fin_cases i
        · simp [p, hx0]
        · simp [p, hx1]
        · simp [p, hx2]
        · simp [p, c, div_mul_cancel₀ _ hh4]
        · simp [p, c]
          field_simp [hh4]
          linear_combination hx34
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hx_eq
        exact hne hx_eq
      exact ⟨c, hc_ne, hx_eq⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0
        exact hc ((smul_eq_zero.mp h0).resolve_right hp_ne)
      · show OMA.S_mo_332676.hyper h (c • p) = 0
        rw [hyper_eq]
        simp [p]
        ring
      · unfold OMA.S_mo_332676.q
        simp [p]
      · intro y _
        rw [polar_eq]
        simp [p]

end OMA.S_mo_332676_Proof

theorem OMA.solution : type_of% @OMA.S_mo_332676.main :=
  OMA.S_mo_332676_Proof.main_proof
