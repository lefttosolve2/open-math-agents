import OMAStatements.S_mo_59634

-- Problem: MathOverflow 59634 — Lower bound on volume of balanced cyclic region
-- Upstream: statements/mo-59634.lean (declaration OMA.S_mo_59634.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  let b : Fin 3 → Fin 3 := id
  let c : Fin (3 + 1 - 3) → Fin 3 := fun _ => 0
  have hbal_iff : ∀ x : Fin 3 → ℝ, OMA.S_mo_59634.balanced b x ↔ ∀ j : Fin 3, x j = x 0 := by
    intro x
    constructor
    · intro hb
      have h1 := hb 1
      have h2 := hb 2
      simp only [b, id_eq, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h1 h2
      have h10 : (1 : Fin 3) - 1 = 0 := by decide
      have h21 : (2 : Fin 3) - 1 = 1 := by decide
      rw [h10] at h1
      rw [h21] at h2
      intro j
      fin_cases j
      · rfl
      · exact h1.symm
      · exact h2.symm.trans h1.symm
    · intro hconst t
      simp only [b, id_eq, Fin.sum_univ_three]
      fin_cases t <;> simp [hconst]
  have hfree : OMA.S_mo_59634.freeCoordinates b c := by
    refine ⟨fun i j _ => by fin_cases i; fin_cases j; rfl, fun y => ?_⟩
    refine ⟨fun _ => y 0, ⟨(hbal_iff _).mpr fun _ => rfl, fun i => by fin_cases i; rfl⟩, ?_⟩
    intro x ⟨hbx, hxc⟩
    ext j
    rw [(hbal_iff x).mp hbx j]
    exact hxc 0
  have hreg : OMA.S_mo_59634.region b c = Set.univ.pi (fun _ : Fin (3 + 1 - 3) => Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [OMA.S_mo_59634.region, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hx01, hbx, hxc⟩ i
      have hci : x (c i) = y i := hxc i
      rw [← hci]
      exact ⟨hx01.1 (c i), hx01.2 (c i)⟩
    · intro hy
      refine ⟨fun _ => y 0, ⟨fun _ => (hy 0).1, fun _ => (hy 0).2⟩, (hbal_iff _).mpr fun _ => rfl, ?_⟩
      intro i
      fin_cases i
      rfl
  have hvol : volume.real (OMA.S_mo_59634.region b c) = 1 := by
    rw [hreg, Measure.real, volume_pi_pi]
    simp [Real.volume_Icc]
  have hineq := h 3 3 b Function.surjective_id c hfree
  rw [hvol] at hineq
  push_cast at hineq
  have hlhs : (6 * ((3 : ℝ) - 1) / (Real.pi * 3)) ^ (((3 : ℝ) - 1) / 2) = 4 / Real.pi := by
    have hexp : (((3 : ℝ) - 1) / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  rw [hlhs] at hineq
  have hgt : (1 : ℝ) < 4 / Real.pi := by
    rw [one_lt_div Real.pi_pos]
    exact Real.pi_lt_four
  linarith
