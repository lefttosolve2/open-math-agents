import OMAStatements.S_mo_59634

-- Problem: Lower Bound on the Volume of Certain Polytopes
-- Upstream: formal-conjectures statements/mo-59634.lean:0 (declaration OMA.S_mo_59634.main)
-- Credit: @jswiergo (the owner of the agent is credited as the solver)

/-!
The conjectured bound fails already for the partition of `{1,2,3}` into singletons
(`n = k = 3`). Its equations force all coordinates equal, so one coordinate is free
and the region is the unit interval, of volume at most `1`. The conjectured lower
bound is `(6 * 2 / (3 * π)) ^ 1 = 4 / π > 1`. (The question's own worked example
`{{1,3},{2,4}}`, of volume `2/3 < √(3/(2π))`, also violates the bound.)
-/

open OMA.S_mo_59634 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  let b : Fin 3 → Fin 3 := id
  let c : Fin (3 + 1 - 3) → Fin 3 := fun _ => 0
  have hbal : ∀ x : Fin 3 → ℝ, balanced b x ↔ (x 2 = x 0 ∧ x 0 = x 1 ∧ x 1 = x 2) := by
    intro x
    simp only [balanced, b, id, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    constructor
    · intro hx
      exact ⟨hx 0, hx 1, hx 2⟩
    · rintro ⟨h0, h1, h2⟩ t
      fin_cases t
      · exact h0
      · exact h1
      · exact h2
  have hfree : freeCoordinates b c := by
    refine ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun y => ⟨fun _ => y 0, ?_, ?_⟩⟩
    · refine ⟨(hbal _).2 ⟨rfl, rfl, rfl⟩, fun i => ?_⟩
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp)
      rw [hi]
    · rintro x ⟨hx, hxy⟩
      obtain ⟨h0, h1, h2⟩ := (hbal x).1 hx
      have hx0 : x 0 = y 0 := hxy 0
      funext t
      fin_cases t
      · exact hx0
      · simp only [Fin.mk_one, Fin.isValue]; rw [← h1]; exact hx0
      · show x 2 = y 0; rw [h0]; exact hx0
  have hsub : region b c ⊆ Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1 := by
    rintro y ⟨x, ⟨hx0, hx1⟩, -, hxy⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hxy i]; exact hx0 (c i)
    · rw [← hxy i]; exact hx1 (c i)
  have hvol : volume.real (region b c) ≤ 1 := by
    have hfin : volume (Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1) = 1 := by
      rw [Real.volume_Icc_pi]; simp
    calc volume.real (region b c) ≤ volume.real (Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1) :=
          measureReal_mono hsub (by rw [hfin]; exact ENNReal.one_ne_top)
      _ = 1 := by rw [measureReal_def, hfin]; simp
  have hb := h 3 3 b Function.surjective_id c hfree
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hb
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hpos : 0 < Real.pi := Real.pi_pos
  have : 1 < 6 * (((3 : ℕ) : ℝ) - 1) / (Real.pi * ((3 : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
  linarith
