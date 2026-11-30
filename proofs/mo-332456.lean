import OMAStatements.S_mo_332456

namespace OMA.X_mo_332456

open OMA.S_mo_332456

noncomputable def g (x : Fin 2 → ℝ) : ℝ := (x 0 - 1) ^ 2 + (x 1) ^ 2

noncomputable def A (p : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then -p ^ 2 else 1

def b (_ : ℝ) : Fin 1 → ℝ := fun _ => 1

noncomputable def s (p : ℝ) : Fin 2 → ℝ := if p = 0 then (fun _ => 1) else (fun j => if j = 0 then 0 else 1)

lemma mem_feas (p : ℝ) (x : Fin 2 → ℝ) :
    x ∈ feasibleSet (A p) (b p) 0 (fun _ => 1) ↔
      (-p ^ 2 * x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1) := by
  simp only [feasibleSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e := congrFun h1 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, b] at e
    exact ⟨by linarith, h2 0, h2 1, h3 0, h3 1⟩
  · rintro ⟨e, a0, a1, c0, c1⟩
    refine ⟨?_, ?_, ?_⟩
    · funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, b]
      linarith
    · intro i; fin_cases i <;> simpa
    · intro i; fin_cases i <;> simpa

lemma strict : StrictConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a c ha hc hac
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push_neg at h
    apply hxy
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key : a * ((x 0 - 1) ^ 2 + x 1 ^ 2) + c * ((y 0 - 1) ^ 2 + y 1 ^ 2) -
      ((a * x 0 + c * y 0 - 1) ^ 2 + (a * x 1 + c * y 1) ^ 2) =
      a * c * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have : c = 1 - a := by linarith
    subst this
    ring
  have hpos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      positivity
  have := mul_pos (mul_pos ha hc) hpos
  linarith

end OMA.X_mo_332456

open OMA.S_mo_332456 OMA.X_mo_332456 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332456.main) := by
  intro h
  have hs := h 2 1 g A b 0 (fun _ => 1) s ⟨strict, by unfold g; fun_prop⟩
    (by
      intro p
      apply le_antisymm (Matrix.rank_le_height _)
      have : LinearIndependent ℝ (A p).row := by
        rw [linearIndependent_unique_iff]
        intro h0
        have := congrFun h0 1
        simp [A, Matrix.row] at this
      rw [this.rank_matrix]
      simp)
    (by
      refine ⟨?_, ?_⟩
      · intro i j
        fin_cases i; fin_cases j
        · simp [A]; fun_prop
        · simp [A]; fun_prop
      · intro i; simp [b]; fun_prop)
    (by
      intro p
      refine ⟨fun j => if j = 0 then 0 else 1, ?_⟩
      rw [mem_feas]
      simp)
    (by
      intro p
      by_cases hp : p = 0
      · subst hp
        refine ⟨?_, ?_⟩
        · rw [mem_feas]; simp [s]
        · intro x hx
          rw [mem_feas] at hx
          obtain ⟨e, -, -, -, -⟩ := hx
          have h1 : x 1 = 1 := by linarith
          show g (s 0) ≤ g x
          simp [s, g, h1]
          nlinarith [sq_nonneg (x 0 - 1)]
      · refine ⟨?_, ?_⟩
        · rw [mem_feas]; simp [s, hp]
        · intro x hx
          rw [mem_feas] at hx
          obtain ⟨e, a0, a1, c0, c1⟩ := hx
          have hp2 : 0 < p ^ 2 := by positivity
          have hx0 : x 0 = 0 := by nlinarith
          have hx1 : x 1 = 1 := by rw [hx0] at e; linarith
          have hxe : x = s p := by
            funext i
            fin_cases i
            · simp [s, hp, hx0]
            · simp [s, hp, hx1]
          rw [hxe]
          exact le_refl (g (s p)))
  have t1 : Filter.Tendsto s (nhdsWithin 0 {0}ᶜ) (nhds (s 0)) :=
    hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto s (nhdsWithin 0 {0}ᶜ)
      (nhds (fun j : Fin 2 => if j = 0 then (0:ℝ) else 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hp
    simp [s, hp]
  have e := tendsto_nhds_unique t1 t2
  have := congrFun e 0
  simp [s] at this
