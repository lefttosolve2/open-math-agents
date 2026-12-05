import OMAStatements.S_mo_47849
import Mathlib

open OMA.S_mo_47849

/-- The counterexample function: an axis-parallel elliptic paraboloid with maximum at `(3/2, 1)`. -/
noncomputable def mo47849_f : ℝ × ℝ → ℝ := fun q => -(q.1 - 3 / 2) ^ 2 - 3 * (q.2 - 1) ^ 2

/-- The period-10 cycle of states. -/
def mo47849_cyc : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 1), (2, 1))
  | 1 => ((2, 1), (3, 1))
  | 2 => ((3, 1), (3, 0))
  | 3 => ((3, 0), (2, 0))
  | 4 => ((2, 0), (2, 1))
  | 5 => ((2, 1), (1, 1))
  | 6 => ((1, 1), (0, 1))
  | 7 => ((0, 1), (0, 2))
  | 8 => ((0, 2), (1, 2))
  | _ => ((1, 2), (1, 1))

/-- The periodic walk. -/
def mo47849_w (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := mo47849_cyc (k % 10)

theorem mo47849_step0 : IsStep 3 mo47849_f ((1, 1), (2, 1)) ((2, 1), (3, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step1 : IsStep 3 mo47849_f ((2, 1), (3, 1)) ((3, 1), (3, 0)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step2 : IsStep 3 mo47849_f ((3, 1), (3, 0)) ((3, 0), (2, 0)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step3 : IsStep 3 mo47849_f ((3, 0), (2, 0)) ((2, 0), (2, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step4 : IsStep 3 mo47849_f ((2, 0), (2, 1)) ((2, 1), (1, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step5 : IsStep 3 mo47849_f ((2, 1), (1, 1)) ((1, 1), (0, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step6 : IsStep 3 mo47849_f ((1, 1), (0, 1)) ((0, 1), (0, 2)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step7 : IsStep 3 mo47849_f ((0, 1), (0, 2)) ((0, 2), (1, 2)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step8 : IsStep 3 mo47849_f ((0, 2), (1, 2)) ((1, 2), (1, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_step9 : IsStep 3 mo47849_f ((1, 2), (1, 1)) ((1, 1), (2, 1)) := by
  refine ⟨rfl, by decide, by decide, by norm_num [inBox], ?_⟩
  intro d hd h1 h2 h3
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (exfalso; revert h3; norm_num [inBox]; done)
    | (left; norm_num [mo47849_f, toR]; done)
    | (right; refine ⟨?_, by decide⟩; norm_num [mo47849_f, toR]; done)

theorem mo47849_max (q : ℝ × ℝ) (hq : q ≠ ((3 / 2 : ℝ), (1 : ℝ))) :
    mo47849_f q < mo47849_f ((3 / 2 : ℝ), (1 : ℝ)) := by
  obtain ⟨x, y⟩ := q
  have hne : x ≠ 3 / 2 ∨ y ≠ 1 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hq (by rw [hcon.1, hcon.2])
  simp only [mo47849_f]
  norm_num
  rcases hne with h | h
  · have h1 : 0 < (x - 3 / 2) ^ 2 := by
      have : x - 3 / 2 ≠ 0 := sub_ne_zero.mpr h
      positivity
    nlinarith [sq_nonneg (y - 1)]
  · have h1 : 0 < (y - 1) ^ 2 := by
      have : y - 1 ≠ 0 := sub_ne_zero.mpr h
      positivity
    nlinarith [sq_nonneg (x - 3 / 2)]

theorem mo47849_diff : Differentiable ℝ mo47849_f := by
  unfold mo47849_f
  fun_prop

theorem mo47849_fderiv (q : ℝ × ℝ) (hq : q ≠ ((3 / 2 : ℝ), (1 : ℝ))) :
    fderiv ℝ mo47849_f q ≠ 0 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have h := ((h1.sub_const (3 / 2)).pow 2).neg.sub (((h2.sub_const 1).pow 2).const_mul 3)
  have hf : fderiv ℝ mo47849_f q = _ := h.fderiv
  intro h0
  rw [h0] at hf
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hf
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hf
  simp at e1 e2
  obtain ⟨x, y⟩ := q
  simp at e1 e2
  apply hq
  have hx : x = 3 / 2 := by linarith
  have hy : y = 1 := by linarith
  rw [hx, hy]

theorem mo47849_convex (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ mo47849_f q} := by
  intro x hx y hy hxy a b ha hb hab
  have hcont : Continuous mo47849_f := mo47849_diff.continuous
  have hopen : IsOpen {q : ℝ × ℝ | c < mo47849_f q} := isOpen_lt continuous_const hcont
  have hsub : {q : ℝ × ℝ | c < mo47849_f q} ⊆ {q : ℝ × ℝ | c ≤ mo47849_f q} :=
    fun q (hq : c < mo47849_f q) => show c ≤ mo47849_f q from hq.le
  apply interior_maximal hsub hopen
  show c < mo47849_f (a • x + b • y)
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hne : x1 ≠ y1 ∨ x2 ≠ y2 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hxy (by rw [hcon.1, hcon.2])
  have hx' : c ≤ -(x1 - 3 / 2) ^ 2 - 3 * (x2 - 1) ^ 2 := hx
  have hy' : c ≤ -(y1 - 3 / 2) ^ 2 - 3 * (y2 - 1) ^ 2 := hy
  have hb' : b = 1 - a := by linarith
  have key : mo47849_f (a • (x1, x2) + b • (y1, y2)) =
      a * (-(x1 - 3 / 2) ^ 2 - 3 * (x2 - 1) ^ 2) + b * (-(y1 - 3 / 2) ^ 2 - 3 * (y2 - 1) ^ 2)
        + a * b * ((x1 - y1) ^ 2 + 3 * (x2 - y2) ^ 2) := by
    simp only [mo47849_f, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [hb']
    ring
  rw [key]
  have hpos : 0 < (x1 - y1) ^ 2 + 3 * (x2 - y2) ^ 2 := by
    rcases hne with h | h
    · have h1 : 0 < (x1 - y1) ^ 2 := by
        have : x1 - y1 ≠ 0 := sub_ne_zero.mpr h
        positivity
      nlinarith [sq_nonneg (x2 - y2)]
    · have h1 : 0 < (x2 - y2) ^ 2 := by
        have : x2 - y2 ≠ 0 := sub_ne_zero.mpr h
        positivity
      nlinarith [sq_nonneg (x1 - y1)]
  have hab' : 0 < a * b * ((x1 - y1) ^ 2 + 3 * (x2 - y2) ^ 2) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hx' ha.le
  have e2 := mul_le_mul_of_nonneg_left hy' hb.le
  nlinarith

theorem mo47849_wstep (k : ℕ) : IsStep 3 mo47849_f (mo47849_w k) (mo47849_w (k + 1)) := by
  have h1 : mo47849_w k = mo47849_cyc (k % 10) := rfl
  have h2 : mo47849_w (k + 1) = mo47849_cyc ((k % 10 + 1) % 10) := by
    unfold mo47849_w
    congr 1
    omega
  rw [h1, h2]
  have hr : k % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize k % 10 = r at hr
  interval_cases r
  · exact mo47849_step0
  · exact mo47849_step1
  · exact mo47849_step2
  · exact mo47849_step3
  · exact mo47849_step4
  · exact mo47849_step5
  · exact mo47849_step6
  · exact mo47849_step7
  · exact mo47849_step8
  · exact mo47849_step9

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  have hm : (0 : ℝ) < ((3 / 2 : ℝ), (1 : ℝ)).1 ∧ ((3 / 2 : ℝ), (1 : ℝ)).1 < ((3 : ℕ) : ℝ) ∧
      (0 : ℝ) < ((3 / 2 : ℝ), (1 : ℝ)).2 ∧ ((3 / 2 : ℝ), (1 : ℝ)).2 < ((3 : ℕ) : ℝ) := by
    norm_num
  have hw0 : (mo47849_w 0).2 - (mo47849_w 0).1 ∈ dirs := by decide
  obtain ⟨i, j, hset, -⟩ := h 3 mo47849_f ((3 / 2 : ℝ), (1 : ℝ)) hm mo47849_max mo47849_diff
    mo47849_fderiv mo47849_convex mo47849_w hw0 mo47849_wstep 0 10 (by norm_num) rfl
  have m1 : ((1 : ℤ), (1 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (mo47849_w k).2} := ⟨9, Nat.zero_le _, rfl⟩
  have m2 : ((2 : ℤ), (1 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (mo47849_w k).2} := ⟨0, Nat.zero_le _, rfl⟩
  have m3 : ((3 : ℤ), (1 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (mo47849_w k).2} := ⟨1, Nat.zero_le _, rfl⟩
  rw [hset] at m1 m2 m3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at m1 m2 m3
  omega
