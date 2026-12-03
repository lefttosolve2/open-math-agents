import OMAStatements.S_mo_47849

namespace OMA.P_mo_47849

open OMA.S_mo_47849

private def fEx (q : ℝ × ℝ) : ℝ :=
  -((q.1 - 3) ^ 2 + (q.2 - 3) ^ 2 + 9 * (q.1 - q.2) ^ 2)

private def mEx : ℝ × ℝ := (3, 3)

private lemma fEx_lt_max (q : ℝ × ℝ) (hq : q ≠ mEx) : fEx q < fEx mEx := by
  have hne : q.1 ≠ 3 ∨ q.2 ≠ 3 := by
    by_contra h; push Not at h
    exact hq (Prod.ext h.1 h.2)
  dsimp [fEx, mEx]
  rcases hne with h1 | h2
  · have : 0 < (q.1 - 3) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
    nlinarith [sq_nonneg (q.2 - 3), sq_nonneg (q.1 - q.2)]
  · have : 0 < (q.2 - 3) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
    nlinarith [sq_nonneg (q.1 - 3), sq_nonneg (q.1 - q.2)]

private lemma fEx_hasFDerivAt (q : ℝ × ℝ) :
    HasFDerivAt fEx
      (let L : (ℝ × ℝ) →L[ℝ] ℝ :=
        (-2 * (q.1 - 3) - 18 * (q.1 - q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * (q.2 - 3) + 18 * (q.1 - q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
       L) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 3) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst).sub_const 3
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - 3) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd).sub_const 3
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 - 3) ^ 2)
      ((2 * (q.1 - 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have := h1.pow 2
    simpa [smul_smul, mul_comm] using this
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - 3) ^ 2)
      ((2 * (q.2 - 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have := h2.pow 2
    simpa [smul_smul, mul_comm] using this
  have hsq3 : HasFDerivAt (fun p : ℝ × ℝ => 9 * (p.1 - p.2) ^ 2)
      ((18 * (q.1 - q.2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h3' := (h3.pow 2).const_mul 9
    have hL3 : (9 : ℝ) • ((2 : ℕ) • (q.1 - q.2) ^ (2 - 1)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (18 * (q.1 - q.2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext v <;> simp <;> ring
    rw [← hL3]
    exact h3'
  have htot := ((hsq1.add hsq2).add hsq3).neg
  have hL : -((2 * (q.1 - 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (q.2 - 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      (18 * (q.1 - q.2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      (-2 * (q.1 - 3) - 18 * (q.1 - q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-2 * (q.2 - 3) + 18 * (q.1 - q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext v <;> simp <;> ring
  have hf : fEx = -(((fun p : ℝ × ℝ => (p.1 - 3) ^ 2) + fun p => (p.2 - 3) ^ 2) +
      fun p => 9 * (p.1 - p.2) ^ 2) := by
    funext p; simp [fEx]
  dsimp only
  rw [hf, ← hL]
  exact htot

private lemma fEx_diff : Differentiable ℝ fEx :=
  fun q => (fEx_hasFDerivAt q).differentiableAt

private lemma fEx_fderiv_ne_zero (q : ℝ × ℝ) (hq : q ≠ mEx) : fderiv ℝ fEx q ≠ 0 := by
  rw [(fEx_hasFDerivAt q).fderiv]
  intro h0
  have hval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (q.1 - 3, q.2 - 3)) h0
  simp at hval
  have hlt := fEx_lt_max q hq
  dsimp [fEx, mEx] at hlt
  linarith

private lemma fEx_strictConvex (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ fEx q} := by
  intro x hx y hy hxy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy
  have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra h; push Not at h
    exact hxy (Prod.ext h.1 h.2)
  have hstrict : c < fEx (a • x + b • y) := by
    have hdiff : fEx (a • x + b • y) =
        a * fEx x + b * fEx y +
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 + 9 * ((x.1 - y.1) - (x.2 - y.2)) ^ 2) := by
      change -((a * x.1 + b * y.1 - 3) ^ 2 + (a * x.2 + b * y.2 - 3) ^ 2 +
          9 * ((a * x.1 + b * y.1) - (a * x.2 + b * y.2)) ^ 2) = _
      dsimp [fEx]
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    have hpos_q : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 + 9 * ((x.1 - y.1) - (x.2 - y.2)) ^ 2 := by
      rcases hne with h1 | h2
      · have : 0 < (x.1 - y.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        nlinarith [sq_nonneg (x.2 - y.2), sq_nonneg ((x.1 - y.1) - (x.2 - y.2))]
      · have : 0 < (x.2 - y.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
        nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg ((x.1 - y.1) - (x.2 - y.2))]
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hlin : c ≤ a * fEx x + b * fEx y := by
      calc c = a * c + b * c := by linear_combination -c * hab
        _ ≤ a * fEx x + b * fEx y :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hb.le)
    nlinarith
  have hopen : IsOpen {q : ℝ × ℝ | c < fEx q} :=
    isOpen_lt continuous_const fEx_diff.continuous
  have hmem : a • x + b • y ∈ {q : ℝ × ℝ | c < fEx q} := hstrict
  exact interior_maximal (s := {q : ℝ × ℝ | c ≤ fEx q}) (t := {q : ℝ × ℝ | c < fEx q})
    (fun q (hq : c < fEx q) => show c ≤ fEx q from le_of_lt hq) hopen hmem

private def cycPt : ℕ → ℤ × ℤ
  | 0 => (3, 2)
  | 1 => (3, 3)
  | 2 => (4, 3)
  | 3 => (4, 4)
  | 4 => (3, 4)
  | 5 => (3, 3)
  | 6 => (2, 3)
  | _ => (2, 2)

private def walkEx (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (cycPt ((k + 7) % 8), cycPt (k % 8))

private lemma walkEx_step_mod (r : ℕ) (hr : r < 8) :
    IsStep 6 fEx (cycPt ((r + 7) % 8), cycPt r) (cycPt r, cycPt ((r + 1) % 8)) := by
  interval_cases r <;>
  · refine ⟨rfl, by decide, by decide, by simp [inBox, cycPt], ?_⟩
    intro d hd hne1 hne2 _
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      solve
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | (left; simp [fEx, toR, cycPt]; norm_num)
      | (right; refine ⟨by simp [fEx, toR, cycPt]; norm_num, by decide⟩)

private lemma walkEx_isStep (k : ℕ) : IsStep 6 fEx (walkEx k) (walkEx (k + 1)) := by
  have h1 : (k + 7) % 8 = (k % 8 + 7) % 8 := by omega
  have h2 : (k + 1 + 7) % 8 = k % 8 := by omega
  have h3 : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
  unfold walkEx
  rw [h1, h2, h3]
  exact walkEx_step_mod (k % 8) (Nat.mod_lt k (by omega))

end OMA.P_mo_47849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro hall
  have hres := hall 6 OMA.P_mo_47849.fEx OMA.P_mo_47849.mEx
    (by simp [OMA.P_mo_47849.mEx]; norm_num)
    OMA.P_mo_47849.fEx_lt_max
    OMA.P_mo_47849.fEx_diff
    OMA.P_mo_47849.fEx_fderiv_ne_zero
    OMA.P_mo_47849.fEx_strictConvex
    OMA.P_mo_47849.walkEx
    (by decide)
    OMA.P_mo_47849.walkEx_isStep
    0 8 (by omega)
    (by simp [OMA.P_mo_47849.walkEx])
  rcases hres with ⟨i, j, hset, _⟩
  have h3 : ((4 : ℤ), (4 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.P_mo_47849.walkEx k).2} :=
    ⟨3, Nat.zero_le 3, rfl⟩
  have h7 : ((2 : ℤ), (2 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.P_mo_47849.walkEx k).2} :=
    ⟨7, Nat.zero_le 7, rfl⟩
  rw [hset] at h3 h7
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h3 h7
  omega
