import OMAStatements.S_mo_159897
import Mathlib

open Filter Topology

theorem OMA.ent_le_159897 (t : ℝ) (ht : 0 ≤ t) :
    -(t * Real.log t) ≤ t * Real.log 2 + 1 / 2 - t := by
  rcases ht.eq_or_lt with h | h
  · subst h; norm_num
  · have hy : 0 < 1 / (2 * t) := by positivity
    have hl := Real.log_le_sub_one_of_pos hy
    have he : Real.log (1 / (2 * t)) = -(Real.log 2 + Real.log t) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h.ne']
    rw [he] at hl
    have hm := mul_le_mul_of_nonneg_left hl h.le
    have : t * (1 / (2 * t) - 1) = 1 / 2 - t := by field_simp
    linarith

theorem OMA.ent_lt_159897 (t : ℝ) (ht : 0 ≤ t) (h2 : t ≠ 1 / 2) :
    -(t * Real.log t) < t * Real.log 2 + 1 / 2 - t := by
  rcases ht.eq_or_lt with h | h
  · subst h; norm_num
  · have hy : 0 < 1 / (2 * t) := by positivity
    have hne : 1 / (2 * t) ≠ 1 := by
      intro e
      apply h2
      field_simp at e
      linarith
    have hl := Real.log_lt_sub_one_of_pos hy hne
    have he : Real.log (1 / (2 * t)) = -(Real.log 2 + Real.log t) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h.ne']
    rw [he] at hl
    have hm := mul_lt_mul_of_pos_left hl h
    have : t * (1 / (2 * t) - 1) = 1 / 2 - t := by field_simp
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_159897.main := by
  intro H
  let E : Set (Fin 2 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  let c : ℕ → Fin 2 → ℝ := fun k i =>
    if i = 0 then Real.log (1 / 2) + 1 / ((k : ℝ) + 1) else Real.log (1 / 2)
  have hE1 : IsClosed E := by
    have : E = (⋂ i, {x : Fin 2 → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x; simp [E]
    rw [this]
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  have hE2 : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 i
      have := hy.1 i
      positivity
    · show ∑ i, (a • x + b • y) i = 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
      have h2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
      linear_combination a * h1 + b * h2 + hab
  have hpE : p ∈ E := by
    refine ⟨fun i => by norm_num [p], ?_⟩
    simp [p, Fin.sum_univ_two]
  have hent : ∀ x ∈ E, x ≠ p → OMA.S_mo_159897.entropy x < OMA.S_mo_159897.entropy p := by
    intro x hx hxp
    have hs : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hp2 : OMA.S_mo_159897.entropy p = Real.log 2 := by
      simp only [OMA.S_mo_159897.entropy, Fin.sum_univ_two, p]
      rw [one_div, Real.log_inv]
      ring
    rw [hp2]
    simp only [OMA.S_mo_159897.entropy, Fin.sum_univ_two]
    have hnot : x 0 ≠ 1 / 2 ∨ x 1 ≠ 1 / 2 := by
      by_contra hcon
      push_neg at hcon
      apply hxp
      funext i
      fin_cases i
      · exact hcon.1
      · exact hcon.2
    rcases hnot with h0 | h1
    · have a := OMA.ent_lt_159897 (x 0) (hx.1 0) h0
      have b := OMA.ent_le_159897 (x 1) (hx.1 1)
      have : Real.log 2 = (x 0 + x 1) * Real.log 2 := by rw [hs, one_mul]
      nlinarith
    · have a := OMA.ent_le_159897 (x 0) (hx.1 0)
      have b := OMA.ent_lt_159897 (x 1) (hx.1 1) h1
      have : Real.log 2 = (x 0 + x 1) * Real.log 2 := by rw [hs, one_mul]
      nlinarith
  have hc : ∀ i, Tendsto (fun k => c k i) atTop (𝓝 (Real.log (p i))) := by
    intro i
    fin_cases i
    · simp only [c, p, if_true]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (Real.log (1 / 2))
      simpa using this
    · simp only [c, p]
      simp
  obtain ⟨q, hq, hlim⟩ := H 2 E p c hE1 hE2 (fun x hx => hx) hpE (fun i => by norm_num [p])
    hent hc
  have hq0 : ∀ k, q k 0 = 0 := by
    intro k
    obtain ⟨hqE, hmax⟩ := hq k
    let x0 : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    have hx0 : x0 ∈ E := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [x0]; split_ifs <;> norm_num
      · simp [x0, Fin.sum_univ_two]
    have h := hmax x0 hx0
    have hs : q k 0 + q k 1 = 1 := by simpa [Fin.sum_univ_two] using hqE.2
    have e1 : OMA.S_mo_159897.score x0 (c k) = -Real.log (1 / 2) := by
      simp [OMA.S_mo_159897.score, Fin.sum_univ_two, x0, c]
    have e2 : OMA.S_mo_159897.score (q k) (c k) =
        -(q k 0 * (Real.log (1 / 2) + 1 / ((k : ℝ) + 1)) + q k 1 * Real.log (1 / 2)) := by
      simp [OMA.S_mo_159897.score, Fin.sum_univ_two, c]
    rw [e1, e2] at h
    have hsL : q k 0 * Real.log (1 / 2) + q k 1 * Real.log (1 / 2) = Real.log (1 / 2) := by
      rw [← add_mul, hs, one_mul]
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnn := hqE.1 0
    have h' : q k 0 * (1 / ((k : ℝ) + 1)) ≤ 0 := by linarith
    have : q k 0 ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have := mul_pos hcon hk
      linarith
    linarith
  have hl0 : Tendsto (fun k => q k 0) atTop (𝓝 (p 0)) := tendsto_pi_nhds.1 hlim 0
  have hl0' : Tendsto (fun k => q k 0) atTop (𝓝 0) := by
    simp only [hq0]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique hl0 hl0'
  norm_num [p] at this
