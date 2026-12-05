import OMAStatements.S_mo_281057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  intro Z _ hcat0 p q a b ha hb hab
  dsimp only
  have hp : (0 : ℝ) < p.2 := p.2.2
  have hq : (0 : ℝ) < q.2 := q.2.2
  have hKge1 : 1 ≤ OMA.S_mo_281057.K p q := by
    dsimp only [OMA.S_mo_281057.K]
    rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ)), sq_nonneg (dist p.1 q.1)]
  have hn2_pos : 0 < a ^ 2 + 2 * a * b * OMA.S_mo_281057.K p q + b ^ 2 := by
    have h1 : 0 < (a + b) ^ 2 := sq_pos_of_pos hab
    have h2 : 0 ≤ 2 * a * b * (OMA.S_mo_281057.K p q - 1) := by
      have : 0 ≤ OMA.S_mo_281057.K p q - 1 := sub_nonneg.mpr hKge1
      positivity
    linarith
  set n : ℝ := Real.sqrt (a ^ 2 + 2 * a * b * OMA.S_mo_281057.K p q + b ^ 2)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hn2_pos
  have hn_sq : n ^ 2 = a ^ 2 + 2 * a * b * OMA.S_mo_281057.K p q + b ^ 2 :=
    Real.sq_sqrt (le_of_lt hn2_pos)
  set D : ℝ := a * (q.2 : ℝ) + b * (p.2 : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · nlinarith
  set t : ℝ := b * (p.2 : ℝ) / D
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t, D]
    rw [div_le_one hD_pos]
    nlinarith
  obtain ⟨zm, hmx, hmy, hmcat⟩ := hcat0 p.1 q.1 t ht0 ht1
  set hm : ℝ := n * (p.2 : ℝ) * (q.2 : ℝ) / D
  have hm_pos : 0 < hm := by positivity
  have hhm_sq : hm ^ 2 =
      (1 - t) * (p.2 : ℝ) ^ 2 + t * (q.2 : ℝ) ^ 2 + t * (1 - t) * dist p.1 q.1 ^ 2 := by
    have h1 : hm ^ 2 = n ^ 2 * (p.2 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 / D ^ 2 := by
      dsimp only [hm]
      ring
    rw [h1, hn_sq]
    dsimp only [OMA.S_mo_281057.K, t, D]
    have hp0 : (p.2 : ℝ) ≠ 0 := ne_of_gt hp
    have hq0 : (q.2 : ℝ) ≠ 0 := ne_of_gt hq
    have hD0 : a * (q.2 : ℝ) + b * (p.2 : ℝ) ≠ 0 := ne_of_gt hD_pos
    field_simp
    ring
  let m : OMA.S_mo_281057.Cone Z := (zm, ⟨hm, hm_pos⟩)
  refine ⟨m, ?_, ?_, ?_⟩
  · change (dist p.1 zm ^ 2 + (p.2 : ℝ) ^ 2 + hm ^ 2) / (2 * (p.2 : ℝ) * hm) =
      (a + b * OMA.S_mo_281057.K p q) / n
    rw [hmx, hhm_sq]
    dsimp only [OMA.S_mo_281057.K, hm, t, D]
    have hp0 : (p.2 : ℝ) ≠ 0 := ne_of_gt hp
    have hq0 : (q.2 : ℝ) ≠ 0 := ne_of_gt hq
    have hn0 : n ≠ 0 := ne_of_gt hn_pos
    have hD0 : a * (q.2 : ℝ) + b * (p.2 : ℝ) ≠ 0 := ne_of_gt hD_pos
    field_simp
    ring
  · change (dist q.1 zm ^ 2 + (q.2 : ℝ) ^ 2 + hm ^ 2) / (2 * (q.2 : ℝ) * hm) =
      (a * OMA.S_mo_281057.K p q + b) / n
    rw [hmy, hhm_sq]
    dsimp only [OMA.S_mo_281057.K, hm, t, D]
    have hp0 : (p.2 : ℝ) ≠ 0 := ne_of_gt hp
    have hq0 : (q.2 : ℝ) ≠ 0 := ne_of_gt hq
    have hn0 : n ≠ 0 := ne_of_gt hn_pos
    have hD0 : a * (q.2 : ℝ) + b * (p.2 : ℝ) ≠ 0 := ne_of_gt hD_pos
    field_simp
    ring
  · intro r
    have hr : (0 : ℝ) < r.2 := r.2.2
    have hnum : dist r.1 zm ^ 2 + (r.2 : ℝ) ^ 2 + hm ^ 2 ≤
        (1 - t) * (dist r.1 p.1 ^ 2 + (r.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) +
        t * (dist r.1 q.1 ^ 2 + (r.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
      have hcr := hmcat r.1
      rw [hhm_sq]
      linarith
    have hdiv : OMA.S_mo_281057.K r m ≤
        ((1 - t) * (dist r.1 p.1 ^ 2 + (r.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) +
        t * (dist r.1 q.1 ^ 2 + (r.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) / (2 * (r.2 : ℝ) * hm) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hrhs : ((1 - t) * (dist r.1 p.1 ^ 2 + (r.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) +
        t * (dist r.1 q.1 ^ 2 + (r.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) / (2 * (r.2 : ℝ) * hm) =
        (a * OMA.S_mo_281057.K r p + b * OMA.S_mo_281057.K r q) / n := by
      dsimp only [OMA.S_mo_281057.K, hm, t, D]
      have hp0 : (p.2 : ℝ) ≠ 0 := ne_of_gt hp
      have hq0 : (q.2 : ℝ) ≠ 0 := ne_of_gt hq
      have hr0 : (r.2 : ℝ) ≠ 0 := ne_of_gt hr
      have hn0 : n ≠ 0 := ne_of_gt hn_pos
      have hD0 : a * (q.2 : ℝ) + b * (p.2 : ℝ) ≠ 0 := ne_of_gt hD_pos
      field_simp
      ring
    rwa [hrhs] at hdiv
