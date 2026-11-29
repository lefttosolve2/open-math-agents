import OMAStatements.S_arxiv_2605_29186

/-!
On a mesh with two interior nodes per axis, take horizontal convection and
two solutions constant across the interior rows. The activation at the left
interior column is 1/4 for the first solution and 1/2 for the second. The
activation at the right interior column is zero for both. The same right
hand side results from the two distinct vectors.
-/

noncomputable section

namespace ADSCNonuniqueness

open OMA.S_arxiv_2605_29186

private def params : Parameters :=
  ⟨1 / 60, 1, 0, 56703529667116078766635239 / 36342927046622486671000000,
    8 / 100, 25 / 100, 2⟩

private def eta : ℝ := 1453717081864899466840 / 40614380985983705748387

private def detector (t : ℝ) : ℝ := t / (t + eta)

private def first : Grid 3 := fun i _ => if i.val = 0 then 1 else 993 / 1000

private def second : Grid 3 := fun i _ =>
  if i.val = 0 then 30009887167 / 31662138100 else 587378525253 / 633242762000

private def source : Grid 3 := fun i _ =>
  if i.val = 0 then 114459189 / 44000000 else -24469029 / 44000000

private theorem first_solves : applied params detector first = source := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [applied, peclet, baseline, activation, score, value, params, detector, eta,
      first, source, max_def, min_def, Real.sqrt_one]

private theorem second_solves : applied params detector second = source := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [applied, peclet, baseline, activation, score, value, params, detector, eta,
      second, source, max_def, min_def, Real.sqrt_one]

private theorem different : first ≠ second := by
  intro h
  have h' := congrFun (congrFun h 0) 0
  norm_num [first, second] at h'

end ADSCNonuniqueness

open ADSCNonuniqueness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) := by
  intro h
  have eta_pos : 0 < eta := by norm_num [eta]
  have hmono : MonotoneOn detector (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    exact (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hx' eta_pos)
      (add_pos_of_nonneg_of_pos hy' eta_pos)).2 (by nlinarith)
  have hlip : ∃ L, LipschitzOnWith L detector (Set.Ici 0) := by
    refine ⟨⟨1 / eta, by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have hxden := add_pos_of_nonneg_of_pos hx' eta_pos
    have hyden := add_pos_of_nonneg_of_pos hy' eta_pos
    have hd : detector x - detector y = eta * (x - y) / ((x + eta) * (y + eta)) := by
      unfold detector
      field_simp
      ring
    rw [Real.dist_eq, Real.dist_eq, hd, abs_div, abs_mul, abs_of_pos eta_pos,
      abs_of_pos (mul_pos hxden hyden)]
    change eta * |x - y| / ((x + eta) * (y + eta)) ≤ 1 / eta * |x - y|
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (mul_pos hxden hyden) eta_pos).2
    have hden : eta * eta ≤ (x + eta) * (y + eta) :=
      mul_le_mul (by linarith) (by linarith) eta_pos.le hxden.le
    calc
      eta * |x - y| * eta = (eta * eta) * |x - y| := by ring
      _ ≤ ((x + eta) * (y + eta)) * |x - y| :=
        mul_le_mul_of_nonneg_right hden (abs_nonneg (x - y))
      _ = 1 * |x - y| * ((x + eta) * (y + eta)) := by ring
  have hrange : ∀ t ≥ 0, detector t ∈ Set.Icc 0 1 := by
    intro t ht
    have hden := add_pos_of_nonneg_of_pos ht eta_pos
    exact ⟨div_nonneg ht hden.le, (div_le_iff₀ hden).2 (by linarith)⟩
  exact different (h 3 (by decide) params (by norm_num [params]) (by norm_num [params])
    (by norm_num [params]) (by norm_num [params]) (by norm_num [params])
    detector hmono hlip (by simp [detector]) hrange source first second first_solves second_solves)
