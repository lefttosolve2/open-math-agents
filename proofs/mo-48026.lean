import OMAStatements.S_mo_48026
import Mathlib

open Real Finset Set OMA.S_mo_48026

private noncomputable def logLike {k : ℕ} (A : ℝ) (b : Fin k → ℝ) (u : ℝ) : ℝ :=
  -A * u + ∑ j, log (1 - exp (-b j * u))

private theorem tail_pos {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    0 < 1 - exp (-b * u) := by
  rw [sub_pos, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hu

private theorem exp_denom {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    0 < exp (b*u) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hu))

private theorem exp_logLike {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) :
    exp (logLike (∑ i, a i) b u) = likelihood a b u⁻¹ := by
  simp only [logLike, likelihood, exp_add, exp_sum, div_inv_eq_mul]
  have haeq : -(∑ i, a i) * u = ∑ i, -a i * u := by rw [← sum_mul, sum_neg_distrib]
  simp only [haeq, exp_sum]
  congr 1
  exact prod_congr rfl fun j _ => exp_log (tail_pos (hb j) hu)

private theorem logLike_deriv {k : ℕ} (A : ℝ) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j)
    {u : ℝ} (hu : 0 < u) : HasDerivAt (logLike A b) (odds b u - A) u := by
  have hend j : HasDerivAt (fun t => log (1 - exp (-b j * t)))
      (b j / (exp (b j*u) - 1)) u := by
    have d := (hasDerivAt_id u).const_mul (-b j)
    simp only [id_eq, mul_one] at d
    have dd := (hasDerivAt_const u (1:ℝ)).sub (d.exp)
    have dl := dd.log (ne_of_gt (tail_pos (hb j) hu))
    convert dl using 1
    · rfl
    change b j / (exp (b j*u) - 1) =
      (0 - exp (-b j * u) * -b j) / (1 - exp (-b j * u))
    rw [neg_mul, exp_neg]
    field_simp [(exp_denom (hb j) hu).ne', (exp_pos (b j*u)).ne']
    ring
  have h := ((hasDerivAt_id u).const_mul (-A)).add
    (HasDerivAt.fun_sum (fun j (_ : j ∈ (univ : Finset (Fin k))) => hend j))
  convert h using 1 <;> first | rfl | (unfold odds; ring)

private theorem odds_strict {k : ℕ} (hk : 0 < k) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) :
    StrictAntiOn (odds b) (Ioi 0) := by
  intro s hs t ht hst
  have hi : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  unfold odds
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  exact div_lt_div_of_pos_left (hb i) (exp_denom (hb i) hs)
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst (hb i))) _)

private theorem odds_root {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A)
    (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ u > 0, odds b u = A := by
  let j : Fin k := ⟨0,hk⟩
  let B := ∑ i, b i
  have hB : 0 < B := sum_pos (fun i _ => hb i) ⟨j, mem_univ j⟩
  let lo := log (1 + b j / (2*A)) / b j
  have hlo : 0 < lo := div_pos (log_pos (by
    have := div_pos (hb j) (show 0 < 2*A by positivity); linarith)) (hb j)
  have hloe : exp (b j * lo) = 1 + b j / (2*A) := by
    have hh : b j * lo = log (1 + b j / (2*A)) := by
      dsimp [lo]; field_simp [(hb j).ne']
    rw [hh, exp_log (by have := hb j; positivity)]
  have hl : A < odds b lo := by
    have hsingle : b j / (exp (b j * lo) - 1) = 2*A := by
      rw [hloe]
      have he : 1 + b j / (2*A) - 1 = b j / (2*A) := by ring
      rw [he]
      field_simp [(hb j).ne', hA.ne']
    have hh := single_le_sum
      (f := fun i => b i / (exp (b i * lo) - 1))
      (fun i (_ : i ∈ (univ : Finset (Fin k))) => (div_pos (hb i) (exp_denom (hb i) hlo)).le)
      (mem_univ j)
    rw [hsingle] at hh
    unfold odds
    linarith
  let term (i : Fin k) := log (1 + 2*B/A) / b i
  have hterm i : 0 < term i := div_pos (log_pos (by
    have := div_pos (show 0 < 2*B by positivity) hA; linarith)) (hb i)
  let hi := lo + 1 + ∑ i, term i
  have hlt : lo < hi := by
    dsimp [hi]
    linarith [sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin k))) => (hterm i).le)]
  have hhi : 0 < hi := hlo.trans hlt
  have hh : odds b hi ≤ A := by
    have hh i : b i / (exp (b i*hi) - 1) ≤ b i / (2*B/A) := by
      have hu : term i ≤ hi := by
        have hs := single_le_sum
          (fun v (_ : v ∈ (univ : Finset (Fin k))) => (hterm v).le) (mem_univ i)
        dsimp [hi]
        linarith
      have he : b i * term i = log (1 + 2*B/A) := by
        dsimp [term]; field_simp [(hb i).ne']
      have hbnd := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (hb i).le)
      rw [he, exp_log (by positivity)] at hbnd
      exact div_le_div_of_nonneg_left (hb i).le (by positivity) (by linarith)
    unfold odds
    refine (sum_le_sum fun i _ => hh i).trans ?_
    rw [← sum_div]
    change B / (2*B/A) ≤ A
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hc : ContinuousOn (odds b) (Icc lo hi) := by
    unfold odds
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact (exp_denom (hb i) (hlo.trans_le hx.1)).ne'
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hlt.le hc ⟨hh, hl.le⟩
  exact ⟨u, hlo.trans_le hu.1, he⟩

private theorem maximizes_root {m k : ℕ} (hk : 0 < k) (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) (he : odds b u = ∑ i, a i) :
    Maximizes (likelihood a b) u⁻¹ := by
  refine ⟨inv_pos.mpr hu, fun s hs => ?_⟩
  let v := s⁻¹
  have hv : 0 < v := inv_pos.mpr hs
  have hS := odds_strict hk b hb
  let f := logLike (∑ i, a i) b
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f (odds b x - ∑ i, a i) x :=
    logLike_deriv _ _ hb hx
  have hf : f v ≤ f u := by
    rcases lt_trichotomy v u with h | h | h
    · have hm : StrictMonoOn f (Icc v u) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · intro x hx; exact (hd (hv.trans_le hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hd (hv.trans hx.1)).deriv, ← he]
          exact sub_pos.mpr (hS (hv.trans hx.1) hu hx.2)
      exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
    · exact le_of_eq (congrArg f h)
    · have hm : StrictAntiOn f (Icc u v) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        · intro x hx; exact (hd (hu.trans_le hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hd (hu.trans hx.1)).deriv, ← he]
          exact sub_neg.mpr (hS hu (hu.trans hx.1) hx.1)
      exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
  have hh := exp_le_exp.mpr hf
  change exp (logLike _ b v) ≤ exp (logLike _ b u) at hh
  rw [exp_logLike a b hb hv, exp_logLike a b hb hu] at hh
  simpa [v] using hh

theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hsum
  have mixed (hm : 0 < m) (hk : 0 < k) : ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
    have hpos : 0 < ∑ i, a i :=
      sum_pos (fun i _ => ha i) ⟨⟨0,hm⟩, mem_univ _⟩
    obtain ⟨u, hu, he⟩ := odds_root hk hpos b hb
    refine ⟨u, ⟨hu, he, maximizes_root hk a b hb hu he⟩, ?_⟩
    intro v hv
    exact (odds_strict hk b hb).injOn hv.1 hu (hv.2.1.trans he.symm)
  refine ⟨⟨?_, ?_⟩, mixed⟩
  · rintro ⟨s, hs, hmax⟩
    have hh : 0 < m := by
      by_contra! hm
      have hk : 0 < k := by omega
      have hm0 : m = 0 := by omega
      subst m
      have hk' : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
      have hl : likelihood a b s < likelihood a b (s/2) := by
        simp only [likelihood, univ_eq_empty, Finset.prod_empty, one_mul]
        apply prod_lt_prod_of_nonempty
        rotate_right
        · exact univ_nonempty
        · intro j _
          simpa only [div_eq_mul_inv] using tail_pos (hb j) (inv_pos.mpr hs)
        · intro j _
          rw [sub_lt_sub_iff_left, exp_lt_exp]
          have he : -b j / (s/2) = 2 * (-b j / s) := by ring
          rw [he]
          linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (hb j)) hs]
      exact hl.not_ge (hmax _ (by positivity))
    have ht : 0 < k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      subst k
      have hm' : Nonempty (Fin m) := ⟨⟨0,hh⟩⟩
      have hl : likelihood a b s < likelihood a b (2*s) := by
        simp only [likelihood, univ_eq_empty, Finset.prod_empty, mul_one]
        apply prod_lt_prod_of_nonempty
        rotate_right
        · exact univ_nonempty
        · intro j _; exact exp_pos _
        · intro j _
          rw [exp_lt_exp]
          have he : -a j / (2*s) = (-a j / s)/2 := by ring
          rw [he]
          linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (ha j)) hs]
      exact hl.not_ge (hmax _ (by positivity))
    exact ⟨hh,ht⟩
  · rintro ⟨hm,hk⟩
    obtain ⟨u, hu, _⟩ := mixed hm hk
    exact ⟨u⁻¹, hu.2.2⟩
