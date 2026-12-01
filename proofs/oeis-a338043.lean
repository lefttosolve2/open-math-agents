import OMAStatements.S_oeis_a338043
import Mathlib

namespace OMA.R8A338043

open OMA.S_oeis_a338043 Finset Real

/-- Parameter along the left ray of the meeting point. -/
noncomputable def R (α β : ℝ) : ℝ := -2 * Real.sin β / Real.sin (α + β)

/-- The meeting point of the left ray at angle pi - α and the right ray at angle β. -/
noncomputable def P (α β : ℝ) : ℝ × ℝ := (-1 - R α β * Real.cos α, R α β * Real.sin α)

theorem sin_sum_neg {α β : ℝ} (hα : α < π) (hβ : β < π) (h : π < α + β) :
    Real.sin (α + β) < 0 := by
  have h1 : 0 < Real.sin (α + β - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h1
  linarith

theorem meet_iff {α β : ℝ} (hα0 : 0 < α) (hαπ : α < π) (hβ0 : 0 < β) (hβπ : β < π)
    (p : ℝ × ℝ) :
    (0 < p.2 ∧ OnRay (-1) (π - α) p ∧ OnRay 1 β p) ↔ (π < α + β ∧ p = P α β) := by
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  constructor
  · rintro ⟨hp, ⟨r, hr0, h1, h2⟩, ⟨u, hu0, h3, h4⟩⟩
    rw [Real.cos_pi_sub] at h1
    rw [Real.sin_pi_sub] at h2
    have e1 : r * Real.sin α = u * Real.sin β := by rw [← h2, ← h4]
    have e2 : r * Real.cos α + u * Real.cos β = -2 := by linear_combination h1 - h3
    have key : r * Real.sin (α + β) = -2 * Real.sin β := by
      rw [Real.sin_add]
      linear_combination Real.cos β * e1 + Real.sin β * e2
    have hr : 0 < r := by
      by_contra hc
      have h0 : r = 0 := by linarith
      rw [h0, zero_mul] at h2
      linarith
    have hS : Real.sin (α + β) < 0 := by
      by_contra hc
      push_neg at hc
      have : 0 ≤ r * Real.sin (α + β) := mul_nonneg hr0 hc
      linarith
    have hlt : π < α + β := by
      by_contra hc
      push_neg at hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hc
      linarith
    refine ⟨hlt, ?_⟩
    have hSne : Real.sin (α + β) ≠ 0 := ne_of_lt hS
    have hrR : r = R α β := by
      unfold R
      rw [eq_div_iff hSne]
      exact key
    refine Prod.ext ?_ ?_
    · simp only [P]
      rw [← hrR]
      linear_combination h1
    · simp only [P]
      rw [← hrR]
      exact h2
  · rintro ⟨hlt, rfl⟩
    have hS := sin_sum_neg hαπ hβπ hlt
    have hSne : Real.sin (α + β) ≠ 0 := ne_of_lt hS
    have hR : 0 < R α β := by
      unfold R
      exact div_pos_of_neg_of_neg (by linarith) hS
    have hinv : (Real.sin (α + β))⁻¹ * Real.sin (α + β) = 1 := inv_mul_cancel₀ hSne
    have hadd := Real.sin_add α β
    refine ⟨?_, ⟨R α β, hR.le, ?_, ?_⟩,
      ⟨-2 * Real.sin α / Real.sin (α + β), ?_, ?_, ?_⟩⟩
    · simp only [P]
      exact mul_pos hR sα
    · simp only [P]
      rw [Real.cos_pi_sub]
      ring
    · simp only [P]
      rw [Real.sin_pi_sub]
    · exact (div_pos_of_neg_of_neg (by linarith) hS).le
    · simp only [P, R]
      linear_combination 2 * hinv - 2 * (Real.sin (α + β))⁻¹ * hadd
    · simp only [P, R]
      ring

theorem P_inj {α β β' : ℝ} (hα0 : 0 < α) (hαπ : α < π) (hβ0 : 0 < β) (hβπ : β < π)
    (hβ0' : 0 < β') (hβπ' : β' < π) (h : π < α + β) (h' : π < α + β')
    (he : P α β = P α β') : β = β' := by
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hS := sin_sum_neg hαπ hβπ h
  have hS' := sin_sum_neg hαπ hβπ' h'
  have e2 := congrArg Prod.snd he
  simp only [P] at e2
  have hR : R α β = R α β' := mul_right_cancel₀ (ne_of_gt sα) e2
  unfold R at hR
  rw [div_eq_div_iff (ne_of_lt hS) (ne_of_lt hS'), Real.sin_add, Real.sin_add] at hR
  have hz : Real.sin (β - β') = 0 := by
    rw [Real.sin_sub]
    have hm : Real.sin α * (Real.sin β * Real.cos β' - Real.cos β * Real.sin β') = 0 := by
      linear_combination (-1 / 2 : ℝ) * hR
    rcases mul_eq_zero.mp hm with h0 | h0
    · linarith
    · exact h0
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hz
  linarith

theorem idx_bounds {n s : ℕ} (hs : s ∈ indices n) : 1 ≤ s ∧ 2 * s < n := by
  unfold indices at hs
  rw [Finset.mem_Icc] at hs
  omega

theorem angle_pos {n s : ℕ} (hs : s ∈ indices n) : 0 < angle n s := by
  have h := idx_bounds hs
  unfold angle
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have := Real.pi_pos
  positivity

theorem angle_lt_pi {n s : ℕ} (hs : s ∈ indices n) : angle n s < π := by
  have h := idx_bounds hs
  unfold angle
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hn]
  have h2 : (2 * s : ℝ) < n := by exact_mod_cast h.2
  nlinarith [Real.pi_pos]

theorem pi_lt_iff {n s t : ℕ} (hn : 0 < n) :
    π < angle n s + angle n t ↔ n < 2 * (s + t) := by
  unfold angle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← add_div, lt_div_iff₀ hn']
  have e : 2 * π * s + 2 * π * t = π * (2 * (s + t)) := by ring
  rw [e]
  constructor
  · intro h
    have h' : (n : ℝ) < 2 * (s + t) := lt_of_mul_lt_mul_left (by linarith) Real.pi_pos.le
    exact_mod_cast h'
  · intro h
    have h' : (n : ℝ) < 2 * (s + t) := by exact_mod_cast h
    nlinarith [Real.pi_pos]

theorem angle_inj {n t t' : ℕ} (hn : 0 < n) (h : angle n t = angle n t') : t = t' := by
  unfold angle at h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [div_left_inj' hn'] at h
  have hpi : (2 * π) ≠ 0 := by positivity
  have : (t : ℝ) = t' := mul_left_cancel₀ hpi h
  exact_mod_cast this

/-- Number of right rays meeting the left ray `s` (and, by symmetry, of left rays meeting the right ray `s`). -/
def cnt (n s : ℕ) : ℕ := ((indices n).filter (fun t => n < 2 * (s + t))).card

theorem mem_cutsL {n s : ℕ} (hs : s ∈ indices n) (p : ℝ × ℝ) :
    p ∈ geometricCuts n true s ↔ ∃ t ∈ (indices n).filter (fun t => n < 2 * (s + t)),
      P (angle n s) (angle n t) = p := by
  have hn : 0 < n := by have := idx_bounds hs; omega
  simp only [geometricCuts, UpperCrossing, Set.mem_setOf_eq, Finset.mem_filter, if_pos]
  constructor
  · rintro ⟨⟨hp, _, t, ht, hR⟩, hL⟩
    have := (meet_iff (angle_pos hs) (angle_lt_pi hs) (angle_pos ht) (angle_lt_pi ht) p).mp
      ⟨hp, hL, hR⟩
    exact ⟨t, ⟨ht, (pi_lt_iff hn).mp this.1⟩, this.2.symm⟩
  · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
    have := (meet_iff (angle_pos hs) (angle_lt_pi hs) (angle_pos ht) (angle_lt_pi ht) _).mpr
      ⟨(pi_lt_iff hn).mpr hlt, rfl⟩
    exact ⟨⟨this.1, ⟨s, hs, this.2.1⟩, ⟨t, ht, this.2.2⟩⟩, this.2.1⟩

theorem ncard_L {n s : ℕ} (hs : s ∈ indices n) : (geometricCuts n true s).ncard = cnt n s := by
  have hn : 0 < n := by have := idx_bounds hs; omega
  have e : geometricCuts n true s = ↑(((indices n).filter (fun t => n < 2 * (s + t))).image
      (fun t => P (angle n s) (angle n t))) := by
    ext p
    rw [mem_cutsL hs, Finset.coe_image, Set.mem_image]
    simp only [Finset.mem_coe]
  rw [e, Set.ncard_coe_finset, cnt]
  apply Finset.card_image_of_injOn
  intro t ht t' ht' heq
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht ht'
  have h1 := (pi_lt_iff (s := s) hn).mpr ht.2
  have h2 := (pi_lt_iff (s := s) hn).mpr ht'.2
  have := P_inj (angle_pos hs) (angle_lt_pi hs) (angle_pos ht.1) (angle_lt_pi ht.1)
    (angle_pos ht'.1) (angle_lt_pi ht'.1) h1 h2 heq
  exact angle_inj hn this

/-- Reflection in the vertical axis. -/
def refl (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

theorem onRay_refl_L (α : ℝ) (p : ℝ × ℝ) : OnRay (-1) (π - α) (refl p) ↔ OnRay 1 α p := by
  simp only [OnRay, refl, Real.cos_pi_sub, Real.sin_pi_sub]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by linear_combination -h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by linear_combination -h1, h2⟩

theorem onRay_refl_R (α : ℝ) (p : ℝ × ℝ) : OnRay 1 α (refl p) ↔ OnRay (-1) (π - α) p := by
  simp only [OnRay, refl, Real.cos_pi_sub, Real.sin_pi_sub]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by linear_combination -h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by linear_combination -h1, h2⟩

theorem upper_refl (n : ℕ) (p : ℝ × ℝ) : UpperCrossing n (refl p) ↔ UpperCrossing n p := by
  unfold UpperCrossing
  simp only [onRay_refl_L, onRay_refl_R]
  simp only [refl]
  tauto

theorem ncard_R {n s : ℕ} (hs : s ∈ indices n) : (geometricCuts n false s).ncard = cnt n s := by
  have e : geometricCuts n false s = refl ⁻¹' geometricCuts n true s := by
    ext p
    simp only [geometricCuts, Set.mem_setOf_eq, Set.mem_preimage, Bool.false_eq_true,
      if_false, if_true, upper_refl, onRay_refl_L]
  have hinj : Function.Injective refl := by
    intro p q h
    simp only [refl, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  have hsurj : geometricCuts n true s ⊆ Set.range refl := by
    intro p _
    exact ⟨refl p, by simp [refl]⟩
  rw [e, Set.ncard_preimage_of_injective_subset_range hinj hsurj, ncard_L hs]

theorem graphE_eq (n : ℕ) (hn : 0 < n) :
    graphE n = 2 + (if n % 2 = 0 then 1 else 0) +
      2 * ∑ s ∈ indices n, ((cnt n s + 1) + (cnt n s + 1)) := by
  unfold graphE
  rw [if_neg (by omega)]
  congr 2
  apply Finset.sum_congr rfl
  intro s hs
  rw [ncard_L hs, ncard_R hs]

theorem sum_odd (m : ℕ) : ∑ s ∈ Icc 1 m, ((s + 1) + (s + 1)) = m * (m + 1) + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

theorem sum_even (m : ℕ) : ∑ s ∈ Icc 1 m, ((s - 1 + 1) + (s - 1 + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rw [show m + 1 - 1 + 1 = m + 1 by omega]
    ring

theorem closed_odd (m : ℕ) : graphE (2 * m + 1) = 2 + 2 * (m * (m + 1) + 2 * m) := by
  rw [graphE_eq _ (by omega)]
  have hi : indices (2 * m + 1) = Icc 1 m := by
    unfold indices
    rw [show (2 * m + 1 - 1) / 2 = m by omega]
  have hc : ∀ s ∈ Icc 1 m, cnt (2 * m + 1) s = s := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    unfold cnt
    rw [hi]
    have : (Icc 1 m).filter (fun t => 2 * m + 1 < 2 * (s + t)) = Icc (m + 1 - s) m := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [this, Nat.card_Icc]
    omega
  rw [if_neg (by omega), hi, Finset.sum_congr rfl (fun s hs => by rw [hc s hs]), sum_odd]

theorem closed_even (m : ℕ) : graphE (2 * m + 2) = 3 + 2 * (m * (m + 1)) := by
  rw [graphE_eq _ (by omega)]
  have hi : indices (2 * m + 2) = Icc 1 m := by
    unfold indices
    rw [show (2 * m + 2 - 1) / 2 = m by omega]
  have hc : ∀ s ∈ Icc 1 m, cnt (2 * m + 2) s = s - 1 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    unfold cnt
    rw [hi]
    have : (Icc 1 m).filter (fun t => 2 * m + 2 < 2 * (s + t)) = Icc (m + 2 - s) m := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [this, Nat.card_Icc]
    omega
  rw [if_pos (by omega), hi, Finset.sum_congr rfl (fun s hs => by rw [hc s hs]), sum_even]

theorem part1 (n : ℕ) (hn : 0 < n) :
    2 * (graphE n : ℤ) = if n % 2 = 1 then (n : ℤ) ^ 2 + 4 * n - 1 else (n : ℤ) ^ 2 - 2 * n + 6 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, closed_even, if_neg (by omega)]
    push_cast
    ring
  · rw [closed_odd, if_pos (by omega)]
    push_cast
    ring

theorem part2 (n : ℕ) (hn : 5 < n) :
    (graphE n : ℤ) = graphE (n - 1) + 2 * (graphE (n - 2) : ℤ) - 2 * (graphE (n - 3) : ℤ) -
      graphE (n - 4) + graphE (n - 5) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 6 ∨ n = 2 * j + 7 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨m - 3, Or.inl (by omega)⟩
    · exact ⟨m - 3, Or.inr (by omega)⟩
  · rw [show 2 * j + 6 = 2 * (j + 2) + 2 by ring, show 2 * (j + 2) + 2 - 1 = 2 * (j + 2) + 1 by omega,
      show 2 * (j + 2) + 2 - 2 = 2 * (j + 1) + 2 by omega,
      show 2 * (j + 2) + 2 - 3 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 2) + 2 - 4 = 2 * j + 2 by omega,
      show 2 * (j + 2) + 2 - 5 = 2 * j + 1 by omega]
    rw [closed_even, closed_odd, closed_even, closed_odd, closed_even, closed_odd]
    push_cast
    ring
  · rw [show 2 * j + 7 = 2 * (j + 3) + 1 by ring, show 2 * (j + 3) + 1 - 1 = 2 * (j + 2) + 2 by omega,
      show 2 * (j + 3) + 1 - 2 = 2 * (j + 2) + 1 by omega,
      show 2 * (j + 3) + 1 - 3 = 2 * (j + 1) + 2 by omega,
      show 2 * (j + 3) + 1 - 4 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 3) + 1 - 5 = 2 * j + 2 by omega]
    rw [closed_odd, closed_even, closed_odd, closed_even, closed_odd, closed_even]
    push_cast
    ring

open PowerSeries in
theorem part3 : series graphE * commonDen = X * (2 + X + 3 * X ^ 2 - 5 * X ^ 3 + 3 * X ^ 4) := by
  have eL : series graphE * commonDen = series graphE - X ^ 1 * series graphE -
      X ^ 2 * series graphE - X ^ 2 * series graphE + X ^ 3 * series graphE +
      X ^ 3 * series graphE + X ^ 4 * series graphE - X ^ 5 * series graphE := by
    unfold commonDen
    ring
  have eR : (X * (2 + X + 3 * X ^ 2 - 5 * X ^ 3 + 3 * X ^ 4) : S) =
      X ^ 1 + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 3 + X ^ 3 - X ^ 4 - X ^ 4 - X ^ 4 - X ^ 4 - X ^ 4 +
      X ^ 5 + X ^ 5 + X ^ 5 := by
    ring
  rw [eL, eR]
  have g0 : graphE 0 = 0 := by unfold graphE; simp
  have g1 : graphE 1 = 2 := by simpa using closed_odd 0
  have g2 : graphE 2 = 3 := by simpa using closed_even 0
  have g3 : graphE 3 = 10 := by simpa using closed_odd 1
  have g4 : graphE 4 = 7 := by simpa using closed_even 1
  have g5 : graphE 5 = 22 := by simpa using closed_odd 2
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, series,
    PowerSeries.coeff_mk]
  by_cases hn : n ≤ 5
  · interval_cases n <;> simp [g0, g1, g2, g3, g4, g5]
  · push_neg at hn
    have hr := part2 n hn
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, ↓reduceIte]
    linarith

end OMA.R8A338043

open OMA.S_oeis_a338043 OMA.R8A338043 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338043.main := by
  exact ⟨fun n hn => part1 n hn, fun n hn => part2 n hn, part3⟩
