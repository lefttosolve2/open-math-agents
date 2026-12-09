import OMAStatements.S_mo_148562

open scoped BigOperators
open Finset Real Set

namespace OMA.Mo148562

private def freq (n₀ d : ℕ) : ℕ := if d = 0 then n₀ else d

private noncomputable def radial (n₀ N : ℕ) (c : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ d ∈ range (N + 1), c d * r ^ d * sin ((freq n₀ d : ℝ) * θ)

private noncomputable def scaled (n₀ N : ℕ) (c : ℕ → ℝ) (t θ : ℝ) : ℝ :=
  ∑ d ∈ range (N + 1), c d * t ^ (N - d) * sin ((freq n₀ d : ℝ) * θ)

private theorem scaled_cont (n₀ N : ℕ) (c : ℕ → ℝ) :
    Continuous (fun x : ℝ × ℝ => scaled n₀ N c x.1 x.2) := by
  unfold scaled
  fun_prop

private theorem scaled_zero (n₀ N : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    scaled n₀ N c 0 θ = c N * sin ((freq n₀ N : ℝ) * θ) := by
  rw [scaled, sum_range_succ]
  have hz : (∑ d ∈ range N, c d * (0 : ℝ) ^ (N - d) * sin ((freq n₀ d : ℝ) * θ)) = 0 := by
    apply sum_eq_zero
    intro d hd
    have hne : N - d ≠ 0 := by
      have := mem_range.mp hd
      omega
    simp [zero_pow hne]
  simp [hz]

private theorem scaled_at {n₀ N : ℕ} {c : ℕ → ℝ} {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    scaled n₀ N c t θ = t ^ N * radial n₀ N c t⁻¹ θ := by
  rw [scaled, radial, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdegree := mem_range.mp hd
  have hpow : t ^ (N - d) = t ^ N * (t⁻¹) ^ d := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ ht), ← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

private noncomputable def coeff {l : ℕ} (n : Fin (l + 1) → ℕ) (a : Fin (l + 1) → ℝ)
    (d : ℕ) : ℝ :=
  if d = 0 then 1 else ∑ j, if n j = d then a j else 0

private theorem coeff_nonneg {l : ℕ} (n : Fin (l + 1) → ℕ) (a : Fin (l + 1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (d : ℕ) : 0 ≤ coeff n a d := by
  unfold coeff
  split
  · norm_num
  · exact sum_nonneg fun j _ => by split <;> simp [ha]

private theorem coeff_pos_of_term {l : ℕ} (n : Fin (l + 1) → ℕ) (a : Fin (l + 1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (j : Fin (l + 1)) (hd : n j ≠ 0) (hj : 0 < a j) :
    0 < coeff n a (n j) := by
  rw [coeff, if_neg hd]
  apply hj.trans_le
  have hle := single_le_sum (f := fun i => if n i = n j then a i else 0)
    (fun i _ => by split <;> simp [ha]) (mem_univ j)
  rwa [if_pos rfl] at hle

private theorem radial_eq_trig {l n₀ N : ℕ} (n : Fin (l + 1) → ℕ)
    (a : Fin (l + 1) → ℝ) (hn : ∀ j, 0 < n j) (hN : ∀ j, n j ≤ N) (r θ : ℝ) :
    radial n₀ N (coeff n a) r θ = OMA.S_mo_148562.trig n₀ n a r θ := by
  let w (d : ℕ) := r ^ d * sin ((freq n₀ d : ℝ) * θ)
  have h (d : ℕ) : coeff n a d * w d =
      (if d = 0 then sin ((n₀ : ℝ) * θ) else 0) +
        ∑ j, if n j = d then a j * w d else 0 := by
    by_cases hd : d = 0
    · subst d
      simp [coeff, w, freq, (hn _).ne']
    · simp only [coeff, hd, if_false, zero_add, sum_mul, ite_mul, zero_mul]
  calc
    radial n₀ N (coeff n a) r θ = ∑ d ∈ range (N+1), coeff n a d * w d := by
      apply sum_congr rfl
      intro d _
      simp only [w, mul_assoc]
    _ = _ := by
      simp_rw [h, sum_add_distrib]
      rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.zero_lt_succ N)), sum_comm]
      unfold OMA.S_mo_148562.trig
      congr 1
      apply sum_congr rfl
      intro j _
      rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hN j)))]
      simp [w, freq, (hn j).ne', mul_assoc]

private theorem radius_of_open {X : Type*} [MetricSpace X] {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) : ∃ ε > 0, Metric.ball x ε ⊆ s :=
  Metric.mem_nhds_iff.mp (hs.mem_nhds hx)

private theorem radial_opposite {n₀ N : ℕ} (hn₀ : 0 < n₀) (hN : n₀ < N)
    (c d : ℕ → ℝ) (hc : c 0 = 1) (hd : d 0 = 1) (hlead : 0 < c N + d N)
    (hne : ∃ r > 0, ∃ θ, radial n₀ N c r θ ≠ radial n₀ N d r θ) :
    ∃ r > 0, ∃ θ, radial n₀ N c r θ * radial n₀ N d r θ < 0 := by
  classical
  let h (i : ℕ) := c N * d i - d N * c i
  have htN : h N = 0 := by dsimp [h]; ring
  let s := (range N).filter fun i => h i ≠ 0
  have hs : s.Nonempty := by
    by_contra hx
    have hz (i : ℕ) (hi : i < N) : h i = 0 := by
      by_contra hni
      exact hx ⟨i, by simp [s, hi, hni]⟩
    have heq : c N = d N := by
      have hm := hz 0 (hn₀.trans hN)
      simpa [h, hc, hd, sub_eq_zero] using hm
    have hpos : 0 < c N := by linarith
    obtain ⟨r, _, θ, hdiff⟩ := hne
    apply hdiff
    unfold radial
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hiZero : h i = 0 := by
      by_cases e : i = N
      · simpa [e] using htN
      · exact hz i (by omega)
    have he : c N * d i = c N * c i := by
      simpa [h, ← heq, sub_eq_zero] using hiZero
    rw [mul_left_cancel₀ hpos.ne' he]
  let k := s.max' hs
  have hk : k < N ∧ h k ≠ 0 := by simpa [s, k] using s.max'_mem hs
  have hzero (i : ℕ) (hik : k < i) (hiN : i ≤ N) : h i = 0 := by
    by_cases e : i = N
    · simpa [e] using htN
    by_contra hni
    have hm : i ∈ s := by simp [s, show i < N by omega, hni]
    exact (not_le_of_gt hik) (s.le_max' i hm)
  have hcomb (r θ : ℝ) :
      radial n₀ k h r θ = c N * radial n₀ N d r θ - d N * radial n₀ N c r θ := by
    unfold radial
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range (N + 1), h i * r ^ i * sin ((freq n₀ i : ℝ) * θ) := by
        apply sum_subset (range_mono (Nat.succ_le_succ hk.1.le))
        intro i hi hik
        rw [hzero i (by simpa using hik) (Nat.le_of_lt_succ (mem_range.mp hi)), zero_mul, zero_mul]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        dsimp [h]
        ring
  let θ₀ := π / (N : ℝ)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hn₀.trans hN
  have hθpos : 0 < θ₀ := div_pos pi_pos hNpos
  have hθN : (N : ℝ) * θ₀ = π := by
    dsimp [θ₀]
    rw [mul_comm, div_mul_cancel₀ _ hNpos.ne']
  have hfreq : 0 < freq n₀ k ∧ freq n₀ k < N := by
    unfold freq
    split <;> omega
  have hsin : 0 < sin ((freq n₀ k : ℝ) * θ₀) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by exact_mod_cast hfreq.1) hθpos
    · rw [← hθN]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hfreq.2) hθpos
  let H (p : ℝ × ℝ) := scaled n₀ k h p.1 p.2
  have hH : Continuous H := scaled_cont _ _ _
  have hH0 : H (0, θ₀) ≠ 0 := by
    change scaled n₀ k h 0 θ₀ ≠ 0
    rw [scaled_zero]
    exact mul_ne_zero hk.2 hsin.ne'
  obtain ⟨ε, hε, hball⟩ :=
    radius_of_open (isOpen_ne_fun hH continuous_const) hH0
  let F (p : ℝ × ℝ) := scaled n₀ N c p.1 p.2 + scaled n₀ N d p.1 p.2
  have hF : Continuous F := (scaled_cont _ _ _).add (scaled_cont _ _ _)
  have hF0 (θ : ℝ) : F (0, θ) = (c N + d N) * sin ((N : ℝ) * θ) := by
    change (scaled n₀ N c 0 θ + scaled n₀ N d 0 θ) = _
    rw [scaled_zero, scaled_zero, freq, if_neg (Nat.ne_of_gt (hn₀.trans hN)), add_mul]
  let δ := min (ε / 2) (θ₀ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδθ : δ ≤ θ₀ / 2 := min_le_right _ _
  let L := θ₀ - δ
  let U := θ₀ + δ
  have hLπ : (N : ℝ) * L < π := by
    rw [← hθN]
    exact mul_lt_mul_of_pos_left (by dsimp [L]; linarith) hNpos
  have hUπ : π < (N : ℝ) * U := by
    rw [← hθN]
    exact mul_lt_mul_of_pos_left (by dsimp [U]; linarith) hNpos
  have hU2π : (N : ℝ) * U < π + π := by
    rw [← hθN, ← mul_add]
    exact mul_lt_mul_of_pos_left (by dsimp [U]; linarith) hNpos
  have hL : 0 < F (0, L) := by
    rw [hF0]
    exact mul_pos hlead (sin_pos_of_pos_of_lt_pi
      (mul_pos hNpos (by dsimp [L]; linarith)) hLπ)
  have hU : F (0, U) < 0 := by
    rw [hF0]
    apply mul_neg_of_pos_of_neg hlead
    have he := sin_pos_of_pos_of_lt_pi (x := (N : ℝ) * U - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at he
    linarith
  have hLcont : Continuous (fun t : ℝ => F (t, L)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hUcont : Continuous (fun t : ℝ => F (t, U)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨εL, hεL, hballL⟩ := radius_of_open (isOpen_lt continuous_const hLcont) hL
  obtain ⟨εU, hεU, hballU⟩ := radius_of_open (isOpen_lt hUcont continuous_const) hU
  let t := min (ε / 2) (min (εL / 2) (εU / 2))
  have ht : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have htε : t ≤ ε / 2 := min_le_left _ _
  have htL : t ≤ εL / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htU : t ≤ εU / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have dist_t : dist t 0 = t := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]
  have hLt : 0 < F (t, L) := hballL (by rw [Metric.mem_ball, dist_t]; linarith)
  have hUt : F (t, U) < 0 := hballU (by rw [Metric.mem_ball, dist_t]; linarith)
  have hFt : Continuous (fun θ : ℝ => F (t, θ)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hLU : L ≤ U := by dsimp [L, U]; linarith
  obtain ⟨θ, hθ, hsum⟩ := intermediate_value_Icc' hLU hFt.continuousOn
    (show (0 : ℝ) ∈ Icc (F (t, U)) (F (t, L)) from ⟨hUt.le, hLt.le⟩)
  have hdθ : dist θ θ₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    have hlo := hθ.1
    have hhi := hθ.2
    dsimp [L] at hlo
    dsimp [U] at hhi
    constructor <;> linarith
  have hHnt : H (t, θ) ≠ 0 := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_t]
    exact ⟨by linarith, hdθ⟩)
  have hrawsum : radial n₀ N c t⁻¹ θ + radial n₀ N d t⁻¹ θ = 0 := by
    change scaled n₀ N c t θ + scaled n₀ N d t θ = 0 at hsum
    rw [scaled_at ht.ne', scaled_at ht.ne', ← mul_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ ht.ne')
  have hrawcomb : c N * radial n₀ N d t⁻¹ θ - d N * radial n₀ N c t⁻¹ θ ≠ 0 := by
    change scaled n₀ k h t θ ≠ 0 at hHnt
    rw [scaled_at ht.ne', hcomb, mul_ne_zero_iff] at hHnt
    exact hHnt.2
  have hpc : radial n₀ N c t⁻¹ θ ≠ 0 := by
    intro hp
    have hq : radial n₀ N d t⁻¹ θ = 0 := by simpa [hp] using hrawsum
    simp [hp, hq] at hrawcomb
  refine ⟨t⁻¹, inv_pos.mpr ht, θ, ?_⟩
  rw [show radial n₀ N d t⁻¹ θ = -radial n₀ N c t⁻¹ θ by linarith]
  nlinarith [sq_pos_of_ne_zero hpc]

end OMA.Mo148562

open OMA.Mo148562 in
theorem OMA.solution : type_of% @OMA.S_mo_148562.main := by
  intro l n₀ n m a b hn₀ hn hm hns hms ha hb haLast hbLast hne
  let N := max (n (Fin.last l)) (m (Fin.last l))
  have hN : n₀ < N := (hns (Fin.last l)).trans_le (le_max_left _ _)
  have hnN (j : Fin (l+1)) : n j ≤ N := (hn.monotone (Fin.le_last j)).trans (le_max_left _ _)
  have hmN (j : Fin (l+1)) : m j ≤ N := (hm.monotone (Fin.le_last j)).trans (le_max_right _ _)
  have hn₀pos := Nat.zero_lt_one.trans_le hn₀
  have hlead : 0 < coeff n a N + coeff m b N := by
    rcases le_total (m (Fin.last l)) (n (Fin.last l)) with h | h
    · have e : N = n (Fin.last l) := max_eq_left h
      exact add_pos_of_pos_of_nonneg
        (by rw [e]; exact coeff_pos_of_term n a ha (Fin.last l) (hn₀pos.trans (hns _)).ne' haLast)
        (coeff_nonneg m b hb N)
    · have e : N = m (Fin.last l) := max_eq_right h
      exact add_pos_of_nonneg_of_pos (coeff_nonneg n a ha N)
        (by rw [e]; exact coeff_pos_of_term m b hb (Fin.last l) (hn₀pos.trans (hms _)).ne' hbLast)
  have hc : coeff n a 0 = 1 := by simp [coeff]
  have hd : coeff m b 0 = 1 := by simp [coeff]
  have eqn := radial_eq_trig (n₀ := n₀) n a (fun j => hn₀pos.trans (hns j)) hnN
  have eqm := radial_eq_trig (n₀ := n₀) m b (fun j => hn₀pos.trans (hms j)) hmN
  obtain ⟨r, hr, θ, hθ⟩ := radial_opposite hn₀ hN (coeff n a) (coeff m b) hc hd hlead
    (by simpa only [eqn, eqm] using hne)
  exact ⟨r, hr, θ, by simpa only [eqn, eqm] using hθ⟩
