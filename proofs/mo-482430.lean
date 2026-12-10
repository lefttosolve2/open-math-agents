import OMAStatements.S_mo_482430
import Mathlib

namespace W227Erd

open Real

theorem fact_ub (r : ℕ) (hr : 1 ≤ r) :
    ((r.factorial : ℕ) : ℝ) ≤ exp 1 * r * ((r : ℝ) / exp 1) ^ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hpos : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h
  have hs : √(2 * ((m + 1 : ℕ) : ℝ)) = √2 * √((m + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  calc (((m + 1).factorial : ℕ) : ℝ) ≤ exp 1 / √2 * (√2 * √((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by rw [← hs]; exact h
    _ = exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
        field_simp
    _ ≤ exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
        gcongr

theorem fact_add_le (r j : ℕ) : (r + j).factorial ≤ r.factorial * (r + j) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc (r + j + 1) * (r + j).factorial ≤ (r + j + 1) * (r.factorial * (r + j) ^ j) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (r + j + 1) * (r.factorial * (r + j + 1) ^ j) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j))
      _ = r.factorial * ((r + j + 1) ^ j * (r + j + 1)) := by ring

theorem keyexp (a : ℝ) (ha : 1 ≤ a) (r : ℕ) (hr1 : (r : ℝ) ≤ a) (hr2 : a < r + 1)
    (hr : 1 ≤ r) : exp (a - 1) ≤ (exp 1 * a / r) ^ r := by
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : 0 < exp 1 * a / r := by positivity
  rw [← Real.exp_log (pow_pos hpos r), Real.log_pow, Real.log_div (by positivity) rpos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  apply Real.exp_le_exp.2
  have hl : 1 - (a / r)⁻¹ ≤ Real.log (a / r) := Real.one_sub_inv_le_log_of_pos (by positivity)
  rw [Real.log_div (by positivity) rpos.ne'] at hl
  rw [inv_div] at hl
  have h3 : (r : ℝ) * (1 - r / a) ≤ r * (Real.log a - Real.log r) :=
    mul_le_mul_of_nonneg_left hl rpos.le
  have h4 : (r : ℝ) * (1 - r / a) = r - r ^ 2 / a := by field_simp
  have h5 : a - 1 ≤ 2 * r - r ^ 2 / a := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

theorem term_lb (n : ℕ) (L : ℝ) (hL : L = Real.log n) (h10 : 10 ≤ L) (r : ℕ)
    (hr1 : (r : ℝ) ≤ exp 1 ^ 2 * L) (hr2 : exp 1 ^ 2 * L < r + 1) :
    (n : ℝ) ^ (exp 1 ^ 2) / (n : ℝ) ^ 8 * L ^ 8 / (1024 * exp 1 ^ 4) ≤
      (n : ℝ) ^ ((r + 1) + r) / ((((r + 1).factorial : ℕ) : ℝ) * ((r.factorial : ℕ) : ℝ)) *
        ((((r + 1) * r).choose (r + 8) : ℝ) * (L / n) ^ (r + 8)) / (n : ℝ) ^ (r + 1) := by
  set E := exp 1 with hE
  have hE1 : 2 < E := by have := Real.exp_one_gt_d9; rw [hE]; linarith
  have hE2 : E < 3 := by have := Real.exp_one_lt_d9; rw [hE]; linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hL; linarith
    · exact_mod_cast h
  have hr39 : (39 : ℝ) < r := by nlinarith
  have hr39' : 39 < r := by exact_mod_cast hr39
  have hr40 : 40 ≤ r := hr39'
  have hr70 : (40 : ℝ) ≤ r := by exact_mod_cast hr40
  set rr : ℝ := ((r : ℕ) : ℝ) with hrr
  set F : ℝ := ((r.factorial : ℕ) : ℝ) with hF
  have Fpos : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos r
  set G : ℝ := E * rr * (rr / E) ^ r with hG
  have FG : F ≤ G := fact_ub r (by omega)
  have h1fact : (((r + 1).factorial : ℕ) : ℝ) = (rr + 1) * F := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hch : (rr ^ 2 - 7) ^ (r + 8) / (F * (2 * rr) ^ 8) ≤ (((r + 1) * r).choose (r + 8) : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) (r + 8) ((r + 1) * r)
    have hsub : (((r + 1) * r + 1 - (r + 8) : ℕ) : ℝ) = rr ^ 2 - 7 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [hsub] at h
    refine le_trans ?_ h
    have hf8 : (((r + 8).factorial : ℕ) : ℝ) ≤ F * (2 * rr) ^ 8 := by
      have := fact_add_le r 8
      have h2 : ((r.factorial * (r + 8) ^ 8 : ℕ) : ℝ) ≤ F * (2 * rr) ^ 8 := by
        push_cast; rw [hF]; gcongr; linarith
      exact le_trans (by exact_mod_cast this) h2
    have hp : 0 ≤ (rr ^ 2 - 7) ^ (r + 8) := by
      apply pow_nonneg; nlinarith
    exact div_le_div_of_nonneg_left hp (by exact_mod_cast Nat.factorial_pos _) hf8
  have hbern : rr ^ (2 * r + 16) / 2 ≤ (rr ^ 2 - 7) ^ (r + 8) := by
    have hb := one_add_mul_le_pow (a := -7 / rr ^ 2) (by
      rw [le_div_iff₀ (by positivity)] ; nlinarith) (r + 8)
    have e1 : (rr ^ 2 - 7) ^ (r + 8) = rr ^ (2 * r + 16) * (1 + -7 / rr ^ 2) ^ (r + 8) := by
      rw [show 2 * r + 16 = 2 * (r + 8) by ring, pow_mul, ← mul_pow]
      congr 1; field_simp; ring
    rw [e1]
    have e2 : (1 : ℝ) / 2 ≤ 1 + ((r + 8 : ℕ) : ℝ) * (-7 / rr ^ 2) := by
      have k : (rr + 8) * 7 / rr ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have : ((r + 8 : ℕ) : ℝ) * (-7 / rr ^ 2) = -((rr + 8) * 7 / rr ^ 2) := by
        push_cast; ring
      rw [this]; linarith
    have : 0 ≤ rr ^ (2 * r + 16) := by positivity
    nlinarith
  have hp : 0 ≤ (rr ^ 2 - 7) ^ (r + 8) := by
    apply pow_nonneg; nlinarith
  have hC0 : (0 : ℝ) ≤ (((r + 1) * r).choose (r + 8) : ℝ) := by positivity
  have hLpos : 0 < L := by linarith
  have Gpos : 0 < G := lt_of_lt_of_le Fpos FG
  have hK := keyexp (E ^ 2 * L) (by nlinarith) r hr1 hr2 (by omega)
  have hnE : (n : ℝ) ^ (E ^ 2) = exp (E ^ 2 * L) := by
    rw [Real.rpow_def_of_pos hnpos, hL, mul_comm]
  have hexp : exp (E ^ 2 * L) = E * exp (E ^ 2 * L - 1) := by
    rw [hE, ← Real.exp_add]; ring_nf
  rw [h1fact]
  calc (n : ℝ) ^ (E ^ 2) / (n : ℝ) ^ 8 * L ^ 8 / (1024 * E ^ 4)
      = L ^ 8 * 1 * exp (E ^ 2 * L - 1) / (1024 * E ^ 3) / (n : ℝ) ^ 8 := by
        rw [hnE, hexp]; field_simp
    _ ≤ L ^ 8 * rr ^ 4 * (E * (E ^ 2 * L) / rr) ^ r / (1024 * E ^ 3) / (n : ℝ) ^ 8 := by
        gcongr
        · exact one_le_pow₀ (by linarith)
    _ = L ^ (r + 8) * ((rr ^ (2 * r + 16) / 2) / (G * (2 * rr) ^ 8)) / ((2 * rr) * G * G) /
          (n : ℝ) ^ 8 := by
        rw [hG, div_pow, div_pow, mul_pow, mul_pow]; field_simp; ring
    _ ≤ L ^ (r + 8) * ((rr ^ 2 - 7) ^ (r + 8) / (F * (2 * rr) ^ 8)) / ((rr + 1) * F * F) /
          (n : ℝ) ^ 8 := by
        gcongr ?_ * (?_ / (?_ * ?_)) / (?_ * ?_ * ?_) / ?_
        all_goals first | linarith | positivity | exact hp |
          exact mul_nonneg (by positivity) (div_nonneg hp (by positivity)) | skip
    _ ≤ L ^ (r + 8) * (((r + 1) * r).choose (r + 8) : ℝ) / ((rr + 1) * F * F) /
          (n : ℝ) ^ 8 := by
        gcongr
    _ = (n : ℝ) ^ ((r + 1) + r) / ((rr + 1) * F * F) *
        ((((r + 1) * r).choose (r + 8) : ℝ) * (L / n) ^ (r + 8)) / (n : ℝ) ^ (r + 1) := by
        have hn8 : (n : ℝ) ^ ((r + 1) + r) = (n : ℝ) ^ (r + 8) * (n : ℝ) ^ (r + 1) / (n : ℝ) ^ 8 := by
          field_simp; ring
        rw [hn8, div_pow]; field_simp

end W227Erd

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  set E := Real.exp 1 with hE
  have hE1 : 2 < E := by have := Real.exp_one_gt_d9; rw [hE]; linarith
  have hE2 : E < 2.7182818286 := by have := Real.exp_one_lt_d9; rw [hE]; linarith
  have hexp2 : Real.exp 2 = E ^ 2 := by
    rw [hE, Real.exp_one_pow]; norm_num
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcube : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ 3‖ ≤ 1 * ‖((n : ℕ) : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound one_pos)
  have hev := (hC.and hcube).and
    (hlog.eventually_ge_atTop (max 10 (1024 * E ^ 4 * (|C| + 1))))
  obtain ⟨n, ⟨hCn, hcn⟩, hLn⟩ := hev.exists
  set L := Real.log n with hL
  have h10 : 10 ≤ L := le_trans (le_max_left _ _) hLn
  have hM : 1024 * E ^ 4 * (|C| + 1) ≤ L := le_trans (le_max_right _ _) hLn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0; rw [hL, h0, Real.log_zero] at h10; linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0)
  have hL3 : L ^ 3 ≤ n := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul] at hcn
    exact hcn
  set a := E ^ 2 * L with ha
  set r := ⌊a⌋₊ with hr
  have ha0 : 0 ≤ a := by positivity
  have hr1 : (r : ℝ) ≤ a := Nat.floor_le ha0
  have hr2 : a < r + 1 := Nat.lt_floor_add_one a
  have hr39 : (39 : ℝ) < r := by nlinarith
  have hr39' : 39 < r := by exact_mod_cast hr39
  -- cutoff is large
  have hcut : (r : ℝ) + 1 < OMA.S_mo_482430.cutoff n := by
    unfold OMA.S_mo_482430.cutoff
    rw [← hL]
    have hl1 : 1 ≤ Real.log (L ^ 2) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      rw [← hE]; nlinarith
    rw [lt_div_iff₀ (by positivity)]
    have : 8 * (n : ℝ) ≤ 8 * n * Real.log (L ^ 2) := by nlinarith
    have hE7 : E ^ 2 < 7.4 := by nlinarith
    have e1 : (r : ℝ) + 1 ≤ 15 / 2 * L := by nlinarith
    have e2 : ((r : ℝ) + 1) * L ^ 2 ≤ 15 / 2 * L * L ^ 2 :=
      mul_le_mul_of_nonneg_right e1 (sq_nonneg L)
    have e3 : 15 / 2 * L * L ^ 2 = 15 / 2 * L ^ 3 := by ring
    linarith
  have hcutN : r + 1 < ⌈OMA.S_mo_482430.cutoff n⌉₊ := by
    apply Nat.lt_ceil.2; exact_mod_cast hcut
  have hterm := W227Erd.term_lb n L hL h10 r hr1 hr2
  have htot : (n : ℝ) ^ (E ^ 2) / (n : ℝ) ^ 8 * L ^ 8 / (1024 * E ^ 4) ≤
      OMA.S_mo_482430.total n := by
    refine le_trans hterm ?_
    unfold OMA.S_mo_482430.total
    rw [← hL]
    have hnn : ∀ k r' : ℕ, 0 ≤ (n : ℝ) ^ (k + r') / ((k.factorial : ℝ) * (r'.factorial : ℝ)) *
        (∑ s ∈ Finset.Icc (r' + 8) (k * r'), ((k * r').choose s : ℝ) * (L / (n : ℝ)) ^ s) /
        (n : ℝ) ^ k := by
      intro k r'
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro s _; positivity
    refine le_trans ?_ (Finset.single_le_sum (f := fun r' => ∑ k ∈ Finset.Ico (r' + 1)
      ⌈OMA.S_mo_482430.cutoff n⌉₊, (n : ℝ) ^ (k + r') / ((k.factorial : ℝ) * (r'.factorial : ℝ)) *
        (∑ s ∈ Finset.Icc (r' + 8) (k * r'), ((k * r').choose s : ℝ) * (L / (n : ℝ)) ^ s) /
        (n : ℝ) ^ k) (fun r' _ => Finset.sum_nonneg fun k _ => hnn k r')
      (Finset.mem_range.2 (by omega : r < ⌈OMA.S_mo_482430.cutoff n⌉₊)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => (n : ℝ) ^ (k + r) /
        ((k.factorial : ℝ) * (r.factorial : ℝ)) *
        (∑ s ∈ Finset.Icc (r + 8) (k * r), ((k * r).choose s : ℝ) * (L / (n : ℝ)) ^ s) /
        (n : ℝ) ^ k) (fun k _ => hnn k r)
      (Finset.mem_Ico.2 ⟨le_refl (r + 1), hcutN⟩))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum (f := fun s => (((r + 1) * r).choose s : ℝ) * (L / (n : ℝ)) ^ s)
      (fun s _ => by positivity) (Finset.mem_Icc.2 ⟨le_refl _, by nlinarith⟩)
  have hrp : (n : ℝ) ^ (Real.exp 2 - 8) = (n : ℝ) ^ (E ^ 2) / (n : ℝ) ^ 8 := by
    rw [Real.rpow_sub hnpos, hexp2]
    congr 1
    exact_mod_cast Real.rpow_natCast (n : ℝ) 8
  have hpos : 0 < (n : ℝ) ^ (Real.exp 2 - 8) := Real.rpow_pos_of_pos hnpos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hCn
  rw [← hrp] at htot
  have h1 : (n : ℝ) ^ (Real.exp 2 - 8) * (L ^ 8 / (1024 * E ^ 4)) ≤
      C * (n : ℝ) ^ (Real.exp 2 - 8) := by
    rw [← mul_div_assoc]; exact le_trans htot (le_trans (le_abs_self _) hCn)
  have h2 : L ^ 8 / (1024 * E ^ 4) ≤ C := by
    exact (mul_le_mul_iff_of_pos_left hpos).1 (by linarith)
  have h3 : L ≤ L ^ 8 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 1024 * E ^ 4 * (|C| + 1) ≤ L ^ 8 / (1024 * E ^ 4) * (1024 * E ^ 4) := by
    rw [div_mul_cancel₀ _ (by positivity)]; linarith
  have h5 : 0 < 1024 * E ^ 4 := by positivity
  have h6 := le_abs_self C
  nlinarith
