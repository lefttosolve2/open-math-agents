import OMAStatements.S_mo_445289
import Mathlib

-- Problem: an Omega bound for an alternating sum of twisted Mertens sums (MathOverflow 445289)
-- Statement: statements/mo-445289.lean (declaration OMA.S_mo_445289.main)
-- The statement is false: the sum is O(log x), already for the trivial character modulo 1.

namespace Mo445289Ours


noncomputable def twistedMertens {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, (ArithmeticFunction.moebius (j + 1) : ℂ) * χ (↑(j + 1))

noncomputable def alternatingSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range ⌊x⌋₊,
    (-1 : ℂ) ^ j * star (χ (↑(j + 1))) * twistedMertens χ (j + 1) / (↑(j + 1) : ℂ)


end Mo445289Ours

open Finset Filter Asymptotics Mo445289Ours


private def muC (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)

private theorem muC_norm (n : ℕ) : ‖muC n‖ ≤ 1 := by
  rw [muC, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem term_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖muC n * χ (n : ZMod q)‖ ≤ 1 := by
  rw [norm_mul]
  simpa using mul_le_mul (muC_norm n) (χ.norm_le_one n) (norm_nonneg _) zero_le_one

private noncomputable def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * star (χ ((j + 1 : ℕ) : ZMod q))

private theorem coeff_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    ‖coeff χ j‖ ≤ 1 := by
  simpa [coeff, norm_mul, norm_pow, norm_star] using χ.norm_le_one ((j + 1 : ℕ) : ZMod q)

private theorem coeff_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    coeff χ (j + q) = (-1 : ℂ) ^ q * coeff χ j := by
  have hcast : ((j + q + 1 : ℕ) : ZMod q) = ((j + 1 : ℕ) : ZMod q) := by
    simp [Nat.cast_add]
  rw [coeff, hcast, pow_add, coeff]
  ring

private theorem coeff_periodic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Function.Periodic (coeff χ) (2 * q) := by
  intro j
  rw [show j + 2 * q = (j + q) + q by omega, coeff_shift, coeff_shift,
    ← mul_assoc, ← pow_add]
  simp [(show Even (q + q) from ⟨q, rfl⟩).neg_one_pow]

private theorem coeff_even {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : Even q) (j : ℕ) :
    coeff χ j = star (χ ((j + 1 : ℕ) : ZMod q)) := by
  by_cases hj : Even j
  · simp [coeff, hj.neg_one_pow]
  · have hunit : ¬ IsUnit ((j + 1 : ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have hd := Nat.dvd_gcd (Nat.even_add_one.mpr hj).two_dvd hq.two_dvd
      rw [hc.gcd_eq_one] at hd
      norm_num at hd
    rw [coeff, χ.map_nonunit hunit, star_zero, mul_zero]

private theorem char_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ j ∈ range q, χ ((j + 1 : ℕ) : ZMod q)) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv.trans (Equiv.addRight 1)
  have hcast (i : Fin q) : (((i : ℕ) + 1 : ℕ) : ZMod q) = e i := by
    change (((i : ℕ) + 1 : ℕ) : ZMod q) = ZMod.finEquiv q i + 1
    push_cast
    congr 1
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q =>
      change ((i : ℕ) : ZMod (q + 1)) = i
      exact ZMod.natCast_zmod_val (show ZMod (q + 1) from i)
  simpa only [Fintype.sum_equiv e _ _ (fun i => congrArg χ (hcast i))] using
    MulChar.sum_eq_zero_of_ne_one hχ

private theorem coeff_full_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : (∑ j ∈ range (2 * q), coeff χ j) = 0 := by
  rw [two_mul, sum_range_add]
  rcases Nat.even_or_odd q with hq | hq
  · have hχ' : χ ≠ 1 := by
      intro h
      have hlevel := (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h).symm.trans hχ
      subst q
      norm_num at hq
    simp_rw [add_comm q _, coeff_shift, hq.neg_one_pow, one_mul]
    have hz : (∑ j ∈ range q, coeff χ j) = 0 := by
      simp_rw [coeff_even χ hq]
      change (∑ j ∈ range q, (starRingEnd ℂ) (χ ((j + 1 : ℕ) : ZMod q))) = 0
      rw [← map_sum, char_sum χ hχ', map_zero]
    rw [hz, zero_add]
  · simp_rw [add_comm q _, coeff_shift, hq.neg_one_pow, neg_one_mul]
    rw [sum_neg_distrib, add_neg_cancel]

private theorem periodic_prefix_bound (a : ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    (hper : Function.Periodic a m) (hzero : (∑ j ∈ range m, a j) = 0)
    (hnorm : ∀ j, ‖a j‖ ≤ 1) (n : ℕ) : ‖∑ j ∈ range n, a j‖ ≤ (m : ℝ) := by
  have hshift (k : ℕ) : (∑ j ∈ range (m + k), a j) = ∑ j ∈ range k, a j := by
    rw [sum_range_add, hzero, zero_add]
    exact sum_congr rfl fun j _ => by simpa only [add_comm m j] using hper j
  have hremove (k r : ℕ) : (∑ j ∈ range (m * k + r), a j) = ∑ j ∈ range r, a j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m * (k + 1) + r = m + (m * k + r) by ring, hshift, ih]
  have hdecomp : n = m * (n / m) + n % m := by
    rw [add_comm, Nat.mod_add_div]
  conv_lhs => rw [hdecomp, hremove]
  calc
    _ ≤ ∑ j ∈ range (n % m), ‖a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (n % m), (1 : ℝ) := sum_le_sum fun j _ => hnorm j
    _ ≤ (m : ℝ) := by simpa using (Nat.cast_le.mpr (Nat.mod_lt n hm).le : (↑(n % m) : ℝ) ≤ m)

private noncomputable def quot {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) : ℂ :=
  twistedMertens χ (j + 1) / ((j + 1 : ℕ) : ℂ)

private theorem quot_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) : ‖quot χ j‖ ≤ 1 := by
  rw [quot, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ i ∈ range (j + 1), ‖muC (i + 1) * χ ((i + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (j + 1), (1 : ℝ) := sum_le_sum fun i _ => term_norm χ (i + 1)
    _ = _ := by simp

private theorem quot_diff {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) :
    ‖quot χ (j + 1) - quot χ j‖ ≤ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
  have hstep : twistedMertens χ (j + 1 + 1) = twistedMertens χ (j + 1) +
      muC (j + 1 + 1) * χ ((j + 1 + 1 : ℕ) : ZMod q) := sum_range_succ _ _
  have heq : quot χ (j + 1) - quot χ j =
      (muC (j + 1 + 1) * χ ((j + 1 + 1 : ℕ) : ZMod q) - quot χ j) /
        ((j + 1 + 1 : ℕ) : ℂ) := by
    unfold quot
    rw [hstep]
    push_cast
    have h₁ : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
    have h₂ : (j : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (show j + 1 + 1 ≠ 0 by omega)
    field_simp
    ring
  rw [heq, norm_div, Complex.norm_natCast]
  calc
    _ ≤ 2 / ((j + 1 + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (by linarith [term_norm χ (j + 1 + 1), quot_norm χ j])) (by positivity)
    _ ≤ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Nat.cast_le.mpr (Nat.le_succ _))

private theorem harmonic_mono_real : Monotone (fun n : ℕ ↦ (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  push_cast
  exact le_add_of_nonneg_right (by positivity)

private theorem log_bound {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (x : ℝ) (hx : 1 ≤ x) :
    ‖alternatingSum χ x‖ ≤ (2 * (q : ℝ)) * (3 + 2 * Real.log x) := by
  let : NeZero q := ⟨hq.ne'⟩
  let n := ⌊x⌋₊
  let a := coeff χ
  let b := quot χ
  let C : ℝ := 2 * q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA (k : ℕ) : ‖∑ j ∈ range k, a j‖ ≤ C := by
    simpa [a, C] using periodic_prefix_bound (coeff χ) (2 * q) (by omega)
      (coeff_periodic χ) (coeff_full_sum χ hχ) (coeff_norm χ) k
  have hs : alternatingSum χ x = ∑ j ∈ range n, b j • a j := by
    unfold alternatingSum
    apply sum_congr rfl
    intro j _
    simp only [b, a, quot, coeff, smul_eq_mul]
    ring
  rw [hs, sum_range_by_parts]
  have hfirst : ‖b (n - 1) • ∑ j ∈ range n, a j‖ ≤ C := by
    rw [norm_smul]
    simpa [one_mul] using mul_le_mul (quot_norm χ (n - 1)) (hA n) (norm_nonneg _) zero_le_one
  have hdiff (j : ℕ) :
      ‖(b (j + 1) - b j) • ∑ i ∈ range (j + 1), a i‖ ≤
        (2 * ((j + 1 : ℕ) : ℝ)⁻¹) * C := by
    rw [norm_smul]
    exact mul_le_mul (quot_diff χ j) (hA _) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖b (n - 1) • ∑ j ∈ range n, a j‖ +
        ∑ j ∈ range (n - 1), ‖(b (j + 1) - b j) • ∑ i ∈ range (j + 1), a i‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ C + ∑ j ∈ range (n - 1), (2 * ((j + 1 : ℕ) : ℝ)⁻¹) * C :=
      add_le_add hfirst (sum_le_sum fun j _ => hdiff j)
    _ = C + 2 * (harmonic (n - 1) : ℝ) * C := by
      rw [← sum_mul, ← mul_sum]
      simp [harmonic]
    _ ≤ C * (3 + 2 * Real.log x) := by
      have h := (harmonic_mono_real (Nat.sub_le n 1)).trans (harmonic_floor_le_one_add_log x hx)
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr h)]

private theorem ours_main :
    ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ →
        (alternatingSum χ) =o[atTop] (fun x : ℝ ↦ x ^ δ) := by
  intro q hq χ hχ δ hδ
  have hconst : (fun _ : ℝ => (3 : ℝ)) =o[atTop] (fun x : ℝ => x ^ δ) := by
    apply isLittleO_const_left.mpr
    right
    change Tendsto (fun x : ℝ => ‖x ^ δ‖) atTop atTop
    simp_rw [Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop hδ)
  have hlog : (fun x : ℝ => 3 + 2 * Real.log x) =o[atTop] (fun x : ℝ => x ^ δ) :=
    hconst.add ((isLittleO_log_rpow_atTop hδ).const_mul_left 2)
  apply IsBigO.trans_isLittleO _ hlog
  apply IsBigO.of_bound (2 * (q : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (by linarith [Real.log_nonneg hx])]
  exact log_bound hq χ hχ x hx


private theorem sum_Icc_one_eq_range (g : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ j ∈ Finset.range N, g (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem M_bridge {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    OMA.S_mo_445289.M n χ = twistedMertens χ n := by
  unfold OMA.S_mo_445289.M twistedMertens
  exact sum_Icc_one_eq_range (fun j => (ArithmeticFunction.moebius j : ℂ) * χ j) n

private theorem f_bridge {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    OMA.S_mo_445289.f x χ = alternatingSum χ x := by
  unfold OMA.S_mo_445289.f alternatingSum
  rw [sum_Icc_one_eq_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [M_bridge, Nat.add_sub_cancel]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445289.main) := by
  intro h
  obtain ⟨c, hc, hfreq⟩ :=
    h 1 one_pos 1 DirichletCharacter.isPrimitive_one_level_one (1 / 4) (by norm_num)
  have ho := ours_main 1 one_pos 1 DirichletCharacter.isPrimitive_one_level_one
    (1 / 4) (by norm_num)
  have hev := ho.bound (half_pos hc)
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    (hfreq.and_eventually (hev.and (eventually_gt_atTop (1 : ℝ)))).exists
  have hpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
  rw [f_bridge] at hx1
  rw [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at hx1
  rw [Real.norm_of_nonneg hpos.le] at hx2
  nlinarith
