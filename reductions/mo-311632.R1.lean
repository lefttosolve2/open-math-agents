import OMAStatements.S_mo_311632

/-!
# Integer resultant reduction for the logarithmic root discriminant

The upper bound with constant 2 follows by estimating P' at every
complex root, then bounding the resulting height by the Mahler measure.

For the other direction use |Res(P,P')| = |lead(P)| |Disc(P)|. If the
derivative has content g, the nonzero integer resultant is divisible
by g^D. This proves the lower bound whenever g L ≥ D, where L is the
sum of absolute coefficients. The remaining estimate involves only
integers, without any splitting or analytic hypotheses.
-/

namespace OMA.R_mo_311632_R1

open OMA.S_mo_311632 Polynomial Finset

/-- Only the sparse, small derivative-content regime is needed. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ P : ℤ[X], let D := P.natDegree
    let L := ∑ i ∈ P.support, |P.coeff i|
    let R := resultant P P.derivative D (D-1)
    R ≠ 0 → |P.derivative.content| * L < (D:ℤ) →
      (D:ℤ)^D ≤ (L^B)^D * |R|

/-- Complex rootwise derivative estimate in terms of the Mahler measure. -/
def H2 : Prop :=
  ∀ p : ℂ[X], p.roots.Nodup →
    ‖p.leadingCoeff‖ ^ (p.natDegree - 1) * (∏ x ∈ p.roots.toFinset, ‖eval x p.derivative‖) ≤
      ((p.natDegree:ℝ) * (∑ i ∈ p.support, ‖p.coeff i‖))^p.natDegree *
        p.mahlerMeasure^(p.natDegree - 1)

section Estimates

private noncomputable def res (P : ℤ[X]) : ℤ :=
  resultant P P.derivative P.natDegree (P.natDegree - 1)

private noncomputable def liftP (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

private theorem inject : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective

private theorem deg (P : ℤ[X]) : (liftP P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective inject P

private theorem lead (P : ℤ[X]) : ‖(liftP P).leadingCoeff‖ = |(P.leadingCoeff:ℝ)| := by
  rw [liftP, leadingCoeff_map_of_injective inject]
  exact Complex.norm_intCast _

private theorem card (P : ℤ[X]) (hd : (liftP P).roots.Nodup) :
    (liftP P).roots.toFinset.card = P.natDegree := by
  rw [Multiset.toFinset_card_of_nodup hd, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, deg]

private theorem prodRoots {M : Type} [CommMonoid M] {s : Multiset ℂ} (h : s.Nodup)
    (f : ℂ → M) : (s.map f).prod = ∏ x ∈ s.toFinset, f x := by
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h]

private theorem res_prod (P : ℤ[X]) (hd : (liftP P).roots.Nodup) :
    |(res P:ℝ)| = ‖(liftP P).leadingCoeff‖ ^ (P.natDegree - 1) *
      ∏ x ∈ (liftP P).roots.toFinset, ‖eval x (liftP P).derivative‖ := by
  have eq : (res P:ℂ) = (liftP P).leadingCoeff ^ (P.natDegree - 1) *
      ((liftP P).roots.map (fun x => eval x (liftP P).derivative)).prod := by
    have H := resultant_eq_prod_eval (liftP P) (liftP P).derivative _
      (natDegree_derivative_le _) (IsAlgClosed.splits _)
    rw [deg P, liftP, derivative_map, resultant_map_map] at H
    rw [liftP, derivative_map]
    exact H
  rw [← Complex.norm_intCast, eq, prodRoots hd, norm_mul, norm_pow, norm_prod]

private theorem deriv_root (p : ℂ[X]) (hd : p.roots.Nodup) (x : ℂ)
    (hx : x ∈ p.roots.toFinset) :
    ‖eval x p.derivative‖ = ‖p.leadingCoeff‖ *
      ∏ y ∈ p.roots.toFinset, if x ≠ y then ‖x-y‖ else 1 := by
  have hx' := Multiset.mem_toFinset.mp hx
  have eq : eval x p.derivative =
      p.leadingCoeff * ((p.roots.erase x).map (x - ·)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hx']
  have he : (p.roots.erase x).toFinset = p.roots.toFinset.erase x := by
    apply Finset.val_injective
    rw [erase_val, Multiset.toFinset_val, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (hd.erase x), Multiset.dedup_eq_self.mpr hd]
  rw [eq, norm_mul, prodRoots (hd.erase x), norm_prod, he]
  congr 1
  rw [← prod_erase p.roots.toFinset (f := fun y => if x ≠ y then ‖x-y‖ else 1)
    (a := x) (by simp)]
  exact prod_congr rfl fun y hy => (if_pos (Ne.symm (mem_erase.mp hy).1)).symm

private theorem res_disc (P : ℤ[X]) (hD : 1 ≤ P.natDegree) (hd : (liftP P).roots.Nodup) :
    |(res P:ℝ)| = |(P.leadingCoeff:ℝ)| * absDisc P := by
  rw [res_prod P hd]
  have hr := prod_congr (s₁ := (liftP P).roots.toFinset) rfl (deriv_root _ hd)
  rw [hr, prod_mul_distrib, prod_const, card _ hd, lead, ← mul_assoc, ← pow_add,
    show P.natDegree - 1 + P.natDegree = 2 * P.natDegree - 2 + 1 by omega, pow_succ',
    absDisc, prod_filter, prod_product, mul_assoc]
  rfl

private theorem lead_ge (P : ℤ[X]) (hp : P ≠ 0) : 1 ≤ |(P.leadingCoeff:ℝ)| := by
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)

private theorem disc_pos (P : ℤ[X]) (hp : P ≠ 0) : 0 < absDisc P := by
  have ha : 0 < |(P.leadingCoeff:ℝ)| := lt_of_lt_of_le zero_lt_one (lead_ge P hp)
  refine mul_pos (pow_pos ha _) (prod_pos fun p hp' => norm_pos_iff.mpr ?_)
  exact sub_ne_zero.mpr (mem_filter.mp hp').2


private theorem sum_coeff (P : ℤ[X]) :
    (∑ i ∈ (liftP P).support, ‖(liftP P).coeff i‖) = l1 P := by
  rw [liftP, support_map_of_injective _ inject, l1, Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_map, Int.cast_abs]; exact Complex.norm_intCast _

private theorem mahler_le (P : ℤ[X]) : (liftP P).mahlerMeasure ≤ l1 P :=
  (mahlerMeasure_le_sum_norm_coeff _).trans_eq (sum_coeff P)

private theorem lead_le (P : ℤ[X]) : |(P.leadingCoeff:ℝ)| ≤ l1 P := by
  rw [← lead]
  exact (leadingCoeff_le_mahlerMeasure _).trans (mahler_le P)

private theorem upper (h : H2) (P : ℤ[X]) (hp : P ≠ 0) (hd : (liftP P).roots.Nodup) :
    |(res P:ℝ)| ≤ ((P.natDegree:ℝ) * l1 P)^P.natDegree * (l1 P)^P.natDegree := by
  have hL := (lead_ge P hp).trans (lead_le P)
  have hu := h (liftP P) hd
  rw [deg, sum_coeff] at hu
  rw [res_prod P hd]
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (mahlerMeasure_nonneg _) (mahler_le P) _).trans
      (pow_le_pow_right₀ hL (Nat.sub_le _ _))) (by positivity))


private theorem content_bound (P : ℤ[X]) (hr : res P ≠ 0) :
    |P.derivative.content| ^ P.natDegree ≤ |res P| := by
  have eq : res P =
      P.derivative.content ^ P.natDegree *
        resultant P P.derivative.primPart P.natDegree (P.natDegree - 1) := by
    rw [res, ← resultant_C_mul_right, ← P.derivative.eq_C_content_mul_primPart]
  rw [eq] at hr ⊢
  rw [abs_mul, abs_pow]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _)
    (Int.one_le_abs (right_ne_zero_of_mul hr))

private theorem lower (h : H1) :
    ∃ B : ℕ, ∀ P : ℤ[X], P ≠ 0 → res P ≠ 0 →
      (P.natDegree:ℝ)^P.natDegree ≤ ((l1 P)^B)^P.natDegree * |(res P:ℝ)| := by
  obtain ⟨B,h⟩ := h
  refine ⟨B+1, fun P hp hr => ?_⟩
  have hL := (lead_ge P hp).trans (lead_le P)
  have hL0 : 0 < l1 P := lt_of_lt_of_le zero_lt_one hL
  by_cases hsmall : |P.derivative.content| * (∑ i ∈ P.support, |P.coeff i|) < (P.natDegree:ℤ)
  · have hh : (P.natDegree:ℝ)^P.natDegree ≤ ((l1 P)^B)^P.natDegree * |(res P:ℝ)| := by
      unfold l1 res
      exact_mod_cast h P hr hsmall
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL (Nat.le_succ _)) _) (abs_nonneg _))
  · have hi : (P.natDegree:ℝ) ≤ l1 P * |(P.derivative.content:ℝ)| := by
      rw [mul_comm, l1]
      exact_mod_cast le_of_not_gt hsmall
    have hc : |(P.derivative.content:ℝ)| ^ P.natDegree ≤ |(res P:ℝ)| := by
      exact_mod_cast content_bound P hr
    refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hL0.le
      (le_self_pow₀ hL (Nat.succ_ne_zero _)) _) hc (by positivity) (by positivity)


end Estimates

theorem main : H1 → H2 → type_of% @OMA.S_mo_311632.main := by
  intro h h2
  obtain ⟨B,hB⟩ := lower h
  refine ⟨(B:ℝ)+2, fun P hp hD hd => ?_⟩
  have hD1 : 1 ≤ (P.natDegree:ℝ) := by exact_mod_cast hD
  have hD0 : 0 < (P.natDegree:ℝ) := lt_of_lt_of_le zero_lt_one hD1
  have ha := lead_ge P hp
  have ha0 := lt_of_lt_of_le zero_lt_one ha
  have hL := ha.trans (lead_le P)
  have hL0 := lt_of_lt_of_le zero_lt_one hL
  have hp0 := disc_pos P hp
  have he := res_disc P hD hd
  have hr0 : 0 < |(res P:ℝ)| := he.symm ▸ mul_pos ha0 hp0
  have hr : res P ≠ 0 := by
    intro hz
    simp [hz] at hr0
  have hlow := Real.log_le_log (by positivity) (hB P hp hr)
  have hupp := Real.log_le_log hr0 (upper h2 P hp hd)
  have hR : Real.log |(res P:ℝ)| =
      Real.log |(P.leadingCoeff:ℝ)| + Real.log (absDisc P) := by
    rw [he, Real.log_mul ha0.ne' hp0.ne']
  rw [Real.log_pow, Real.log_mul (by positivity) hr0.ne', Real.log_pow, Real.log_pow, hR] at hlow
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hD0.ne' hL0.ne'] at hupp
  have hAd := Real.log_nonneg ha
  have hLd := Real.log_nonneg hL
  have hAx : Real.log |(P.leadingCoeff:ℝ)| ≤ (P.natDegree:ℝ) * Real.log (l1 P) :=
    (Real.log_le_log ha0 (lead_le P)).trans (le_mul_of_one_le_left hLd hD1)
  have hDx := mul_nonneg hD0.le hLd
  have hBx := mul_nonneg (Nat.cast_nonneg B) hDx
  rw [abs_le, d, one_div, inv_mul_eq_div]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD0]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hD0]
    linarith

end OMA.R_mo_311632_R1
