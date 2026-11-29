import OMAStatements.S_oeis_a326604

-- Problem: A326604 a(k) = 6 mod 9 on A191107: reduction mod 3, h + h^2 = X and a Frobenius digit recursion
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a326604.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A326604

open PowerSeries
noncomputable section

private theorem canSub {R : Type*} [CommRing R] (V : PowerSeries R) : HasSubst (X * V) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private theorem composeCoeff {R : Type*} [CommRing R] (V F : PowerSeries R) (n : ℕ) :
    coeff n (subst (X * V) F) =
      ∑ j ∈ Finset.range (n+1), coeff j F * coeff (n-j) (V^j) := by
  rw [coeff_subst' (canSub V)]
  simp_rw [smul_eq_mul, mul_pow, coeff_X_pow_mul']
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (by simpa using hj : j ≤ n)]
  · intro j hj
    change _ ≠ 0 at hj
    by_contra hn
    have h : ¬ j ≤ n := by simpa using hn
    simp [h] at hj

private theorem composeStep {R : Type*} [CommRing R] (V F : PowerSeries R)
    (h : V.constantCoeff = 1) (n : ℕ) :
    coeff n (subst (X * V) F) =
      (∑ j ∈ Finset.range n, coeff j F * coeff (n-j) (V^j)) + coeff n F := by
  rw [composeCoeff, Finset.sum_range_succ]
  simp [coeff_zero_eq_constantCoeff, h]

private theorem composeInj {R : Type*} [CommRing R] (V : PowerSeries R)
    (h : V.constantCoeff = 1) (F J : PowerSeries R)
    (he : subst (X * V) F = subst (X * V) J) : F = J := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (coeff n) he
    rw [composeStep V F h, composeStep V J h] at hn
    apply add_left_cancel (a := ∑ j ∈ Finset.range n, coeff j F * coeff (n-j) (V^j))
    convert hn using 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j (Finset.mem_range.mp hj)]

private theorem powMem (A : PowerSeries ℚ) (S : Subring ℚ) (N : ℕ)
    (ih : ∀ m < N, coeff m A ∈ S) (j m : ℕ) (hm : m < N) : coeff m (A^j) ∈ S := by
  induction j generalizing m with
  | zero =>
    simp only [pow_zero, coeff_one]
    split <;> simp
  | succ j hj =>
    rw [pow_succ, coeff_mul]
    apply S.sum_mem
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact S.mul_mem (hj p.1 (by omega)) (ih p.2 (by omega))

private theorem integralLift (A : PowerSeries ℚ)
    (he : (3-X)*A = 1+2*subst (X*A) A) :
    ∃ V : PowerSeries ℤ, map (Int.castRingHom ℚ) V = A ∧ V.constantCoeff = 1 ∧
      (3-X)*V = 1+2*subst (X*V) V := by
  have H : A+A+A-X*A = 1+subst (X*A) A+subst (X*A) A := by linear_combination he
  have hc := congrArg (coeff 0) H
  simp only [map_add, map_sub, coeff_zero_X_mul, coeff_zero_one, composeCoeff,
    sub_zero] at hc
  simp at hc
  have h0 : A.constantCoeff = 1 := by
    exact hc
  let S := (Int.castRingHom ℚ).range
  have hi (n : ℕ) : coeff n A ∈ S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff, h0]
      | succ m =>
        have hn := congrArg (coeff (m+1)) H
        simp only [map_add, map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
          if_false, composeStep A A h0] at hn
        have hm : coeff (m+1) A = coeff m A + 2 *
            ∑ j ∈ Finset.range (m+1), coeff j A * coeff (m+1-j) (A^j) := by linarith
        rw [hm]
        apply S.add_mem (ih m (by omega))
        apply S.mul_mem (show (2:ℚ) ∈ S from ⟨2, by simp⟩)
        apply S.sum_mem
        intro j hj
        have hj' := Finset.mem_range.mp hj
        cases j with
        | zero => simp [coeff_one]
        | succ j => exact S.mul_mem (ih _ hj') (powMem A S _ ih _ _ (by omega))
  choose f hf using hi
  let V := PowerSeries.mk f
  have hv : map (Int.castRingHom ℚ) V = A := by
    ext n
    simpa [V, coeff_map] using hf n
  have hv0 : V.constantCoeff = 1 := by
    have eq := congrArg (coeff 0) hv
    rw [coeff_map, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff, h0] at eq
    exact_mod_cast (show ((V.constantCoeff : ℤ) : ℚ) = 1 from eq)
  refine ⟨V, hv, hv0, ?_⟩
  apply map_injective (Int.castRingHom ℚ) (by intro x y h; exact_mod_cast (show (x:ℚ) = y from h))
  have hs : map (Int.castRingHom ℚ) (subst (X*V) V) =
      subst (map (Int.castRingHom ℚ) (X*V)) (map (Int.castRingHom ℚ) V) :=
    map_subst (canSub V) V
  simpa [map_mul, map_sub, map_ofNat, hs, hv] using he

private theorem reduceThree : (3 : PowerSeries (ZMod 3)) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 3)) (by decide : (3 : ZMod 3) = 0)

private theorem mapComp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (V B : PowerSeries R) :
    map f (subst (X*V) B) = subst (X*map f V) (map f B) := by
  have hm : map f (subst (X*V) B) = subst (map f (X*V)) (map f B) := map_subst (canSub V) B
  simpa only [map_mul, map_X] using hm

private theorem firstReduction (V : PowerSeries ℤ) (hc : V.constantCoeff = 1)
    (he : (3-X)*V = 1+2*subst (X*V) V) :
    map (Int.castRingHom (ZMod 3)) V = 1+X := by
  let f := Int.castRingHom (ZMod 3)
  let W := map f V
  have hm := congrArg (map f) he
  simp only [map_mul, map_sub, map_ofNat, map_add, map_one, map_X, mapComp] at hm
  change (3-X)*W = 1+2*subst (X*W) W at hm
  have hW : W.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (map f V) = 1
    rw [coeff_map, coeff_zero_eq_constantCoeff, hc, map_one]
  apply composeInj W hW
  have hs : subst (X*W) (1+X : PowerSeries (ZMod 3)) = 1+X*W := by
    rw [← coe_substAlgHom (canSub W), map_add, map_one, substAlgHom_X]
  rw [hs]
  linear_combination hm + (subst (X*W) W - W) * reduceThree

private theorem divideThree (V : PowerSeries ℤ)
    (h : map (Int.castRingHom (ZMod 3)) V = 1+X) :
    ∃ B : PowerSeries ℤ, V = 1+X+3*B := by
  let J : PowerSeries ℤ := V-(1+X)
  have hz : map (Int.castRingHom (ZMod 3)) J = 0 := by simp [J, h]
  have hd (n : ℕ) : (3:ℤ) ∣ coeff n J := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    have := congrArg (coeff n) hz
    simpa only [coeff_map, Int.coe_castRingHom, map_zero] using this
  choose b hb using hd
  let B := PowerSeries.mk b
  use B
  have eq : J = B+B+B := by
    ext n
    simp only [map_add, B, coeff_mk]
    rw [hb n]
    ring
  change V-(1+X) = B+B+B at eq
  linear_combination eq

private theorem reverted (V B : PowerSeries ℤ)
    (he : (3-X)*V = 1+2*subst (X*V) V) (hb : V = 1+X+3*B)
    (hw : map (Int.castRingHom (ZMod 3)) V = 1+X) :
    let h := X - map (Int.castRingHom (ZMod 3)) B
    h.constantCoeff = 0 ∧ h + h^2 = X := by
  let f := Int.castRingHom (ZMod 3)
  let W : PowerSeries (ZMod 3) := 1+X
  let U := X*W
  let b := map f B
  let h : PowerSeries (ZMod 3) := X-b
  change h.constantCoeff = 0 ∧ h+h^2 = X
  have sc := congrArg (substAlgHom (R := ℤ) (canSub V)) hb
  simp only [map_add, map_one,
    substAlgHom_X, map_mul, map_ofNat] at sc
  simp only [coe_substAlgHom] at sc
  have eq : 3*B = X^2+3*X*B+2*subst (X*V) B := by
    have hn : (3 : PowerSeries ℤ) ≠ 0 := by
      intro hz
      have hc := congrArg (constantCoeff (R := ℤ)) hz
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hn
    linear_combination he + 2*sc - (3-3*X)*hb
  have hm := congrArg (map f) eq
  simp only [map_mul, map_ofNat, map_add, map_pow, map_X, mapComp] at hm
  change 3*b = X^2+3*X*b+2*subst (X*(map f V)) b at hm
  rw [show map f V = W from hw] at hm
  change 3*b = X^2+3*X*b+2*subst U b at hm
  have hu : subst U b = X^2 := by
    linear_combination hm + (subst U b - b + X*b)*reduceThree
  have hU : HasSubst U := canSub W
  have hu' : subst U h = X := by
    rw [show h = X-b from rfl, subst_sub hU, subst_X hU, hu]
    dsimp [U, W]
    ring
  have hw0 : W.constantCoeff = 1 := by simp [W]
  constructor
  · have hh := congrArg (coeff 0) hu'
    change coeff 0 (subst (X*W) h) = coeff 0 X at hh
    simpa [composeStep W h hw0, coeff_zero_eq_constantCoeff] using hh
  · apply composeInj W hw0
    change subst U (h+h^2) = subst U X
    rw [subst_add hU, subst_pow hU, hu', subst_X hU]
    dsimp [U, W]
    ring

private theorem cube_eq_expand (f : PowerSeries (ZMod 3)) :
    f ^ 3 = expand 3 (by decide) f := by
  change f ^ 3 = MvPowerSeries.expand 3 (by decide) f
  rw [← MvPowerSeries.map_frobenius_expand 3 (by decide), ZMod.frobenius_zmod,
    MvPowerSeries.map_id, RingHom.id_apply]

private theorem coeff_times_X (f : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff (n+1) (f * X) = coeff n f := by
  simpa only [pow_one] using coeff_mul_X_pow f 1 n

private theorem three_digit_step (E : PowerSeries (ZMod 3))
    (hr : E = expand 3 (by decide) E + expand 3 (by decide) E * X) (n : ℕ) :
    coeff (3*n) E = coeff n E ∧ coeff (3*n+1) E = coeff n E := by
  constructor
  · cases n with
    | zero => simp
    | succ n =>
      have H := congrArg (coeff (3*(n+1))) hr
      rw [map_add, coeff_expand_mul] at H
      have hs : coeff (3*(n+1)) (expand 3 (by decide) E * X) = 0 := by
        rw [show 3*(n+1) = (3*n+2)+1 by omega, coeff_times_X,
          coeff_expand_of_not_dvd _ _ _ (by omega)]
      simpa [hs] using H
  · have H := congrArg (coeff (3*n+1)) hr
    rw [map_add, coeff_times_X, coeff_expand_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), zero_add] at H
    exact H

private theorem coeff_digit_one (E : PowerSeries (ZMod 3))
    (h0 : coeff 0 E = 1) (hr : E = expand 3 (by decide) E + expand 3 (by decide) E * X)
    (y : ℕ) (hd : ∀ d ∈ Nat.digits 3 y, d ≤ 1) : coeff y E = 1 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y = 0
    · simpa [hy] using h0
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hy] at hd
      have hlow : y % 3 ≤ 1 := hd _ List.mem_cons_self
      have htail := ih (y/3) (by omega) (fun d hm => hd _ (List.mem_cons_of_mem _ hm))
      obtain h | h : y = 3*(y/3) ∨ y = 3*(y/3)+1 := by omega
      · exact (congrArg (fun t => coeff t E) h).trans ((three_digit_step E hr _).1.trans htail)
      · exact (congrArg (fun t => coeff t E) h).trans ((three_digit_step E hr _).2.trans htail)

theorem digitCoeff (h : PowerSeries (ZMod 3)) (hc : h.constantCoeff = 0)
    (he : h + h^2 = X) (y : ℕ) (hd : ∀ d ∈ Nat.digits 3 y, d ≤ 1) :
    coeff (3*y+1) h = 1 := by
  let D : PowerSeries (ZMod 3) := 1 + h + h
  let E := D⁻¹
  have hD0 : constantCoeff D = 1 := by simp [D, hc]
  have hDE : D * E = 1 := PowerSeries.mul_inv_cancel D (by simp [hD0])
  have h4 : (4 : PowerSeries (ZMod 3)) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (C (R := ZMod 3)) (by decide : (4 : ZMod 3) = 1)
  have hD : D^2 = 1 + X := calc
    D^2 = 1 + 4*(h+h^2) := by dsimp [D]; ring
    _ = 1 + X := by rw [he, h4, one_mul]
  have hE : E = expand 3 (by decide) E + expand 3 (by decide) E * X := calc
    E = (D*E)^2 * E := by rw [hDE]; ring
    _ = D^2 * E^3 := by ring
    _ = expand 3 (by decide) E + expand 3 (by decide) E * X := by rw [hD, cube_eq_expand]; ring
  have ht : D = E + E * X := calc
    D = D * (D*E) := by rw [hDE, mul_one]
    _ = D^2 * E := by ring
    _ = E + E * X := by rw [hD]; ring
  have H := congrArg (coeff (3*y+1)) ht
  have he0 : coeff 0 E = 1 := by simp [E, coeff_zero_eq_constantCoeff, constantCoeff_inv, hD0]
  have hp := three_digit_step E hE y
  have hu := coeff_digit_one E he0 hE y hd
  change coeff (3*y+1) (1+h+h) = coeff (3*y+1) (E + E*X) at H
  simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_times_X,
    hp.1, hp.2, hu] at H
  apply mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0)
  simpa only [two_mul] using H

theorem liftCoeff (A : PowerSeries ℚ) (V B : PowerSeries ℤ) (k : ℕ)
    (hVA : map (Int.castRingHom ℚ) V = A) (hV : V = 1 + X + 3 * B)
    (hB : coeff k (X - map (Int.castRingHom (ZMod 3)) B) = 1) (hk0 : k ≠ 0)
    (hk1 : k ≠ 1) : ∃ z : ℤ, coeff k A = 9 * z + 6 := by
  simp only [map_sub, coeff_X, if_neg hk1, coeff_map, Int.coe_castRingHom, zero_sub] at hB
  have hc : ((2 : ℤ) : ZMod 3) = ((coeff k B : ℤ) : ZMod 3) := calc
    ((2 : ℤ) : ZMod 3) = -1 := by decide
    _ = ((coeff k B : ℤ) : ZMod 3) := (neg_eq_iff_eq_neg.mp hB).symm
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 2 (coeff k B) 3).mp hc
  have hv := congrArg (coeff k) hV
  rw [show 3 * B = B + B + B by ring] at hv
  simp only [map_add, coeff_one, coeff_X, if_neg hk0, if_neg hk1, zero_add] at hv
  refine ⟨z, ?_⟩
  rw [← hVA, coeff_map, Int.coe_castRingHom]
  change ((coeff k V : ℤ) : ℚ) = 9 * (z : ℚ) + 6
  exact_mod_cast (show coeff k V = 9 * z + 6 by omega)

end
end A326604

open A326604 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326604.main := by
  intro A he k hk hne
  obtain ⟨y, rfl, hd⟩ := hk
  obtain ⟨V, hA, hc, hV⟩ := integralLift A he
  have hw := firstReduction V hc hV
  obtain ⟨B, hB⟩ := divideThree V hw
  obtain ⟨hz, hq⟩ := reverted V B hV hB hw
  exact liftCoeff A V B _ hA hB (digitCoeff _ hz hq y hd) (by omega) hne
