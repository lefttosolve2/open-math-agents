import OMAReductions.R_mo_446494_R2

/- Bounded-denominator branch of the reduction by @alecsadl3r-eng.

Clear denominators prime to 3, then restrict to a progression on which the

constant is 4 modulo 9. Frobenius controls the linear coefficient. -/

open Polynomial Finset
open scoped Polynomial

private theorem twice_split (F : ℤ[X]) :
    F = C (F.coeff 0) + X * C (F.coeff 1) + X^2 * F.divX.divX := by
  calc
    F = X * F.divX + C (F.coeff 0) := (X_mul_divX_add F).symm
    _ = X * (X * F.divX.divX + C (F.divX.coeff 0)) + C (F.coeff 0) := by
      rw [X_mul_divX_add F.divX]
    _ = _ := by rw [coeff_divX]; ring

private theorem scale3 (F : ℤ[X]) (h0 : (9 : ℤ) ∣ F.eval 0) (h3 : (9 : ℤ) ∣ F.eval 3) :
    ∃ B : ℤ[X], F.comp (C 3 * X) = C 9 * B := by
  have t0 : F.eval 0 = F.coeff 0 := (coeff_zero_eq_eval_zero F).symm
  have t3 : F.eval 3 = F.coeff 0 + 3 * F.coeff 1 + 9 * F.divX.divX.eval 3 := by
    have h := congrArg (fun p : ℤ[X] => p.eval 3) (twice_split F)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
    convert h using 1 <;> ring
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h3
  have e0 : F.coeff 0 = 9 * a := t0.symm.trans ha
  have e1 : F.coeff 1 = 3 * (b - a - F.divX.divX.eval 3) := by linarith
  refine ⟨C a + X*C (b-a-F.divX.divX.eval 3) + X^2 * F.divX.divX.comp (C 3 * X), ?_⟩
  conv_lhs => rw [twice_split F]
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, e0, e1, C_mul]
  norm_num [map_ofNat]
  ring

private theorem clear_denoms (α : Fin 4 → ℚ[X])
    (hden : ∀ i j, ¬ 3 ∣ ((9 : ℚ)*(α i).coeff j).den) :
    ∃ D : ℕ, ¬ 3 ∣ D ∧ ∃ F : Fin 4 → ℤ[X],
      ∀ i, (F i).map (Int.castRingHom ℚ) = C (9*(D : ℚ)) * α i := by
  classical
  let ds (z : Fin 4 × ℕ) := ((9 : ℚ)*(α z.1).coeff z.2).den
  let s := Finset.univ.sigma (fun i : Fin 4 => (α i).support)
  let D := ∏ z ∈ s, ds (z.1,z.2)
  let ds' (z : (i : Fin 4) × ℕ) := ds (z.1,z.2)
  have hp : Nat.Prime 3 := by decide
  have hp' : Prime (3 : ℕ) := Nat.prime_iff.mp hp
  have hD : ¬ 3 ∣ D := by
    change ¬ 3 ∣ ∏ z ∈ s, ds' z
    intro h
    obtain ⟨z,_,hz⟩ := (hp'.dvd_finsetProd_iff ds').mp h
    exact hden z.1 z.2 hz
  have hdvd (i : Fin 4) (j : ℕ) (hj : j ∈ (α i).support) : ds (i,j) ∣ D := by
    have hm : (⟨i,j⟩ : (i : Fin 4) × ℕ) ∈ s := Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hj⟩
    exact Finset.dvd_prod_of_mem ds' hm
  let f (i : Fin 4) (j : ℕ) : ℤ := (((9 : ℚ)*(α i).coeff j).num) * ((D / ds (i,j) : ℕ) : ℤ)
  let F (i : Fin 4) := ∑ j ∈ (α i).support, monomial j (f i j)
  refine ⟨D,hD,F,fun i => ?_⟩
  ext j
  rw [coeff_map, coeff_C_mul]
  change ((F i).coeff j : ℚ) = _
  rw [show (F i).coeff j = if j ∈ (α i).support then f i j else 0 by
    simp only [F, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']]
  split_ifs with hj
  · have hh : (D / ds (i,j)) * ds (i,j) = D := Nat.div_mul_cancel (hdvd i j hj)
    have h : ((D / ds (i,j) : ℕ) : ℚ) * (ds (i,j) : ℚ) = D := by exact_mod_cast hh
    have hv := Rat.den_mul_eq_num ((9 : ℚ)*(α i).coeff j)
    simp only [f, Int.cast_mul, Int.cast_natCast, ← hv]
    change ((ds (i,j) : ℕ) : ℚ) * (9*(α i).coeff j) * ((D / ds (i,j) : ℕ) : ℚ) = _
    calc
      _ = (((D / ds (i,j) : ℕ) : ℚ) * (ds (i,j) : ℚ)) * (9*(α i).coeff j) := by ring
      _ = _ := by rw [h]; ring
  · have ht : (α i).coeff j = 0 := notMem_support_iff.mp hj
    simp [ht]
open Polynomial Finset
open scoped Polynomial

private def red3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) _
private theorem intHom_apply {R : Type*} [Ring R] (x : ℤ) : Int.castRingHom R x = (x : R) := rfl
private theorem evalHom_apply {R : Type*} [CommSemiring R] (x : R) (p : R[X]) :
    evalRingHom x p = p.eval x := rfl

private theorem choose4 : ∀ p q : ZMod 9, red3 p ≠ 0 → ∃ r : ZMod 9, p*r+q=4 := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem cube_four : ∀ a b c d : ZMod 9,
    a^3+b^3+c^3+d^3=4 → red3 a=1 ∧ red3 b=1 ∧ red3 c=1 ∧ red3 d=1 := by
  decide +kernel

private theorem cube_coeff_one {R : Type*} [CommRing R] (p : R[X]) :
    (p^3).coeff 1 = 3 * p.coeff 0 ^ 2 * p.coeff 1 := by
  simp only [pow_succ, pow_zero, one_mul, mul_coeff_one, mul_coeff_zero]
  ring

private theorem coeff_mod3_const (B : Fin 4 → ℤ[X]) (P Q : ℤ)
    (hb : ∑ i, (B i)^3 = C (3*P)*X+C Q) :
    ∑ i, ((B i).coeff 1 : ZMod 3) = 0 := by
  let β (i : Fin 4) := (B i).map (Int.castRingHom (ZMod 3))
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) hb
  have hh : ∑ i, β i ^ 3 = C (Q : ZMod 3) := by
    have t : ((3 : ℤ) : ZMod 3) = 0 := by decide
    simpa only [β, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, map_mul, intHom_apply, t, C_0, zero_mul, zero_add] using he
  have cube : (∑ i, β i)^3 = (C (Q : ZMod 3))^3 := by
    rw [sum_pow_char 3, hh, ← C_pow]
    exact congrArg C ((by decide : ∀ x : ZMod 3, x ^ 3 = x) (Q : ZMod 3)).symm
  have sum_const : ∑ i, β i = C (Q : ZMod 3) := by
    apply sub_eq_zero.mp
    by_contra hn
    apply pow_ne_zero 3 hn
    calc
      ((∑ i, β i) - C (Q : ZMod 3)) ^ 3 = (∑ i, β i) ^ 3 - (C (Q : ZMod 3)) ^ 3 := by
        rw [sub_eq_add_neg, add_pow_char (p := 3)]
        ring
      _ = 0 := by rw [cube, sub_self]
  have ec := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) sum_const
  simpa only [β, finsetSum_coeff, coeff_map, intHom_apply, coeff_C, if_neg (by decide : 1 ≠ (0 : ℕ))] using ec

private theorem int_obstruction (B : Fin 4 → ℤ[X]) (P Q : ℤ) (hq : (Q : ZMod 9) = 4)
    (hb : ∑ i, (B i)^3 = C (3*P)*X+C Q) : (3 : ℤ) ∣ P := by
  let ev := (Int.castRingHom (ZMod 9)).comp (evalRingHom (0 : ℤ))
  let k (i : Fin 4) : ZMod 9 := ((B i).eval 0 : ℤ)
  have hk : ∑ i, (k i)^3 = 4 := by
    have he := congrArg ev hb
    simpa only [map_sum, map_pow, map_add, map_mul, ev, RingHom.comp_apply,
      evalHom_apply, intHom_apply, eval_C, eval_X, Int.cast_zero, mul_zero, zero_add, hq, k] using he
  rw [Fin.sum_univ_four] at hk
  obtain ⟨h0a,h0b,h0c,h0d⟩ := cube_four _ _ _ _ hk
  have ones (i : Fin 4) : ((B i).coeff 0 : ZMod 3) = 1 := by
    have hs : red3 (k i) = 1 := by fin_cases i <;> assumption
    change red3 (((B i).eval 0 : ℤ) : ZMod 9) = 1 at hs
    rw [map_intCast] at hs
    simpa only [coeff_zero_eq_eval_zero] using hs
  have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) hb
  have three : 3 * (∑ i, (B i).coeff 0 ^ 2 * (B i).coeff 1) = 3*P := by
    simpa only [finsetSum_coeff, cube_coeff_one, mul_assoc, ← Finset.mul_sum, coeff_add, coeff_C_mul,
      coeff_X_one, mul_one, coeff_C, if_neg (by decide : 1 ≠ (0 : ℕ)), add_zero] using h1
  have h1' : ∑ i, (B i).coeff 0 ^ 2 * (B i).coeff 1 = P := by linarith
  have eq := congrArg (Int.castRingHom (ZMod 3)) h1'
  have eq' : ∑ i, ((B i).coeff 0 : ZMod 3)^2 * ((B i).coeff 1 : ZMod 3) = (P : ZMod 3) := by
    simpa only [map_sum, map_mul, map_pow, intHom_apply] using eq
  simp only [ones, one_pow, one_mul, coeff_mod3_const B P Q hb] at eq'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp eq'.symm
private theorem bounded_denominator_case (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hval : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hden : ∀ i j, ¬ 3 ∣ ((9 : ℚ)*(α i).coeff j).den)
    (hs : ∑ i, α i ^ 3 = C (P : ℚ)*X+C (Q : ℚ)) : (3 : ℤ) ∣ P := by
  classical
  by_contra hp
  obtain ⟨D,hD,F,hF⟩ := clear_denoms α hden
  have d3 : (D : ZMod 3) ≠ 0 := by
    intro h
    apply hD
    exact (ZMod.natCast_eq_zero_iff D 3).mp h
  have p3 : (P : ZMod 3) ≠ 0 := by
    intro h
    exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp h)
  let S : ℤ := (D : ℤ)^3*P
  let T : ℤ := (D : ℤ)^3*Q
  have s3 : red3 (S : ZMod 9) ≠ 0 := by
    rw [map_intCast]
    simpa only [S, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using mul_ne_zero (pow_ne_zero 3 d3) p3
  obtain ⟨r, hr⟩ := choose4 (S : ZMod 9) (T : ZMod 9) s3
  let t : ℤ := (r.val : ℤ)
  have tr : (t : ZMod 9) = r := by
    simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  have H (i : Fin 4) (z : ℤ) : (9 : ℤ) ∣ (F i).eval z := by
    obtain ⟨w, hw⟩ := hval i z
    refine ⟨(D : ℤ)*w, ?_⟩
    have he := congrArg (fun p : ℚ[X] => p.eval (z : ℚ)) (hF i)
    have e : (((F i).eval z : ℤ) : ℚ) = (9 * (D : ℚ)) * (w : ℚ) := by
      have hh := he
      change ((F i).map (Int.castRingHom ℚ)).eval (z : ℚ) = (C (9 * (D : ℚ)) * α i).eval (z : ℚ) at hh
      rw [eval_map, eval₂_at_intCast, intHom_apply, eval_mul, eval_C, hw] at hh
      exact hh
    have e' : (F i).eval z = ((9 * D : ℕ) : ℤ) * w := by exact_mod_cast e
    push_cast at e'
    linarith only [e']
  let U (i : Fin 4) := (F i).comp (X + C t)
  have scaled (i : Fin 4) : ∃ B : ℤ[X], (U i).comp (C 3*X) = C 9 * B := by
    apply scale3
    · simpa only [U, eval_comp, eval_add, eval_X, eval_C, zero_add] using H i t
    · simpa only [U, eval_comp, eval_add, eval_X, eval_C] using H i (3+t)
  choose B hB using scaled
  let V : ℚ[X] := C 3*X+C (t : ℚ)
  have hb (i : Fin 4) : (B i).map (Int.castRingHom ℚ) = C (D : ℚ) * (α i).comp V := by
    have e := congrArg (Polynomial.map (Int.castRingHom ℚ)) (hB i)
    have clean : C (9 : ℚ) * (C (D : ℚ) * (α i).comp V) = C (9 : ℚ) * (B i).map (Int.castRingHom ℚ) := by
      simpa only [U, Polynomial.map_comp, hF i, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, intHom_apply, Int.cast_ofNat, mul_comp, C_comp, comp_assoc, add_comp, X_comp,
        C_mul, mul_assoc, V] using e
    exact (mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0)) clean).symm
  have hiden : ∑ i, (B i)^3 = C (3*S)*X+C (S*t+T) := by
    apply Polynomial.map_injective (f := Int.castRingHom ℚ) (by
      intro a b h
      change (a : ℚ) = (b : ℚ) at h
      exact_mod_cast h)
    have hcomp := congrArg (fun p : ℚ[X] => p.comp V) hs
    have hc : ∑ i, (α i).comp V ^ 3 = C (P : ℚ)*V+C (Q : ℚ) := by
      simpa only [Polynomial.sum_comp, pow_comp, add_comp, mul_comp, C_comp, X_comp] using hcomp
    simp only [Polynomial.map_sum, Polynomial.map_pow, hb, mul_pow, ← Finset.mul_sum, hc,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, intHom_apply,
      Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, S, T, V]
    simp only [mul_add, ← mul_assoc, ← C_pow, ← C_mul, add_assoc, ← C_add]
    congr 2 <;> ring
  have hQ : ((S*t+T : ℤ) : ZMod 9) = 4 := by
    simpa only [Int.cast_add, Int.cast_mul, tr] using hr
  exact s3 (by rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd S 3).mpr (int_obstruction B S (S*t+T) hQ hiden))

theorem OMA.solution : OMA.R_mo_446494_R2.H1 :=
  bounded_denominator_case
