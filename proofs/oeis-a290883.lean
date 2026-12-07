import OMAStatements.S_oeis_a290883
import Mathlib

section
open PowerSeries Finset OMA.S_oeis_a290883

private lemma two_ne_zero_ps : (2 : ℚ⟦X⟧) ≠ 0 := fun hz => by
  have e := congrArg (constantCoeff (R := ℚ)) hz
  rw [show (2 : ℚ⟦X⟧) = 1 + 1 by ring, map_add, map_one, map_zero] at e; norm_num at e

private theorem trajectory {C S A : ℚ⟦X⟧} (h : IsSol C S A) :
    let B := derivative ℚ A
    constantCoeff A = 1 ∧ constantCoeff B = 0 ∧ A ^ 4 * (1 - B ^ 2) = 1 ∧
      A ^ 5 * derivative ℚ B = 2 ∧ derivative ℚ (derivative ℚ (A ^ 3)) = 6 * A := by
  obtain ⟨c0, cs, norm, a0, asq⟩ := h
  let D := derivative ℚ; let W := C * D S - S * D C; let B := D A
  change constantCoeff A = 1 ∧ constantCoeff B = 0 ∧ A ^ 4 * (1 - B ^ 2) = 1 ∧ A ^ 5 * D B = 2 ∧ D (D (A ^ 3)) = 6 * A
  have tangent := congrArg D cs; have speed := congrArg D asq
  simp only [map_sub, map_add, Derivation.leibniz_pow, D, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Derivation.map_one_eq_zero] at tangent speed
  have tang : C * D C = S * D S := mul_left_cancel₀ two_ne_zero_ps (by dsimp [D]; linear_combination tangent)
  have tangentA : A * B = C * D C + S * D S := mul_left_cancel₀ two_ne_zero_ps (by dsimp [B, D]; linear_combination speed)
  have dC : D C = S * W := by dsimp [W]; linear_combination C * tang - D C * cs
  have dS : D S = C * W := by dsimp [W]; linear_combination S * tang - D S * cs
  change D C ^ 2 + D S ^ 2 = 1 at norm
  have Wnorm : A ^ 2 * W ^ 2 = 1 := by rw [dC, dS] at norm; linear_combination norm + W ^ 2 * asq
  have cos : A * B = 2 * C * S * W := by linear_combination tangentA + C * dC + S * dS
  have sos : constantCoeff S = 0 := by
    have c := congrArg (constantCoeff (R := ℚ)) cs; simp only [map_sub, map_pow, map_one, c0, one_pow] at c
    exact sq_eq_zero_iff.1 (by linarith)
  have b0 : constantCoeff B = 0 := by simpa [a0, sos] using congrArg (constantCoeff (R := ℚ)) cos
  have An : A ≠ 0 := fun e => by simp [e] at a0
  have Cn : C ≠ 0 := fun e => by simp [e] at c0
  have Wn : W ≠ 0 := fun e => by simp [e] at Wnorm
  have Sn : S ≠ 0 := fun e => by rw [e, zero_mul] at dC; rw [e, map_zero, dC] at norm; norm_num at norm
  have Bn : B ≠ 0 := fun e => by rw [e, mul_zero] at cos; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero_ps Cn) Sn) Wn) cos.symm
  have ids : A ^ 4 - 1 = 4 * C ^ 2 * S ^ 2 := by linear_combination (A ^ 2 + C ^ 2 + S ^ 2) * asq + (C ^ 2 - S ^ 2 + 1) * cs
  have pc : A ^ 4 * B ^ 2 = 4 * C ^ 2 * S ^ 2 := by linear_combination A ^ 2 * (A * B + 2 * C * S * W) * cos + 4 * C ^ 2 * S ^ 2 * Wnorm
  have inv : A ^ 4 * (1 - B ^ 2) = 1 := by linear_combination ids - pc
  have der := congrArg D inv
  simp only [D, map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, zero_sub] at der
  have eq : A ^ 3 * B * (2 * (1 - B ^ 2) - A * D B) = 0 := mul_left_cancel₀ two_ne_zero_ps (by dsimp [B, D] at der ⊢; linear_combination der)
  have rel := (mul_eq_zero.1 eq).resolve_left (mul_ne_zero (pow_ne_zero _ An) Bn)
  refine ⟨a0, b0, inv, by linear_combination 2 * inv - A ^ 4 * rel, ?_⟩
  simp [D, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  dsimp [B, D] at rel
  have h3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := by rw [show (3 : ℚ⟦X⟧) = 1 + 1 + 1 by ring, map_add, map_add, Derivation.map_one_eq_zero]; ring
  rw [h3]; linear_combination -3 * A * rel

private noncomputable def rising (m : ℕ) : ℚ := (∏ i ∈ range m, (4 * i + 5 : ℕ) : ℕ) / ((4 : ℚ) ^ m * m.factorial)
private noncomputable def profile : ℚ⟦X⟧ := mk fun n => if n % 2 = 0 then rising (n / 2) else 0
private noncomputable def primitive : ℚ⟦X⟧ := mk fun n => if n % 2 = 1 then rising (n / 2) / (2 * n) else 0

private theorem primitive_data : constantCoeff primitive = 0 ∧ coeff 1 primitive = 1 / 2 ∧ constantCoeff profile = 1 ∧
    2 * derivative ℚ primitive = profile ∧ 2 * ((1 - X ^ 2) * derivative ℚ profile) = 5 * (X * profile) := by
  have hrec (m : ℕ) : 4 * ((m : ℚ) + 1) * rising (m + 1) = (4 * m + 5) * rising m := by
    simp only [rising, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]; field_simp
  have even (m : ℕ) : coeff (2 * m) profile = rising m ∧ coeff (2 * m) primitive = 0 := by simp [profile, primitive]
  have odd (m : ℕ) : coeff (2 * m + 1) profile = 0 ∧ coeff (2 * m + 1) primitive = rising m / (2 * (2 * m + 1)) := by
    simp only [profile, primitive, coeff_mk, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, if_true, reduceCtorEq, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; norm_num
  have htwo : (2 : ℚ⟦X⟧) = C 2 := (map_natCast (C (R := ℚ)) 2).symm
  have hfiv : (5 : ℚ⟦X⟧) = C 5 := (map_natCast (C (R := ℚ)) 5).symm
  refine ⟨by simp [primitive], by norm_num [primitive, rising], by simp [profile, rising], ?_, ?_⟩
  · ext n; rw [htwo, coeff_C_mul, coeff_derivative]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show n = 2 * m by omega, (odd m).2, (even m).1]; push_cast; field_simp
    · rw [show n = 2 * m + 1 by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, (even (m + 1)).2, (odd m).1]; simp
  · ext n; rw [htwo, hfiv, coeff_C_mul, coeff_C_mul, sub_mul, one_mul, map_sub]
    have shift (n : ℕ) : coeff n (X * profile) = if 1 ≤ n then coeff (n - 1) profile else 0 := by simpa using coeff_X_pow_mul' profile 1 n
    rw [coeff_X_pow_mul', shift, coeff_derivative]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show n = 2 * m by omega, (odd m).1]; simp only [zero_mul, zero_sub]
      cases m with
      | zero => norm_num
      | succ j => rw [if_pos (by omega), if_pos (by omega), show 2 * (j + 1) - 2 = 2 * j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, coeff_derivative, (odd j).1]; simp
    · rw [show n = 2 * m + 1 by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, (even (m + 1)).1, if_pos (by omega : 1 ≤ 2 * m + 1), show 2 * m + 1 - 1 = 2 * m by omega, (even m).1]
      cases m with
      | zero => norm_num [rising]
      | succ j =>
        rw [if_pos (by omega), show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega, coeff_derivative, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, (even (j + 1)).1]
        have e := hrec (j + 1); push_cast at e ⊢; linear_combination e

private theorem same_primitive {P Q : ℚ⟦X⟧} (cc : constantCoeff P = constantCoeff Q) (der : derivative ℚ P = derivative ℚ Q) : P = Q := by
  ext n; cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using cc
  | succ n =>
    have e := congrArg (coeff (R := ℚ) n) der; rw [coeff_derivative, coeff_derivative] at e
    exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) e

private theorem cc_subst {B : ℚ⟦X⟧} (b0 : constantCoeff B = 0) (P : ℚ⟦X⟧) : constantCoeff (P.subst B) = constantCoeff P := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (.of_constantCoeff_zero' b0), finsum_eq_single _ 0]
  · simp
  · intro i hi; simp [coeff_zero_eq_constantCoeff_apply, b0, zero_pow hi]

private theorem identify {A B U F : ℚ⟦X⟧} (a0 : constantCoeff A = 1) (b0 : constantCoeff B = 0)
    (u0 : constantCoeff U = 1) (f0 : constantCoeff F = 0)
    (inv : A ^ 4 * (1 - B ^ 2) = 1) (flow : A ^ 5 * derivative ℚ B = 2) (b : derivative ℚ A = B)
    (ud : 2 * ((1 - X ^ 2) * derivative ℚ U) = 5 * (X * U)) (fd : 2 * derivative ℚ F = U) :
    F.subst B = X ∧ A = U.subst B * (1 - B ^ 2) := by
  have An : A ≠ 0 := fun e => by simp [e] at a0
  have relation : A * derivative ℚ B = 2 * (1 - B ^ 2) := mul_left_cancel₀ (pow_ne_zero 4 An) (by linear_combination flow - 2 * inv)
  have hs : HasSubst B := .of_constantCoeff_zero' b0
  let phi := substAlgHom (R := ℚ) hs
  have xs : phi (X : ℚ⟦X⟧) = B := substAlgHom_X hs
  have ue := congrArg phi ud; have fe := congrArg phi fd
  simp only [map_mul, map_ofNat, map_one, map_sub, map_pow, xs] at ue fe
  have phi_apply (P : ℚ⟦X⟧) : phi P = P.subst B := congrFun (coe_substAlgHom (R := ℚ) hs) P
  simp only [phi_apply] at ue fe
  let W := U.subst B; let H := A⁻¹
  have ac : A * H = 1 := PowerSeries.mul_inv_cancel _ (by simp [a0])
  have dh : derivative ℚ H = -H ^ 2 * B := by simp [H, b]
  have wd : A * derivative ℚ W = 5 * B * W := by
    rw [show derivative ℚ W = (derivative ℚ U).subst B * derivative ℚ B from derivative_subst hs]
    change 2 * ((1 - B ^ 2) * (derivative ℚ U).subst B) = 5 * (B * W) at ue
    linear_combination ue + (derivative ℚ U).subst B * relation
  have cd : W * H ^ 5 = 1 := same_primitive (by simp [W, H, a0, (cc_subst b0 U).trans u0]) (by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, Nat.reduceSub, smul_eq_mul, dh, derivative_one]
    linear_combination H ^ 6 * wd - H ^ 5 * derivative ℚ W * ac)
  have ws : W = A ^ 5 := by
    have hp : A ^ 5 * H ^ 5 = 1 := by rw [← mul_pow, ac, one_pow]
    linear_combination A ^ 5 * cd - W * hp
  refine ⟨same_primitive (by simp [cc_subst b0, f0]) ?_, by change A = W * (1 - B ^ 2); rw [ws]; linear_combination -A * inv⟩
  rw [derivative_X, derivative_subst hs]
  exact mul_left_cancel₀ two_ne_zero_ps (by change 2 * ((derivative ℚ F).subst B) = W at fe; linear_combination derivative ℚ B * fe + derivative ℚ B * ws + flow)

private theorem prim_local (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) : ¬ p ∣ (coeff n primitive).den := by
  have hval (m : ℕ) : ((2 * m + 1) * m.factorial).factorization p ≤ (∏ i ∈ range m, (4 * i + 5)).factorization p := by
    let b := Nat.log p (4 * m + 5) + 1
    have hb : 4 * m + 5 < p ^ b := Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [b]; omega)
    have hfac : Nat.log p m < b := by have := Nat.log_mono_right (b := p) (by omega : m ≤ 4 * m + 5); dsimp [b]; omega
    have levels (x : ℕ) (hx : 0 < x) (hx' : x ≤ 4 * m + 5) : x.factorization p = ∑ j ∈ Ico 1 b, (if p ^ j ∣ x then 1 else 0) := by
      rw [sum_boole]; exact Nat.factorization_eq_card_pow_dvd_of_lt hp hx (by omega)
    rw [Nat.factorization_prod_apply (fun _ _ => by omega), Nat.factorization_mul (by omega) m.factorial_ne_zero,
      Finsupp.add_apply, Nat.factorization_factorial hp hfac, levels _ (by omega) (by omega), ← sum_add_distrib]
    calc _ ≤ ∑ j ∈ Ico 1 b, ((range m).filter fun i => p ^ j ∣ 4 * i + 5).card := sum_le_sum fun j hj => by
          have hj1 := (mem_Ico.1 hj).1
          let q := p ^ j; have hq : 1 < q := one_lt_pow₀ hp.one_lt (by omega)
          have hq4 : q % 4 = 1 := by simp [q, Nat.pow_mod, hp4]
          let r := (q - 5) / 4; have hqr : q = 4 * r + 5 := by dsimp [r]; omega
          rw [Nat.add_comm, ← card_range (m / q + if q ∣ 2 * m + 1 then 1 else 0)]
          refine card_le_card_of_injOn (fun t : ℕ => t * q + r) (fun t ht => mem_filter.2 ⟨mem_range.2 ?_, ⟨4 * t + 1, by dsimp only; change 4 * (t * q + r) + 5 = q * (4 * t + 1); linarith [hqr]⟩⟩)
            (fun i _ k _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by dsimp at h; omega))
          dsimp only; have ht' := mem_range.1 ht; have hmq := Nat.mod_add_div m q
          by_cases h : t < m / q
          · have hmul := Nat.mul_le_mul_right q (by omega : t + 1 ≤ m / q); rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / q) q] at hmul; omega
          · have he : q ∣ 2 * m + 1 := by by_contra hn; simp [hn] at ht'; omega
            have het : t = m / q := by simp [he] at ht'; omega
            have hd : q ∣ 2 * (m % q) + 1 := (Nat.dvd_add_iff_left (Nat.dvd_mul_right q (2 * (m / q)))).2
              (by rwa [show 2 * (m % q) + 1 + q * (2 * (m / q)) = 2 * m + 1 by nlinarith [congrArg (fun x => 2 * x) hmq]])
            have := Nat.le_of_dvd (by omega : 0 < 2 * (m % q) + 1) hd; rw [het, Nat.mul_comm (m / q) q]; omega
      _ = ∑ i ∈ range m, (4 * i + 5).factorization p := by
          trans ∑ j ∈ Ico 1 b, ∑ i ∈ range m, (if p ^ j ∣ 4 * i + 5 then 1 else 0); · simp [sum_boole]
          rw [sum_comm]; exact sum_congr rfl fun i hi => (levels _ (by omega) (by have := mem_range.1 hi; omega)).symm
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show n = 2 * m by omega]; simpa [primitive] using hp.not_dvd_one
  · rw [show n = 2 * m + 1 by omega]
    simp only [primitive, coeff_mk, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, if_true]
    have e : rising m / (2 * ↑(2 * m + 1)) = (↑(∏ i ∈ range m, (4 * i + 5 : ℕ)) : ℚ) / ↑((2 * 4 ^ m) * ((2 * m + 1) * m.factorial) : ℕ) := by
      unfold rising; rw [div_div]; congr 1; push_cast; ring
    rw [e]; let : Fact p.Prime := ⟨hp⟩
    let u := ∏ i ∈ range m, (4 * i + 5 : ℕ); let v := (2 * m + 1) * m.factorial; let w := 2 * 4 ^ m
    have hu : u ≠ 0 := prod_ne_zero_iff.2 fun _ _ => by omega
    have hv : v ≠ 0 := by positivity
    have hw : w ≠ 0 := by positivity
    have hnw : ¬ p ∣ w := fun hd => (hp.dvd_mul.1 hd).elim
      (fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega)
      (fun h => by have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); have := hp.two_le; omega)
    have hfactor (a : ℕ) (ha : a ≠ 0) : padicValNat p a = a.factorization p := (padicValNat_def' hp.ne_one ha).trans (Nat.multiplicity_eq_factorization hp ha)
    set q : ℚ := (u : ℚ) / ↑(w * v)
    have hx : 0 ≤ padicValRat p q := by
      rw [show q = (u : ℚ) / ↑(w * v) from rfl, padicValRat.div (by exact_mod_cast hu) (by exact_mod_cast mul_ne_zero hw hv),
        padicValRat.of_nat, padicValRat.of_nat, padicValNat.mul hw hv, padicValNat.eq_zero_of_not_dvd hnw, zero_add, hfactor u hu, hfactor v hv]
      have := hval m; dsimp only [u, v] at *; omega
    intro hd
    have hn : ¬ p ∣ q.num.natAbs := fun hnum => hp.not_dvd_one (by rw [← Rat.reduced _]; exact Nat.dvd_gcd hnum hd)
    have hzero : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hn
    have hpos : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd (Rat.den_ne_zero _) hd
    change 0 ≤ (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den at hx
    omega

private theorem integral_from_identities (A B : ℚ⟦X⟧) (ha : constantCoeff A = 1) (hb : constantCoeff B = 0)
    (dA : derivative ℚ A = B) (inv : A ^ 4 * (1 - B ^ 2) = 1) (diff : A ^ 5 * derivative ℚ B = 2) (n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℚ) * coeff n A = z := by
  let U := A ^ 3 * (1 - B ^ 2)
  have unit : A * U = 1 := by dsimp [U]; linear_combination inv
  have hu : constantCoeff U = 1 := by simp [U, ha, hb]
  have hB : derivative ℚ B = 2 * U ^ 5 := by
    calc derivative ℚ B = (A * U) ^ 5 * derivative ℚ B := by rw [unit]; simp
      _ = (A ^ 5 * derivative ℚ B) * U ^ 5 := by ring
      _ = _ := by rw [diff]
  have hder := congrArg (derivative ℚ) unit
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, dA] at hder
  have hU : derivative ℚ U = -(U ^ 2) * B := by linear_combination U * hder - derivative ℚ U * unit
  let T := Subring.closure ({A, B, U} : Set ℚ⟦X⟧)
  have aT : A ∈ T := Subring.subset_closure (by simp)
  have bT : B ∈ T := Subring.subset_closure (by simp)
  have uT : U ∈ T := Subring.subset_closure (by simp)
  have stable {x : ℚ⟦X⟧} (hx : x ∈ T) : derivative ℚ x ∈ T := by
    induction hx using Subring.closure_induction with
    | mem x h =>
      rcases (by simpa using h : x = A ∨ x = B ∨ x = U) with rfl | rfl | rfl
      · simpa [dA] using bT
      · rw [hB]; exact T.mul_mem (by simpa only [one_add_one_eq_two] using T.add_mem T.one_mem T.one_mem) (T.pow_mem uT 5)
      · rw [hU]; exact T.mul_mem (T.neg_mem (T.pow_mem uT 2)) bT
    | zero => simp
    | one => simp
    | add _ _ _ _ ix iy => simpa using T.add_mem ix iy
    | neg _ _ ih => simpa using T.neg_mem ih
    | mul _ _ hx hy ix iy => simpa only [Derivation.leibniz, smul_eq_mul] using T.add_mem (T.mul_mem hx iy) (T.mul_mem hy ix)
  have integral_cc : T ≤ (Int.castRingHom ℚ).range.comap (constantCoeff (R := ℚ)) := Subring.closure_le.2 fun x hx => by
    rcases (by simpa using hx : x = A ∨ x = B ∨ x = U) with rfl | rfl | rfl
    · exact ⟨1, by simp [ha]⟩
    · exact ⟨0, by simp [hb]⟩
    · exact ⟨1, by simp [hu]⟩
  have derivs : ∀ i, (derivative ℚ)^[i] A ∈ T := fun i => by
    induction i with
    | zero => exact aT
    | succ i hi => rw [Function.iterate_succ_apply']; exact stable hi
  obtain ⟨z, hz⟩ := integral_cc (derivs n)
  exact ⟨z, (constantCoeff_iterate_derivative A n).symm.trans hz.symm⟩

private theorem inverse_cube_integral (G : Subring ℚ) (F B U A : ℚ⟦X⟧)
    (hF : ∀ n, coeff n F ∈ G) (f0 : constantCoeff F = 0) (b0 : constantCoeff B = 0)
    (f1 : coeff 1 F = 1 / 2) (inv : F.subst B = X) (u : 2 * derivative ℚ F = U) (a : A = U.subst B * (1 - B ^ 2)) :
    ∀ n, coeff n (A ^ 3) ∈ G := by
  let F₀ := F.toSubring G hF
  have f₀ : constantCoeff F₀ = 0 := Subtype.ext (by simpa [F₀] using f0)
  have unit : IsUnit (coeff 1 F₀) := isUnit_iff_exists_inv.2 ⟨2, Subtype.ext (by change (↑(coeff 1 F₀) : ℚ) * 2 = 1; simp [F₀, f1])⟩
  let J := F₀.substInvOfIsUnit unit
  have lift : PowerSeries.map G.subtype F₀ = F := by ext n; simp [F₀]
  have mapped_subst (P Q : G⟦X⟧) (hq : HasSubst Q) :
      PowerSeries.map G.subtype (P.subst Q) = (PowerSeries.map G.subtype P).subst (PowerSeries.map G.subtype Q) :=
    PowerSeries.map_subst (h := G.subtype) hq P
  have jf : (PowerSeries.map G.subtype J).subst F = X := by
    have w := congrArg (PowerSeries.map G.subtype) (F₀.subst_substInvOfIsUnit_left f₀ unit)
    rwa [mapped_subst J F₀ (HasSubst.of_constantCoeff_zero' f₀), map_X, lift] at w
  have eq : PowerSeries.map G.subtype J = B := by
    have hf := HasSubst.of_constantCoeff_zero' f0; have hb := HasSubst.of_constantCoeff_zero' b0
    calc PowerSeries.map G.subtype J = (PowerSeries.map G.subtype J).subst (X : ℚ⟦X⟧) := (X_subst _).symm
      _ = (PowerSeries.map G.subtype J).subst (F.subst B) := by rw [inv]
      _ = PowerSeries.subst B (PowerSeries.subst F (PowerSeries.map G.subtype J)) := (subst_comp_subst_apply (R := ℚ) (S := ℚ) (T := ℚ) hf hb _).symm
      _ = (X : ℚ⟦X⟧).subst B := by rw [jf]
      _ = B := subst_X hb
  let V : G⟦X⟧ := 2 * derivative G F₀
  have v : PowerSeries.map G.subtype V = U := by
    rw [← u]; change PowerSeries.map G.subtype (2 * derivative G F₀) = 2 * derivative ℚ F
    rw [map_mul, map_ofNat]; congr 1; ext n; simp [coeff_derivative, F₀]
  let K : G⟦X⟧ := (V.subst J * (1 - J ^ 2)) ^ 3
  have image : PowerSeries.map G.subtype K = A ^ 3 := by
    dsimp only [K]; rw [map_pow, map_mul, map_sub, map_one, map_pow,
      mapped_subst V J (HasSubst.substInvOfIsUnit F₀ unit), v, eq, a]
  intro n; rw [← image, coeff_map]; exact (coeff n K).property

theorem OMA.solution : type_of% @OMA.S_oeis_a290883.main := by
  intro C S A sol p k n hp hp4 hk
  let B := derivative ℚ A
  obtain ⟨a0, b0, inv, flow, twice⟩ := trajectory sol
  obtain ⟨f0, f1, u0, df, du⟩ := primitive_data
  obtain ⟨fb, form⟩ := identify (B := B) a0 b0 u0 f0 inv flow rfl du df
  let G : Subring ℚ := {
    carrier := {q | ¬ p ∣ q.den}
    zero_mem' := by simpa using hp.not_dvd_one
    one_mem' := by simpa using hp.not_dvd_one
    add_mem' := fun {x y} hx hy h => (hp.dvd_mul.1 (h.trans (Rat.add_den_dvd x y))).elim hx hy
    neg_mem' := fun hx => by simpa only [Set.mem_setOf_eq, Rat.neg_den] using hx
    mul_mem' := fun {x y} hx hy h => (hp.dvd_mul.1 (h.trans (Rat.mul_den_dvd x y))).elim hx hy }
  have qG : coeff (2 * n + 2) (A ^ 3) ∈ G :=
    inverse_cube_integral G primitive B profile A (prim_local p hp hp4) f0 b0 f1 fb df form (2 * n + 2)
  obtain ⟨z, hz⟩ := integral_from_identities A B a0 b0 rfl inv flow (2 * n)
  have conclude (hfac : p ^ k ∣ (2 * n + 2).factorial) : ∃ z : ℤ, OMA.S_oeis_a290883.a A n = (p : ℚ) ^ k * z := by
    obtain ⟨t, ht⟩ := hfac
    have hp6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; interval_cases p <;> norm_num at *
    let q := coeff (2 * n + 2) (A ^ 3)
    let u : ℚ := t * (6 : ℚ)⁻¹ * q
    have hu : ¬ p ∣ u.den := G.mul_mem (G.mul_mem (by simpa [G] using hp.not_dvd_one)
      (by show ¬ p ∣ ((6 : ℚ)⁻¹).den; rw [show ((6 : ℚ)⁻¹).den = 6 by norm_num [Rat.den_inv_of_ne_zero]]; exact hp6)) qG
    have he := congrArg (coeff (R := ℚ) (2 * n)) twice
    rw [show (6 : ℚ⟦X⟧) = PowerSeries.C (R := ℚ) 6 from (map_ofNat (PowerSeries.C (R := ℚ)) 6).symm, coeff_C_mul, coeff_derivative, coeff_derivative] at he
    change q * ((2 * n + 1 : ℕ) + 1 : ℚ) * ((2 * n : ℕ) + 1 : ℚ) = 6 * coeff (2 * n) A at he
    have hval : ((2 * n).factorial : ℚ) * coeff (2 * n) A = (2 * n + 2).factorial * q / 6 := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast at he ⊢; linear_combination -((2 * n).factorial : ℚ) / 6 * he
    have heq : (z : ℚ) = (p : ℚ) ^ k * u := by rw [← hz, hval, ht]; dsimp [u]; push_cast; ring
    have hrat : (z : ℚ) * u.den = (p : ℚ) ^ k * u.num := by rw [heq, mul_assoc, Rat.mul_den_eq_num]
    have hint : z * (u.den : ℤ) = (p : ℤ) ^ k * u.num := by exact_mod_cast hrat
    obtain ⟨s, hs⟩ := ((hp.coprime_iff_not_dvd.2 hu).isCoprime.pow_left).dvd_of_dvd_mul_right ⟨u.num, hint⟩
    exact ⟨s, hz.trans (by exact_mod_cast hs)⟩
  refine ⟨fun size => conclude ?_, conclude⟩
  have h := Nat.prod_factorial_dvd_factorial_sum (range k) (fun _ => p)
  simp only [prod_const, sum_const, card_range, nsmul_eq_mul] at h
  exact ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos le_rfl) k).trans h).trans (Nat.factorial_dvd_factorial (by omega))

end
