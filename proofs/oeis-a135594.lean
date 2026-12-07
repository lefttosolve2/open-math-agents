import OMAStatements.S_oeis_a135594

namespace OMA.S_oeis_a135594
open scoped Polynomial PowerSeries
open Finset PowerSeries
noncomputable section

private abbrev P := Polynomial ℚ
private abbrev S := PowerSeries ℚ
private abbrev T := PowerSeries P
private abbrev Xp : P := Polynomial.X
private abbrev Cp := Polynomial.C (R := ℚ)
private abbrev Xs : S := PowerSeries.X

section Alg
variable {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']

private def E (a : R) : PowerSeries R := rescale a (exp R)
private lemma E_add (a b : R) : E (a + b) = E a * E b := (exp_mul_exp_eq_exp_add a b).symm
private lemma E_0 : E (0 : R) = 1 := by simp [E, rescale_zero]
private lemma cfE (a : R) (n : ℕ) : coeff n (E a) = algebraMap ℚ R (1 / (n.factorial : ℚ)) * a ^ n := by
  simp [E, coeff_rescale, coeff_exp, mul_comm]
private lemma mapE (f : R →+* R') (a : R) : PowerSeries.map f (E a) = E (f a) := by
  simp only [E, ← rescale_map, map_exp]

private def qE (a : R) := E (-4 * a)
private def J (a : R) : PowerSeries R := PowerSeries.mk fun n => -coeff (n + 1) (qE a)

private lemma XJ (a : R) : J a * PowerSeries.X = 1 - qE a := by
  ext n; cases n with
  | zero => simp [coeff_zero_mul_X, ← coeff_zero_eq_constantCoeff, qE, cfE]
  | succ n => simp [coeff_succ_mul_X, J]

private lemma qEa (a b : R) : qE (a + b) = qE a * qE b := by simp only [qE, mul_add, E_add]

private lemma Ja (a b : R) : J (a + b) = J a + qE a * J b := by
  have h : J (a + b) * PowerSeries.X = (J a + qE a * J b) * PowerSeries.X := by
    rw [add_mul, mul_assoc, XJ, XJ, XJ, qEa]; ring
  ext n; simpa only [coeff_succ_mul_X] using congrArg (coeff (n + 1)) h

private lemma mapqE (f : R →+* R') (a : R) : PowerSeries.map f (qE a) = qE (f a) := by
  unfold qE; rw [mapE]; congr 1; simp [show f 4 = 4 from map_natCast f 4]

private lemma mapJ (f : R →+* R') (a : R) : PowerSeries.map f (J a) = J (f a) := by
  ext n; simp only [J, coeff_map, coeff_mk, map_neg]; rw [← coeff_map, mapqE]
end Alg

private def lS : S →+* T := PowerSeries.map Polynomial.C
private def mS : S := (1 + E (1 : ℚ))⁻¹
private def mom (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n mS
private def A : P →ₗ[ℚ] ℚ := Polynomial.lsum fun n => (mom n) • LinearMap.id
private def M (f : T) : S := PowerSeries.mk fun n => A (coeff n f)
private def sh : P →+* P := Polynomial.compRingHom (Xp + 1)
private def ev : P →+* ℚ := Polynomial.evalRingHom 0
private def Sh : T →+* T := PowerSeries.map sh
private def Ev : T →+* S := PowerSeries.map ev

private lemma AC (r : ℚ) (p : P) : A (Cp r * p) = r * A p := by
  rw [← Polynomial.smul_eq_C_mul, A.map_smul]; rfl
private lemma Msub (f g : T) : M (f - g) = M f - M g := by ext n; simp [M]
private lemma Mlm (f : S) (g : T) : M (lS f * g) = f * M g := by
  ext n; simp only [M, coeff_mk, coeff_mul, map_sum, lS, coeff_map, AC]
private lemma MEc (p : P) (n : ℕ) : coeff n (M (E p)) = A (p ^ n) / (n.factorial : ℚ) := by
  rw [M, coeff_mk, cfE]; change A (Cp (1 / (n.factorial : ℚ)) * p ^ n) = _; rw [AC]; ring

private lemma fundS (f : T) : M f + M (Sh f) = Ev f := by
  have fund (p : P) : A p + A (sh p) = ev p := by
    have mEX : M (E Xp) = mS := by
      ext n; rw [MEc, show A (Xp ^ n) = mom n by
        rw [← Polynomial.monomial_one_right_eq_X_pow]; simp [A, Polynomial.lsum_apply, Polynomial.sum_monomial_index], mom]
      field_simp
    have law : M (E Xp) + M (E (Xp + 1)) = 1 := by
      rw [show (Xp + 1 : P) = 1 + Xp by ring, E_add,
        show E (1 : P) = lS (E (1 : ℚ)) by dsimp [lS]; rw [mapE, map_one],
        Mlm, mEX, ← one_add_mul, mS]
      exact PowerSeries.mul_inv_cancel _ (by simp [E])
    have bs (n : ℕ) : A (Xp ^ n) + A (sh (Xp ^ n)) = ev (Xp ^ n) := by
      have h := congrArg (coeff n) law
      simp only [map_add, MEc, coeff_one] at h
      rw [map_pow sh, show sh Xp = Xp + 1 by simp [sh], map_pow ev, show ev Xp = 0 by simp [ev]]
      cases n with
      | zero => simpa using h
      | succ n =>
        simp only [Nat.succ_ne_zero, if_false, zero_pow (Nat.succ_ne_zero n)] at h ⊢
        field_simp at h; simpa using h
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add] at *; linarith
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, AC, map_mul sh, map_mul ev,
        show sh (Cp r) = Cp r by simp [sh], AC, show ev (Cp r) = r by simp [ev]]
      linear_combination r * bs n
  ext n; simpa only [M, coeff_mk, map_add, Sh, Ev, coeff_map] using fund (coeff n f)

private def ag (h : ℕ) : P := Xp + (h : P)
private def B : T := E (-2 * Xp * (Xp + 1))
private def V : ℕ → T | 0 => 1 | h + 1 => V h * J (ag (h + 1))
private def dn : ℕ → S | 0 => 1 | h + 1 => dn h * J (h + 1 : ℚ)
private def U (h : ℕ) : S := M (B * V h)
private def G : ℕ → S | 0 => 1 | h + 1 => U h * (dn h)⁻¹

private lemma shB : Sh B = B * qE (ag 1) := by
  rw [Sh, B, mapE, qE, ← E_add]; congr 1; simp [sh, ag]; ring
private lemma evB : Ev B = 1 := by rw [Ev, B, mapE]; simp [ev, E_0]
private lemma Vev (h : ℕ) : Ev (V h) = dn h := by
  induction h with
  | zero => simp [V, dn]
  | succ h ih => rw [V, dn, map_mul, ih, Ev, mapJ]; simp [ag, ev]
private lemma dnU (h : ℕ) : IsUnit (dn h) := by
  induction h with
  | zero => exact isUnit_one
  | succ h ih =>
    refine ih.mul (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_))
    rw [← coeff_zero_eq_constantCoeff]; simp [J, qE, cfE]; positivity

private lemma Grec (h : ℕ) : G h = 2 * G (h + 1) - (1 - qE (h + 1 : ℚ)) * G (h + 2) := by
  have gv (k : ℕ) : dn k * G (k + 1) = U k := by
    rw [G, mul_left_comm, PowerSeries.mul_inv_cancel _ (isUnit_iff_ne_zero.mp (isUnit_constantCoeff _ (dnU k))), mul_one]
  have ts (k : ℕ) : B * V k * qE (ag (k + 1)) = B * V k - lS Xs * (B * V (k + 1)) := by
    rw [V, show lS Xs = PowerSeries.X by simp [lS]]; linear_combination (B * V k) * XJ (ag (k + 1))
  rw [← XJ]; cases h with
  | zero =>
    have f := fundS B; rw [shB, evB] at f
    have h0 := congrArg M (ts 0); simp only [V, mul_one] at h0 f; rw [Msub, Mlm] at h0
    have ub : 1 = 2 * U 0 - Xs * U 1 := by simp only [U, V, mul_one]; linear_combination -f + h0
    have g0 := gv 0; have g1 := gv 1; simp only [dn, one_mul] at g0 g1
    change 1 = 2 * G 1 - J (0 + 1 : ℚ) * Xs * G 2; rw [g0]; linear_combination ub + Xs * g1
  | succ h =>
    have vsh : ∀ k, Sh (V k) * J (ag 1) = V (k + 1) := fun k => by
      induction k with
      | zero => simp [V]
      | succ k ih =>
        rw [V, map_mul, show Sh (J (ag (k + 1))) = J (ag ((k + 1) + 1)) by
          rw [Sh, mapJ]; congr 1; simp [ag, sh]; ring, mul_right_comm, ih]; rfl
    let Z := B * V (h + 1) - lS (J (h + 1 : ℚ)) * (B * V h)
    have ez : Ev Z = 0 := by
      simp only [Z, map_sub, map_mul, evB, one_mul, Vev, dn,
        show Ev (lS (J (h + 1 : ℚ))) = J (h + 1 : ℚ) by ext n; simp [Ev, lS, ev]]; ring
    have subZ : Z = B * V h * (qE (h + 1 : P) * J Xp) := by
      dsimp only [Z]; rw [V, show ag (h + 1) = (h + 1 : P) + Xp by simp [ag]; ring, Ja, show lS (J (h + 1 : ℚ)) = J (Cp (h + 1)) from mapJ _ _]
      simp; ring
    have sz : Sh Z = B * V (h + 1) * qE (ag (h + 2)) := by
      rw [subZ, map_mul, map_mul, map_mul, shB,
        show Sh (J Xp) = J (ag 1) by rw [Sh, mapJ]; simp [sh, ag],
        show Sh (qE (h + 1 : P)) = qE (h + 1 : P) by rw [Sh, mapqE]; simp,
        ← vsh, show ag (h + 2) = ag 1 + (h + 1 : P) by simp [ag]; ring, qEa (ag 1) (h + 1 : P)]
      ring
    have f := fundS Z; rw [sz, ez, ts] at f; unfold Z at f; simp only [Msub, Mlm] at f
    have us : J (h + 1 : ℚ) * U h = 2 * U (h + 1) - Xs * U (h + 2) := by
      change J (h + 1 : ℚ) * M (B * V h) = 2 * M (B * V (h + 1)) - Xs * M (B * V (h + 2))
      linear_combination -f
    apply mul_left_cancel₀ (dnU (h + 1)).ne_zero
    rw [← gv h, ← gv (h + 1), ← gv (h + 2)] at us
    simp only [dn] at us ⊢; push_cast at us ⊢; linear_combination us

private def Y : P := 2 * Xp + 1

private lemma xform (n : ℕ) : coeff n (2 * eExp (-1) * G 1) = seq n / (n.factorial : ℚ) := by
  let H : S := M (E Y)
  have hyp : (E (1 : ℚ) + E (-1 : ℚ)) * H = 1 := by
    have f := fundS (E Y)
    have s : Sh (E Y) = lS (E (2 : ℚ)) * E Y := by
      rw [Sh, mapE, lS, mapE, ← E_add]; congr 1
      simp [sh, Y, show Cp 2 = (2 : P) from map_natCast Cp 2]; ring
    have v : Ev (E Y) = E (1 : ℚ) := by rw [Ev, mapE]; simp [ev, Y]
    rw [s, v, Mlm] at f
    have e1 : E (-1 : ℚ) * E (1 : ℚ) = 1 := by rw [← E_add]; norm_num [E_0]
    have e2 : E (-1 : ℚ) * E (2 : ℚ) = E 1 := by rw [← E_add]; norm_num
    change H + E (2 : ℚ) * H = E (1 : ℚ) at f
    linear_combination E (-1 : ℚ) * f - H * e2 + e1
  let ι : ℚ →+* ℂ := algebraMap ℚ ℂ
  let lC : S →+* PowerSeries ℂ := PowerSeries.map ι
  let rot : S →+* PowerSeries ℂ := (rescale Complex.I).comp lC
  have cR (p : S) (k : ℕ) : coeff k (rot p) = Complex.I ^ k * ι (coeff k p) := by simp [rot, lC, coeff_rescale]
  have cosR : rot (E (1 : ℚ) + E (-1 : ℚ)) = 2 * lC (PowerSeries.cos ℚ) := by
    ext k; rw [cR, two_mul, map_add, map_add, cfE, cfE]
    simp only [lC, coeff_map, ← map_add, PowerSeries.cos]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega, pow_mul, Complex.I_sq]; simp [ι, neg_one_pow_eq_pow_mod_two]; ring
    · simp [ι, Nat.not_even_bit1, neg_one_pow_eq_pow_mod_two]
  have secR : 2 * rot H = lC (PowerSeries.cos ℚ)⁻¹ := by
    have law := congrArg rot hyp; rw [map_mul, map_one, cosR] at law
    have pr := congrArg lC (PowerSeries.mul_inv_cancel (PowerSeries.cos ℚ) (by rw [← coeff_zero_eq_constantCoeff]; simp [PowerSeries.cos]))
    rw [map_mul, map_one] at pr
    exact mul_left_cancel₀ (a := lC (PowerSeries.cos ℚ)) (fun z => by rw [z, zero_mul] at pr; exact zero_ne_one pr) (by linear_combination law - pr)
  have secM (j : ℕ) : 2 * A (Y ^ (2 * j)) = (-1 : ℚ) ^ j * secant j := by
    have e := congrArg (coeff (2 * j)) secR
    rw [two_mul (rot H), map_add, cR, pow_mul, Complex.I_sq] at e
    simp only [H, MEc, lC, coeff_map] at e
    have x : (-1 : ℚ) ^ j * (A (Y ^ (2 * j)) / (2 * j).factorial) + (-1 : ℚ) ^ j * (A (Y ^ (2 * j)) / (2 * j).factorial) =
        coeff (2 * j) (PowerSeries.cos ℚ)⁻¹ := ι.injective (by simpa only [map_add, map_mul, map_pow, map_neg, map_one] using e)
    have sg : ((-1 : ℚ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [secant]; field_simp at x
    linear_combination (-1 : ℚ) ^ j * x - 2 * A (Y ^ (2 * j)) * sg
  let F : P := Cp (-1 / 2 : ℚ) * (Y ^ 2 + 1)
  have e : eExp (-1) * G 1 = M (E F) := by
    rw [show G 1 = M B by simp [G, U, dn, V], ← Mlm]; congr 1
    rw [lS, B, show eExp (-1) = E (-1 : ℚ) from rfl, mapE, ← E_add]; congr 1
    have ch : 2 * Cp (-1 / 2 : ℚ) = (-1 : P) := by rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    dsimp only [F, Y]; simp only [map_neg, map_one]
    linear_combination -(2 * Xp ^ 2 + 2 * Xp + 1) * ch
  have pe : A ((Y ^ 2 + 1) ^ n) = ∑ i ∈ range (n + 1), (n.choose i : ℚ) * A (Y ^ (2 * i)) := by
    rw [add_pow, map_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, ← pow_mul]; rw [mul_comm, ← map_natCast Cp (n.choose i), AC]
  have wt : 2 * (-1 / 2 : ℚ) ^ n * (∑ i ∈ range (n + 1), (n.choose i : ℚ) * A (Y ^ (2 * i))) = seq n := by
    rw [seq, div_pow]; refine (eq_div_iff (by positivity : (2 : ℚ) ^ n ≠ 0)).mpr ?_
    have h : 2 * ((-1 : ℚ) ^ n / 2 ^ n) * (∑ i ∈ range (n + 1), (n.choose i : ℚ) * A (Y ^ (2 * i))) * 2 ^ n =
        2 * (-1 : ℚ) ^ n * (∑ i ∈ range (n + 1), (n.choose i : ℚ) * A (Y ^ (2 * i))) := by field_simp
    rw [h, mul_sum]; refine sum_congr rfl fun i hi => ?_
    have sc : (-1 : ℚ) ^ n * (-1) ^ i = (-1) ^ (n - i) := by
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show (-1 : ℚ) ^ n = (-1) ^ (n - i) * (-1) ^ i by rw [← pow_add, Nat.sub_add_cancel hi'],
        mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℚ) ^ n * (n.choose i : ℚ) * secM i + (n.choose i : ℚ) * secant i * sc
  rw [mul_assoc, e, two_mul (M (E F)), map_add, MEc,
    show A (F ^ n) = (-1 / 2 : ℚ) ^ n * (∑ i ∈ range (n + 1), (n.choose i : ℚ) * A (Y ^ (2 * i))) by
      dsimp only [F]; rw [mul_pow, ← map_pow Cp, AC, pe], ← wt]
  ring

private lemma cfStab (n : ℕ) : coeff n (2 * eExp (-1) * cfTail n 0) = coeff n (2 * eExp (-1) * G 1) := by
  have e1 (a : ℚ) : constantCoeff (E a) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [E, coeff_rescale, coeff_exp]
  have c2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]; norm_num
  have td (d h : ℕ) : (X : ℚ⟦X⟧) ^ (d + 1) ∣ cfTail d h * G h - G (h + 1) := by
    induction d generalizing h with
    | zero =>
      rw [pow_one, X_dvd_iff]
      have hh := congrArg (constantCoeff (R := ℚ)) (Grec h)
      simp [qE, e1, c2] at hh
      simp [cfTail, hh]
    | succ d ih =>
      let B := 1 - eExp (-4 * (h + 1 : ℚ)); let f := cfTail d (h + 1); let u := 2 - B * f
      have hB : constantCoeff B = 0 := by
        dsimp [B]; rw [map_sub, map_one, show eExp (-4 * (h + 1 : ℚ)) = E (-4 * (h + 1 : ℚ)) from rfl, e1, sub_self]
      have hI : u⁻¹ * u = 1 := by rw [mul_comm, PowerSeries.mul_inv_cancel u (by simp [u, hB, c2])]
      change (X : ℚ⟦X⟧) ^ (d + 1 + 1) ∣ u⁻¹ * G h - G (h + 1)
      have eq : u⁻¹ * G h - G (h + 1) = u⁻¹ * (B * (f * G (h + 1) - G (h + 2))) := by
        calc _ = u⁻¹ * (G h - u * G (h + 1)) := by rw [mul_sub, ← mul_assoc, hI, one_mul]
          _ = _ := by rw [Grec h]; dsimp [u, B, f, qE, E, eExp]; ring
      rw [eq, pow_succ']; exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr hB) (ih (h + 1))) _
  have hh := td n 0; rw [show G 0 = 1 from rfl, mul_one] at hh
  have hc := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hh (2 * eExp (-1))) n (Nat.lt_succ_self n)
  rwa [mul_sub, map_sub, sub_eq_zero] at hc

private def secV : List ℕ := [1, 1, 5, 61, 1385, 50521, 2702765, 199360981, 19391512145, 2404879675441, 370371188237525, 69348874393137901, 15514534163557086905, 4087072509293123892361, 1252259641403629865468285, 441543893249023104553682821, 177519391579539289436664789665, 80723299235887898062168247453281, 41222060339517702122347079671259045, 23489580527043108252017828576198947741, 14851150718114980017877156781405826684425, 10364622733519612119397957304745185976310201]
private def cosA (j : ℕ) : ℚ := if j % 2 = 0 then (-1 : ℚ) ^ (j / 2) / (j.factorial : ℚ) else 0
private def secA (j : ℕ) : ℚ := if j % 2 = 0 then (secV[j / 2]?.getD 0 : ℚ) / (j.factorial : ℚ) else 0

private lemma certRow (n : Fin 43) : ∑ k ∈ range (n.val + 1), cosA k * secA (n.val - k) = if n.val = 0 then 1 else 0 := by
  have rows : ∀ j : Fin 43, ∑ k ∈ range (j.val + 1), cosA k * secA (j.val - k) = if j.val = 0 then 1 else 0 := by
    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 1000000 in
    decide +kernel
  exact rows n

private lemma secMod : seq 1 = 0 ∧ ∃ m : ℤ, seq 21 = (m : ℚ) ∧ m % 25 = 20 := by
  have cA (j : ℕ) : coeff j (PowerSeries.cos ℚ) = cosA j := by simp [PowerSeries.cos, cosA, Nat.even_iff]
  have sAg : (X : ℚ⟦X⟧) ^ 43 ∣ (PowerSeries.cos ℚ)⁻¹ - PowerSeries.mk secA := by
    have hp : (X : ℚ⟦X⟧) ^ 43 ∣ 1 - PowerSeries.cos ℚ * PowerSeries.mk secA := X_pow_dvd_iff.mpr fun j hj => by
      rw [map_sub, sub_eq_zero, coeff_one, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa only [cA, coeff_mk] using (certRow ⟨j, hj⟩).symm
    have hh := dvd_mul_of_dvd_right hp (PowerSeries.cos ℚ)⁻¹
    rwa [mul_sub, mul_one, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff_apply, cA]; norm_num [cosA]), one_mul] at hh
  have hv (n : ℕ) (hn : n ≤ 21) : seq n = (∑ i ∈ range (n + 1), (-1 : ℚ) ^ (n - i) * (n.choose i : ℚ) * (secV[i]?.getD 0 : ℚ)) / 2 ^ n := by
    unfold seq; congr 1; refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 21 := by have := mem_range.mp hi; omega
    have hc := X_pow_dvd_iff.mp sAg (2 * i) (by omega)
    rw [map_sub, sub_eq_zero, coeff_mk] at hc
    rw [secant, hc, show secA (2 * i) = (secV[i]?.getD 0 : ℚ) / ((2 * i).factorial : ℚ) by simp [secA, show (2 * i) / 2 = i by omega]]
    field_simp
  rw [hv 1 (by decide), hv 21 (by decide)]
  exact ⟨by decide +kernel, 4795850293421766287309338534240208820, by decide +kernel, by decide⟩

end
end OMA.S_oeis_a135594

theorem OMA.solution : type_of% @OMA.S_oeis_a135594.main := by
  refine ⟨fun n => (OMA.S_oeis_a135594.cfStab n).trans (OMA.S_oeis_a135594.xform n), OMA.S_oeis_a135594.secMod, ?_⟩
  rintro ⟨d, ⟨k, hk⟩, hp⟩
  rw [show Nat.totient 25 = 20 by decide] at hk
  have it : ∀ j, ∃ z : ℤ, OMA.S_oeis_a135594.seq (1 + d * j) = OMA.S_oeis_a135594.seq 1 + 25 * (z : ℚ) := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := hp (1 + d * j) (by omega)
      exact ⟨a + b, by rw [Nat.mul_succ, ← Nat.add_assoc, hb, ha, Int.cast_add]; ring⟩
  obtain ⟨z, hz⟩ := it k; obtain ⟨h1, m, hm, hmod⟩ := OMA.S_oeis_a135594.secMod
  rw [← hk, h1, show 1 + 20 = 21 by decide, hm, zero_add] at hz
  have : m = 25 * z := by exact_mod_cast hz
  omega
