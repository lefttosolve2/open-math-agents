import OMAReductions.R_oeis_a228947_R1_H3_R1_H2_R1

-- Reduction oeis-a228947.R1.H3.R1.H2.R1.H2.R1 of step oeis-a228947.R1.H3.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R1_H2_R1

private def geom (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * k + 1), p ^ i

private def phase (p k : ℕ) : ℕ := if p % 3 = 1 ∧ k % 3 = 2 then 2 else 1

private def weight (p k : ℕ) : ℕ :=
  if p % 3 = 1 then
    if k % 3 = 2 then k / 3 + 2 + (p % 9 - 1) / 3 else 2 * (k / 3)
  else k * ((p % 9 + 1) / 3)

private def twos (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2

private def correction (m : ℕ) : ℕ :=
  (twos m).card / 2 + ∑ p ∈ m.primeFactors, weight p (m.factorization p)

private def shiftedProd (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, (p - 1)

private theorem geom_congr {p q k : ℕ} (h : p ≡ q [MOD 9]) : geom p k ≡ geom q k [MOD 9] :=
  Nat.ModEq.sum (fun i _ => h.pow i)

private theorem six_term_table : ∀ p : Fin 9, p.val % 3 ≠ 0 →
    p.val ^ 6 ≡ 1 [MOD 9] ∧
    (∑ i ∈ Finset.range 6, p.val ^ i) ≡ (if p.val % 3 = 1 then 6 else 0) [MOD 9] ∧
    ∀ e : Fin 3, (p.val % 3 = 1 → e.val ≠ 1) →
      geom p.val e.val ≡
        p.val ^ (2 * e.val) * (phase p.val e.val * (1 + 3 * weight p.val e.val)) [MOD 9] := by
  decide +kernel

private theorem geom_step (p k : ℕ) :
    geom p (k + 3) = (∑ i ∈ Finset.range 6, p ^ i) + p ^ 6 * geom p k := by
  unfold geom
  rw [show 2 * (k + 3) + 1 = 6 + (2 * k + 1) by omega, Finset.sum_range_add]
  simp only [pow_add, Finset.mul_sum]

private theorem geom_blocks (p r : ℕ) (hSix : p ^ 6 ≡ 1 [MOD 9]) :
    ∀ t : ℕ, geom p (3 * t + r) ≡
      geom p r + (∑ i ∈ Finset.range 6, p ^ i) * t [MOD 9] := by
  intro t
  induction t with
  | zero => simpa using (Nat.ModEq.refl (n := 9) (geom p r))
  | succ t ih =>
    rw [show 3 * (t + 1) + r = 3 * t + r + 3 by omega, geom_step]
    refine (Nat.ModEq.refl _ |>.add (hSix.mul ih)).trans ?_
    rw [Nat.one_mul]
    exact (congrArg (· % 9) (by ring))

private theorem geom_normalized (p k : ℕ) (hp : p % 3 ≠ 0)
    (hk : p % 3 = 1 → k % 3 ≠ 1) :
    geom p k ≡ p ^ (2 * k) * (phase p k * (1 + 3 * weight p k)) [MOD 9] := by
  have hres : (p % 9) % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide)
  have hmod : p ≡ p % 9 [MOD 9] := (Nat.mod_modEq p 9).symm
  obtain ⟨h6, hBlock, hBase⟩ := six_term_table ⟨p % 9, Nat.mod_lt _ (by decide)⟩
    (by simpa only [hres] using hp)
  have hSix := (hmod.pow 6).trans h6
  have hBlock' : (∑ i ∈ Finset.range 6, p ^ i) ≡ (if p % 3 = 1 then 6 else 0) [MOD 9] :=
    (Nat.ModEq.sum (fun i _ => hmod.pow i)).trans (by simpa only [hres] using hBlock)
  let t := k / 3
  let r := k % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hrmod : r % 3 = r := Nat.mod_eq_of_lt hr
  have hrDiv : r / 3 = 0 := Nat.div_eq_of_lt hr
  have he : k = 3 * t + r := by dsimp [t, r]; omega
  have hG : geom p k ≡ geom p r + (if p % 3 = 1 then 6 else 0) * t [MOD 9] := by
    rw [he]
    exact (geom_blocks p r hSix t).trans ((Nat.ModEq.refl _).add (hBlock'.mul_right t))
  have hP : p ^ (2 * k) ≡ p ^ (2 * r) [MOD 9] := by
    rw [show 2 * k = 6 * t + 2 * r by omega, pow_add, pow_mul]
    simpa only [one_pow, Nat.one_mul] using (hSix.pow t).mul_right (p ^ (2 * r))
  have hBase' := hBase ⟨r, hr⟩ (by simpa only [hres] using hk)
  have hWeight : weight (p % 9) r = weight p r := by simp only [weight, hres, Nat.mod_mod]
  have hPhase : phase (p % 9) r = phase p r := by simp only [phase, hres]
  change geom (p % 9) r ≡
    (p % 9) ^ (2 * r) * (phase (p % 9) r * (1 + 3 * weight (p % 9) r)) [MOD 9] at hBase'
  rw [hPhase, hWeight] at hBase'
  have hSmall : geom p r ≡ p ^ (2 * r) * (phase p r * (1 + 3 * weight p r)) [MOD 9] :=
    (geom_congr hmod).trans (hBase'.trans ((hmod.pow (2 * r)).symm.mul_right _))
  refine hG.trans (?_ : _ ≡ p ^ (2 * k) * (phase p k * (1 + 3 * weight p k)) [MOD 9])
  by_cases hone : p % 3 = 1
  · rw [if_pos hone]
    have hpow3 : p ^ (2 * r) ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show p ≡ 1 [MOD 3] from hone).pow (2 * r)
    have hCorr : 6 * t ≡ p ^ (2 * r) * (6 * t) [MOD 9] := by
      have h := (hpow3.symm.mul_right (2 * t)).mul_left' 3
      convert h using 1 <;> ring
    have hIdentity : phase p r * (1 + 3 * weight p r) + 6 * t =
        phase p k * (1 + 3 * weight p k) := by
      by_cases htwo : r = 2 <;>
        simp only [phase, weight, hone, true_and, if_true, hrmod, hrDiv,
          show k % 3 = r from rfl, htwo, if_false, Nat.mul_zero, Nat.zero_add] <;>
        dsimp [t] <;> ring
    calc
      _ ≡ p ^ (2 * r) * (phase p r * (1 + 3 * weight p r)) + p ^ (2 * r) * (6 * t)
        [MOD 9] := hSmall.add hCorr
      _ ≡ p ^ (2 * r) * (phase p k * (1 + 3 * weight p k)) [MOD 9] := by
        rw [← Nat.mul_add, hIdentity]
      _ ≡ _ [MOD 9] := hP.symm.mul_right _
  · rw [if_neg hone, Nat.zero_mul, Nat.add_zero]
    have hCoef : 1 + 3 * weight p r ≡ 1 + 3 * weight p k [MOD 9] := by
      simp only [weight, if_neg hone]
      let c := (p % 9 + 1) / 3
      change 1 + 3 * (r * c) ≡ 1 + 3 * (k * c) [MOD 9]
      have hEq : 1 + 3 * (k * c) = 1 + 3 * (r * c) + 9 * (t * c) := by rw [he]; ring
      rw [hEq]
      exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 9 _)).symm
    have hphase (j : ℕ) : phase p j = 1 := by simp [phase, hone]
    simp only [hphase, Nat.one_mul] at hSmall ⊢
    exact hSmall.trans (hP.symm.mul hCoef)

private theorem linear_product (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ s, (1 + 3 * f p)) ≡ 1 + 3 * (∑ p ∈ s, f p) [MOD 9] := by
  induction s using Finset.induction_on with
  | empty => simpa using (Nat.ModEq.refl (n := 9) 1)
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    refine ((Nat.ModEq.refl _).mul ih).trans ?_
    have hEq : (1 + 3 * f p) * (1 + 3 * (∑ q ∈ s, f q)) =
        1 + 3 * (f p + ∑ q ∈ s, f q) + 9 * (f p * (∑ q ∈ s, f q)) := by ring
    rw [hEq]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 9 _))

private theorem four_pow_normalized (n : ℕ) : 4 ^ n ≡ 1 + 3 * n [MOD 9] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul_right 4).trans ?_
    rw [show (1 + 3 * n) * 4 = (1 + 3 * (n + 1)) + 9 * n by ring]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 9 _))

private theorem shifted_prod_dvd (m : ℕ) : 3 ^ (twos m).card ∣ shiftedProd m := by
  rw [← Finset.prod_const (s := twos m) 3]
  refine (Finset.prod_dvd_prod_of_dvd (fun _ => 3) (fun p => p - 1) ?_).trans
    (Finset.prod_dvd_prod_of_subset (twos m) m.primeFactors (fun p => p - 1)
      (Finset.filter_subset _ _))
  intro p hp
  have := (Finset.mem_filter.mp hp).2.1
  omega

private theorem necessary_congruence {m : ℕ} (hm : m ≠ 0) (h3 : ¬ 3 ∣ m)
    (hExp : ∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1)
    (heven : Even (twos m).card) (hcount : 2 ≤ (twos m).card)
    (hEq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    3 ∣ correction m := by
  have hMod : ∀ p ∈ m.primeFactors, p % 3 ≠ 0 := by
    intro p hp h
    exact h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mem_primeFactors hp))
  have hSigma : ArithmeticFunction.sigma 1 (m ^ 2) ≡ m ^ 2 * (1 + 3 * correction m) [MOD 9] := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (pow_ne_zero 2 hm), Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
    simp only [Nat.mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hpows := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)] at hpows
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpows
    have h := Nat.ModEq.prod (s := m.primeFactors) fun p hp =>
      geom_normalized p (m.factorization p) (hMod p hp) (hExp p hp)
    rw [Finset.prod_mul_distrib, ← hpows, Finset.prod_mul_distrib] at h
    have hphase : (∏ p ∈ m.primeFactors, phase p (m.factorization p)) = 2 ^ (twos m).card := by
      simp only [phase, Finset.prod_ite, Finset.prod_const, one_pow, Nat.mul_one, twos]
    rw [hphase] at h
    have hEvenDvd := even_iff_two_dvd.mp heven
    have heq : (twos m).card = 2 * ((twos m).card / 2) := by omega
    have hFour : 2 ^ (twos m).card ≡ 1 + 3 * ((twos m).card / 2) [MOD 9] := by
      conv_lhs => rw [heq, pow_mul]
      exact four_pow_normalized _
    refine h.trans (Nat.ModEq.mul_left _ ((hFour.mul (linear_product _ _)).trans ?_))
    unfold correction
    have hr : ∀ a b : ℕ, (1 + 3 * a) * (1 + 3 * b) ≡ 1 + 3 * (a + b) [MOD 9] := by
      intro a b
      rw [show (1 + 3 * a) * (1 + 3 * b) = 1 + 3 * (a + b) + 9 * (a * b) by ring]
      exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 9 _))
    exact hr _ _
  rw [hEq, Nat.mul_add, Nat.mul_one] at hSigma
  have hφ := (Nat.ModEq.add_left_cancel' (m ^ 2) hSigma).symm
  have hprod := Nat.totient_mul_prod_primeFactors (m ^ 2)
  rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)] at hprod
  let P := ∏ p ∈ m.primeFactors, p
  change (Nat.totient (m ^ 2)) * P = m ^ 2 * shiftedProd m at hprod
  have hcong := hφ.mul_right P
  rw [hprod, Nat.mul_assoc] at hcong
  have hcop : Nat.Coprime 3 m := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3
  have hcore := Nat.ModEq.cancel_left_of_coprime ((hcop.pow_left 2).pow_right 2) hcong
  have hC : Nat.Coprime 3 P := Nat.Coprime.prod_right (fun p hp =>
    (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
      (fun hd => h3 (hd.trans (Nat.dvd_of_mem_primeFactors hp))))
  have hd : 9 ∣ shiftedProd m := (pow_dvd_pow 3 hcount).trans (shifted_prod_dvd m)
  have hz := hcore.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  have hz' : 3 * correction m ≡ 0 [MOD 9] :=
    Nat.ModEq.cancel_right_of_coprime (hC.pow_left 2) (by simpa only [Nat.zero_mul] using hz)
  have := Nat.modEq_zero_iff_dvd.mp hz'
  omega

def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬3 ∣ m →
    (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) →
    (twos m).card = 2 → 3 ∣ correction m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬3 ∣ m →
    (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) →
    4 ≤ (twos m).card → Even (twos m).card → 81 ∣ shiftedProd m → 3 ∣ correction m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hOdd hCard h3 hExp ⟨p, hp, hp1, hp2⟩ hEven hEq
  have hp' : p ∈ twos m := Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩
  have hPos := Finset.card_pos.mpr ⟨p, hp'⟩
  have hEven' : Even (twos m).card := hEven
  have hDvd := even_iff_two_dvd.mp hEven'
  have hTwo : 2 ≤ (twos m).card := by omega
  have hResidue := necessary_congruence hOdd.pos.ne' h3 hExp hEven' hTwo hEq
  by_cases hSmall : (twos m).card = 2
  · exact h1 m hOdd hCard h3 hExp hSmall hResidue hEq
  · have hLarge : 4 ≤ (twos m).card := by omega
    have h81 : 81 ∣ shiftedProd m := (pow_dvd_pow 3 hLarge).trans (shifted_prod_dvd m)
    exact h2 m hOdd hCard h3 hExp hLarge hEven' h81 hResidue hEq

end OMA.R_oeis_a228947_R1_H3_R1_H2_R1_H2_R1
