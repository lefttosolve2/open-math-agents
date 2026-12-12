import OMAReductions.R_oeis_a228947_R1_H3_R1_H2_R1

-- Reduction oeis-a228947.R1.H3.R1.H2.R1.H1.R1 of step oeis-a228947.R1.H3.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R1_H1_R1

private def geom (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * k + 1), p ^ i

private def weight (p k : ℕ) : ℕ := if p % 3 = 1 then 2 * (k / 3) else k * ((p % 9 + 1) / 3)

private def exponentSum (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, weight p (m.factorization p)

private def primeProd (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

private def shiftedProd (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, (p - 1)

private theorem geom_congr {p q k : ℕ} (h : p ≡ q [MOD 9]) : geom p k ≡ geom q k [MOD 9] :=
  Nat.ModEq.sum (fun i _ => h.pow i)

private theorem six_term_table : ∀ p : Fin 9, p.val % 3 ≠ 0 →
    p.val ^ 6 ≡ 1 [MOD 9] ∧
    (∑ i ∈ Finset.range 6, p.val ^ i) ≡ (if p.val % 3 = 1 then 6 else 0) [MOD 9] ∧
    ∀ e : Fin 3, p.val % 3 = 2 →
      geom p.val e.val ≡ p.val ^ (2 * e.val) * (1 + 3 * weight p.val e.val) [MOD 9] := by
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
    (hk : p % 3 = 1 → k % 3 = 0) :
    geom p k ≡ p ^ (2 * k) * (1 + 3 * weight p k) [MOD 9] := by
  have hres : (p % 9) % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide)
  have hmod : p ≡ p % 9 [MOD 9] := (Nat.mod_modEq p 9).symm
  obtain ⟨h6, hBlock, hBase⟩ := six_term_table ⟨p % 9, Nat.mod_lt _ (by decide)⟩
    (by simpa only [hres] using hp)
  have hSix := (hmod.pow 6).trans h6
  have hBlock' : (∑ i ∈ Finset.range 6, p ^ i) ≡ (if p % 3 = 1 then 6 else 0) [MOD 9] :=
    (Nat.ModEq.sum (fun i _ => hmod.pow i)).trans (by simpa only [hres] using hBlock)
  let t := k / 3
  let r := k % 3
  have he : k = 3 * t + r := by dsimp [t, r]; omega
  have hG : geom p k ≡ geom p r + (if p % 3 = 1 then 6 else 0) * t [MOD 9] := by
    rw [he]
    exact (geom_blocks p r hSix t).trans ((Nat.ModEq.refl _).add (hBlock'.mul_right t))
  have hP : p ^ (2 * k) ≡ p ^ (2 * r) [MOD 9] := by
    rw [show 2 * k = 6 * t + 2 * r by omega, pow_add, pow_mul]
    simpa only [one_pow, Nat.one_mul] using (hSix.pow t).mul_right (p ^ (2 * r))
  refine hG.trans (?_ : _ ≡ p ^ (2 * k) * (1 + 3 * weight p k) [MOD 9])
  by_cases hone : p % 3 = 1
  · have hr : r = 0 := hk hone
    rw [if_pos hone, hr, weight, if_pos hone]
    have hP' : p ^ (2 * k) ≡ 1 [MOD 9] := by simpa only [hr, Nat.mul_zero, pow_zero] using hP
    have hg0 : geom p 0 = 1 := by simp [geom]
    have hEq : geom p 0 + 6 * t = 1 * (1 + 3 * (2 * (k / 3))) := by
      rw [hg0]
      dsimp [t]
      ring
    exact (congrArg (· % 9) hEq).trans (hP'.symm.mul_right _)
  · rw [if_neg hone, Nat.zero_mul, Nat.add_zero]
    have htwo : p % 3 = 2 := by omega
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have hBase' := hBase ⟨r, hr⟩ (by simpa only [hres] using htwo)
    have hWeight : weight (p % 9) r = weight p r := by
      simp only [weight, hres, Nat.mod_mod]
    change geom (p % 9) r ≡ (p % 9) ^ (2 * r) * (1 + 3 * weight (p % 9) r) [MOD 9] at hBase'
    rw [hWeight] at hBase'
    have hCoef : 1 + 3 * weight p r ≡ 1 + 3 * weight p k [MOD 9] := by
      simp only [weight, if_neg hone]
      let c := (p % 9 + 1) / 3
      change 1 + 3 * (r * c) ≡ 1 + 3 * (k * c) [MOD 9]
      have hEq : 1 + 3 * (k * c) = 1 + 3 * (r * c) + 9 * (t * c) := by
        rw [he]
        ring
      rw [hEq]
      exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 9 _)).symm
    exact (geom_congr hmod).trans <| hBase'.trans <|
      ((hmod.pow (2 * r)).symm.trans hP.symm).mul hCoef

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

private theorem necessary_congruence {m : ℕ} (hm : m ≠ 0) (h3 : ¬ 3 ∣ m)
    (hExp : ∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 = 0)
    (hEq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    3 * exponentSum m * primeProd m ≡ shiftedProd m [MOD 9] := by
  have hMod : ∀ p ∈ m.primeFactors, p % 3 ≠ 0 := by
    intro p hp h
    exact h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mem_primeFactors hp))
  have hSigma : ArithmeticFunction.sigma 1 (m ^ 2) ≡ m ^ 2 * (1 + 3 * exponentSum m) [MOD 9] := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (pow_ne_zero 2 hm), Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
    simp only [Nat.mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hpows := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)] at hpows
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpows
    have h := Nat.ModEq.prod (s := m.primeFactors) fun p hp =>
      geom_normalized p (m.factorization p) (hMod p hp) (hExp p hp)
    rw [Finset.prod_mul_distrib, ← hpows] at h
    exact h.trans ((linear_product m.primeFactors (fun p => weight p (m.factorization p))).mul_left (m ^ 2))
  rw [hEq, Nat.mul_add, Nat.mul_one] at hSigma
  have hφ := (Nat.ModEq.add_left_cancel' (m ^ 2) hSigma).symm.mul_right (primeProd m)
  have hprod := Nat.totient_mul_prod_primeFactors (m ^ 2)
  rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)] at hprod
  change (Nat.totient (m ^ 2)) * primeProd m = m ^ 2 * shiftedProd m at hprod
  rw [hprod, Nat.mul_assoc] at hφ
  have hcop : Nat.Coprime 3 m := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3
  exact Nat.ModEq.cancel_left_of_coprime ((hcop.pow_left 2).pow_right 2) hφ

def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 = 0) →
    9 ∣ shiftedProd m → 3 ∣ exponentSum m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m p : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    p ∈ m.primeFactors → (p % 9 = 4 ∨ p % 9 = 7) →
    (∀ q ∈ m.primeFactors, q % 3 = 1 → q = p) → m.factorization p % 3 = 0 →
    3 * exponentSum m * primeProd m ≡ shiftedProd m [MOD 9] →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hOdd hCard h3 hExists hExp hEq
  have hc := necessary_congruence hOdd.pos.ne' h3 hExp hEq
  by_cases h9 : 9 ∣ shiftedProd m
  · have hcop : Nat.Coprime 3 (primeProd m) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
        (fun hd => h3 (dvd_trans hd (Nat.dvd_of_mem_primeFactors hp)))
    have hz := hc.trans (Nat.modEq_zero_iff_dvd.mpr h9)
    have hz' : 3 * exponentSum m ≡ 0 [MOD 9] :=
      Nat.ModEq.cancel_right_of_coprime (hcop.pow_left 2) (by simpa only [Nat.zero_mul] using hz)
    exact h1 m hOdd hCard h3 hExists hExp h9 (by have := Nat.modEq_zero_iff_dvd.mp hz'; omega) hEq
  · obtain ⟨p, hp, hp1⟩ := hExists
    have hD : ¬ 9 ∣ p - 1 := fun h => h9 (h.trans (Finset.dvd_prod_of_mem (fun q => q - 1) hp))
    have hUnique : ∀ q ∈ m.primeFactors, q % 3 = 1 → q = p := by
      intro q hq hq1
      by_contra hne
      have hq' := Finset.mem_erase.mpr ⟨hne, hq⟩
      have hd : (p - 1) * (q - 1) ∣ shiftedProd m := by
        unfold shiftedProd
        rw [← Finset.mul_prod_erase _ (fun q => q - 1) hp]
        exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun q => q - 1) hq')
      have h3p : 3 ∣ p - 1 := by omega
      have h3q : 3 ∣ q - 1 := by omega
      exact h9 ((mul_dvd_mul h3p h3q).trans hd)
    exact h2 m p hOdd hCard h3 hp (by omega) hUnique (hExp p hp hp1) hc hEq

end OMA.R_oeis_a228947_R1_H3_R1_H2_R1_H1_R1
