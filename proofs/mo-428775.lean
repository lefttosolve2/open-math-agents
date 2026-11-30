import OMAStatements.S_mo_428775
import Mathlib

open Polynomial

namespace Sol428775

open OMA.S_mo_428775

variable {F : Type*} [Field F]

noncomputable def A (K : Type*) [Field K] (k m : ℕ) : ℕ :=
  Nat.card {p : K[X] // p.Monic ∧ p.natDegree = m ∧ IsKFree k p}

lemma cardM [Fintype F] (m : ℕ) :
    Nat.card {p : F[X] // p.Monic ∧ p.natDegree = m} = Fintype.card F ^ m := by
  rw [Nat.card_congr ((Polynomial.monicEquivDegreeLT m).trans
    (Polynomial.degreeLTEquiv F m).toEquiv)]
  simp [Nat.card_eq_fintype_card]

lemma finM [Fintype F] (m : ℕ) : Finite {p : F[X] // p.Monic ∧ p.natDegree = m} :=
  Finite.of_equiv _ ((Polynomial.monicEquivDegreeLT m).trans
    (Polynomial.degreeLTEquiv F m).toEquiv).symm

lemma finK [Fintype F] (k m : ℕ) :
    Finite {p : F[X] // p.Monic ∧ p.natDegree = m ∧ IsKFree k p} := by
  have := finM (F := F) m
  exact Finite.of_injective
    (fun p => (⟨p.1, p.2.1, p.2.2.1⟩ : {p : F[X] // p.Monic ∧ p.natDegree = m}))
    (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))

lemma exist (k : ℕ) (hk : 1 ≤ k) : ∀ (N : ℕ) (p : F[X]), p.natDegree = N → p.Monic →
    ∃ d s : F[X], d.Monic ∧ s.Monic ∧ IsKFree k s ∧ p = d ^ k * s := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hN hp
    by_cases hf : IsKFree k p
    · exact ⟨1, p, monic_one, hp, hf, by simp⟩
    · unfold IsKFree at hf
      push Not at hf
      obtain ⟨e, he, hu⟩ := hf
      have e0 : e ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega), zero_dvd_iff] at he
        exact hp.ne_zero he
      have hm : (e * C e.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv e0
      have hunit : IsUnit (C e.leadingCoeff⁻¹) :=
        isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 e0)))
      generalize hc : C e.leadingCoeff⁻¹ = c at hm hunit
      have hdv : (e * c) ^ k ∣ p := by
        rw [mul_pow]
        exact (IsUnit.mul_right_dvd (hunit.pow k)).2 he
      have hpos : 0 < (e * c).natDegree := by
        rcases Nat.eq_zero_or_pos (e * c).natDegree with h | h
        · have h2 : (e * c).leadingCoeff = 1 := hm
          rw [Polynomial.leadingCoeff, h] at h2
          have h1 : e * c = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h, h2, map_one]
          have h3 : IsUnit (e * c) := by
            rw [h1]; exact isUnit_one
          exact absurd (isUnit_of_mul_isUnit_left h3) hu
        · exact h
      obtain ⟨r, hr⟩ := hdv
      have hrm : r.Monic := (hm.pow k).of_mul_monic_left (hr ▸ hp)
      have hdeg : p.natDegree = k * (e * c).natDegree + r.natDegree := by
        conv_lhs => rw [hr]
        rw [(hm.pow k).natDegree_mul hrm, natDegree_pow]
      have : 0 < k * (e * c).natDegree := Nat.mul_pos (by omega) hpos
      obtain ⟨d, s, hd, hs, hsf, h⟩ := ih r.natDegree (by omega) r rfl hrm
      refine ⟨e * c * d, s, hm.mul hd, hs, hsf, ?_⟩
      rw [hr, h, mul_pow (e * c) d, mul_assoc]

lemma uniq (k : ℕ) (d1 d2 s1 s2 : F[X]) (h1 : d1.Monic) (h2 : d2.Monic)
    (f1 : IsKFree k s1) (f2 : IsKFree k s2) (h : d1 ^ k * s1 = d2 ^ k * s2) :
    d1 = d2 ∧ s1 = s2 := by
  classical
  have g0 : gcd d1 d2 ≠ 0 := fun hg => h1.ne_zero ((gcd_eq_zero_iff _ _).1 hg).1
  obtain ⟨a, ha⟩ := gcd_dvd_left d1 d2
  obtain ⟨b, hb⟩ := gcd_dvd_right d1 d2
  have hc : IsCoprime a b := by
    have := isCoprime_div_gcd_div_gcd (p := d1) (q := d2) h2.ne_zero
    have ea : d1 / gcd d1 d2 = a := by
      conv_lhs => arg 1; rw [ha]
      exact mul_div_cancel_left₀ a g0
    have eb : d2 / gcd d1 d2 = b := by
      conv_lhs => arg 1; rw [hb]
      exact mul_div_cancel_left₀ b g0
    rwa [ea, eb] at this
  generalize gcd d1 d2 = g at g0 ha hb
  have h' : a ^ k * s1 = b ^ k * s2 := by
    apply mul_left_cancel₀ (pow_ne_zero k g0)
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← ha, ← hb]
    exact h
  have ua : IsUnit a := f2 a ((hc.pow (m := k) (n := k)).dvd_of_dvd_mul_left ⟨s1, h'.symm⟩)
  have ub : IsUnit b := f1 b ((hc.symm.pow (m := k) (n := k)).dvd_of_dvd_mul_left ⟨s2, h'⟩)
  have as1 : Associated g d1 := ha ▸ associated_mul_unit_right g a ua
  have as2 : Associated g d2 := hb ▸ associated_mul_unit_right g b ub
  have e : d1 = d2 := eq_of_monic_of_associated h1 h2 (as1.symm.trans as2)
  subst e
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero k h1.ne_zero) h⟩

lemma total [Fintype F] (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    Fintype.card F ^ n = ∑ j ∈ Finset.range (n / k + 1), Fintype.card F ^ j *
      A F k (n - k * j) := by
  have hle : ∀ j : Fin (n / k + 1), k * j.val ≤ n := fun j =>
    le_trans (Nat.mul_le_mul_left k (Nat.le_of_lt_succ j.isLt)) (Nat.mul_div_le n k)
  have := fun m => finM (F := F) m
  have := fun m => finK (F := F) k m
  let Φ : (Σ j : Fin (n / k + 1), {p : F[X] // p.Monic ∧ p.natDegree = j.val} ×
      {p : F[X] // p.Monic ∧ p.natDegree = n - k * j.val ∧ IsKFree k p}) →
      {p : F[X] // p.Monic ∧ p.natDegree = n} := fun x =>
    ⟨x.2.1.1 ^ k * x.2.2.1, (x.2.1.2.1.pow k).mul x.2.2.2.1, by
      rw [(x.2.1.2.1.pow k).natDegree_mul x.2.2.2.1, natDegree_pow, x.2.1.2.2,
        x.2.2.2.2.1]
      have := hle x.1
      omega⟩
  have bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨j1, ⟨d1, hd1⟩, ⟨s1, hs1⟩⟩ ⟨j2, ⟨d2, hd2⟩, ⟨s2, hs2⟩⟩ h
      have h' : d1 ^ k * s1 = d2 ^ k * s2 := congrArg Subtype.val h
      obtain ⟨e1, e2⟩ := uniq k d1 d2 s1 s2 hd1.1 hd2.1 hs1.2.2 hs2.2.2 h'
      have hj : j1 = j2 := Fin.ext (by rw [← hd1.2, ← hd2.2, e1])
      subst hj
      subst e1
      subst e2
      rfl
    · rintro ⟨p, hp, hpn⟩
      obtain ⟨d, s, hd, hs, hsf, hpe⟩ := exist k hk n p hpn hp
      have hdeg : n = k * d.natDegree + s.natDegree := by
        rw [← hpn, hpe, (hd.pow k).natDegree_mul hs, natDegree_pow]
      have hj : d.natDegree < n / k + 1 := by
        apply Nat.lt_succ_of_le
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [Nat.mul_comm]
        omega
      exact ⟨⟨⟨d.natDegree, hj⟩, ⟨d, hd, rfl⟩,
        ⟨s, hs, (by show s.natDegree = n - k * d.natDegree; omega), hsf⟩⟩,
        Subtype.ext hpe.symm⟩
  have e := Nat.card_congr (Equiv.ofBijective Φ bij)
  rw [cardM, Nat.card_sigma] at e
  refine e.symm.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.card_prod, cardM]
  try rfl

end Sol428775

open OMA.S_mo_428775 in
theorem OMA.solution : type_of% @OMA.S_mo_428775.main := by
  intro F _ _ n k hk hkn
  have h1 := Sol428775.total (F := F) k hk n
  have h2 := Sol428775.total (F := F) k hk (n - k)
  have hd : n / k = (n - k) / k + 1 := by
    rw [← Nat.add_div_right (n - k) (by omega : 0 < k), Nat.sub_add_cancel hkn]
  rw [hd, Finset.sum_range_succ'] at h1
  have h3 : ∑ j ∈ Finset.range ((n - k) / k + 1),
      Fintype.card F ^ (j + 1) * Sol428775.A F k (n - k * (j + 1))
      = Fintype.card F * Fintype.card F ^ (n - k) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : n - k * (j + 1) = n - k - k * j := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h4, pow_succ]
    ring
  rw [h3] at h1
  simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul] at h1
  have h5 : Fintype.card F * Fintype.card F ^ (n - k) = Fintype.card F ^ (n - k + 1) := by
    ring
  show Sol428775.A F k n = _
  omega
