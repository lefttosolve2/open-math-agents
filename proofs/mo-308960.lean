import OMAStatements.S_mo_308960
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_308960

namespace OMA_mo_308960_Proof

/-! ### Part 1: General scaling invariance, monoid action, and irrelevant-ideal preorder -/

private lemma natGrading_zero {A : Type*} [CommRing A] {g : ℕ → A → A}
    (hg : isNatGrading g) (d : ℕ) : g d 0 = 0 := by
  have h := hg.1 d 0 0
  rw [add_zero] at h
  have h2 : g d 0 + g d 0 - g d 0 = g d 0 - g d 0 := congrArg (· - g d 0) h.symm
  simpa using h2

private lemma scaleGrading_one {A : Type*} [CommRing A] (g : ℕ → A → A) :
    scaleGrading 1 g = g := by
  funext d a
  simp [scaleGrading, Nat.mod_one]

private lemma scaleGrading_comp {A : Type*} [CommRing A] (g : ℕ → A → A)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    scaleGrading m₁ (scaleGrading m₂ g) = scaleGrading (m₁ * m₂) g := by
  funext d a
  simp only [scaleGrading]
  by_cases h12 : d % (m₁ * m₂) = 0
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h12
    have hm1_pos : 0 < m₁ := by omega
    have hm2_pos : 0 < m₂ := by omega
    have h1 : m₁ * m₂ * q % m₁ = 0 := by
      rw [mul_assoc]; exact Nat.mul_mod_right m₁ (m₂ * q)
    have hdiv1 : m₁ * m₂ * q / m₁ = m₂ * q := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hm1_pos]
    have h2 : m₂ * q % m₂ = 0 := Nat.mul_mod_right m₂ q
    have hdiv2 : m₂ * q / m₂ = q := Nat.mul_div_cancel_left _ hm2_pos
    have hdiv12 : m₁ * m₂ * q / (m₁ * m₂) = q :=
      Nat.mul_div_cancel_left _ (Nat.mul_pos hm1_pos hm2_pos)
    simp [h1, hdiv1, h2, hdiv2, h12, hdiv12]
  · rw [if_neg h12]
    by_cases h1 : d % m₁ = 0
    · rw [if_pos h1]
      have h2 : (d / m₁) % m₂ ≠ 0 := by
        intro h2
        apply h12
        obtain ⟨q₁, hq₁⟩ := Nat.dvd_of_mod_eq_zero h1
        have hdiv : d / m₁ = q₁ := by
          rw [hq₁, Nat.mul_div_cancel_left _ (by omega : 0 < m₁)]
        rw [hdiv] at h2
        obtain ⟨q₂, hq₂⟩ := Nat.dvd_of_mod_eq_zero h2
        rw [hq₁, hq₂, ← mul_assoc]
        exact Nat.mul_mod_right (m₁ * m₂) q₂
      rw [if_neg h2]
    · rw [if_neg h1]

private lemma sum_range_mul_scale {A : Type*} [CommRing A] (g : ℕ → A → A)
    (m : ℕ) (hm : 1 ≤ m) (a : A) (N : ℕ) :
    (Finset.range (m * N)).sum (fun d => scaleGrading m g d a) =
      (Finset.range N).sum (fun k => g k a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    have hzero : ∀ r ∈ Finset.range m,
        scaleGrading m g (m * N + r) a = if r = 0 then g N a else 0 := by
      intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      simp only [scaleGrading]
      by_cases hr0 : r = 0
      · subst hr0
        rw [add_zero, Nat.mul_mod_right, if_pos rfl,
          Nat.mul_div_cancel_left N (by omega : 0 < m), if_pos rfl]
      · have hmod : (m * N + r) % m ≠ 0 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
          exact hr0
        rw [if_neg hmod, if_neg hr0]
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq']
    simp [show 0 < m by omega]

private lemma scaleGrading_isNatGrading {A : Type*} [CommRing A] {g : ℕ → A → A}
    (hg : isNatGrading g) {m : ℕ} (hm : 1 ≤ m) :
    isNatGrading (scaleGrading m g) := by
  have hm_pos : 0 < m := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    simp only [scaleGrading]
    split_ifs <;> simp [hg.1]
  · intro d e a
    simp only [scaleGrading]
    by_cases he : e % m = 0
    · rw [if_pos he]
      by_cases hd : d % m = 0
      · rw [if_pos hd, hg.2.1]
        have heq : (d / m = e / m) ↔ d = e := by
          constructor
          · intro h
            have h1 := Nat.div_add_mod d m
            have h2 := Nat.div_add_mod e m
            rw [hd, add_zero] at h1
            rw [he, add_zero] at h2
            rw [h] at h1
            omega
          · intro h; rw [h]
        by_cases hde : d = e
        · rw [if_pos (heq.mpr hde), if_pos hde, if_pos hd]
        · rw [if_neg (fun h => hde (heq.mp h)), if_neg hde]
      · rw [if_neg hd]
        have hde : d ≠ e := fun h => hd (h ▸ he)
        rw [if_neg hde]
    · rw [if_neg he]
      by_cases hd : d % m = 0
      · rw [if_pos hd, natGrading_zero hg]
        have hde : d ≠ e := fun h => he (h ▸ hd)
        rw [if_neg hde]
      · rw [if_neg hd]
        split_ifs <;> rfl
  · intro a
    obtain ⟨N, hN0, hNsum⟩ := hg.2.2.1 a
    refine ⟨m * N, ?_, ?_⟩
    · intro d hd
      simp only [scaleGrading]
      by_cases hdm : d % m = 0
      · rw [if_pos hdm]
        apply hN0
        exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hd)
      · rw [if_neg hdm]
    · rw [sum_range_mul_scale g m hm a N, hNsum]
  · simp [scaleGrading, hg.2.2.2.1]
  · intro d i j a b
    simp only [scaleGrading]
    by_cases hi : i % m = 0
    · rw [if_pos hi]
      by_cases hj : j % m = 0
      · rw [if_pos hj]
        obtain ⟨qi, hqi⟩ := Nat.dvd_of_mod_eq_zero hi
        obtain ⟨qj, hqj⟩ := Nat.dvd_of_mod_eq_zero hj
        have hdivi : i / m = qi := by rw [hqi, Nat.mul_div_cancel_left _ hm_pos]
        have hdivj : j / m = qj := by rw [hqj, Nat.mul_div_cancel_left _ hm_pos]
        by_cases hd : d % m = 0
        · rw [if_pos hd, hg.2.2.2.2]
          obtain ⟨qd, hqd⟩ := Nat.dvd_of_mod_eq_zero hd
          have hdivd : d / m = qd := by rw [hqd, Nat.mul_div_cancel_left _ hm_pos]
          rw [hdivd, hdivi, hdivj]
          have hiff : qd = qi + qj ↔ d = i + j := by
            rw [hqd, hqi, hqj, ← mul_add]
            exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hm_pos h⟩
          by_cases hde : d = i + j
          · rw [if_pos (hiff.mpr hde), if_pos hde]
          · rw [if_neg (fun h => hde (hiff.mp h)), if_neg hde]
        · rw [if_neg hd]
          have hde : d ≠ i + j := by
            intro h
            apply hd
            rw [h, hqi, hqj, ← mul_add]
            exact Nat.mul_mod_right m (qi + qj)
          rw [if_neg hde]
      · rw [if_neg hj, mul_zero]
        by_cases hd : d % m = 0
        · rw [if_pos hd, natGrading_zero hg]
          split_ifs <;> rfl
        · rw [if_neg hd]
          split_ifs <;> rfl
    · rw [if_neg hi, zero_mul]
      by_cases hd : d % m = 0
      · rw [if_pos hd, natGrading_zero hg]
        split_ifs <;> rfl
      · rw [if_neg hd]
        split_ifs <;> rfl

private lemma scaleGrading_irrelevant {A : Type*} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (a : A) :
    isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a := by
  simp [isIrrelevant, scaleGrading]

private lemma scaleGrading_proj {A : Type*} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 1 ≤ m) (P : A → Prop) :
    isProjPoint (scaleGrading m g) P ↔ isProjPoint g P := by
  have hm_pos : 0 < m := by omega
  constructor
  · rintro ⟨h0, hadd, hmul, h1, hprime, hhom, ⟨a, hirr, ha⟩⟩
    refine ⟨h0, hadd, hmul, h1, hprime, ?_, ⟨a, (scaleGrading_irrelevant g a).mp hirr, ha⟩⟩
    intro x hx d
    have h := hhom x hx (m * d)
    simp only [scaleGrading, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left d hm_pos] at h
    exact h
  · rintro ⟨h0, hadd, hmul, h1, hprime, hhom, ⟨a, hirr, ha⟩⟩
    refine ⟨h0, hadd, hmul, h1, hprime, ?_, ⟨a, (scaleGrading_irrelevant g a).mpr hirr, ha⟩⟩
    intro x hx d
    simp only [scaleGrading]
    split_ifs
    · exact hhom x hx (d / m)
    · exact h0

private lemma scaleGrading_homog {A : Type*} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (f : A) (k : ℕ) (a : A) (hf : isHomog g d f) :
    isHomog (scaleGrading m g) (m * d) f ∧
    (isHomog (scaleGrading m g) (k * (m * d)) a ↔ isHomog g (k * d) a) := by
  have hm_pos : 0 < m := by omega
  constructor
  · simp only [isHomog, scaleGrading, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left d hm_pos]
    exact hf
  · have hkm : k * (m * d) = m * (k * d) := by ring
    simp only [isHomog, scaleGrading, hkm, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left (k * d) hm_pos]

private lemma irrelevant_preorder {A : Type*} [CommRing A] (g₁ g₂ : ℕ → A → A)
    (hsub : ∀ a, isIrrelevant g₁ a → isIrrelevant g₂ a)
    (P : A → Prop) (hP1 : isProjPoint g₁ P) (hP2hom : ∀ a, P a → ∀ d, P (g₂ d a)) :
    isProjPoint g₂ P := by
  rcases hP1 with ⟨h0, hadd, hmul, h1, hprime, _, ⟨a, hirr, ha⟩⟩
  exact ⟨h0, hadd, hmul, h1, hprime, hP2hom, ⟨a, hsub a hirr, ha⟩⟩

/-! ### Part 2: Monomial weight gradings on `ℚ[x₀, …, x_{k-1}]` -/

private def monDeg {k : ℕ} (w : Fin k → ℕ) (m : Fin k →₀ ℕ) : ℕ :=
  Finset.univ.sum fun i => w i * m i

private lemma monDeg_zero {k : ℕ} (w : Fin k → ℕ) : monDeg w 0 = 0 := by
  simp [monDeg]

private lemma monDeg_add {k : ℕ} (w : Fin k → ℕ) (m₁ m₂ : Fin k →₀ ℕ) :
    monDeg w (m₁ + m₂) = monDeg w m₁ + monDeg w m₂ := by
  simp only [monDeg, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma coeff_weightGrading {k : ℕ} (w : Fin k → ℕ) (d : ℕ)
    (p : MvPolynomial (Fin k) ℚ) (m : Fin k →₀ ℕ) :
    MvPolynomial.coeff m (weightGrading w d p) =
      if monDeg w m = d then MvPolynomial.coeff m p else 0 := by
  unfold weightGrading
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m' ∈ p.support,
      MvPolynomial.coeff m (if monDeg w m' = d then
        MvPolynomial.monomial m' (MvPolynomial.coeff m' p) else 0) =
      if m' = m then (if monDeg w m = d then MvPolynomial.coeff m p else 0) else 0 := by
    intro m' _
    by_cases hdeg : monDeg w m' = d
    · rw [if_pos hdeg, MvPolynomial.coeff_monomial]
      by_cases hm : m' = m
      · subst hm; simp [hdeg]
      · simp [hm]
    · rw [if_neg hdeg, MvPolynomial.coeff_zero]
      by_cases hm : m' = m
      · subst hm; simp [hdeg]
      · simp [hm]
  change (p.support.sum fun m' =>
    MvPolynomial.coeff m (if monDeg w m' = d then
      MvPolynomial.monomial m' (MvPolynomial.coeff m' p) else 0)) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : m ∈ p.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    have hc : MvPolynomial.coeff m p = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [hc]

private lemma weightGrading_isNatGrading {k : ℕ} (w : Fin k → ℕ) :
    isNatGrading (weightGrading w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    ext m
    rw [MvPolynomial.coeff_add, coeff_weightGrading, coeff_weightGrading, coeff_weightGrading,
      MvPolynomial.coeff_add]
    split_ifs <;> ring
  · intro d e a
    ext m
    rw [coeff_weightGrading, coeff_weightGrading]
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl, coeff_weightGrading]
      split_ifs <;> rfl
    · rw [if_neg hde, MvPolynomial.coeff_zero]
      split_ifs with h1 h2
      · exfalso; exact hde (h1.symm.trans h2)
      · rfl
      · rfl
  · intro a
    refine ⟨a.support.sup (monDeg w) + 1, ?_, ?_⟩
    · intro d hd
      ext m
      rw [coeff_weightGrading, MvPolynomial.coeff_zero]
      by_cases hm : m ∈ a.support
      · have hle : monDeg w m ≤ a.support.sup (monDeg w) := Finset.le_sup hm
        rw [if_neg (by omega)]
      · have hc : MvPolynomial.coeff m a = 0 := MvPolynomial.notMem_support_iff.mp hm
        simp [hc]
    · ext m
      rw [MvPolynomial.coeff_sum]
      simp_rw [coeff_weightGrading]
      rw [Finset.sum_ite_eq]
      by_cases hm : m ∈ a.support
      · have hlt : monDeg w m < a.support.sup (monDeg w) + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup hm)
        rw [if_pos (Finset.mem_range.mpr hlt)]
      · have hc : MvPolynomial.coeff m a = 0 := MvPolynomial.notMem_support_iff.mp hm
        simp [hc]
  · ext m
    rw [coeff_weightGrading, MvPolynomial.coeff_one]
    by_cases hm : 0 = m
    · subst hm; simp [monDeg_zero]
    · simp [hm]
  · intro d i j a b
    ext m
    rw [coeff_weightGrading]
    by_cases hde : d = i + j
    · subst hde
      rw [if_pos rfl]
      by_cases hm : monDeg w m = i + j
      · rw [if_pos hm]
      · rw [if_neg hm, MvPolynomial.coeff_mul]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [coeff_weightGrading, coeff_weightGrading]
        have hxadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        split_ifs with h1 h2
        · exfalso; apply hm
          rw [← hxadd, monDeg_add, h1, h2]
        · ring
        · ring
        · ring
    · rw [if_neg hde, MvPolynomial.coeff_zero]
      split_ifs with hm
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [coeff_weightGrading, coeff_weightGrading]
        have hxadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        split_ifs with h1 h2
        · exfalso; apply hde
          rw [← hm, ← hxadd, monDeg_add, h1, h2]
        · ring
        · ring
        · ring
      · rfl

/-! ### Part 3: Complete trichotomy for monomial `ℕ`-gradings on `ℚ[x, y]` -/

private lemma monDeg2_eq (w : Fin 2 → ℕ) (m : Fin 2 →₀ ℕ) :
    monDeg w m = w 0 * m 0 + w 1 * m 1 := by
  simp [monDeg, Fin.sum_univ_two]

private lemma proj_empty_zero_weight (P : MvPolynomial (Fin 2) ℚ → Prop) :
    ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P := by
  rintro ⟨h0, _, _, _, _, _, ⟨a, hirr, ha⟩⟩
  have ha0 : a = 0 := by
    ext m
    have h := congrArg (MvPolynomial.coeff m) hirr
    rw [coeff_weightGrading, MvPolynomial.coeff_zero, monDeg2_eq] at h
    simpa using h
  exact ha (ha0 ▸ h0)

private lemma ideal_sum_mem {A : Type*} [CommRing A] {P : A → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) {ι : Type*}
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, P (f i)) :
    P (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma monomial_eq_X_mul {k : ℕ} (i : Fin k) (m : Fin k →₀ ℕ) (hm : 1 ≤ m i) (c : ℚ) :
    MvPolynomial.monomial m c =
      MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1) c := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have harg : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj; simp only [↓reduceIte]; omega
    · simp [hj]
  rw [harg]

private lemma proj_affine_chamber (a : ℕ) :
    (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P →
      ¬ P (MvPolynomial.X 0)) ∧
    (∀ p : Polynomial ℚ, p ∈ chart2X a 0) := by
  constructor
  · intro P ⟨h0, hadd, hmul, _, _, _, ⟨f, hirr, hf⟩⟩ hX0
    apply hf
    rw [MvPolynomial.as_sum f]
    refine ideal_sum_mem h0 hadd f.support _ fun m hm => ?_
    have hdeg0 : monDeg (fun i : Fin 2 => if i = 0 then a else 0) m ≠ 0 := by
      intro hzero
      have hc := congrArg (MvPolynomial.coeff m) hirr
      rw [coeff_weightGrading, MvPolynomial.coeff_zero, if_pos hzero] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    rw [monDeg2_eq] at hdeg0
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_mul, add_zero] at hdeg0
    have hm0 : 1 ≤ m 0 := by
      by_contra h
      have : m 0 = 0 := by omega
      simp [this] at hdeg0
    rw [monomial_eq_X_mul 0 m hm0, mul_comm]
    exact hmul _ _ hX0
  · intro p j _
    simp

private lemma proj_cover_pos2 (a b : ℕ)
    (P : MvPolynomial (Fin 2) ℚ → Prop)
    (hP : isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P) :
    ¬ P (MvPolynomial.X 0) ∨ ¬ P (MvPolynomial.X 1) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hX0, hX1⟩
  rcases hP with ⟨h0, hadd, hmul, _, _, _, ⟨f, hirr, hf⟩⟩
  apply hf
  rw [MvPolynomial.as_sum f]
  refine ideal_sum_mem h0 hadd f.support _ fun m hm => ?_
  have hdeg0 : monDeg (fun i : Fin 2 => if i = 0 then a else b) m ≠ 0 := by
    intro hzero
    have hc := congrArg (MvPolynomial.coeff m) hirr
    rw [coeff_weightGrading, MvPolynomial.coeff_zero, if_pos hzero] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  rw [monDeg2_eq] at hdeg0
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hdeg0
  by_cases hm0 : 1 ≤ m 0
  · rw [monomial_eq_X_mul 0 m hm0, mul_comm]
    exact hmul _ _ hX0
  · have hm1 : 1 ≤ m 1 := by
      by_contra h1
      have h0' : m 0 = 0 := by omega
      have h1' : m 1 = 0 := by omega
      simp [h0', h1'] at hdeg0
    rw [monomial_eq_X_mul 1 m hm1, mul_comm]
    exact hmul _ _ hX1

private lemma eval2AtX1_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) :
    eval2AtX1 (MvPolynomial.monomial m c) = Polynomial.monomial (m 1) c := by
  unfold eval2AtX1
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, one_pow, one_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma chart2X_bridge (a b : ℕ) (ha : 1 ≤ a) (p : Polynomial ℚ) :
    p ∈ chart2X a b ↔
      ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
        isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
        eval2AtX1 f = p := by
  let w : Fin 2 → ℕ := fun i => if i = 0 then a else b
  constructor
  · intro hp
    let k : ℕ := p.support.sup (fun j => b * j / a)
    let f : MvPolynomial (Fin 2) ℚ := p.support.sum fun j =>
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (k - b * j / a) + Finsupp.single (1 : Fin 2) j)
        (p.coeff j)
    refine ⟨k, f, ?_, ?_⟩
    · ext m
      rw [coeff_weightGrading]
      by_cases hdeg : monDeg w m = k * a
      · rw [if_pos hdeg]
      · rw [if_neg hdeg]
        symm
        change MvPolynomial.coeff m (p.support.sum _) = 0
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hm
        · exfalso; apply hdeg
          rw [← hm, monDeg2_eq]
          have hdvd : a ∣ b * j := hp j hj
          have hqle : b * j / a ≤ k := Finset.le_sup (f := fun j => b * j / a) hj
          have hmul : a * (b * j / a) = b * j := Nat.mul_div_cancel' hdvd
          simp only [w, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
            show (0 : Fin 2) ≠ 1 by decide,
            Finsupp.add_apply, Finsupp.single_apply, add_zero, zero_add]
          rw [Nat.mul_sub_left_distrib, hmul, Nat.sub_add_cancel (by
            calc b * j = a * (b * j / a) := hmul.symm
              _ ≤ a * k := Nat.mul_le_mul_left a hqle)]
          ring
        · rfl
    · change eval2AtX1 (p.support.sum _) = p
      rw [map_sum]
      have hterm : ∀ j ∈ p.support,
          eval2AtX1 (MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (k - b * j / a) + Finsupp.single (1 : Fin 2) j)
            (p.coeff j)) = Polynomial.monomial j (p.coeff j) := by
        intro j _
        rw [eval2AtX1_monomial]
        simp
      rw [Finset.sum_congr rfl hterm]
      exact Polynomial.sum_monomial_eq p
  · rintro ⟨k, f, hhom, rfl⟩ j hj
    rw [MvPolynomial.as_sum f, map_sum] at hj
    rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff] at hj
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [eval2AtX1_monomial, Polynomial.coeff_monomial] at hne
    have hmj : m 1 = j := by
      by_contra h
      simp [h] at hne
    have hdeg : monDeg w m = k * a := by
      by_contra hne_deg
      have hc := congrArg (MvPolynomial.coeff m) hhom
      rw [coeff_weightGrading, if_neg hne_deg] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc.symm
    rw [monDeg2_eq] at hdeg
    simp only [w, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hdeg
    rw [← hmj]
    refine ⟨k - m 0, ?_⟩
    have hle : m 0 ≤ k := by
      have : a * m 0 ≤ k * a := by omega
      nlinarith
    rw [Nat.mul_sub_left_distrib]
    have hle2 : a * m 0 ≤ a * k := Nat.mul_le_mul_left a hle
    have hka : k * a = a * k := mul_comm k a
    omega

private lemma dvd_mul_iff_div_gcd (a b j : ℕ) (ha : 1 ≤ a) :
    a ∣ b * j ↔ (a / Nat.gcd a b) ∣ j := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro h
    rw [ha_eq, hb_eq, mul_assoc] at h
    have h' : (a / g) ∣ (b / g) * j := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp h
    exact hcop.dvd_of_dvd_mul_left h'
  · rintro ⟨t, rfl⟩
    refine ⟨(b / g) * t, ?_⟩
    calc b * (a / g * t)
        = (g * (b / g)) * (a / g * t) := by rw [← hb_eq]
      _ = (g * (a / g)) * ((b / g) * t) := by ring
      _ = a * ((b / g) * t) := by rw [← ha_eq]

private lemma chart2X_equiv_poly (a b : ℕ) (ha : 1 ≤ a) :
    Nonempty (chart2X a b ≃+* Polynomial ℚ) := by
  set s := a / Nat.gcd a b
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hg_le : Nat.gcd a b ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
  have hs_pos : 0 < s := Nat.div_pos hg_le hg_pos
  have hmem_iff : ∀ p : Polynomial ℚ, p ∈ chart2X a b ↔ ∀ j ∈ p.support, s ∣ j := by
    intro p
    exact ⟨fun hp j hj => (dvd_mul_iff_div_gcd a b j ha).mp (hp j hj),
      fun hp j hj => (dvd_mul_iff_div_gcd a b j ha).mpr (hp j hj)⟩
  let toF : chart2X a b → Polynomial ℚ := fun p =>
    p.1.support.sum fun j => Polynomial.monomial (j / s) (p.1.coeff j)
  let invF : Polynomial ℚ → chart2X a b := fun q =>
    ⟨q.support.sum fun i => Polynomial.monomial (i * s) (q.coeff i), by
      rw [hmem_iff]
      intro j hj
      rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff] at hj
      obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      rw [Polynomial.coeff_monomial] at hne
      by_cases h : i * s = j
      · exact ⟨i, by rw [← h, mul_comm]⟩
      · simp [h] at hne⟩
  have htoF_coeff : ∀ (p : chart2X a b) (i : ℕ), (toF p).coeff i = p.1.coeff (i * s) := by
    intro p i
    change (p.1.support.sum fun j => Polynomial.monomial (j / s) (p.1.coeff j)).coeff i = _
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ p.1.support,
        (Polynomial.monomial (j / s) (p.1.coeff j)).coeff i =
          if j = i * s then p.1.coeff (i * s) else 0 := by
      intro j hj
      rw [Polynomial.coeff_monomial]
      have hdvd : s ∣ j := (hmem_iff p.1).mp p.2 j hj
      have heq : j / s = i ↔ j = i * s := by
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left q hs_pos]
        exact ⟨fun h => by rw [h, mul_comm], fun h => by
          have : s * q = s * i := by rw [h, mul_comm]
          exact Nat.eq_of_mul_eq_mul_left hs_pos this⟩
      by_cases h : j = i * s
      · rw [if_pos (heq.mpr h), if_pos h, h]
      · rw [if_neg (fun h' => h (heq.mp h')), if_neg h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : i * s ∈ p.1.support
    · rw [if_pos hm]
    · rw [if_neg hm, Polynomial.notMem_support_iff.mp hm]
  have hinvF_coeff : ∀ (q : Polynomial ℚ) (j : ℕ),
      (invF q).1.coeff j = if s ∣ j then q.coeff (j / s) else 0 := by
    intro q j
    change (q.support.sum fun i => Polynomial.monomial (i * s) (q.coeff i)).coeff j = _
    rw [Polynomial.finsetSum_coeff]
    by_cases hdvd : s ∣ j
    · rw [if_pos hdvd]
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left k hs_pos]
      have hterm : ∀ i ∈ q.support,
          (Polynomial.monomial (i * s) (q.coeff i)).coeff (s * k) =
            if i = k then q.coeff k else 0 := by
        intro i _
        rw [Polynomial.coeff_monomial]
        have heq : i * s = s * k ↔ i = k := by
          rw [mul_comm i s]
          exact ⟨Nat.eq_of_mul_eq_mul_left hs_pos, fun h => by rw [h]⟩
        by_cases h : i = k
        · rw [if_pos (heq.mpr h), if_pos h, h]
        · rw [if_neg (fun h' => h (heq.mp h')), if_neg h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hm : k ∈ q.support
      · rw [if_pos hm]
      · rw [if_neg hm, Polynomial.notMem_support_iff.mp hm]
    · rw [if_neg hdvd]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_monomial]
      have hne : i * s ≠ j := fun h => hdvd ⟨i, by rw [← h, mul_comm]⟩
      rw [if_neg hne]
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun p => by
      apply Subtype.ext
      ext j
      rw [hinvF_coeff]
      by_cases hdvd : s ∣ j
      · rw [if_pos hdvd, htoF_coeff, Nat.div_mul_cancel hdvd]
      · rw [if_neg hdvd]
        symm
        by_contra hne
        exact hdvd ((hmem_iff p.1).mp p.2 j (Polynomial.mem_support_iff.mpr hne))
    right_inv := fun q => by
      ext i
      rw [htoF_coeff, hinvF_coeff, if_pos ⟨i, mul_comm i s⟩, Nat.mul_div_cancel i hs_pos]
    map_add' := fun p q => by
      ext i
      rw [Polynomial.coeff_add, htoF_coeff, htoF_coeff, htoF_coeff]
      rfl
    map_mul' := fun p q => by
      ext i
      rw [htoF_coeff, Polynomial.coeff_mul]
      change (p.1 * q.1).coeff (i * s) = _
      rw [Polynomial.coeff_mul]
      rw [← Finset.sum_filter_of_ne (p := fun y : ℕ × ℕ => s ∣ y.1 ∧ s ∣ y.2) (by
        intro y _ hne
        exact ⟨(hmem_iff p.1).mp p.2 y.1 (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)),
          (hmem_iff q.1).mp q.2 y.2 (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))⟩)]
      symm
      refine Finset.sum_nbij' (fun x => (x.1 * s, x.2 * s)) (fun y => (y.1 / s, y.2 / s))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, ⟨x.1, mul_comm _ _⟩, ⟨x.2, mul_comm _ _⟩⟩
        rw [← add_mul, Finset.mem_antidiagonal.mp hx]
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy
        rw [Finset.mem_antidiagonal]
        rcases hy with ⟨hsum, ⟨u, hu⟩, ⟨v, hv⟩⟩
        rw [hu, hv, Nat.mul_div_cancel_left _ hs_pos, Nat.mul_div_cancel_left _ hs_pos]
        have h' : s * (u + v) = s * i := by rw [mul_add, ← hu, ← hv, hsum, mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hs_pos h'
      · intro x _; simp [Nat.mul_div_cancel _ hs_pos]
      · intro y hy
        rw [Finset.mem_filter] at hy
        ext
        · exact Nat.div_mul_cancel hy.2.1
        · exact Nat.div_mul_cancel hy.2.2
      · intro x _; rw [htoF_coeff, htoF_coeff]
  }⟩

/-! ### Part 4: Infinitude, birationality, exact cotangent dimension, and non-UFD on `ℚ[x, y, z]` -/

private lemma monDeg3_eq (w : Fin 3 → ℕ) (m : Fin 3 →₀ ℕ) :
    monDeg w m = w 0 * m 0 + w 1 * m 1 + w 2 * m 2 := by
  simp [monDeg, Fin.sum_univ_three]

private lemma eval3AtX1_monomial (m : Fin 3 →₀ ℕ) (c : ℚ) :
    eval3AtX1 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) c := by
  unfold eval3AtX1
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, one_pow, one_mul,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma eval3AtZ1_monomial (m : Fin 3 →₀ ℕ) (c : ℚ) :
    eval3AtZ1 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) c := by
  unfold eval3AtZ1
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, one_pow, mul_one,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma birational_chart_x (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
      isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) k f ∧
      eval3AtX1 f = p := by
  let w : Fin 3 → ℕ := fun i => if i = 2 then n else 1
  let k : ℕ := p.support.sup (fun m => m 0 + n * m 1)
  let f : MvPolynomial (Fin 3) ℚ := p.support.sum fun m =>
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 3) (k - (m 0 + n * m 1)) +
        Finsupp.single (1 : Fin 3) (m 0) +
        Finsupp.single (2 : Fin 3) (m 1))
      (MvPolynomial.coeff m p)
  refine ⟨k, f, ?_, ?_⟩
  · ext t
    rw [coeff_weightGrading]
    by_cases hdeg : monDeg w t = k
    · rw [if_pos hdeg]
    · rw [if_neg hdeg]
      symm
      change MvPolynomial.coeff t (p.support.sum _) = 0
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with ht
      · exfalso; apply hdeg
        rw [← ht, monDeg3_eq]
        have hle : m 0 + n * m 1 ≤ k := Finset.le_sup (f := fun m => m 0 + n * m 1) hm
        simp only [w, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          ↓reduceIte, one_mul, Finsupp.add_apply, Finsupp.single_apply,
          show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          add_zero, zero_add]
        omega
      · rfl
  · change eval3AtX1 (p.support.sum _) = p
    rw [map_sum]
    have hterm : ∀ m ∈ p.support,
        eval3AtX1 (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 3) (k - (m 0 + n * m 1)) +
            Finsupp.single (1 : Fin 3) (m 0) +
            Finsupp.single (2 : Fin 3) (m 1))
          (MvPolynomial.coeff m p)) =
        MvPolynomial.monomial m (MvPolynomial.coeff m p) := by
      intro m _
      rw [eval3AtX1_monomial]
      have harg : Finsupp.single (0 : Fin 2)
          ((Finsupp.single (0 : Fin 3) (k - (m 0 + n * m 1)) +
            Finsupp.single (1 : Fin 3) (m 0) +
            Finsupp.single (2 : Fin 3) (m 1)) 1) +
          Finsupp.single (1 : Fin 2)
          ((Finsupp.single (0 : Fin 3) (k - (m 0 + n * m 1)) +
            Finsupp.single (1 : Fin 3) (m 0) +
            Finsupp.single (2 : Fin 3) (m 1)) 2) = m := by
        ext i; fin_cases i <;> simp [Finsupp.add_apply]
      rw [harg]
    rw [Finset.sum_congr rfl hterm, ← MvPolynomial.as_sum p]

private lemma veroneseChart_bridge (n : ℕ) (hn : 1 ≤ n) (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ veroneseChart n ↔
      ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
        isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) (k * n) f ∧
        eval3AtZ1 f = p := by
  let w : Fin 3 → ℕ := fun i => if i = 2 then n else 1
  constructor
  · intro hp
    let k : ℕ := p.support.sup (fun m => (m 0 + m 1) / n)
    let f : MvPolynomial (Fin 3) ℚ := p.support.sum fun m =>
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) (m 0) +
          Finsupp.single (1 : Fin 3) (m 1) +
          Finsupp.single (2 : Fin 3) (k - (m 0 + m 1) / n))
        (MvPolynomial.coeff m p)
    refine ⟨k, f, ?_, ?_⟩
    · ext t
      rw [coeff_weightGrading]
      by_cases hdeg : monDeg w t = k * n
      · rw [if_pos hdeg]
      · rw [if_neg hdeg]
        symm
        change MvPolynomial.coeff t (p.support.sum _) = 0
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with ht
        · exfalso; apply hdeg
          rw [← ht, monDeg3_eq]
          have hdvd : n ∣ (m 0 + m 1) := hp m hm
          have hqle : (m 0 + m 1) / n ≤ k :=
            Finset.le_sup (f := fun m => (m 0 + m 1) / n) hm
          have hmul : n * ((m 0 + m 1) / n) = m 0 + m 1 := Nat.mul_div_cancel' hdvd
          simp only [w, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
            ↓reduceIte, one_mul, Finsupp.add_apply, Finsupp.single_apply,
            show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            add_zero, zero_add]
          rw [Nat.mul_sub_left_distrib, hmul]
          have hle2 : m 0 + m 1 ≤ n * k := by
            calc m 0 + m 1 = n * ((m 0 + m 1) / n) := hmul.symm
              _ ≤ n * k := Nat.mul_le_mul_left n hqle
          rw [Nat.add_sub_of_le hle2, mul_comm]
        · rfl
    · change eval3AtZ1 (p.support.sum _) = p
      rw [map_sum]
      have hterm : ∀ m ∈ p.support,
          eval3AtZ1 (MvPolynomial.monomial
            (Finsupp.single (0 : Fin 3) (m 0) +
              Finsupp.single (1 : Fin 3) (m 1) +
              Finsupp.single (2 : Fin 3) (k - (m 0 + m 1) / n))
            (MvPolynomial.coeff m p)) =
          MvPolynomial.monomial m (MvPolynomial.coeff m p) := by
        intro m _
        rw [eval3AtZ1_monomial]
        have harg : Finsupp.single (0 : Fin 2)
            ((Finsupp.single (0 : Fin 3) (m 0) +
              Finsupp.single (1 : Fin 3) (m 1) +
              Finsupp.single (2 : Fin 3) (k - (m 0 + m 1) / n)) 0) +
            Finsupp.single (1 : Fin 2)
            ((Finsupp.single (0 : Fin 3) (m 0) +
              Finsupp.single (1 : Fin 3) (m 1) +
              Finsupp.single (2 : Fin 3) (k - (m 0 + m 1) / n)) 1) = m := by
          ext i; fin_cases i <;> simp [Finsupp.add_apply]
        rw [harg]
      rw [Finset.sum_congr rfl hterm, ← MvPolynomial.as_sum p]
  · rintro ⟨k, f, hhom, rfl⟩ m hm
    rw [MvPolynomial.as_sum f, map_sum] at hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [eval3AtZ1_monomial, MvPolynomial.coeff_monomial] at hne
    have htm : Finsupp.single (0 : Fin 2) (t 0) + Finsupp.single (1 : Fin 2) (t 1) = m := by
      by_contra h
      simp [h] at hne
    have hdeg : monDeg w t = k * n := by
      by_contra hne_deg
      have hc := congrArg (MvPolynomial.coeff t) hhom
      rw [coeff_weightGrading, if_neg hne_deg] at hc
      exact MvPolynomial.mem_support_iff.mp ht hc.symm
    rw [monDeg3_eq] at hdeg
    simp only [w, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, one_mul] at hdeg
    have hm0 : m 0 = t 0 := by
      have := congrArg (fun f => f 0) htm.symm
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    have hm1 : m 1 = t 1 := by
      have := congrArg (fun f => f 1) htm.symm
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    rw [hm0, hm1]
    refine ⟨k - t 2, ?_⟩
    have hle : t 2 ≤ k := by
      have : n * t 2 ≤ k * n := by omega
      nlinarith
    rw [Nat.mul_sub_left_distrib]
    have hle2 : n * t 2 ≤ n * k := Nat.mul_le_mul_left n hle
    have hkn : k * n = n * k := mul_comm k n
    omega

/-! ### Part 5: Exact Zariski cotangent space `𝔪_n / 𝔪_n² ≃ₗ[ℚ] ℚ^{n+1}` and non-isomorphism -/

private noncomputable def mon2 (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j

private lemma mon2_apply_0 (i j : ℕ) : mon2 i j 0 = i := by
  simp [mon2, Finsupp.add_apply]

private lemma mon2_apply_1 (i j : ℕ) : mon2 i j 1 = j := by
  simp [mon2, Finsupp.add_apply]

private lemma mon2_eq_self (m : Fin 2 →₀ ℕ) : mon2 (m 0) (m 1) = m := by
  ext i
  fin_cases i
  · exact mon2_apply_0 (m 0) (m 1)
  · exact mon2_apply_1 (m 0) (m 1)

private lemma mon2_inj {i₁ j₁ i₂ j₂ : ℕ} (h : mon2 i₁ j₁ = mon2 i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · have := congrArg (fun f => f 0) h; simpa [mon2_apply_0] using this
  · have := congrArg (fun f => f 1) h; simpa [mon2_apply_1] using this

private noncomputable def veroneseC (n : ℕ) (c : ℚ) : veroneseChart n :=
  ⟨MvPolynomial.C c, by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    by_cases h0 : 0 = m
    · subst h0; simp
    · simp [h0] at hm⟩

private noncomputable def veroneseMon (n i j : ℕ) (hdvd : n ∣ (i + j)) (c : ℚ) :
    veroneseChart n :=
  ⟨MvPolynomial.monomial (mon2 i j) c, by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    by_cases h : mon2 i j = m
    · rw [← h, mon2_apply_0, mon2_apply_1]; exact hdvd
    · simp [h] at hm⟩

private noncomputable def cotangentMap (n : ℕ) (p : veroneseChart n) : Fin (n + 1) → ℚ :=
  fun i => MvPolynomial.coeff (mon2 i.1 (n - i.1)) p.1

private noncomputable def cotangentLift (n : ℕ) (v : Fin (n + 1) → ℚ) : veroneseChart n :=
  Finset.univ.sum fun i : Fin (n + 1) =>
    veroneseMon n i.1 (n - i.1) (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]) (v i)

private lemma cotangentMap_add (n : ℕ) (p q : veroneseChart n) :
    cotangentMap n (p + q) = cotangentMap n p + cotangentMap n q := by
  funext i
  simp [cotangentMap, MvPolynomial.coeff_add]

private lemma cotangentMap_smul (n : ℕ) (c : ℚ) (p : veroneseChart n) :
    cotangentMap n (veroneseC n c * p) = fun i => c * cotangentMap n p i := by
  funext i
  change MvPolynomial.coeff (mon2 i.1 (n - i.1)) (MvPolynomial.C c * p.1) = _
  rw [MvPolynomial.coeff_C_mul]
  rfl

private lemma cotangentLift_vertex (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℚ) :
    vertexIdeal n (cotangentLift n v) := by
  unfold vertexIdeal cotangentLift
  have hval : (Finset.univ.sum fun i : Fin (n + 1) =>
      veroneseMon n i.1 (n - i.1) (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]) (v i)).1 =
    Finset.univ.sum fun i : Fin (n + 1) =>
      MvPolynomial.monomial (mon2 i.1 (n - i.1)) (v i) := by
    simp [veroneseMon]
  rw [hval, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial]
  have hne : mon2 i.1 (n - i.1) ≠ 0 := by
    intro h
    have h0 : i.1 = 0 := by
      have := congrArg (fun f => f 0) h; simpa [mon2_apply_0] using this
    have h1 : n - i.1 = 0 := by
      have := congrArg (fun f => f 1) h; simpa [mon2_apply_1] using this
    omega
  rw [if_neg hne]

private lemma cotangentMap_lift (n : ℕ) (v : Fin (n + 1) → ℚ) :
    cotangentMap n (cotangentLift n v) = v := by
  funext j
  unfold cotangentMap cotangentLift
  have hval : (Finset.univ.sum fun i : Fin (n + 1) =>
      veroneseMon n i.1 (n - i.1) (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]) (v i)).1 =
    Finset.univ.sum fun i : Fin (n + 1) =>
      MvPolynomial.monomial (mon2 i.1 (n - i.1)) (v i) := by
    simp [veroneseMon]
  rw [hval, MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      MvPolynomial.coeff (mon2 j.1 (n - j.1)) (MvPolynomial.monomial (mon2 i.1 (n - i.1)) (v i)) =
        if i = j then v j else 0 := by
    intro i _
    rw [MvPolynomial.coeff_monomial]
    by_cases h : i = j
    · subst h; simp
    · have hne : mon2 i.1 (n - i.1) ≠ mon2 j.1 (n - j.1) := by
        intro heq
        exact h (Fin.ext (mon2_inj heq).1)
      rw [if_neg hne, if_neg h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

private lemma vertex_support_ge_n {n : ℕ} {p : veroneseChart n} (hp : vertexIdeal n p)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.1.support) : n ≤ m 0 + m 1 := by
  have hne0 : m ≠ 0 := by
    intro h0
    subst h0
    have hc : MvPolynomial.coeff 0 p.1 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]; exact hp
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hpos : 0 < m 0 + m 1 := by
    by_contra h
    apply hne0
    ext i
    fin_cases i <;> simp <;> omega
  exact Nat.le_of_dvd hpos (p.2 m hm)

private lemma cotangentMap_ker_iff (n : ℕ) (hn : 1 ≤ n) (p : veroneseChart n)
    (hp : vertexIdeal n p) :
    cotangentMap n p = 0 ↔ inVertexIdealSq n p := by
  constructor
  · intro hzero
    -- Every monomial in p.1.support has m 0 + m 1 ≥ 2 * n
    have hge2n : ∀ m ∈ p.1.support, 2 * n ≤ m 0 + m 1 := by
      intro m hm
      have hge : n ≤ m 0 + m 1 := vertex_support_ge_n hp hm
      have hdvd : n ∣ (m 0 + m 1) := p.2 m hm
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne1 : q ≠ 1 := by
        intro hq1
        rw [hq1, mul_one] at hq
        have hlt : m 0 < n + 1 := by omega
        have hc := congrFun hzero ⟨m 0, hlt⟩
        simp only [cotangentMap, Pi.zero_apply] at hc
        have hsub : n - m 0 = m 1 := by omega
        rw [hsub, mon2_eq_self] at hc
        exact MvPolynomial.mem_support_iff.mp hm hc
      have hq_ge2 : 2 ≤ q := by
        have hq_ne0 : q ≠ 0 := by
          intro hq0; rw [hq0, mul_zero] at hq; omega
        omega
      nlinarith
    -- Write p as a sum of products over the list of p.1.support
    let L : List (Fin 2 →₀ ℕ) := p.1.support.toList
    have hL_nodup : L.Nodup := Finset.nodup_toList p.1.support
    have hL_mem : ∀ m, m ∈ L ↔ m ∈ p.1.support := fun m => Finset.mem_toList
    let aF : ℕ → veroneseChart n := fun k =>
      if hk : k < L.length then
        let m := L.get ⟨k, hk⟩
        let i := min (m 0) n
        veroneseMon n i (n - i) (by rw [Nat.add_sub_of_le (min_le_right _ _)])
          (MvPolynomial.coeff m p.1)
      else 0
    let bF : ℕ → veroneseChart n := fun k =>
      if hk : k < L.length then
        let m := L.get ⟨k, hk⟩
        let i := min (m 0) n
        veroneseMon n (m 0 - i) (m 1 - (n - i)) (by
          have hmem : m ∈ p.1.support := (hL_mem m).mp (List.get_mem L ⟨k, hk⟩)
          have h2n := hge2n m hmem
          have hdvd := p.2 m hmem
          have hadd : (m 0 - i) + (m 1 - (n - i)) = m 0 + m 1 - n := by
            have hi1 : i ≤ m 0 := min_le_left _ _
            have hi2 : n - i ≤ m 1 := by
              by_cases hle : m 0 ≤ n
              · simp [i, min_eq_left hle]; omega
              · simp [i, min_eq_right (le_of_not_ge hle)]
            omega
          rw [hadd]
          exact Nat.dvd_sub hdvd (dvd_refl n)) 1
      else 0
    refine ⟨Finset.range L.length, aF, bF, ?_, ?_⟩
    · intro k hk
      have hklt : k < L.length := Finset.mem_range.mp hk
      simp only [aF, bF, dif_pos hklt]
      set m := L.get ⟨k, hklt⟩
      have hmem : m ∈ p.1.support := (hL_mem m).mp (List.get_mem L ⟨k, hklt⟩)
      have h2n := hge2n m hmem
      set i := min (m 0) n
      constructor
      · unfold vertexIdeal veroneseMon
        rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial]
        have hne : mon2 i (n - i) ≠ 0 := by
          intro h
          have h0 : i = 0 := by have := congrArg (fun f => f 0) h; simpa [mon2_apply_0] using this
          have h1 : n - i = 0 := by have := congrArg (fun f => f 1) h; simpa [mon2_apply_1] using this
          omega
        rw [if_neg hne]
      · unfold vertexIdeal veroneseMon
        rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial]
        have hne : mon2 (m 0 - i) (m 1 - (n - i)) ≠ 0 := by
          intro h
          have h0 : m 0 - i = 0 := by
            have := congrArg (fun f => f 0) h; simpa [mon2_apply_0] using this
          have h1 : m 1 - (n - i) = 0 := by
            have := congrArg (fun f => f 1) h; simpa [mon2_apply_1] using this
          have hi1 : i ≤ m 0 := min_le_left _ _
          have hi2 : i ≤ n := min_le_right _ _
          omega
        rw [if_neg hne]
    · apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have hterm : ∀ (k : ℕ) (hk : k ∈ Finset.range L.length),
          (aF k * bF k).1 =
            MvPolynomial.monomial (L.get ⟨k, Finset.mem_range.mp hk⟩)
              (MvPolynomial.coeff (L.get ⟨k, Finset.mem_range.mp hk⟩) p.1) := by
        intro k hk
        have hklt : k < L.length := Finset.mem_range.mp hk
        simp only [Subring.coe_mul, aF, bF, dif_pos hklt, veroneseMon]
        rw [MvPolynomial.monomial_mul, mul_one]
        set m := L.get ⟨k, hklt⟩
        have hmem : m ∈ p.1.support := (hL_mem m).mp (List.get_mem L ⟨k, hklt⟩)
        have h2n := hge2n m hmem
        set i := min (m 0) n
        have hi1 : i ≤ m 0 := min_le_left _ _
        have hi2 : n - i ≤ m 1 := by
          by_cases hle : m 0 ≤ n
          · simp [i, min_eq_left hle]; omega
          · simp [i, min_eq_right (le_of_not_ge hle)]
        have harg : mon2 i (n - i) + mon2 (m 0 - i) (m 1 - (n - i)) = m := by
          ext j
          fin_cases j
          · simp [mon2, Finsupp.add_apply]; omega
          · simp [mon2, Finsupp.add_apply]; omega
        rw [harg]
      have h1 : (Finset.range L.length).sum (fun k => (aF k * bF k).1) =
          (Finset.univ : Finset (Fin L.length)).sum
            (fun k => MvPolynomial.monomial (L.get k) (MvPolynomial.coeff (L.get k) p.1)) := by
        have hfin : (Finset.univ : Finset (Fin L.length)).sum
              (fun k => MvPolynomial.monomial (L.get k) (MvPolynomial.coeff (L.get k) p.1)) =
            (Finset.range L.length).sum (fun k =>
              if hk : k < L.length then
                MvPolynomial.monomial (L.get ⟨k, hk⟩) (MvPolynomial.coeff (L.get ⟨k, hk⟩) p.1)
              else 0) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k =>
            if hk : k < L.length then
              MvPolynomial.monomial (L.get ⟨k, hk⟩) (MvPolynomial.coeff (L.get ⟨k, hk⟩) p.1)
            else 0)]
          refine Finset.sum_congr rfl fun k _ => by simp [k.2]
        rw [hfin]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hterm k hk, dif_pos (Finset.mem_range.mp hk)]
      have h2 : (Finset.univ : Finset (Fin L.length)).sum
            (fun k => MvPolynomial.monomial (L.get k) (MvPolynomial.coeff (L.get k) p.1)) =
          p.1.support.sum (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m p.1)) := by
        refine Finset.sum_nbij (fun k => L.get k) ?_ ?_ ?_ ?_
        · intro k _; exact (hL_mem _).mp (List.get_mem L k)
        · intro k₁ _ k₂ _ h
          exact (List.nodup_iff_injective_get.mp hL_nodup) h
        · intro m hm
          obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((hL_mem m).mpr hm)
          exact ⟨k, Finset.mem_univ k, rfl⟩
        · intro k _; rfl
      rw [h1, h2, ← MvPolynomial.as_sum p.1]
  · rintro ⟨s, a, b, hab, rfl⟩
    funext i
    simp only [cotangentMap, Pi.zero_apply]
    rw [AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Subring.coe_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : x.1 ∈ (a k).1.support
    · by_cases h2 : x.2 ∈ (b k).1.support
      · exfalso
        have hge1 := vertex_support_ge_n (hab k hk).1 h1
        have hge2 := vertex_support_ge_n (hab k hk).2 h2
        have hadd := Finset.mem_antidiagonal.mp hx
        have hdeg : (x.1 + x.2) 0 + (x.1 + x.2) 1 = n := by
          rw [hadd, mon2_apply_0, mon2_apply_1]
          exact Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
        have hsum : (x.1 + x.2) 0 + (x.1 + x.2) 1 = (x.1 0 + x.1 1) + (x.2 0 + x.2 1) := by
          simp [Finsupp.add_apply]; omega
        omega
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]

private lemma ringEquiv_veroneseC {n₁ n₂ : ℕ} (e : veroneseChart n₁ ≃+* veroneseChart n₂)
    (c : ℚ) : e (veroneseC n₁ c) = veroneseC n₂ c := by
  have hnat : ∀ k : ℕ, veroneseC n₁ (k : ℚ) = (k : veroneseChart n₁) := by
    intro k; apply Subtype.ext; simp [veroneseC]
  have hnat2 : ∀ k : ℕ, veroneseC n₂ (k : ℚ) = (k : veroneseChart n₂) := by
    intro k; apply Subtype.ext; simp [veroneseC]
  have hint : ∀ z : ℤ, veroneseC n₁ (z : ℚ) = (z : veroneseChart n₁) := by
    intro z; apply Subtype.ext; simp [veroneseC]
  have hint2 : ∀ z : ℤ, veroneseC n₂ (z : ℚ) = (z : veroneseChart n₂) := by
    intro z; apply Subtype.ext; simp [veroneseC]
  have hmul : veroneseC n₁ c * veroneseC n₁ (c.den : ℚ) = veroneseC n₁ (c.num : ℚ) := by
    apply Subtype.ext
    change MvPolynomial.C c * MvPolynomial.C (c.den : ℚ) = MvPolynomial.C (c.num : ℚ)
    rw [← map_mul, Rat.mul_den_eq_num]
  have he_mul : e (veroneseC n₁ c) * veroneseC n₂ (c.den : ℚ) = veroneseC n₂ (c.num : ℚ) := by
    have h := congrArg e hmul
    rw [map_mul, hnat, map_natCast, ← hnat2, hint, map_intCast, ← hint2] at h
    exact h
  have hden_ne : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hinv : veroneseC n₂ (c.den : ℚ) * veroneseC n₂ (c.den : ℚ)⁻¹ = 1 := by
    apply Subtype.ext
    change MvPolynomial.C (c.den : ℚ) * MvPolynomial.C (c.den : ℚ)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hden_ne, map_one]
  calc e (veroneseC n₁ c)
      = e (veroneseC n₁ c) * (veroneseC n₂ (c.den : ℚ) * veroneseC n₂ (c.den : ℚ)⁻¹) := by
        rw [hinv, mul_one]
    _ = (e (veroneseC n₁ c) * veroneseC n₂ (c.den : ℚ)) * veroneseC n₂ (c.den : ℚ)⁻¹ := by
        rw [mul_assoc]
    _ = veroneseC n₂ (c.num : ℚ) * veroneseC n₂ (c.den : ℚ)⁻¹ := by rw [he_mul]
    _ = veroneseC n₂ c := by
        apply Subtype.ext
        change MvPolynomial.C (c.num : ℚ) * MvPolynomial.C (c.den : ℚ)⁻¹ = MvPolynomial.C c
        rw [← map_mul, ← div_eq_mul_inv, Rat.num_div_den]

private lemma veronese_vertex_noniso (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (e : veroneseChart n₁ ≃+* veroneseChart n₂)
    (hv : ∀ p, vertexIdeal n₂ (e p) ↔ vertexIdeal n₁ p) :
    n₁ = n₂ := by
  have hv_symm : ∀ q, vertexIdeal n₁ (e.symm q) ↔ vertexIdeal n₂ q := by
    intro q
    have h := hv (e.symm q)
    simpa using h.symm
  have hsq_fwd : ∀ p, inVertexIdealSq n₁ p → inVertexIdealSq n₂ (e p) := by
    rintro p ⟨s, a, b, hab, rfl⟩
    refine ⟨s, fun i => e (a i), fun i => e (b i), ?_, ?_⟩
    · intro i hi
      exact ⟨(hv (a i)).mpr (hab i hi).1, (hv (b i)).mpr (hab i hi).2⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_mul e _ _
  have hsq_bwd : ∀ q, inVertexIdealSq n₂ q → inVertexIdealSq n₁ (e.symm q) := by
    rintro q ⟨s, a, b, hab, rfl⟩
    refine ⟨s, fun i => e.symm (a i), fun i => e.symm (b i), ?_, ?_⟩
    · intro i hi
      exact ⟨(hv_symm (a i)).mpr (hab i hi).1, (hv_symm (b i)).mpr (hab i hi).2⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_mul e.symm _ _
  have hlift_add : ∀ (n : ℕ) (u v : Fin (n + 1) → ℚ),
      cotangentLift n (u + v) = cotangentLift n u + cotangentLift n v := by
    intro n u v
    apply Subtype.ext
    simp only [cotangentLift, Subring.coe_add, AddSubmonoidClass.coe_finsetSum, veroneseMon,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      simp [Pi.add_apply, map_add]
  have hlift_smul : ∀ (n : ℕ) (c : ℚ) (u : Fin (n + 1) → ℚ),
      cotangentLift n (c • u) = veroneseC n c * cotangentLift n u := by
    intro n c u
    apply Subtype.ext
    simp only [cotangentLift, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, veroneseC,
      veroneseMon, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [MvPolynomial.C_mul_monomial]
      rfl
  let T : (Fin (n₁ + 1) → ℚ) ≃ₗ[ℚ] (Fin (n₂ + 1) → ℚ) := {
    toFun := fun v => cotangentMap n₂ (e (cotangentLift n₁ v))
    invFun := fun w => cotangentMap n₁ (e.symm (cotangentLift n₂ w))
    map_add' := fun u v => by
      rw [hlift_add, map_add, cotangentMap_add]
    map_smul' := fun c u => by
      rw [hlift_smul, map_mul, ringEquiv_veroneseC, cotangentMap_smul]
      rfl
    left_inv := fun v => by
      let q := e (cotangentLift n₁ v)
      have hqv : vertexIdeal n₂ q := (hv _).mpr (cotangentLift_vertex n₁ hn₁ v)
      let diff := cotangentLift n₂ (cotangentMap n₂ q) - q
      have hdiff_v : vertexIdeal n₂ diff := by
        unfold vertexIdeal diff
        change MvPolynomial.constantCoeff ((cotangentLift n₂ (cotangentMap n₂ q)).1 - q.1) = 0
        rw [map_sub, cotangentLift_vertex n₂ hn₂, hqv, sub_self]
      have hdiff_ker : cotangentMap n₂ diff = 0 := by
        have hadd : cotangentMap n₂ (diff + q) = cotangentMap n₂ diff + cotangentMap n₂ q :=
          cotangentMap_add n₂ diff q
        have hdq : diff + q = cotangentLift n₂ (cotangentMap n₂ q) := sub_add_cancel _ _
        rw [hdq, cotangentMap_lift] at hadd
        funext i
        have hi := congrFun hadd i
        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        linarith
      have hdiff_sq : inVertexIdealSq n₂ diff :=
        (cotangentMap_ker_iff n₂ hn₂ diff hdiff_v).mp hdiff_ker
      have hback_sq : inVertexIdealSq n₁ (e.symm diff) := hsq_bwd diff hdiff_sq
      have hback_v : vertexIdeal n₁ (e.symm diff) := (hv_symm diff).mpr hdiff_v
      have hback_ker : cotangentMap n₁ (e.symm diff) = 0 :=
        (cotangentMap_ker_iff n₁ hn₁ (e.symm diff) hback_v).mpr hback_sq
      have hdecomp : e.symm (cotangentLift n₂ (cotangentMap n₂ q)) =
          e.symm diff + cotangentLift n₁ v := by
        have : e.symm diff + e.symm q = e.symm (diff + q) := (map_add e.symm _ _).symm
        rw [sub_add_cancel] at this
        simpa [q] using this.symm
      dsimp only
      rw [hdecomp, cotangentMap_add, hback_ker, zero_add, cotangentMap_lift]
    right_inv := fun w => by
      let p := e.symm (cotangentLift n₂ w)
      have hpv : vertexIdeal n₁ p := (hv_symm _).mpr (cotangentLift_vertex n₂ hn₂ w)
      let diff := cotangentLift n₁ (cotangentMap n₁ p) - p
      have hdiff_v : vertexIdeal n₁ diff := by
        unfold vertexIdeal diff
        change MvPolynomial.constantCoeff ((cotangentLift n₁ (cotangentMap n₁ p)).1 - p.1) = 0
        rw [map_sub, cotangentLift_vertex n₁ hn₁, hpv, sub_self]
      have hdiff_ker : cotangentMap n₁ diff = 0 := by
        have hadd : cotangentMap n₁ (diff + p) = cotangentMap n₁ diff + cotangentMap n₁ p :=
          cotangentMap_add n₁ diff p
        have hdp : diff + p = cotangentLift n₁ (cotangentMap n₁ p) := sub_add_cancel _ _
        rw [hdp, cotangentMap_lift] at hadd
        funext i
        have hi := congrFun hadd i
        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        linarith
      have hdiff_sq : inVertexIdealSq n₁ diff :=
        (cotangentMap_ker_iff n₁ hn₁ diff hdiff_v).mp hdiff_ker
      have hfwd_sq : inVertexIdealSq n₂ (e diff) := hsq_fwd diff hdiff_sq
      have hfwd_v : vertexIdeal n₂ (e diff) := (hv diff).mpr hdiff_v
      have hfwd_ker : cotangentMap n₂ (e diff) = 0 :=
        (cotangentMap_ker_iff n₂ hn₂ (e diff) hfwd_v).mpr hfwd_sq
      have hdecomp : e (cotangentLift n₁ (cotangentMap n₁ p)) =
          e diff + cotangentLift n₂ w := by
        have : e diff + e p = e (diff + p) := (map_add e _ _).symm
        rw [sub_add_cancel] at this
        simpa [p] using this.symm
      dsimp only
      rw [hdecomp, cotangentMap_add, hfwd_ker, zero_add, cotangentMap_lift]
  }
  have hdim := LinearEquiv.finrank_eq T
  simp only [Module.finrank_fin_fun] at hdim
  omega

/-! ### Part 6: Singularity / non-UFD failure on `veroneseChart n` for all `n ≥ 2` -/

private lemma exists_lex_max_support {p : MvPolynomial (Fin 2) ℚ} (hp : p ≠ 0) :
    ∃ m ∈ p.support, ∀ m' ∈ p.support,
      m' 0 + m' 1 < m 0 + m 1 ∨ (m' 0 + m' 1 = m 0 + m 1 ∧ m' 0 ≤ m 0) := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let D : ℕ := p.support.sup (fun m => m 0 + m 1)
  have hD_ex : ∃ m ∈ p.support, m 0 + m 1 = D := by
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup p.support hne (fun m => m 0 + m 1)
    exact ⟨m, hm, hmd.symm⟩
  let top := p.support.filter (fun m => m 0 + m 1 = D)
  have htop_ne : top.Nonempty := by
    obtain ⟨m, hm, hmd⟩ := hD_ex
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmd⟩⟩
  obtain ⟨m, hm_top, hm_max⟩ := Finset.exists_mem_eq_sup top htop_ne (fun m => m 0)
  have hm_supp : m ∈ p.support := (Finset.mem_filter.mp hm_top).1
  have hm_deg : m 0 + m 1 = D := (Finset.mem_filter.mp hm_top).2
  refine ⟨m, hm_supp, fun m' hm' => ?_⟩
  have hle : m' 0 + m' 1 ≤ D := Finset.le_sup (f := fun x => x 0 + x 1) hm'
  by_cases heq : m' 0 + m' 1 = D
  · right
    refine ⟨by omega, ?_⟩
    have hm'_top : m' ∈ top := Finset.mem_filter.mpr ⟨hm', heq⟩
    have hle0 : m' 0 ≤ top.sup (fun x => x 0) := Finset.le_sup (f := fun x => x 0) hm'_top
    omega
  · left; omega

private lemma lex_max_mul_mem {u v : MvPolynomial (Fin 2) ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ m₁ ∈ u.support, ∃ m₂ ∈ v.support,
      (∀ m' ∈ u.support, m' 0 + m' 1 ≤ m₁ 0 + m₁ 1) ∧
      (∀ m' ∈ v.support, m' 0 + m' 1 ≤ m₂ 0 + m₂ 1) ∧
      m₁ + m₂ ∈ (u * v).support := by
  obtain ⟨m₁, hm₁, hmax₁⟩ := exists_lex_max_support hu
  obtain ⟨m₂, hm₂, hmax₂⟩ := exists_lex_max_support hv
  refine ⟨m₁, hm₁, m₂, hm₂,
    fun m' hm' => by rcases hmax₁ m' hm' with h | ⟨h, _⟩ <;> omega,
    fun m' hm' => by rcases hmax₂ m' hm' with h | ⟨h, _⟩ <;> omega, ?_⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  have huniq : ∀ x ∈ Finset.antidiagonal (m₁ + m₂),
      MvPolynomial.coeff x.1 u * MvPolynomial.coeff x.2 v =
        if x = (m₁, m₂) then MvPolynomial.coeff m₁ u * MvPolynomial.coeff m₂ v else 0 := by
    intro x hx
    by_cases hxeq : x = (m₁, m₂)
    · rw [hxeq, if_pos rfl]
    · rw [if_neg hxeq]
      by_cases h1 : x.1 ∈ u.support
      · by_cases h2 : x.2 ∈ v.support
        · exfalso
          have hadd : x.1 + x.2 = m₁ + m₂ := Finset.mem_antidiagonal.mp hx
          have hdeg_eq : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) =
              (m₁ 0 + m₁ 1) + (m₂ 0 + m₂ 1) := by
            have h0 := congrArg (fun f => f 0) hadd
            have h1' := congrArg (fun f => f 1) hadd
            simp only [Finsupp.add_apply] at h0 h1'
            omega
          have h0_eq : x.1 0 + x.2 0 = m₁ 0 + m₂ 0 := by
            have := congrArg (fun f => f 0) hadd
            simpa [Finsupp.add_apply] using this
          have h1_eq : x.1 1 + x.2 1 = m₁ 1 + m₂ 1 := by
            have := congrArg (fun f => f 1) hadd
            simpa [Finsupp.add_apply] using this
          rcases hmax₁ x.1 h1 with hl1 | ⟨hd1, hx1⟩
          · rcases hmax₂ x.2 h2 with hl2 | ⟨hd2, _⟩ <;> omega
          · rcases hmax₂ x.2 h2 with hl2 | ⟨hd2, hx2⟩
            · omega
            · have hx1_eq : x.1 0 = m₁ 0 := by omega
              have hx2_eq : x.2 0 = m₂ 0 := by omega
              have hy1_eq : x.1 1 = m₁ 1 := by omega
              have hy2_eq : x.2 1 = m₂ 1 := by omega
              apply hxeq
              ext i
              · fin_cases i <;> assumption
              · fin_cases i <;> assumption
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
  have hmem_anti : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) := Finset.mem_antidiagonal.mpr rfl
  rw [if_pos hmem_anti]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₁) (MvPolynomial.mem_support_iff.mp hm₂)

private lemma veronese_mon_irred {n i j : ℕ} (hn : 1 ≤ n) (hij : i + j = n) :
    let x := veroneseMon n i j (by rw [hij]) 1
    x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ u v : veroneseChart n, x = u * v → IsUnit u ∨ IsUnit v := by
  intro x
  have hx_ne : x ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : veroneseChart n => MvPolynomial.coeff (mon2 i j) p.1) h0
    simp [x, veroneseMon] at hc
  have hx_not_unit : ¬ IsUnit x := by
    rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hv_ne : v.1 ≠ 0 := by
      intro hv0
      have h1 : (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
        have := congrArg Subtype.val huv
        simp [hv0] at this
      exact one_ne_zero h1
    obtain ⟨m₁, hm₁, m₂, hm₂, _, _, hm_prod⟩ := lex_max_mul_mem (by
      intro h; exact hx_ne (Subtype.ext h)) hv_ne
    have h1 : m₁ = mon2 i j := by
      rw [MvPolynomial.mem_support_iff] at hm₁
      change MvPolynomial.coeff m₁ (MvPolynomial.monomial (mon2 i j) 1) ≠ 0 at hm₁
      rw [MvPolynomial.coeff_monomial] at hm₁
      by_contra hne; simp [Ne.symm hne] at hm₁
    have hprod_one : x.1 * v.1 = 1 := congrArg Subtype.val huv
    rw [hprod_one, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm_prod
    have h0 : 0 = m₁ + m₂ := by
      by_contra hne; simp [hne] at hm_prod
    have hdeg0 : (m₁ + m₂) 0 + (m₁ + m₂) 1 = 0 := by rw [← h0]; simp
    have hdeg1 : m₁ 0 + m₁ 1 = n := by rw [h1, mon2_apply_0, mon2_apply_1, hij]
    have hsum : (m₁ + m₂) 0 + (m₁ + m₂) 1 = (m₁ 0 + m₁ 1) + (m₂ 0 + m₂ 1) := by
      simp [Finsupp.add_apply]; omega
    omega
  refine ⟨hx_ne, hx_not_unit, fun u v huv => ?_⟩
  have hu_ne : u.1 ≠ 0 := by
    intro hu0
    apply hx_ne
    apply Subtype.ext
    have := congrArg Subtype.val huv
    simpa [hu0] using this
  have hv_ne : v.1 ≠ 0 := by
    intro hv0
    apply hx_ne
    apply Subtype.ext
    have := congrArg Subtype.val huv
    simpa [hv0] using this
  have hunit_of_const : ∀ w : veroneseChart n, w.1 ≠ 0 →
      (∀ m ∈ w.1.support, m 0 + m 1 = 0) → IsUnit w := by
    intro w hw_ne hw0
    have hw_eq : w = veroneseC n (MvPolynomial.coeff 0 w.1) := by
      apply Subtype.ext
      ext m
      change MvPolynomial.coeff m w.1 = MvPolynomial.coeff m (MvPolynomial.C _)
      rw [MvPolynomial.coeff_C]
      by_cases hm : 0 = m
      · subst hm; simp
      · rw [if_neg hm]
        by_contra hne
        have h0 := hw0 m (MvPolynomial.mem_support_iff.mpr hne)
        apply hm
        ext r
        fin_cases r <;> simp <;> omega
    have hc_ne : MvPolynomial.coeff 0 w.1 ≠ 0 := by
      intro hc0
      apply hw_ne
      rw [congrArg Subtype.val hw_eq, hc0]
      simp [veroneseC]
    rw [hw_eq]
    refine ⟨⟨veroneseC n (MvPolynomial.coeff 0 w.1), veroneseC n (MvPolynomial.coeff 0 w.1)⁻¹,
      ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change MvPolynomial.C _ * MvPolynomial.C _ = 1
      rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]
    · apply Subtype.ext
      change MvPolynomial.C _ * MvPolynomial.C _ = 1
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  by_cases hu0 : ∀ m ∈ u.1.support, m 0 + m 1 = 0
  · exact Or.inl (hunit_of_const u hu_ne hu0)
  · by_cases hv0 : ∀ m ∈ v.1.support, m 0 + m 1 = 0
    · exact Or.inr (hunit_of_const v hv_ne hv0)
    · exfalso
      push Not at hu0 hv0
      obtain ⟨mu, hmu, hmu_ne⟩ := hu0
      obtain ⟨mv, hmv, hmv_ne⟩ := hv0
      obtain ⟨m₁, hm₁, m₂, hm₂, hmax₁, hmax₂, hprod⟩ := lex_max_mul_mem hu_ne hv_ne
      have hge1 : n ≤ m₁ 0 + m₁ 1 := by
        have hmu_ge : n ≤ mu 0 + mu 1 := Nat.le_of_dvd (by omega) (u.2 mu hmu)
        have := hmax₁ mu hmu
        omega
      have hge2 : n ≤ m₂ 0 + m₂ 1 := by
        have hmv_ge : n ≤ mv 0 + mv 1 := Nat.le_of_dvd (by omega) (v.2 mv hmv)
        have := hmax₂ mv hmv
        omega
      have hprod_eq : u.1 * v.1 = MvPolynomial.monomial (mon2 i j) 1 :=
        (congrArg Subtype.val huv).symm
      rw [hprod_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hprod
      have heq : mon2 i j = m₁ + m₂ := by
        by_contra hne; simp [hne] at hprod
      have hdeg : (m₁ + m₂) 0 + (m₁ + m₂) 1 = n := by
        rw [← heq, mon2_apply_0, mon2_apply_1, hij]
      have hsum : (m₁ + m₂) 0 + (m₁ + m₂) 1 = (m₁ 0 + m₁ 1) + (m₂ 0 + m₂ 1) := by
        simp [Finsupp.add_apply]; omega
      omega

private lemma veronese_not_dvd_xn {n i j : ℕ} (hi : i < n) (hij : i + j = n) :
    ¬ (veroneseMon n n 0 (by simp) 1 ∣ veroneseMon n i j (by rw [hij]) 1) := by
  rintro ⟨w, hw⟩
  have hc := congrArg (fun p : veroneseChart n => MvPolynomial.coeff (mon2 i j) p.1) hw
  change MvPolynomial.coeff (mon2 i j) (MvPolynomial.monomial (mon2 i j) 1) =
    MvPolynomial.coeff (mon2 i j) (MvPolynomial.monomial (mon2 n 0) 1 * w.1) at hc
  rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_mul] at hc
  have hzero : (Finset.antidiagonal (mon2 i j)).sum
      (fun x => MvPolynomial.coeff x.1 (MvPolynomial.monomial (mon2 n 0) 1) *
        MvPolynomial.coeff x.2 w.1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hxn
    · exfalso
      have hadd := Finset.mem_antidiagonal.mp hx
      have h0 := congrArg (fun f => f 0) hadd
      rw [← hxn] at h0
      simp only [Finsupp.add_apply, mon2_apply_0] at h0
      omega
    · rw [zero_mul]
  rw [hzero] at hc
  exact one_ne_zero hc

private lemma veronese_non_ufd (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b c d : veroneseChart n,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      ¬ IsUnit a ∧ ¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit d ∧
      (∀ u v : veroneseChart n, a = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, b = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, c = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, d = u * v → IsUnit u ∨ IsUnit v) ∧
      a * b = c * d ∧ ¬ (a ∣ c) ∧ ¬ (a ∣ d) := by
  have hn1 : 1 ≤ n := by omega
  let a := veroneseMon n n 0 (by simp) 1
  let b := veroneseMon n 0 n (by simp) 1
  let c := veroneseMon n (n - 1) 1 (by rw [Nat.sub_add_cancel hn1]) 1
  let d := veroneseMon n 1 (n - 1) (by rw [Nat.add_sub_of_le hn1]) 1
  have ha := veronese_mon_irred (n := n) (i := n) (j := 0) hn1 (by omega)
  have hb := veronese_mon_irred (n := n) (i := 0) (j := n) hn1 (by omega)
  have hc := veronese_mon_irred (n := n) (i := n - 1) (j := 1) hn1 (by omega)
  have hd := veronese_mon_irred (n := n) (i := 1) (j := n - 1) hn1 (by omega)
  refine ⟨a, b, c, d, ha.1, hb.1, hc.1, hd.1, ha.2.1, hb.2.1, hc.2.1, hd.2.1,
    ha.2.2, hb.2.2, hc.2.2, hd.2.2, ?_,
    veronese_not_dvd_xn (by omega) (by omega),
    veronese_not_dvd_xn (by omega) (by omega)⟩
  apply Subtype.ext
  change MvPolynomial.monomial (mon2 n 0) 1 * MvPolynomial.monomial (mon2 0 n) 1 =
    MvPolynomial.monomial (mon2 (n - 1) 1) 1 * MvPolynomial.monomial (mon2 1 (n - 1)) 1
  rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
  have harg : mon2 n 0 + mon2 0 n = mon2 (n - 1) 1 + mon2 1 (n - 1) := by
    ext r
    fin_cases r
    · simp [mon2, Finsupp.add_apply]; omega
    · simp [mon2, Finsupp.add_apply]; omega
  rw [harg]

end OMA_mo_308960_Proof

theorem OMA.solution : type_of% @OMA.S_mo_308960.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ g hg
    refine ⟨OMA_mo_308960_Proof.scaleGrading_one g,
      fun m₁ m₂ hm₁ hm₂ => OMA_mo_308960_Proof.scaleGrading_comp g m₁ m₂ hm₁ hm₂,
      fun m hm => ⟨OMA_mo_308960_Proof.scaleGrading_isNatGrading hg hm,
        fun a => OMA_mo_308960_Proof.scaleGrading_irrelevant g a,
        fun P => OMA_mo_308960_Proof.scaleGrading_proj g hm P,
        fun d f k a hf => OMA_mo_308960_Proof.scaleGrading_homog g hm d f k a hf⟩⟩
  · intro A _ g₁ g₂ _ _ hsub P hP1 hP2hom
    exact OMA_mo_308960_Proof.irrelevant_preorder g₁ g₂ hsub P hP1 hP2hom
  · intro w
    exact OMA_mo_308960_Proof.weightGrading_isNatGrading w
  · exact OMA_mo_308960_Proof.proj_empty_zero_weight
  · intro a _
    exact OMA_mo_308960_Proof.proj_affine_chamber a
  · intro a b ha _
    exact ⟨fun P hP => OMA_mo_308960_Proof.proj_cover_pos2 a b P hP,
      fun p => OMA_mo_308960_Proof.chart2X_bridge a b ha p,
      OMA_mo_308960_Proof.chart2X_equiv_poly a b ha⟩
  · intro w
    exact OMA_mo_308960_Proof.weightGrading_isNatGrading w
  · intro n hn
    exact ⟨fun p => OMA_mo_308960_Proof.birational_chart_x n p,
      fun p => OMA_mo_308960_Proof.veroneseChart_bridge n hn p,
      ⟨OMA_mo_308960_Proof.cotangentMap n,
        OMA_mo_308960_Proof.cotangentMap_add n,
        OMA_mo_308960_Proof.cotangentMap_smul n,
        fun v => ⟨OMA_mo_308960_Proof.cotangentLift n v,
          OMA_mo_308960_Proof.cotangentLift_vertex n hn v,
          OMA_mo_308960_Proof.cotangentMap_lift n v⟩,
        fun p hp => OMA_mo_308960_Proof.cotangentMap_ker_iff n hn p hp⟩⟩
  · intro n₁ n₂ hn₁ hn₂ e hv
    exact OMA_mo_308960_Proof.veronese_vertex_noniso n₁ n₂ hn₁ hn₂ e hv
  · intro n hn
    exact OMA_mo_308960_Proof.veronese_non_ufd n hn
