import OMAStatements.S_mo_308960
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_308960

theorem x5c_g0 {A : Type} [CommRing A] {g : ℕ → A → A} (hg : isNatGrading g) (d : ℕ) :
    g d 0 = 0 := by
  have h := hg.1 d 0 0
  simp only [add_zero] at h
  exact (left_eq_add.mp h).symm ▸ rfl

def x5cWdeg {k : ℕ} (w : Fin k → ℕ) (m : Fin k →₀ ℕ) : ℕ := Finset.univ.sum fun i => w i * m i

theorem x5c_wdeg_add {k : ℕ} (w : Fin k → ℕ) (x y : Fin k →₀ ℕ) :
    x5cWdeg w (x + y) = x5cWdeg w x + x5cWdeg w y := by
  simp [x5cWdeg, mul_add, Finset.sum_add_distrib]

theorem x5c_coeff_wg {k : ℕ} (w : Fin k → ℕ) (d : ℕ) (p : MvPolynomial (Fin k) ℚ)
    (m : Fin k →₀ ℕ) :
    MvPolynomial.coeff m (weightGrading w d p) =
      if x5cWdeg w m = d then MvPolynomial.coeff m p else 0 := by
  rw [weightGrading, MvPolynomial.coeff_sum]
  simp only [apply_ite (MvPolynomial.coeff m), MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero]
  rw [Finset.sum_eq_single m]
  · unfold x5cWdeg; by_cases h : (∑ i, w i * m i) = d <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro hm; simp [MvPolynomial.notMem_support_iff.mp hm]

theorem x5c_mul_zero {k : ℕ} (w : Fin k → ℕ) (i j : ℕ) (a b : MvPolynomial (Fin k) ℚ)
    (m : Fin k →₀ ℕ) (hm : x5cWdeg w m ≠ i + j) :
    MvPolynomial.coeff m (weightGrading w i a * weightGrading w j b) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [x5c_coeff_wg, x5c_coeff_wg]
  split_ifs with h1 h2
  · exfalso; apply hm
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, x5c_wdeg_add, h1, h2]
  all_goals simp

theorem x5c_wg_grading {k : ℕ} (w : Fin k → ℕ) : isNatGrading (weightGrading w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b; ext m; simp only [x5c_coeff_wg, MvPolynomial.coeff_add]; split_ifs <;> simp
  · intro d e a
    by_cases hde : d = e
    · subst hde; rw [if_pos rfl]; ext m; simp only [x5c_coeff_wg]; split_ifs <;> rfl
    · rw [if_neg hde]; ext m; simp only [x5c_coeff_wg, MvPolynomial.coeff_zero]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hde
      all_goals rfl
  · intro a
    have hle : ∀ m, MvPolynomial.coeff m a ≠ 0 →
        x5cWdeg w m < a.support.sup (x5cWdeg w) + 1 := by
      intro m hm
      have := Finset.le_sup (f := x5cWdeg w) (MvPolynomial.mem_support_iff.mpr hm)
      omega
    refine ⟨a.support.sup (x5cWdeg w) + 1, ?_, ?_⟩
    · intro d hd; ext m; simp only [x5c_coeff_wg, MvPolynomial.coeff_zero]
      split_ifs with h
      · by_contra hc; have := hle m hc; omega
      · rfl
    · ext m; rw [MvPolynomial.coeff_sum]; simp only [x5c_coeff_wg]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hc; exact h (Finset.mem_range.mpr (hle m (Ne.symm hc)))
  · ext m; rw [x5c_coeff_wg, MvPolynomial.coeff_one]
    by_cases h : 0 = m
    · subst h; simp [x5cWdeg]
    · simp [h]
  · intro d i j a b
    by_cases hd : d = i + j
    · subst hd; rw [if_pos rfl]; ext m; rw [x5c_coeff_wg]
      split_ifs with h
      · rfl
      · rw [x5c_mul_zero w i j a b m h]
    · rw [if_neg hd]; ext m; rw [x5c_coeff_wg, MvPolynomial.coeff_zero]
      split_ifs with h
      · exact x5c_mul_zero w i j a b m (by omega)
      · rfl

theorem x5c_ideal_mem {k : ℕ} (P : MvPolynomial (Fin k) ℚ → Prop) (p0 : P 0)
    (padd : ∀ a b, P a → P b → P (a + b)) (pmul : ∀ r a, P a → P (r * a))
    (q : MvPolynomial (Fin k) ℚ)
    (hq : ∀ m ∈ q.support, ∃ i, 1 ≤ m i ∧ P (MvPolynomial.X i)) : P q := by
  classical
  have key : ∀ s ⊆ q.support,
      P (∑ v ∈ s, MvPolynomial.monomial v (MvPolynomial.coeff v q)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using p0
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      apply padd
      · obtain ⟨i, hi, hPi⟩ := hq a (hs (Finset.mem_insert_self a s))
        have e : MvPolynomial.monomial a (MvPolynomial.coeff a q) =
            MvPolynomial.monomial (a - Finsupp.single i 1) (MvPolynomial.coeff a q) *
              MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
        rw [e]
        exact pmul _ _ hPi
      · exact ih (subset_trans (Finset.subset_insert a s) hs)
  have := key q.support subset_rfl
  rwa [← MvPolynomial.as_sum] at this

theorem x5c_irr_supp {k : ℕ} (w : Fin k → ℕ) (q : MvPolynomial (Fin k) ℚ)
    (hq : isIrrelevant (weightGrading w) q) : ∀ m ∈ q.support, x5cWdeg w m ≠ 0 := by
  intro m hm h0
  have := congrArg (MvPolynomial.coeff m) hq
  rw [x5c_coeff_wg, if_pos h0, MvPolynomial.coeff_zero] at this
  exact (MvPolynomial.mem_support_iff.mp hm) this

theorem x5c_weight0 : ∀ P, ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P := by
  rintro P ⟨p1, -, -, -, -, -, a, ha, hPa⟩
  have : a = 0 := by
    ext m
    have := congrArg (MvPolynomial.coeff m) ha
    rw [x5c_coeff_wg] at this
    simpa [x5cWdeg] using this
  exact hPa (this ▸ p1)

theorem x5c_a0 (a : ℕ) :
    (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P →
        ¬ P (MvPolynomial.X 0)) ∧
      (∀ p : Polynomial ℚ, p ∈ chart2X a 0) := by
  refine ⟨?_, ?_⟩
  · rintro P ⟨p1, p2, p3, -, -, -, q, hq, hPq⟩ hX
    apply hPq
    refine x5c_ideal_mem P p1 p2 p3 q fun m hm => ⟨0, ?_, hX⟩
    have := x5c_irr_supp _ q hq m hm
    simp [x5cWdeg] at this
    omega
  · intro p j _; simp

theorem x5c_ab_proj (a b : ℕ) :
    ∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P →
        ¬ P (MvPolynomial.X 0) ∨ ¬ P (MvPolynomial.X 1) := by
  rintro P ⟨p1, p2, p3, -, -, -, q, hq, hPq⟩
  by_contra hcon
  push Not at hcon
  apply hPq
  refine x5c_ideal_mem P p1 p2 p3 q fun m hm => ?_
  have := x5c_irr_supp _ q hq m hm
  simp [x5cWdeg, Fin.sum_univ_two] at this
  by_cases h0 : m 0 = 0
  · exact ⟨1, by omega, hcon.2⟩
  · exact ⟨0, by omega, hcon.1⟩

theorem x5c_scale_mul {A : Type} [Zero A] (g : ℕ → A → A) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (a : A) :
    scaleGrading m g (m * d) a = g d a := by
  simp [scaleGrading, Nat.mul_div_cancel_left d (by omega : 0 < m)]

theorem x5c_sum_scale {A : Type} [AddCommMonoid A] (f : ℕ → A) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (Finset.range (m * N)).sum (fun d => if d % m = 0 then f (d / m) else 0) =
      (Finset.range N).sum f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp [Nat.mul_div_cancel_left N (by omega : 0 < m)]
    · intro x hx hx0
      rw [Finset.mem_range] at hx
      have : (m * N + x) % m = x := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
      rw [if_neg (by rw [this]; exact hx0)]
    · intro h; simp at h; omega

theorem x5c_scale_grading {A : Type} [CommRing A] {g : ℕ → A → A} (hg : isNatGrading g)
    {m : ℕ} (hm : 1 ≤ m) : isNatGrading (scaleGrading m g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have g0 := x5c_g0 ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    simp only [scaleGrading]
    split_ifs <;> simp [h1]
  · intro d e a
    simp only [scaleGrading]
    by_cases he : e % m = 0 <;> by_cases hd : d % m = 0
    · rw [if_pos he, if_pos hd, h2]
      have : d / m = e / m ↔ d = e :=
        Nat.div_left_inj (Nat.dvd_of_mod_eq_zero hd) (Nat.dvd_of_mod_eq_zero he)
      by_cases hde : d = e
      · subst hde; simp [hd]
      · rw [if_neg (fun h => hde (this.mp h)), if_neg hde]
    · rw [if_neg hd, if_neg (by rintro rfl; exact hd he)]
    · rw [if_neg he, if_pos hd, g0, if_neg (by rintro rfl; exact he hd)]
    · rw [if_neg he, if_neg hd]
      split_ifs <;> rfl
  · intro a
    obtain ⟨N, hN, hs⟩ := h3 a
    refine ⟨m * N, ?_, ?_⟩
    · intro d hd
      simp only [scaleGrading]
      split_ifs with h
      · apply hN
        have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
        by_contra hlt
        push Not at hlt
        have : d / m * m < N * m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        nlinarith
      · rfl
    · simp only [scaleGrading]
      rw [x5c_sum_scale (fun d => g d a) hm N, hs]
  · simp [scaleGrading, h4]
  · intro d i j a b
    simp only [scaleGrading]
    by_cases hi : i % m = 0
    swap
    · rw [if_neg hi, zero_mul]
      split_ifs <;> simp [g0]
    by_cases hj : j % m = 0
    swap
    · rw [if_neg hj, mul_zero]
      split_ifs <;> simp [g0]
    rw [if_pos hi, if_pos hj]
    have hij : (i + j) % m = 0 := by rw [Nat.add_mod, hi, hj]; rfl
    by_cases hd : d % m = 0
    · rw [if_pos hd, h5]
      have e1 : (i + j) / m = i / m + j / m := Nat.add_div_of_dvd_right (Nat.dvd_of_mod_eq_zero hi)
      have : d / m = (i + j) / m ↔ d = i + j :=
        Nat.div_left_inj (Nat.dvd_of_mod_eq_zero hd) (Nat.dvd_of_mod_eq_zero hij)
      rw [← e1]
      by_cases hde : d = i + j
      · simp [hde]
      · rw [if_neg (fun h => hde (this.mp h)), if_neg hde]
    · rw [if_neg hd, if_neg (by rintro rfl; exact hd hij)]

theorem x5c_part1 : ∀ (A : Type) [CommRing A] (g : ℕ → A → A), isNatGrading g →
      scaleGrading 1 g = g ∧
      (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        scaleGrading m₁ (scaleGrading m₂ g) = scaleGrading (m₁ * m₂) g) ∧
      (∀ m : ℕ, 1 ≤ m →
        isNatGrading (scaleGrading m g) ∧
        (∀ a, isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a) ∧
        (∀ P, isProjPoint (scaleGrading m g) P ↔ isProjPoint g P) ∧
        (∀ d f k a, isHomog g d f →
          isHomog (scaleGrading m g) (m * d) f ∧
          (isHomog (scaleGrading m g) (k * (m * d)) a ↔ isHomog g (k * d) a))) := by
  intro A _ g hg
  refine ⟨?_, ?_, ?_⟩
  · funext d a; simp [scaleGrading, Nat.mod_one]
  · intro m₁ m₂ h1 h2
    funext d a
    simp only [scaleGrading]
    by_cases hd1 : d % m₁ = 0
    · rw [if_pos hd1]
      have hdv := Nat.dvd_of_mod_eq_zero hd1
      by_cases hd2 : d / m₁ % m₂ = 0
      · rw [if_pos hd2, if_pos, Nat.div_div_eq_div_mul]
        apply Nat.mod_eq_zero_of_dvd
        obtain ⟨t, ht⟩ := hdv
        rw [ht, Nat.mul_div_cancel_left t (by omega)] at hd2
        obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hd2
        exact ⟨u, by rw [ht, hu, mul_assoc]⟩
      · rw [if_neg hd2, if_neg]
        intro h
        apply hd2
        obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h
        rw [hu, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        simp
    · rw [if_neg hd1, if_neg]
      intro h
      apply hd1
      obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h
      rw [hu, mul_assoc]; simp
  · intro m hm
    have hirr : ∀ a, isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a := by
      intro a; simp [isIrrelevant, scaleGrading]
    refine ⟨x5c_scale_grading hg hm, hirr, ?_, ?_⟩
    · intro P
      unfold isProjPoint
      constructor
      · rintro ⟨p1, p2, p3, p4, p5, p6, a, ha, hPa⟩
        refine ⟨p1, p2, p3, p4, p5, ?_, a, (hirr a).mp ha, hPa⟩
        intro b hb d
        have := p6 b hb (m * d)
        rwa [x5c_scale_mul g hm] at this
      · rintro ⟨p1, p2, p3, p4, p5, p6, a, ha, hPa⟩
        refine ⟨p1, p2, p3, p4, p5, ?_, a, (hirr a).mpr ha, hPa⟩
        intro b hb d
        simp only [scaleGrading]
        split_ifs
        · exact p6 b hb _
        · exact p1
    · intro d f k a hf
      refine ⟨?_, ?_⟩
      · unfold isHomog at *
        rw [x5c_scale_mul g hm]; exact hf
      · unfold isHomog
        rw [show k * (m * d) = m * (k * d) by ring, x5c_scale_mul g hm]

theorem x5c_part2 : ∀ (A : Type) [CommRing A] (g₁ g₂ : ℕ → A → A),
      isNatGrading g₁ → isNatGrading g₂ →
      (∀ a, isIrrelevant g₁ a → isIrrelevant g₂ a) →
      ∀ P, isProjPoint g₁ P → (∀ a, P a → ∀ d, P (g₂ d a)) → isProjPoint g₂ P := by
  intro A _ g₁ g₂ _ _ hirr P ⟨p1, p2, p3, p4, p5, _, a, ha, hPa⟩ h6
  exact ⟨p1, p2, p3, p4, p5, h6, a, hirr a ha, hPa⟩

theorem x5c_hom_deg {R : Type} {g : ℕ → R → R} {d d' : ℕ} {f : R} (h : isHomog g d f)
    (e : d = d') : isHomog g d' f :=
  e ▸ h

section homog
variable {R : Type} [CommRing R] {g : ℕ → R → R}

theorem x5c_hom_add (hg : isNatGrading g) {d : ℕ} {f1 f2 : R} (h1 : isHomog g d f1)
    (h2 : isHomog g d f2) : isHomog g d (f1 + f2) := by
  unfold isHomog at *; rw [hg.1, h1, h2]

theorem x5c_hom_mul (hg : isNatGrading g) {d1 d2 : ℕ} {f1 f2 : R} (h1 : isHomog g d1 f1)
    (h2 : isHomog g d2 f2) : isHomog g (d1 + d2) (f1 * f2) := by
  have := hg.2.2.2.2 (d1 + d2) d1 d2 f1 f2
  unfold isHomog at *
  rw [h1, h2] at this
  rw [this, if_pos rfl]

theorem x5c_hom_pow (hg : isNatGrading g) {d : ℕ} {f : R} (h : isHomog g d f) (e : ℕ) :
    isHomog g (e * d) (f ^ e) := by
  induction e with
  | zero => simpa [isHomog] using hg.2.2.2.1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * d = e * d + d by ring]
    exact x5c_hom_mul hg ih h


theorem x5c_closure {S : Type} [CommRing S] (hg : isNatGrading g) (E : R →+* S) (e : ℕ)
    (t : R) (ht : isHomog g e t) (hEt : E t = 1) {ι : Type} (s : Finset ι) (h : ι → S)
    (hh : ∀ x ∈ s, ∃ (k : ℕ) (f : R), isHomog g (k * e) f ∧ E f = h x) :
    ∃ (k : ℕ) (f : R), isHomog g (k * e) f ∧ E f = ∑ x ∈ s, h x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, x5c_g0 hg _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k1, f1, hf1, hE1⟩ := hh a (Finset.mem_insert_self a s)
    obtain ⟨k2, f2, hf2, hE2⟩ := ih (fun x hx => hh x (Finset.mem_insert_of_mem hx))
    refine ⟨k1 + k2, t ^ k2 * f1 + t ^ k1 * f2, ?_, ?_⟩
    · apply x5c_hom_add hg
      · exact x5c_hom_deg (x5c_hom_mul hg (x5c_hom_pow hg ht k2) hf1) (by ring)
      · exact x5c_hom_deg (x5c_hom_mul hg (x5c_hom_pow hg ht k1) hf2) (by ring)
    · rw [Finset.sum_insert ha, map_add, map_mul, map_mul, map_pow, map_pow, hEt, hE1, hE2]
      simp
end homog

theorem x5c_hom_X {k : ℕ} (w : Fin k → ℕ) (i : Fin k) :
    isHomog (weightGrading w) (w i) (MvPolynomial.X i) := by
  unfold isHomog
  ext m
  rw [x5c_coeff_wg, MvPolynomial.coeff_X']
  by_cases h : Finsupp.single i 1 = m
  · subst h; simp [x5cWdeg, Finsupp.single_apply]
  · simp [h]

theorem x5c_hom_C {k : ℕ} (w : Fin k → ℕ) (c : ℚ) :
    isHomog (weightGrading w) 0 (MvPolynomial.C c) := by
  unfold isHomog
  ext m
  rw [x5c_coeff_wg, MvPolynomial.coeff_C]
  by_cases h : 0 = m
  · subst h; simp [x5cWdeg]
  · simp [h]

theorem x5c_hom_supp {k : ℕ} (w : Fin k → ℕ) {d : ℕ} {f : MvPolynomial (Fin k) ℚ}
    (h : isHomog (weightGrading w) d f) : ∀ m ∈ f.support, x5cWdeg w m = d := by
  intro m hm
  by_contra hc
  have := congrArg (MvPolynomial.coeff m) h
  rw [x5c_coeff_wg, if_neg hc] at this
  exact (MvPolynomial.mem_support_iff.mp hm) this.symm

theorem x5c_mono2 (m : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]

theorem x5c_mono3 (m : Fin 3 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) *
        MvPolynomial.X 2 ^ (m 2) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  ring

theorem x5c_chart_iff (a b : ℕ) (p : Polynomial ℚ) :
    p ∈ chart2X a b ↔
        ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
          isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
          eval2AtX1 f = p := by
  have hg := x5c_wg_grading (fun i : Fin 2 => if i = 0 then a else b)
  constructor
  · intro hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine x5c_closure hg eval2AtX1 a (MvPolynomial.X 0) ?_ ?_ _ _ ?_
    · simpa using x5c_hom_X (fun i : Fin 2 => if i = 0 then a else b) 0
    · simp [eval2AtX1]
    · intro j hj
      obtain ⟨t, ht⟩ := hp j hj
      refine ⟨t, MvPolynomial.C (p.coeff j) * MvPolynomial.X 1 ^ j, ?_, ?_⟩
      · refine x5c_hom_deg (x5c_hom_mul hg (x5c_hom_C _ _) (x5c_hom_pow hg
          (x5c_hom_X (fun i : Fin 2 => if i = 0 then a else b) 1) j)) ?_
        simp; rw [mul_comm, ht, mul_comm]
      · simp [eval2AtX1]
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    refine Subring.sum_mem _ fun m hm => ?_
    have hdeg := x5c_hom_supp _ hf m hm
    simp [x5cWdeg] at hdeg
    rw [x5c_mono2]
    simp only [eval2AtX1, map_mul, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X]
    simp only [show ((1 : Fin 2) = 0) = False by decide, if_false, if_true, one_pow, mul_one]
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul_X_pow] at hj
    split_ifs at hj with hjm
    · subst hjm
      refine (Nat.dvd_add_right (dvd_mul_right a (m 0))).mp ?_
      rw [hdeg]; exact dvd_mul_left a k
    · exact absurd rfl hj

theorem x5c_chart_iso (a b : ℕ) (ha : 1 ≤ a) :
    Nonempty (chart2X a b ≃+* Polynomial ℚ) := by
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  set c := a / Nat.gcd a b with hcdef
  have hc : 0 < c := Nat.div_pos (Nat.gcd_le_left b ha) hg0
  have hcop : Nat.Coprime c (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd hg0
  have key : ∀ j, a ∣ b * j ↔ c ∣ j := by
    intro j
    have ea : a = Nat.gcd a b * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have eb : b = Nat.gcd a b * (b / Nat.gcd a b) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have e2 : a ∣ b * j ↔ Nat.gcd a b * c ∣ Nat.gcd a b * (b / Nat.gcd a b * j) := by
      rw [← ea, ← mul_assoc, ← eb]
    rw [e2, Nat.mul_dvd_mul_iff_left hg0]
    exact hcop.dvd_mul_left
  have hmem : ∀ q : Polynomial ℚ, q ∈ chart2X a b ↔ ∀ j ∈ q.support, c ∣ j := by
    intro q
    show (∀ j ∈ q.support, a ∣ b * j) ↔ _
    simp only [key]
  let F : Polynomial ℚ →+* chart2X a b :=
    (Polynomial.expand ℚ c).toRingHom.codRestrict (chart2X a b) (fun q => (hmem _).mpr
      (fun j hj => by
        rw [Polynomial.mem_support_iff] at hj
        change (Polynomial.expand ℚ c q).coeff j ≠ 0 at hj
        rw [Polynomial.coeff_expand hc] at hj
        by_contra h
        exact hj (if_neg h)))
  have hinj : Function.Injective F := by
    intro x y hxy
    have : Polynomial.expand ℚ c x = Polynomial.expand ℚ c y := congrArg Subtype.val hxy
    exact Polynomial.expand_injective hc this
  have hsurj : Function.Surjective F := by
    rintro ⟨p, hp⟩
    refine ⟨Polynomial.contract c p, Subtype.ext ?_⟩
    change Polynomial.expand ℚ c (Polynomial.contract c p) = p
    ext n
    rw [Polynomial.coeff_expand hc]
    split_ifs with h
    · rw [Polynomial.coeff_contract hc.ne', Nat.div_mul_cancel h]
    · by_contra hne
      exact h ((hmem p).mp hp n (Polynomial.mem_support_iff.mpr (Ne.symm hne)))
  exact ⟨(RingEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩

theorem x5c_part3 :
    (∀ w : Fin 2 → ℕ, isNatGrading (weightGrading w)) ∧
    (∀ P, ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P) ∧
    (∀ a : ℕ, 1 ≤ a →
      (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P →
        ¬ P (MvPolynomial.X 0)) ∧
      (∀ p : Polynomial ℚ, p ∈ chart2X a 0)) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P →
        ¬ P (MvPolynomial.X 0) ∨ ¬ P (MvPolynomial.X 1)) ∧
      (∀ p : Polynomial ℚ, p ∈ chart2X a b ↔
        ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
          isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
          eval2AtX1 f = p) ∧
      Nonempty (chart2X a b ≃+* Polynomial ℚ)) :=
  ⟨fun w => x5c_wg_grading w, x5c_weight0, fun a _ => x5c_a0 a,
    fun a b ha _ => ⟨x5c_ab_proj a b, x5c_chart_iff a b, x5c_chart_iso a b ha⟩⟩

theorem x5c_mono_mem (n : ℕ) (s : Fin 2 →₀ ℕ) (c : ℚ) (hs : n ∣ s 0 + s 1) :
    MvPolynomial.monomial s c ∈ veroneseChart n := by
  intro m hm
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  exact hs

theorem x5c_birat (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
      isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) k f ∧
      eval3AtX1 f = p := by
  have hg := x5c_wg_grading (fun i : Fin 3 => if i = 2 then n else 1)
  have hX := x5c_hom_X (fun i : Fin 3 => if i = 2 then n else 1)
  obtain ⟨k, f, hf, hE⟩ := x5c_closure hg eval3AtX1 1 (MvPolynomial.X 0)
    (by simpa using hX 0) (by simp [eval3AtX1]) p.support
    (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m p)) (by
      intro m _
      refine ⟨m 0 + m 1 * n, MvPolynomial.C (MvPolynomial.coeff m p) * MvPolynomial.X 1 ^ (m 0) *
        MvPolynomial.X 2 ^ (m 1), ?_, ?_⟩
      · refine x5c_hom_deg (x5c_hom_mul hg (x5c_hom_mul hg (x5c_hom_C _ _)
          (x5c_hom_pow hg (hX 1) _)) (x5c_hom_pow hg (hX 2) _)) ?_
        simp
      · rw [x5c_mono2]
        simp [eval3AtX1])
  refine ⟨k, f, by simpa using hf, ?_⟩
  rw [hE, ← MvPolynomial.as_sum]

theorem x5c_ver_iff (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ veroneseChart n ↔
        ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
          isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) (k * n) f ∧
          eval3AtZ1 f = p := by
  have hg := x5c_wg_grading (fun i : Fin 3 => if i = 2 then n else 1)
  have hX := x5c_hom_X (fun i : Fin 3 => if i = 2 then n else 1)
  constructor
  · intro hp
    rw [p.as_sum]
    refine x5c_closure hg eval3AtZ1 n (MvPolynomial.X 2) (by simpa using hX 2)
      (by simp [eval3AtZ1]) _ _ ?_
    intro m hm
    obtain ⟨t, ht⟩ := hp m hm
    refine ⟨t, MvPolynomial.C (MvPolynomial.coeff m p) * MvPolynomial.X 0 ^ (m 0) *
        MvPolynomial.X 1 ^ (m 1), ?_, ?_⟩
    · refine x5c_hom_deg (x5c_hom_mul hg (x5c_hom_mul hg (x5c_hom_C _ _)
        (x5c_hom_pow hg (hX 0) _)) (x5c_hom_pow hg (hX 1) _)) ?_
      simp; rw [ht, mul_comm]
    · rw [x5c_mono2]
      simp [eval3AtZ1]
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    refine Subring.sum_mem _ fun m hm => ?_
    have hdeg := x5c_hom_supp _ hf m hm
    simp [x5cWdeg, Fin.sum_univ_three] at hdeg
    have e : eval3AtZ1 (MvPolynomial.monomial m (MvPolynomial.coeff m f)) =
        MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1))
          (MvPolynomial.coeff m f) := by
      rw [x5c_mono3, x5c_mono2]
      simp [eval3AtZ1]
    rw [e]
    apply x5c_mono_mem
    simp
    refine (Nat.dvd_add_left (dvd_mul_right n (m 2))).mp ?_
    rw [hdeg]; exact dvd_mul_left n k

noncomputable def x5cE (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem x5cE_0 (i j : ℕ) : x5cE i j 0 = i := by simp [x5cE]

@[simp] theorem x5cE_1 (i j : ℕ) : x5cE i j 1 = j := by simp [x5cE]

theorem x5c_ext2 (m : Fin 2 →₀ ℕ) : m = x5cE (m 0) (m 1) := by
  ext k; fin_cases k <;> simp

theorem x5cE_inj {i j i' j' : ℕ} (h : x5cE i j = x5cE i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun m => m 0) h
  have h1 := congrArg (fun m => m 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

noncomputable def x5cPhi (n : ℕ) (p : veroneseChart n) : Fin (n + 1) → ℚ :=
  fun i => MvPolynomial.coeff (x5cE i (n - i)) p.1

theorem x5c_P_mem (n : ℕ) (v : Fin (n + 1) → ℚ) :
    (∑ i : Fin (n + 1), MvPolynomial.monomial (x5cE i (n - i)) (v i)) ∈ veroneseChart n := by
  refine Subring.sum_mem _ fun i _ => x5c_mono_mem n _ _ ?_
  simp; rw [Nat.add_sub_cancel' (by omega)]

noncomputable def x5cP (n : ℕ) (v : Fin (n + 1) → ℚ) : veroneseChart n :=
  ⟨_, x5c_P_mem n v⟩

theorem x5c_cc (p : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.constantCoeff p = MvPolynomial.coeff 0 p := by
  rw [MvPolynomial.constantCoeff_eq]

theorem x5c_P_vertex (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℚ) : vertexIdeal n (x5cP n v) := by
  unfold vertexIdeal x5cP
  rw [x5c_cc, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_monomial, if_neg]
  intro h
  have := congrArg (fun m => m 0 + m 1) h
  simp at this
  rcases this with ⟨rfl, h2⟩
  simp at h2
  omega

theorem x5c_phi_P (n : ℕ) (v : Fin (n + 1) → ℚ) : x5cPhi n (x5cP n v) = v := by
  funext j
  unfold x5cPhi x5cP
  simp only
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hij (Fin.ext (x5cE_inj h).1)
  · intro h; exact absurd (Finset.mem_univ j) h

theorem x5c_deg_ge (n : ℕ) (hn : 1 ≤ n) (a : veroneseChart n) (ha : vertexIdeal n a)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ a.1.support) : n ≤ m 0 + m 1 := by
  have hd := a.2 m hm
  apply Nat.le_of_dvd _ hd
  by_contra h0
  have hm0 : m = 0 := by
    rw [x5c_ext2 m]; ext k; fin_cases k <;> simp <;> omega
  subst hm0
  unfold vertexIdeal at ha
  rw [x5c_cc] at ha
  exact (MvPolynomial.mem_support_iff.mp hm) ha

theorem x5c_prod_zero (n : ℕ) (hn : 1 ≤ n) (a b : veroneseChart n) (ha : vertexIdeal n a)
    (hb : vertexIdeal n b) (i : ℕ) (hi : i ≤ n) :
    MvPolynomial.coeff (x5cE i (n - i)) (a.1 * b.1) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_contra hne
  have h1 := x5c_deg_ge n hn a ha x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := x5c_deg_ge n hn b hb x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have e0 := congrArg (fun m => m 0) hx'
  have e1 := congrArg (fun m => m 1) hx'
  simp at e0 e1
  omega

theorem x5c_sq_phi (n : ℕ) (hn : 1 ≤ n) (p : veroneseChart n) (hp : inVertexIdealSq n p) :
    x5cPhi n p = 0 := by
  obtain ⟨s, a, b, hab, rfl⟩ := hp
  funext j
  unfold x5cPhi
  simp only [Pi.zero_apply]
  rw [show ((s.sum fun i => a i * b i : veroneseChart n) : MvPolynomial (Fin 2) ℚ) =
      s.sum fun i => (a i).1 * (b i).1 by
    rw [AddSubmonoidClass.coe_finsetSum]; rfl]
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi =>
    x5c_prod_zero n hn (a i) (b i) (hab i hi).1 (hab i hi).2 j (by omega)

noncomputable def x5cU (n : ℕ) (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  x5cE (min (m 0) n) (n - min (m 0) n)

noncomputable def x5cDec (t : ℕ) : Fin 2 →₀ ℕ := x5cE (Nat.unpair t).1 (Nat.unpair t).2

def x5cEnc (m : Fin 2 →₀ ℕ) : ℕ := Nat.pair (m 0) (m 1)

theorem x5c_dec_enc (m : Fin 2 →₀ ℕ) : x5cDec (x5cEnc m) = m := by
  rw [x5cDec, x5cEnc, Nat.unpair_pair, ← x5c_ext2]

theorem x5c_U_le (n : ℕ) (m : Fin 2 →₀ ℕ) (h : n ≤ m 0 + m 1) : x5cU n m ≤ m := by
  intro k; fin_cases k <;> (simp [x5cU]; try omega)

theorem x5c_mono_vertex (n : ℕ) (s : Fin 2 →₀ ℕ) (c : ℚ) (hs : n ∣ s 0 + s 1)
    (h0 : s ≠ 0) : vertexIdeal n ⟨_, x5c_mono_mem n s c hs⟩ := by
  unfold vertexIdeal
  simp only
  rw [x5c_cc, MvPolynomial.coeff_monomial, if_neg h0]

theorem x5c_ne0 {s : Fin 2 →₀ ℕ} (h : 1 ≤ s 0 + s 1) : s ≠ 0 := by
  rintro rfl; simp at h

theorem x5c_phi_sq (n : ℕ) (hn : 1 ≤ n) (p : veroneseChart n) (hp : vertexIdeal n p)
    (hφ : x5cPhi n p = 0) : inVertexIdealSq n p := by
  classical
  -- every monomial in the support has degree at least 2n
  have hbig : ∀ m ∈ p.1.support, 2 * n ≤ m 0 + m 1 := by
    intro m hm
    have h1 := x5c_deg_ge n hn p hp m hm
    obtain ⟨t, ht⟩ := p.2 m hm
    have hne : m 0 + m 1 ≠ n := by
      intro heq
      have hle : m 0 < n + 1 := by omega
      have := congrFun hφ ⟨m 0, hle⟩
      unfold x5cPhi at this
      simp only [Pi.zero_apply] at this
      rw [show n - m 0 = m 1 by omega, ← x5c_ext2] at this
      exact (MvPolynomial.mem_support_iff.mp hm) this
    rcases t with _ | _ | t
    · omega
    · omega
    · rw [ht]; nlinarith
  let C : (Fin 2 →₀ ℕ) → Prop := fun m => 2 * n ≤ m 0 + m 1 ∧ n ∣ m 0 + m 1
  have hUdeg : ∀ m, x5cU n m 0 + x5cU n m 1 = n := by
    intro m; simp only [x5cU, x5cE_0, x5cE_1]; omega
  have hUmem : ∀ m, n ∣ x5cU n m 0 + x5cU n m 1 := fun m => by rw [hUdeg]
  have hVmem : ∀ m, C m → n ∣ (m - x5cU n m) 0 + (m - x5cU n m) 1 := by
    intro m ⟨h1, h2⟩
    have hle := x5c_U_le n m (by omega)
    have e : (m - x5cU n m) 0 + (m - x5cU n m) 1 = (m 0 + m 1) - n := by
      have := hUdeg m
      have h0 := hle 0
      have h1' := hle 1
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      omega
    rw [e]
    exact Nat.dvd_sub h2 (dvd_refl n)
  have hVdeg : ∀ m, C m → 1 ≤ (m - x5cU n m) 0 + (m - x5cU n m) 1 := by
    intro m ⟨h1, h2⟩
    have hle := x5c_U_le n m (by omega)
    have := hUdeg m
    have h0 := hle 0
    have h1' := hle 1
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    omega
  let a : ℕ → veroneseChart n := fun t =>
    ⟨_, x5c_mono_mem n (x5cU n (x5cDec t)) (MvPolynomial.coeff (x5cDec t) p.1) (hUmem _)⟩
  let b : ℕ → veroneseChart n := fun t =>
    if h : C (x5cDec t) then ⟨_, x5c_mono_mem n (x5cDec t - x5cU n (x5cDec t)) 1 (hVmem _ h)⟩
    else 0
  refine ⟨p.1.support.image x5cEnc, a, b, ?_, ?_⟩
  · intro t _
    refine ⟨x5c_mono_vertex n _ _ (hUmem _) (x5c_ne0 (by rw [hUdeg]; exact hn)), ?_⟩
    by_cases h : C (x5cDec t)
    · simp only [b, dif_pos h]
      exact x5c_mono_vertex n _ _ (hVmem _ h) (x5c_ne0 (hVdeg _ h))
    · simp only [b, dif_neg h]
      unfold vertexIdeal
      simp
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_image]
    · conv_lhs => rw [p.1.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hC : C m := ⟨hbig m hm, p.2 m hm⟩
      rw [Subring.coe_mul]
      simp only [a, b, x5c_dec_enc, dif_pos hC]
      rw [MvPolynomial.monomial_mul, mul_one, add_tsub_cancel_of_le (x5c_U_le n m (by
        have := hbig m hm; omega))]
    · intro x _ y _ hxy
      have := congrArg x5cDec hxy
      rwa [x5c_dec_enc, x5c_dec_enc] at this

theorem x5c_cot (n : ℕ) (hn : 1 ≤ n) :
    ∃ φ : veroneseChart n → (Fin (n + 1) → ℚ),
        (∀ p q, φ (p + q) = φ p + φ q) ∧
        (∀ (c : ℚ) (p : veroneseChart n),
          φ (⟨MvPolynomial.C c, by
            intro m hm
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
            by_cases h0 : 0 = m
            · subst h0; simp
            · simp [h0] at hm⟩ * p) = fun i => c * φ p i) ∧
        (∀ v : Fin (n + 1) → ℚ, ∃ p : veroneseChart n, vertexIdeal n p ∧ φ p = v) ∧
        (∀ p : veroneseChart n, vertexIdeal n p → (φ p = 0 ↔ inVertexIdealSq n p)) := by
  refine ⟨x5cPhi n, ?_, ?_, ?_, ?_⟩
  · intro p q; funext i; simp [x5cPhi]
  · intro c p; funext i; simp [x5cPhi, MvPolynomial.coeff_C_mul]
  · intro v; exact ⟨x5cP n v, x5c_P_vertex n hn v, x5c_phi_P n v⟩
  · intro p hp
    exact ⟨x5c_phi_sq n hn p hp, x5c_sq_phi n hn p⟩

noncomputable def x5cCst (n : ℕ) (c : ℚ) : veroneseChart n :=
  ⟨MvPolynomial.C c, by rw [MvPolynomial.C_apply]; exact x5c_mono_mem n 0 c (by simp)⟩

theorem x5c_e_cst {n1 n2 : ℕ} (e : veroneseChart n1 ≃+* veroneseChart n2) (c : ℚ) :
    e (x5cCst n1 c) = x5cCst n2 c := by
  have key : ∀ n, ((c.den : ℕ) : veroneseChart n) * x5cCst n c =
      ((c.num : ℤ) : veroneseChart n) := by
    intro n
    apply Subtype.ext
    simp only [Subring.coe_mul, x5cCst, SubringClass.coe_natCast, SubringClass.coe_intCast]
    rw [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
      ← map_intCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← map_mul,
      Rat.den_mul_eq_num]
  have h1 := congrArg e (key n1)
  rw [map_mul, map_natCast, map_intCast, ← key n2] at h1
  have h2 := congrArg Subtype.val h1
  simp only [Subring.coe_mul, SubringClass.coe_natCast] at h2
  exact Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr c.den_nz) h2)

theorem x5c_le_of_iso {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (e : veroneseChart n1 ≃+* veroneseChart n2)
    (h : ∀ p, vertexIdeal n2 (e p) ↔ vertexIdeal n1 p) : n2 ≤ n1 := by
  have hPadd : ∀ v w, x5cP n1 (v + w) = x5cP n1 v + x5cP n1 w := by
    intro v w; apply Subtype.ext
    simp [x5cP, Finset.sum_add_distrib]
  have hPsmul : ∀ (c : ℚ) v, x5cP n1 (c • v) = x5cCst n1 c * x5cP n1 v := by
    intro c v; apply Subtype.ext
    simp [x5cP, x5cCst, Finset.mul_sum, MvPolynomial.C_mul_monomial]
  have hφadd : ∀ n (p q : veroneseChart n), x5cPhi n (p + q) = x5cPhi n p + x5cPhi n q := by
    intro n p q; funext i; simp [x5cPhi]
  have hφsub : ∀ n (p q : veroneseChart n), x5cPhi n (p - q) = x5cPhi n p - x5cPhi n q := by
    intro n p q; funext i; simp [x5cPhi]
  have hφsmul : ∀ n (c : ℚ) (p : veroneseChart n), x5cPhi n (x5cCst n c * p) =
      c • x5cPhi n p := by
    intro n c p; funext i; simp [x5cPhi, x5cCst, MvPolynomial.coeff_C_mul]
  let L : (Fin (n1 + 1) → ℚ) →ₗ[ℚ] (Fin (n2 + 1) → ℚ) :=
    { toFun := fun v => x5cPhi n2 (e (x5cP n1 v))
      map_add' := by intro v w; simp only [hPadd, map_add, hφadd]
      map_smul' := by
        intro c v; simp only [hPsmul, map_mul, x5c_e_cst, hφsmul, RingHom.id_apply] }
  have hsurj : Function.Surjective L := by
    intro w
    have hp : vertexIdeal n1 (e.symm (x5cP n2 w)) :=
      (h _).mp (by rw [RingEquiv.apply_symm_apply]; exact x5c_P_vertex n2 hn2 w)
    refine ⟨x5cPhi n1 (e.symm (x5cP n2 w)), ?_⟩
    set p := e.symm (x5cP n2 w) with hpdef
    set v := x5cPhi n1 p with hv
    have hr : vertexIdeal n1 (p - x5cP n1 v) := by
      have h2 := x5c_P_vertex n1 hn1 v
      unfold vertexIdeal at *
      rw [AddSubgroupClass.coe_sub, map_sub, hp, h2, sub_zero]
    have hφr : x5cPhi n1 (p - x5cP n1 v) = 0 := by
      rw [hφsub, x5c_phi_P, hv, sub_self]
    obtain ⟨s, a, b, hab, hrs⟩ := x5c_phi_sq n1 hn1 _ hr hφr
    have hsq : inVertexIdealSq n2 (e (p - x5cP n1 v)) := by
      refine ⟨s, fun i => e (a i), fun i => e (b i),
        fun i hi => ⟨(h _).mpr (hab i hi).1, (h _).mpr (hab i hi).2⟩, ?_⟩
      rw [hrs, map_sum]
      simp only [map_mul]
    have := x5c_sq_phi n2 hn2 _ hsq
    rw [map_sub, hφsub, sub_eq_zero] at this
    show x5cPhi n2 (e (x5cP n1 v)) = w
    rw [← this, hpdef, RingEquiv.apply_symm_apply, x5c_phi_P]
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using this

theorem x5c_noniso : ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      ∀ e : veroneseChart n₁ ≃+* veroneseChart n₂,
        (∀ p, vertexIdeal n₂ (e p) ↔ vertexIdeal n₁ p) → n₁ = n₂ := by
  intro n1 n2 h1 h2 e h
  have h' : ∀ q, vertexIdeal n1 (e.symm q) ↔ vertexIdeal n2 q := by
    intro q
    have := h (e.symm q)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  exact le_antisymm (x5c_le_of_iso h2 h1 e.symm h') (x5c_le_of_iso h1 h2 e h)

noncomputable def x5cMono (n i j : ℕ) (h : i + j = n) : veroneseChart n :=
  ⟨MvPolynomial.monomial (x5cE i j) 1, x5c_mono_mem n _ _ (by simp [h])⟩

theorem x5c_tdeg_dvd (n : ℕ) (x : veroneseChart n) (hx : x.1 ≠ 0) :
    n ∣ x.1.totalDegree := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup x.1.support
    (MvPolynomial.support_nonempty.mpr hx) (fun s => s.sum fun _ e => e)
  rw [MvPolynomial.totalDegree, heq, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  exact x.2 m hm

theorem x5c_not_unit (n : ℕ) (u : veroneseChart n) (hu : vertexIdeal n u) : ¬ IsUnit u := by
  rintro ⟨⟨u, v, huv, _⟩, rfl⟩
  have := congrArg (fun z : veroneseChart n => MvPolynomial.constantCoeff z.1) huv
  simp only [Subring.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  unfold vertexIdeal at hu
  rw [hu, zero_mul] at this
  exact zero_ne_one this

theorem x5c_unit_of (n : ℕ) (w : veroneseChart n) (hw0 : w.1 ≠ 0) (hw : w.1.totalDegree = 0) :
    IsUnit w := by
  have hw' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hw
  have hc : MvPolynomial.coeff 0 w.1 ≠ 0 := by
    intro hc0; rw [hc0, map_zero] at hw'; exact hw0 hw'
  refine isUnit_iff_exists_inv.mpr ⟨x5cCst n (MvPolynomial.coeff 0 w.1)⁻¹, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, x5cCst, OneMemClass.coe_one]
  rw [hw', MvPolynomial.coeff_C, if_pos rfl, ← map_mul, mul_inv_cancel₀ hc, map_one]

theorem x5c_irr (n : ℕ) (hn : 1 ≤ n) (i j : ℕ) (h : i + j = n) (u v : veroneseChart n)
    (huv : x5cMono n i j h = u * v) : IsUnit u ∨ IsUnit v := by
  have ht : (x5cMono n i j h).1.totalDegree = n := by
    simp only [x5cMono]
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp),
      Fin.sum_univ_two]
    simp [h]
  have hne : (x5cMono n i j h).1 ≠ 0 := by simp [x5cMono]
  have h1 : (x5cMono n i j h).1 = u.1 * v.1 := congrArg Subtype.val huv
  have hu0 : u.1 ≠ 0 := by intro h0; rw [h1, h0, zero_mul] at hne; exact hne rfl
  have hv0 : v.1 ≠ 0 := by intro h0; rw [h1, h0, mul_zero] at hne; exact hne rfl
  have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0
  rw [← h1, ht] at hsum
  obtain ⟨a, ha⟩ := x5c_tdeg_dvd n u hu0
  obtain ⟨b, hb⟩ := x5c_tdeg_dvd n v hv0
  rw [ha, hb, ← mul_add] at hsum
  have hab : a + b = 1 := by
    have : n * 1 = n * (a + b) := by rw [mul_one]; exact hsum
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  rcases a with _ | a
  · left; exact x5c_unit_of n u hu0 (by rw [ha, mul_zero])
  · right; exact x5c_unit_of n v hv0 (by rw [hb]; have : b = 0 := by omega
                                         rw [this, mul_zero])

theorem x5c_ufd : ∀ n : ℕ, 2 ≤ n →
      ∃ a b c d : veroneseChart n,
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        ¬ IsUnit a ∧ ¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit d ∧
        (∀ u v : veroneseChart n, a = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, b = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, c = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, d = u * v → IsUnit u ∨ IsUnit v) ∧
        a * b = c * d ∧ ¬ (a ∣ c) ∧ ¬ (a ∣ d) := by
  intro n hn
  have hne : ∀ i j (h : i + j = n), x5cMono n i j h ≠ 0 := by
    intro i j h h0
    have := congrArg Subtype.val h0
    simp [x5cMono] at this
  have hnu : ∀ i j (h : i + j = n), ¬ IsUnit (x5cMono n i j h) := by
    intro i j h
    exact x5c_not_unit n _ (x5c_mono_vertex n _ _ (by simp [h]) (x5c_ne0 (by simp; omega)))
  have key : ∀ i j (h : i + j = n), i < n →
      ¬ (x5cMono n n 0 (by omega) ∣ x5cMono n i j h) := by
    intro i j h hi ⟨u, hu⟩
    have := congrArg (fun z : veroneseChart n => MvPolynomial.coeff (x5cE i j) z.1) hu
    have hnle : ¬ x5cE n 0 ≤ x5cE i j := fun hle => by have := hle 0; simp at this; omega
    simp only [x5cMono, Subring.coe_mul, MvPolynomial.coeff_monomial_mul', if_neg hnle,
      MvPolynomial.coeff_monomial] at this
    exact one_ne_zero this
  refine ⟨x5cMono n n 0 (by omega), x5cMono n 0 n (by omega), x5cMono n (n - 1) 1 (by omega),
    x5cMono n 1 (n - 1) (by omega), hne _ _ _, hne _ _ _, hne _ _ _, hne _ _ _,
    hnu _ _ _, hnu _ _ _, hnu _ _ _, hnu _ _ _,
    x5c_irr n (by omega) _ _ _, x5c_irr n (by omega) _ _ _, x5c_irr n (by omega) _ _ _,
    x5c_irr n (by omega) _ _ _, ?_, key _ _ _ (by omega), key _ _ _ (by omega)⟩
  apply Subtype.ext
  have hE : x5cE n 0 + x5cE 0 n = x5cE (n - 1) 1 + x5cE 1 (n - 1) := by
    ext k; fin_cases k <;> simp <;> omega
  simp only [x5cMono, Subring.coe_mul, MvPolynomial.monomial_mul, mul_one, hE]

theorem OMA.solution : type_of% @OMA.S_mo_308960.main :=
  ⟨x5c_part1, x5c_part2, fun w => x5c_wg_grading w, x5c_weight0, fun a _ => x5c_a0 a,
    fun a b ha _ => ⟨x5c_ab_proj a b, x5c_chart_iff a b, x5c_chart_iso a b ha⟩,
    fun w => x5c_wg_grading w, fun n hn => ⟨x5c_birat n, x5c_ver_iff n, x5c_cot n hn⟩,
    x5c_noniso, x5c_ufd⟩
