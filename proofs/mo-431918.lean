import OMAStatements.S_mo_431918

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators RealInnerProductSpace Topology

namespace MO431918

abbrev Space (d : ℕ) := OMA.S_mo_431918.Space d
abbrev Sphere (d : ℕ) := OMA.S_mo_431918.Sphere d

/-! ## Part 0: Small Algebraic & List Helpers -/

lemma pderiv_comm {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  ext m
  simp only [MvPolynomial.coeff_pderiv]
  by_cases h : i = j
  · subst h; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h),
      add_zero, add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)]
    ring

lemma pderiv_finset_prod_zero {σ ι : Type*} [DecidableEq σ] (i : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (h0 : ∀ u ∈ s, MvPolynomial.pderiv i (f u) = 0) :
    MvPolynomial.pderiv i (∏ u ∈ s, f u) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, h0 a (Finset.mem_insert_self a s),
        ih (fun u hu => h0 u (Finset.mem_insert_of_mem hu))]
    simp

lemma eval_aeval_eq {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (v : τ → ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma eval_smul_of_isHomogeneous {σ : Type*} {k : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous k) (r : ℝ) (v : σ → ℝ) :
    MvPolynomial.eval (fun i => r * v i) P = r ^ k * MvPolynomial.eval v P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  simp only [MvPolynomial.eval_monomial]
  have hdeg : ∑ i ∈ e.support, e i = k := (hP.degree_eq_sum_deg_support he).symm
  have hprod : (e.prod fun i n => (r * v i) ^ n) = r ^ k * (e.prod fun i n => (v i) ^ n) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma list_mul_sum {α R : Type*} [Semiring R] (c : R) (l : List α) (f : α → R) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

lemma list_sum_mul {α R : Type*} [Semiring R] (c : R) (l : List α) (f : α → R) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]

lemma finset_sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    ∑ x ∈ s, f x = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-! ## Part 1: Algebraic Laplacian, Gegenbauer Zonal Harmonics, and Uniqueness -/

/-- Formal Laplacian on `MvPolynomial (Fin d) ℝ`. -/
def laplacian {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

lemma laplacian_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    laplacian (P + Q) = laplacian P + laplacian Q := by
  simp only [laplacian, map_add, Finset.sum_add_distrib]

lemma laplacian_zero {d : ℕ} : laplacian (0 : MvPolynomial (Fin d) ℝ) = 0 := by
  simp [laplacian]

lemma laplacian_C_mul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    laplacian (MvPolynomial.C c * P) = MvPolynomial.C c * laplacian P := by
  simp only [laplacian, MvPolynomial.pderiv_C_mul, Finset.mul_sum]

lemma laplacian_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    laplacian (∑ i ∈ s, f i) = ∑ i ∈ s, laplacian (f i) := by
  simp only [laplacian, map_sum]
  exact Finset.sum_comm

lemma laplacian_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    laplacian (P * Q) = laplacian P * Q +
      2 * (∑ i : Fin d, MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q) +
      P * laplacian Q := by
  unfold laplacian
  have hterm : ∀ i : Fin d,
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (P * Q)) =
        MvPolynomial.pderiv i (MvPolynomial.pderiv i P) * Q +
        2 * (MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q) +
        P * MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) := by
    intro i; simp only [MvPolynomial.pderiv_mul, map_add]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-- Linear form `⟨x, a⟩` as a multivariate polynomial. -/
def linPoly {d : ℕ} (a : Space d) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.C (a.ofLp i) * MvPolynomial.X i

/-- Squared norm `‖x‖^2` as a multivariate polynomial. -/
def normSqPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, (MvPolynomial.X i) ^ 2

lemma eval_linPoly {d : ℕ} (a x : Space d) :
    MvPolynomial.eval x.ofLp (linPoly a) = ⟪x, a⟫ := by
  simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]

lemma eval_normSqPoly {d : ℕ} (x : Space d) :
    MvPolynomial.eval x.ofLp (normSqPoly d) = ‖x‖ ^ 2 := by
  simp only [normSqPoly, map_sum, map_pow, MvPolynomial.eval_X, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

lemma pderiv_linPoly {d : ℕ} (a : Space d) (i : Fin d) :
    MvPolynomial.pderiv i (linPoly a) = MvPolynomial.C (a.ofLp i) := by
  simp only [linPoly, map_sum, MvPolynomial.pderiv_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [MvPolynomial.pderiv_X_of_ne hbi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma pderiv_normSqPoly {d : ℕ} (i : Fin d) :
    MvPolynomial.pderiv i (normSqPoly d) = 2 * MvPolynomial.X i := by
  simp only [normSqPoly, map_sum, MvPolynomial.pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [MvPolynomial.pderiv_X_of_ne hbi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma norm_sq_of_mem_sphere {d : ℕ} (a : Sphere d) :
    ∑ i : Fin d, (a.val.ofLp i) ^ 2 = 1 := by
  have h1 : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have h2 := EuclideanSpace.norm_sq_eq a.val
  rw [h1, one_pow] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2.symm

lemma laplacian_linPoly_pow {d : ℕ} (a : Sphere d) (p : ℕ) :
    laplacian ((linPoly a.val) ^ p) =
      MvPolynomial.C ((p * (p - 1) : ℕ) : ℝ) * (linPoly a.val) ^ (p - 2) := by
  cases p with
  | zero => simp [laplacian]
  | succ p =>
    cases p with
    | zero => simp [laplacian, pderiv_linPoly]
    | succ p =>
      have hp1 : p + 2 - 1 = p + 1 := by omega
      have hp2 : p + 2 - 2 = p := by omega
      rw [hp1, hp2]
      unfold laplacian
      have hterm : ∀ i : Fin d,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i ((linPoly a.val) ^ (p + 2))) =
            MvPolynomial.C (((p + 2) * (p + 1) : ℕ) : ℝ) *
              MvPolynomial.C ((a.val.ofLp i) ^ 2) * (linPoly a.val) ^ p := by
        intro i
        rw [MvPolynomial.pderiv_pow, pderiv_linPoly, hp1]
        have hre : ((p + 2 : ℕ) : MvPolynomial (Fin d) ℝ) * (linPoly a.val) ^ (p + 1) *
            MvPolynomial.C (a.val.ofLp i) =
            MvPolynomial.C (((p + 2 : ℕ) : ℝ) * a.val.ofLp i) * (linPoly a.val) ^ (p + 1) := by
          simp only [map_mul, map_natCast]; ring
        rw [hre, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, pderiv_linPoly]
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
          map_mul, map_pow, map_add, map_natCast, map_one, map_ofNat]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, norm_sq_of_mem_sphere a, map_one, mul_one]

lemma laplacian_normSqPoly_pow (d r : ℕ) :
    laplacian ((normSqPoly d) ^ r) =
      MvPolynomial.C ((2 * r * (2 * r + d - 2) : ℕ) : ℝ) * (normSqPoly d) ^ (r - 1) := by
  cases r with
  | zero => simp [laplacian]
  | succ r =>
    have hr1 : r + 1 - 1 = r := by omega
    rw [hr1]
    unfold laplacian
    have hterm : ∀ i : Fin d,
        MvPolynomial.pderiv i (MvPolynomial.pderiv i ((normSqPoly d) ^ (r + 1))) =
          MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ)) * (normSqPoly d) ^ r +
          MvPolynomial.C (4 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) *
            (MvPolynomial.X i) ^ 2 * (normSqPoly d) ^ (r - 1) := by
      intro i
      rw [MvPolynomial.pderiv_pow, pderiv_normSqPoly, hr1]
      have hre : ((r + 1 : ℕ) : MvPolynomial (Fin d) ℝ) * (normSqPoly d) ^ r *
          (2 * MvPolynomial.X i) =
          MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ)) *
            ((normSqPoly d) ^ r * MvPolynomial.X i) := by
        simp only [map_mul, map_ofNat, map_natCast]; ring
      rw [hre, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          mul_one, MvPolynomial.pderiv_pow, pderiv_normSqPoly]
      cases r with
      | zero => simp [map_ofNat]
      | succ r =>
        simp only [Nat.add_sub_cancel, map_mul, map_ofNat, map_natCast]
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change (d : MvPolynomial (Fin d) ℝ) * (MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ)) * (normSqPoly d) ^ r) +
      MvPolynomial.C (4 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) * (normSqPoly d) * (normSqPoly d) ^ (r - 1) = _
    cases r with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
      have hcast : ((2 * 1 * (2 * 1 + d - 2) : ℕ) : ℝ) = 2 * (d : ℝ) := by
        have : 2 * 1 + d - 2 = d := by omega
        rw [this]; push_cast; ring
      rw [hcast]; simp only [map_mul, map_ofNat, map_natCast]; ring
    | succ r =>
      have hpow : normSqPoly d * (normSqPoly d) ^ r = (normSqPoly d) ^ (r + 1) := by rw [pow_succ']
      rw [Nat.add_sub_cancel, mul_assoc, hpow]
      have hsub : 2 * (r + 1 + 1) + d - 2 = 2 * (r + 1) + d := by omega
      rw [hsub]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_mul, map_add,
        map_ofNat, map_natCast, map_one]
      ring

lemma laplacian_lin_mul_normSq {d : ℕ} (a : Sphere d) (p r : ℕ) :
    laplacian ((linPoly a.val) ^ p * (normSqPoly d) ^ r) =
      MvPolynomial.C ((p * (p - 1) : ℕ) : ℝ) * (linPoly a.val) ^ (p - 2) * (normSqPoly d) ^ r +
      MvPolynomial.C ((2 * r * (2 * r + 2 * p + d - 2) : ℕ) : ℝ) *
        (linPoly a.val) ^ p * (normSqPoly d) ^ (r - 1) := by
  rw [laplacian_mul, laplacian_linPoly_pow a p, laplacian_normSqPoly_pow d r]
  have hcross : ∑ i : Fin d,
      MvPolynomial.pderiv i ((linPoly a.val) ^ p) * MvPolynomial.pderiv i ((normSqPoly d) ^ r) =
      MvPolynomial.C ((2 * p * r : ℕ) : ℝ) * (linPoly a.val) ^ p * (normSqPoly d) ^ (r - 1) := by
    cases p with
    | zero => simp
    | succ p =>
      cases r with
      | zero => simp
      | succ r =>
        have hterm : ∀ i : Fin d,
            MvPolynomial.pderiv i ((linPoly a.val) ^ (p + 1)) *
              MvPolynomial.pderiv i ((normSqPoly d) ^ (r + 1)) =
            MvPolynomial.C (2 * ((p + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
              (MvPolynomial.C (a.val.ofLp i) * MvPolynomial.X i) *
              (linPoly a.val) ^ p * (normSqPoly d) ^ r := by
          intro i
          rw [MvPolynomial.pderiv_pow, pderiv_linPoly, MvPolynomial.pderiv_pow, pderiv_normSqPoly]
          simp only [Nat.add_sub_cancel, map_mul, map_ofNat, map_natCast]
          ring
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        change MvPolynomial.C (2 * ((p + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
          (linPoly a.val) * (linPoly a.val) ^ p * (normSqPoly d) ^ r = _
        have hpow : linPoly a.val * (linPoly a.val) ^ p = (linPoly a.val) ^ (p + 1) := by
          rw [pow_succ']
        rw [mul_assoc (MvPolynomial.C _), hpow, Nat.add_sub_cancel]
        simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast]
  rw [hcross]
  cases r with
  | zero => simp
  | succ r =>
    have h1 : 2 * (r + 1) + 2 * p + d - 2 = (2 * (r + 1) + d - 2) + 2 * p := by omega
    rw [h1]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, map_mul, map_add, map_ofNat,
      map_natCast]
    ring

/-- Explicit Gegenbauer coefficients `β(d, k, r)` normalized by `β(d, k, 0) = 1`. -/
def beta (d k : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    - (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) /
      ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * beta d k r

lemma beta_denom_pos {d k r : ℕ} (hd : 2 ≤ d) (hr : 2 * (r + 1) ≤ k) :
    0 < ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) := by
  have h1 : 0 < 2 * (r + 1) := by omega
  have h2 : 0 < 2 * k - 2 * (r + 1) + d - 2 := by omega
  exact_mod_cast Nat.mul_pos h1 h2

lemma beta_ne_zero {d k r : ℕ} (hd : 2 ≤ d) (hr : 2 * r ≤ k) :
    beta d k r ≠ 0 := by
  induction r with
  | zero => simp [beta]
  | succ r ih =>
    simp only [beta]
    have hnum : (0 : ℝ) < (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) := by
      have h1 : 0 < k - 2 * r := by omega
      have h2 : 0 < k - 2 * r - 1 := by omega
      exact_mod_cast Nat.mul_pos h1 h2
    have hden := beta_denom_pos hd hr
    rw [neg_div]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (ne_of_gt hnum) (ne_of_gt hden))) (ih (by omega))

lemma abs_beta_le {d k r : ℕ} (hd : 2 ≤ d) (hr : 2 * r ≤ k) :
    |beta d k r| ≤ ((k : ℝ) ^ 2) ^ r * ((d : ℝ)⁻¹) ^ r := by
  induction r with
  | zero => simp [beta]
  | succ r ih =>
    simp only [beta, abs_mul, abs_neg, abs_div]
    have hden := beta_denom_pos hd hr
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hnum_nn : 0 ≤ (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg hnum_nn, abs_of_pos hden]
    have hnum_le : (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : (k - 2 * r) * (k - 2 * r - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      have : (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [sq] using this
    have hden_ge : (d : ℝ) ≤ ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) := by
      have h1 : d ≤ 2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) := by
        calc d ≤ 2 * k - 2 * (r + 1) + d - 2 := by omega
          _ ≤ 2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) := Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast h1
    have hfrac : (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) /
        ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum_le (inv_anti₀ hd_pos hden_ge) (by positivity) (by positivity)
    calc (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) /
          ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * |beta d k r|
        ≤ ((k : ℝ) ^ 2 * (d : ℝ)⁻¹) * (((k : ℝ) ^ 2) ^ r * ((d : ℝ)⁻¹) ^ r) :=
          mul_le_mul hfrac (ih (by omega)) (abs_nonneg _) (by positivity)
      _ = ((k : ℝ) ^ 2) ^ (r + 1) * ((d : ℝ)⁻¹) ^ (r + 1) := by ring

/-- Standard monic-leading zonal harmonic polynomial of degree `k` with axis `a`. -/
def Gpoly {d : ℕ} (a : Sphere d) (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ r ∈ Finset.range (k / 2 + 1),
    MvPolynomial.C (beta d k r) * (linPoly a.val) ^ (k - 2 * r) * (normSqPoly d) ^ r

lemma isHomogeneous_linPoly {d : ℕ} (a : Space d) :
    (linPoly a).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  exact MvPolynomial.isHomogeneous_C_mul_X (a.ofLp i) i

lemma isHomogeneous_normSqPoly (d : ℕ) :
    (normSqPoly d).IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  exact MvPolynomial.isHomogeneous_X_pow i 2

lemma isHomogeneous_Gpoly {d : ℕ} (a : Sphere d) (k : ℕ) :
    (Gpoly a k).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun r hr => ?_)
  have hrle : 2 * r ≤ k := by have := Finset.mem_range.mp hr; omega
  have h1 := ((isHomogeneous_linPoly a.val).pow (k - 2 * r)).C_mul (beta d k r)
  have h2 := (isHomogeneous_normSqPoly d).pow r
  have hdeg : 1 * (k - 2 * r) + 2 * r = k := by omega
  have hm := h1.mul h2
  rwa [hdeg] at hm

/-- Generic sum of `c_r * L^{k - 2r} * Q^r` has Laplacian equal to the shifted recurrence sum. -/
lemma laplacian_zonal_sum {d : ℕ} (a : Sphere d) (k : ℕ) (c : ℕ → ℝ) :
    laplacian (∑ r ∈ Finset.range (k / 2 + 1),
        MvPolynomial.C (c r) * (linPoly a.val) ^ (k - 2 * r) * (normSqPoly d) ^ r) =
      ∑ r ∈ Finset.range (k / 2),
        MvPolynomial.C ((((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * c r +
          ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * c (r + 1)) *
          (linPoly a.val) ^ (k - 2 * r - 2) * (normSqPoly d) ^ r := by
  rw [laplacian_sum]
  have hterm : ∀ r ∈ Finset.range (k / 2 + 1),
      laplacian (MvPolynomial.C (c r) * (linPoly a.val) ^ (k - 2 * r) * (normSqPoly d) ^ r) =
        MvPolynomial.C ((((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * c r) *
          (linPoly a.val) ^ (k - 2 * r - 2) * (normSqPoly d) ^ r +
        MvPolynomial.C (((2 * r * (2 * r + 2 * (k - 2 * r) + d - 2) : ℕ) : ℝ) * c r) *
          (linPoly a.val) ^ (k - 2 * r) * (normSqPoly d) ^ (r - 1) := by
    intro r _
    rw [mul_assoc, laplacian_C_mul, laplacian_lin_mul_normSq a (k - 2 * r) r]
    simp only [map_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ r ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C ((((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * c r) *
        (linPoly a.val) ^ (k - 2 * r - 2) * (normSqPoly d) ^ r =
      ∑ r ∈ Finset.range (k / 2),
        MvPolynomial.C ((((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * c r) *
          (linPoly a.val) ^ (k - 2 * r - 2) * (normSqPoly d) ^ r := by
    rw [Finset.sum_range_succ]
    have hlast : (k - 2 * (k / 2)) * (k - 2 * (k / 2) - 1) = 0 := by
      have : k - 2 * (k / 2) ≤ 1 := by omega
      cases h : k - 2 * (k / 2) with
      | zero => simp
      | succ n =>
        have hn : n = 0 := by omega
        subst hn; simp
    rw [hlast]; simp
  have hsum2 : ∑ r ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C (((2 * r * (2 * r + 2 * (k - 2 * r) + d - 2) : ℕ) : ℝ) * c r) *
        (linPoly a.val) ^ (k - 2 * r) * (normSqPoly d) ^ (r - 1) =
      ∑ r ∈ Finset.range (k / 2),
        MvPolynomial.C (((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * c (r + 1)) *
          (linPoly a.val) ^ (k - 2 * r - 2) * (normSqPoly d) ^ r := by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, zero_mul, Nat.cast_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrlt : r < k / 2 := Finset.mem_range.mp hr
    have h1 : 2 * (r + 1) + 2 * (k - 2 * (r + 1)) + d - 2 = 2 * k - 2 * (r + 1) + d - 2 := by omega
    have h2 : k - 2 * (r + 1) = k - 2 * r - 2 := by omega
    rw [h1, h2, Nat.add_sub_cancel]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [map_add]; ring

lemma laplacian_Gpoly {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) (k : ℕ) :
    laplacian (Gpoly a k) = 0 := by
  unfold Gpoly
  rw [laplacian_zonal_sum]
  refine Finset.sum_eq_zero (fun r hr => ?_)
  have hrle : 2 * (r + 1) ≤ k := by have := Finset.mem_range.mp hr; omega
  have hden := beta_denom_pos hd hrle
  have hzero : (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * beta d k r +
      ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * beta d k (r + 1) = 0 := by
    simp only [beta]
    have hne : ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hden
    field_simp
    ring
  rw [hzero, map_zero, zero_mul, zero_mul]

/-- Existence of a unit vector orthogonal to a given unit vector when `2 ≤ d`. -/
lemma exists_orth_unit {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) :
    ∃ b : Sphere d, ⟪(a : Space d), (b : Space d)⟫ = 0 := by
  have ha1 : ‖(a : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have ha_ne : (a : Space d) ≠ 0 := by intro h; rw [h, norm_zero] at ha1; linarith
  have hfin : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hne : (Submodule.span ℝ {(a : Space d)})ᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(a : Space d)})
    rw [hbot, finrank_bot, add_zero, hfin, finrank_span_singleton ha_ne] at hsum
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have haw : ⟪(a : Space d), w⟫ = 0 :=
    hw_mem (a : Space d) (Submodule.subset_span (Set.mem_singleton _))
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · rw [inner_smul_right, haw, mul_zero]

/-- Any homogeneous harmonic zonal polynomial `P` equals `c_0 • Gpoly a k`. -/
lemma zonal_harmonic_eq_smul_Gpoly {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) (k : ℕ)
    (P : MvPolynomial (Fin d) ℝ) (hhom : P.IsHomogeneous k) (hharm : laplacian P = 0)
    (hzonal : ∀ x y : Sphere d, ⟪(x : Space d), (a : Space d)⟫ = ⟪(y : Space d), (a : Space d)⟫ →
      MvPolynomial.eval x.val.ofLp P = MvPolynomial.eval y.val.ofLp P) :
    ∃ c0 : ℝ, P = MvPolynomial.C c0 * Gpoly a k := by
  obtain ⟨b, hab⟩ := exists_orth_unit hd a
  have ha1 : ‖(a : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have hb1 : ‖(b : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
  have hba : ⟪(b : Space d), (a : Space d)⟫ = 0 := by rwa [real_inner_comm]
  have hnorm_lin : ∀ t s : ℝ, ‖t • (a : Space d) + s • (b : Space d)‖ ^ 2 = t ^ 2 + s ^ 2 := by
    intro t s
    rw [norm_add_sq_real, norm_smul, norm_smul, ha1, hb1, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hab]
    ring
  have hinner_lin : ∀ t s : ℝ, ⟪t • (a : Space d) + s • (b : Space d), (a : Space d)⟫ = t := by
    intro t s
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, ha1, hba]
    simp
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval (fun i : Fin d =>
      MvPolynomial.C (a.val.ofLp i) * MvPolynomial.X 0 +
      MvPolynomial.C (b.val.ofLp i) * MvPolynomial.X 1)
  have hφ_eval : ∀ t s : ℝ,
      MvPolynomial.eval ![t, s] (φ P) = MvPolynomial.eval (t • (a : Space d) + s • (b : Space d)).ofLp P := by
    intro t s
    rw [show φ P = MvPolynomial.aeval _ P from rfl, eval_aeval_eq]
    refine congrArg (fun f => MvPolynomial.eval f P) ?_
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have heven : ∀ t s : ℝ,
      MvPolynomial.eval (t • (a : Space d) + (-s) • (b : Space d)).ofLp P =
      MvPolynomial.eval (t • (a : Space d) + s • (b : Space d)).ofLp P := by
    intro t s
    by_cases hts : t = 0 ∧ s = 0
    · simp [hts.1, hts.2]
    · set x1 := t • (a : Space d) + (-s) • (b : Space d)
      set x2 := t • (a : Space d) + s • (b : Space d)
      have hn1 : ‖x1‖ ^ 2 = t ^ 2 + s ^ 2 := by
        have := hnorm_lin t (-s); rw [neg_sq] at this; exact this
      have hn2 : ‖x2‖ ^ 2 = t ^ 2 + s ^ 2 := hnorm_lin t s
      have hpos : 0 < t ^ 2 + s ^ 2 := by
        rcases not_and_or.mp hts with ht | hs
        · nlinarith [sq_pos_of_ne_zero ht, sq_nonneg s]
        · nlinarith [sq_pos_of_ne_zero hs, sq_nonneg t]
      have hnorm_eq : ‖x1‖ = ‖x2‖ := by
        have h1 : 0 ≤ ‖x1‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x2‖ := norm_nonneg _
        nlinarith
      have hnorm_pos : 0 < ‖x2‖ := by
        have h2 : 0 ≤ ‖x2‖ := norm_nonneg _
        nlinarith
      set r := ‖x2‖
      have hr_ne : r ≠ 0 := ne_of_gt hnorm_pos
      let u1 : Sphere d := ⟨r⁻¹ • x1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hnorm_pos),
            hnorm_eq, inv_mul_cancel₀ hr_ne]⟩
      let u2 : Sphere d := ⟨r⁻¹ • x2, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hnorm_pos),
            inv_mul_cancel₀ hr_ne]⟩
      have hiu : ⟪(u1 : Space d), (a : Space d)⟫ = ⟪(u2 : Space d), (a : Space d)⟫ := by
        simp only [u1, u2, x1, x2, inner_smul_left, hinner_lin, conj_trivial]
      have hz := hzonal u1 u2 hiu
      have hx1 : x1 = r • (u1 : Space d) := by simp [u1, smul_smul, mul_inv_cancel₀ hr_ne]
      have hx2 : x2 = r • (u2 : Space d) := by simp [u2, smul_smul, mul_inv_cancel₀ hr_ne]
      have hhom1 : MvPolynomial.eval x1.ofLp P = r ^ k * MvPolynomial.eval u1.val.ofLp P := by
        have hfun : x1.ofLp = fun i => r * u1.val.ofLp i := by rw [hx1]; rfl
        rw [hfun]; exact eval_smul_of_isHomogeneous hhom r u1.val.ofLp
      have hhom2 : MvPolynomial.eval x2.ofLp P = r ^ k * MvPolynomial.eval u2.val.ofLp P := by
        have hfun : x2.ofLp = fun i => r * u2.val.ofLp i := by rw [hx2]; rfl
        rw [hfun]; exact eval_smul_of_isHomogeneous hhom r u2.val.ofLp
      rw [hhom1, hhom2, hz]
  have hφ_hom : (φ P).IsHomogeneous k := by
    have hgen : ∀ i : Fin d, (MvPolynomial.C (a.val.ofLp i) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (b.val.ofLp i) * MvPolynomial.X 1).IsHomogeneous 1 := fun i =>
      (MvPolynomial.isHomogeneous_C_mul_X _ 0).add (MvPolynomial.isHomogeneous_C_mul_X _ 1)
    simpa only [one_mul] using hhom.aeval _ hgen
  have hφ_expand : ∀ t s : ℝ,
      MvPolynomial.eval ![t, s] (φ P) =
        ∑ r ∈ Finset.range (k / 2 + 1),
          MvPolynomial.coeff (Finsupp.single 0 (k - 2 * r) + Finsupp.single 1 (2 * r)) (φ P) *
            t ^ (k - 2 * r) * s ^ (2 * r) := by
    have heven_poly : ∀ e : Fin 2 →₀ ℕ, Odd (e 1) → MvPolynomial.coeff e (φ P) = 0 := by
      intro e hodd
      let neg1 : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.aeval (fun j : Fin 2 =>
          if j = 0 then MvPolynomial.X 0 else MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 1)
      have hneg_eq : neg1 (φ P) = φ P := by
        apply MvPolynomial.funext
        intro v
        have hv1 : MvPolynomial.eval v (neg1 (φ P)) = MvPolynomial.eval ![v 0, -(v 1)] (φ P) := by
          rw [show neg1 (φ P) = MvPolynomial.aeval _ (φ P) from rfl, eval_aeval_eq]
          refine congrArg (fun f => MvPolynomial.eval f (φ P)) ?_
          ext j; fin_cases j <;> simp
        have hv2 : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
        rw [hv1, hφ_eval, heven, ← hφ_eval, ← hv2]
      have hcoeff_neg : MvPolynomial.coeff e (neg1 (φ P)) = (-1 : ℝ) ^ (e 1) * MvPolynomial.coeff e (φ P) := by
        have hlin : neg1 (φ P) = ∑ m ∈ (φ P).support,
            MvPolynomial.C (MvPolynomial.coeff m (φ P) * (-1 : ℝ) ^ (m 1)) *
              MvPolynomial.monomial m 1 := by
          conv_lhs => rw [(φ P).as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m (φ P)) =
              MvPolynomial.C (MvPolynomial.coeff m (φ P)) *
                (MvPolynomial.X (0 : Fin 2)) ^ (m 0) * (MvPolynomial.X (1 : Fin 2)) ^ (m 1) := by
            rw [MvPolynomial.monomial_eq,
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_two, mul_assoc]
          have hmon1 : MvPolynomial.monomial m (1 : ℝ) =
              (MvPolynomial.X (0 : Fin 2)) ^ (m 0) * (MvPolynomial.X (1 : Fin 2)) ^ (m 1) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_two]
          rw [hmon, hmon1, map_mul, map_mul, map_pow, map_pow]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [neg1, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, ↓reduceIte,
            h10, mul_pow, ← map_pow]
          rw [map_mul]; ring
        rw [hlin, MvPolynomial.coeff_sum]
        by_cases he : e ∈ (φ P).support
        · rw [Finset.sum_eq_single e]
          · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one, mul_comm]
          · intro m _ hme
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg hme, mul_zero]
          · intro h; exact (h he).elim
        · have h0 : MvPolynomial.coeff e (φ P) = 0 := MvPolynomial.notMem_support_iff.mp he
          rw [h0, mul_zero]
          refine Finset.sum_eq_zero (fun m hm => ?_)
          have hme : m ≠ e := fun h => he (h ▸ hm)
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg hme, mul_zero]
      rw [hneg_eq, hodd.neg_one_pow] at hcoeff_neg
      linarith
    intro t s
    conv_lhs => rw [(φ P).as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial]
    have hsub : (φ P).support.filter (fun e => Even (e 1)) ⊆
        (Finset.range (k / 2 + 1)).image (fun r => Finsupp.single 0 (k - 2 * r) + Finsupp.single 1 (2 * r)) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨r, hr⟩ := he.2
      have hdeg : e 0 + e 1 = k := by
        have h1 := hφ_hom.degree_eq_sum_deg_support he.1
        have h2 : ∑ i ∈ e.support, e i = ∑ i : Fin 2, e i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [h2, Fin.sum_univ_two] at h1
        omega
      rw [Finset.mem_image]
      refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
      ext j; fin_cases j <;> simp <;> omega
    have hzero_odd : ∑ e ∈ (φ P).support,
        MvPolynomial.coeff e (φ P) * (e.prod fun i n => (![t, s] i) ^ n) =
        ∑ e ∈ (φ P).support.filter (fun e => Even (e 1)),
          MvPolynomial.coeff e (φ P) * (e.prod fun i n => (![t, s] i) ^ n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (φ P).support (fun e => Even (e 1))]
      have h0 : ∑ e ∈ (φ P).support.filter (fun e => ¬ Even (e 1)),
          MvPolynomial.coeff e (φ P) * (e.prod fun i n => (![t, s] i) ^ n) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        rw [Finset.mem_filter, Nat.not_even_iff_odd] at he
        rw [heven_poly e he.2, zero_mul]
      rw [h0, add_zero]
    rw [hzero_odd]
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Fin.prod_univ_two]
        simp [mul_assoc]
      · intro r1 _ r2 _ heq
        have := Finsupp.ext_iff.mp heq 1
        simp at this; omega
    · intro e _ hnot
      by_cases hmem : e ∈ (φ P).support
      · exfalso
        rw [Finset.mem_filter] at hnot
        have hne : ¬ Even (e 1) := fun hev => hnot ⟨hmem, hev⟩
        have h0 := heven_poly e (Nat.not_even_iff_odd.mp hne)
        exact MvPolynomial.mem_support_iff.mp hmem h0
      · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
  let α : ℕ → ℝ := fun r =>
    MvPolynomial.coeff (Finsupp.single 0 (k - 2 * r) + Finsupp.single 1 (2 * r)) (φ P)
  let c : ℕ → ℝ := fun m =>
    ∑ r ∈ (Finset.range (k / 2 + 1)).filter (fun r => m ≤ r),
      α r * (Nat.choose r m : ℝ) * (-1 : ℝ) ^ (r - m)
  have hq_eq : ∀ t s : ℝ,
      MvPolynomial.eval (t • (a : Space d) + s • (b : Space d)).ofLp P =
        ∑ m ∈ Finset.range (k / 2 + 1), c m * t ^ (k - 2 * m) * (t ^ 2 + s ^ 2) ^ m := by
    intro t s
    rw [← hφ_eval, hφ_expand]
    have hbin : ∀ r ∈ Finset.range (k / 2 + 1),
        α r * t ^ (k - 2 * r) * s ^ (2 * r) =
          ∑ m ∈ Finset.range (r + 1),
            (α r * (Nat.choose r m : ℝ) * (-1 : ℝ) ^ (r - m)) *
              t ^ (k - 2 * m) * (t ^ 2 + s ^ 2) ^ m := by
      intro r hr
      have hrle : 2 * r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hs2 : s ^ (2 * r) = ((t ^ 2 + s ^ 2) + (-(t ^ 2))) ^ r := by
        rw [show (t ^ 2 + s ^ 2) + -(t ^ 2) = s ^ 2 by ring, ← pow_mul, mul_comm 2 r]
      rw [hs2, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow_t : t ^ (k - 2 * r) * (-(t ^ 2)) ^ (r - m) = (-1 : ℝ) ^ (r - m) * t ^ (k - 2 * m) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        have heq : k - 2 * r + 2 * (r - m) = k - 2 * m := by omega
        calc t ^ (k - 2 * r) * ((-1 : ℝ) ^ (r - m) * t ^ (2 * (r - m)))
            = (-1 : ℝ) ^ (r - m) * (t ^ (k - 2 * r) * t ^ (2 * (r - m))) := by ring
          _ = (-1 : ℝ) ^ (r - m) * t ^ (k - 2 * m) := by rw [← pow_add, heq]
      calc α r * t ^ (k - 2 * r) * ((t ^ 2 + s ^ 2) ^ m * (-(t ^ 2)) ^ (r - m) * (Nat.choose r m : ℝ))
          = α r * (Nat.choose r m : ℝ) * (t ^ (k - 2 * r) * (-(t ^ 2)) ^ (r - m)) * (t ^ 2 + s ^ 2) ^ m := by ring
        _ = α r * (Nat.choose r m : ℝ) * (-1 : ℝ) ^ (r - m) * t ^ (k - 2 * m) * (t ^ 2 + s ^ 2) ^ m := by
            rw [hpow_t]; ring
    rw [Finset.sum_congr rfl hbin]
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨r, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro ⟨r1, m1⟩ _ ⟨r2, m2⟩ _ heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      exact Sigma.ext heq.2 (heq_of_eq heq.1)
    · intro ⟨m, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
      exact ⟨⟨r, m⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hp.2.1, by omega⟩, rfl⟩
    · intro ⟨r, m⟩ _; rfl
  let P' : MvPolynomial (Fin d) ℝ :=
    ∑ m ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C (c m) * (linPoly a.val) ^ (k - 2 * m) * (normSqPoly d) ^ m
  have hP_eq : P = P' := by
    apply MvPolynomial.funext
    intro v
    set x : Space d := WithLp.toLp 2 v
    have hxv : x.ofLp = v := rfl
    rw [← hxv]
    have hP'_eval : MvPolynomial.eval x.ofLp P' =
        ∑ m ∈ Finset.range (k / 2 + 1), c m * ⟪x, (a : Space d)⟫ ^ (k - 2 * m) * (‖x‖ ^ 2) ^ m := by
      simp only [P', map_sum, map_mul, map_pow, MvPolynomial.eval_C, eval_linPoly, eval_normSqPoly]
    rw [hP'_eval]
    by_cases hx0 : x = 0
    · rw [hx0]
      have hq0 := hq_eq 0 0
      simp only [zero_smul, add_zero, zero_pow two_ne_zero] at hq0
      simpa using hq0
    · set t := ⟪x, (a : Space d)⟫
      set w := x - t • (a : Space d)
      set s := ‖w‖
      have hwa : ⟪w, (a : Space d)⟫ = 0 := by
        simp [w, t, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ha1]
      have hnorm_x : ‖x‖ ^ 2 = t ^ 2 + s ^ 2 := by
        have hxsplit : x = t • (a : Space d) + w := by simp [w]
        conv_lhs => rw [hxsplit]
        rw [norm_add_sq_real, norm_smul, ha1, mul_one, Real.norm_eq_abs, sq_abs,
            inner_smul_left, real_inner_comm, hwa]
        ring
      set y := t • (a : Space d) + s • (b : Space d)
      have hnorm_y : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by rw [hnorm_lin t s, hnorm_x]
      have hny_eq : ‖y‖ = ‖x‖ := by
        have h1 : 0 ≤ ‖y‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith
      have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hnx_ne : ‖x‖ ≠ 0 := ne_of_gt hnx_pos
      let ux : Sphere d := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hnx_pos),
            inv_mul_cancel₀ hnx_ne]⟩
      let uy : Sphere d := ⟨‖x‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hnx_pos),
            hny_eq, inv_mul_cancel₀ hnx_ne]⟩
      have hiu : ⟪(ux : Space d), (a : Space d)⟫ = ⟪(uy : Space d), (a : Space d)⟫ := by
        simp only [ux, uy, y, inner_smul_left, hinner_lin, t, conj_trivial]
      have hz := hzonal ux uy hiu
      have hx_eq : x = ‖x‖ • (ux : Space d) := by simp [ux, smul_smul, mul_inv_cancel₀ hnx_ne]
      have hy_eq : y = ‖x‖ • (uy : Space d) := by simp [uy, smul_smul, mul_inv_cancel₀ hnx_ne]
      have h1 : MvPolynomial.eval x.ofLp P = ‖x‖ ^ k * MvPolynomial.eval ux.val.ofLp P := by
        have hfun : x.ofLp = fun i => ‖x‖ * ux.val.ofLp i := by (conv_lhs => rw [hx_eq]); rfl
        rw [hfun]; exact eval_smul_of_isHomogeneous hhom ‖x‖ ux.val.ofLp
      have h2 : MvPolynomial.eval y.ofLp P = ‖x‖ ^ k * MvPolynomial.eval uy.val.ofLp P := by
        have hfun : y.ofLp = fun i => ‖x‖ * uy.val.ofLp i := by (conv_lhs => rw [hy_eq]); rfl
        rw [hfun]; exact eval_smul_of_isHomogeneous hhom ‖x‖ uy.val.ofLp
      rw [h1, hz, ← h2, hq_eq t s, ← hnorm_x]
  have hlap0 : laplacian P' = 0 := by rw [← hP_eq, hharm]
  rw [laplacian_zonal_sum] at hlap0
  let A : ℕ → ℝ := fun r =>
    (((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * c r +
      ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) * c (r + 1)
  have hA0 : ∀ r < k / 2, A r = 0 := by
    let poly1 : Polynomial ℝ := ∑ r ∈ Finset.range (k / 2), Polynomial.C (A r) * Polynomial.X ^ r
    have hvan : ∀ s : ℝ, poly1.eval (1 + s ^ 2) = 0 := by
      intro s
      have hev := congrArg (MvPolynomial.eval ((a : Space d) + s • (b : Space d)).ofLp) hlap0
      simp only [map_zero, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
        eval_linPoly, eval_normSqPoly] at hev
      have h1 : ⟪(a : Space d) + s • (b : Space d), (a : Space d)⟫ = 1 := by
        simpa [one_smul] using hinner_lin 1 s
      have h2 : ‖(a : Space d) + s • (b : Space d)‖ ^ 2 = 1 + s ^ 2 := by
        simpa [one_smul] using hnorm_lin 1 s
      rw [h1, h2] at hev
      simpa [poly1, A, Polynomial.eval_finset_sum] using hev
    have hpoly_zero : poly1 = 0 := by
      by_contra hne
      have hfin : (poly1.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      have hinf : (Set.Ici (1 : ℝ)).Infinite := Set.Ici_infinite 1
      obtain ⟨y, hy1, hynot⟩ := (hinf.diff hfin).nonempty
      have hy0 : 0 ≤ y - 1 := by linarith [Set.mem_Ici.mp hy1]
      have hval : poly1.eval y = 0 := by
        have := hvan (Real.sqrt (y - 1))
        rwa [Real.sq_sqrt hy0, add_sub_cancel] at this
      exact hynot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hval))
    intro r hr
    have hcoeff : poly1.coeff r = 0 := by rw [hpoly_zero, Polynomial.coeff_zero]
    rw [Polynomial.finset_sum_coeff] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
    · intro j _ hjr
      simp [Polynomial.coeff_C_mul_X_pow, hjr.symm]
    · intro h; exact (h (Finset.mem_range.mpr hr)).elim
  have hc_rec : ∀ r ≤ k / 2, c r = c 0 * beta d k r := by
    intro r
    induction r with
    | zero => intro _; simp [beta]
    | succ r ih =>
      intro hr
      have hAr := hA0 r (by omega)
      have hden := beta_denom_pos hd (by omega : 2 * (r + 1) ≤ k)
      have hne : ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hden
      have hih := ih (by omega)
      simp only [A] at hAr
      simp only [beta]
      rw [hih] at hAr
      have hsolve : c (r + 1) =
          -(((k - 2 * r) * (k - 2 * r - 1) : ℕ) : ℝ) * (c 0 * beta d k r) /
            ((2 * (r + 1) * (2 * k - 2 * (r + 1) + d - 2) : ℕ) : ℝ) := by
        field_simp; linarith
      rw [hsolve]; ring
  refine ⟨c 0, ?_⟩
  rw [hP_eq]
  simp only [P', Gpoly, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hrle : r ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [hc_rec r hrle, map_mul]; ring

/-! ## Part 2: Multi-Block Cross Operator `D_cross` and 4-Factor Weight Induction -/

/-- Embed `MvPolynomial (Fin d) ℝ` into block `i` of `MvPolynomial (Fin s × Fin d) ℝ`. -/
def embedBlock {s d : ℕ} (i : Fin s) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin s × Fin d) ℝ :=
  MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X (i, j))

/-- Diagonal specialization `X (i, j) ↦ X j`. -/
def diagMap {s d : ℕ} : MvPolynomial (Fin s × Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (fun p : Fin s × Fin d => MvPolynomial.X p.2)

/-- Block Laplacian `Δ_i` on block `i`. -/
def blockLap {s d : ℕ} (i : Fin s) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    MvPolynomial (Fin s × Fin d) ℝ :=
  ∑ j : Fin d, MvPolynomial.pderiv (i, j) (MvPolynomial.pderiv (i, j) F)

/-- Cross bilinear operator `D_{i1, i2} = ⟨∇_{x_{i1}}, ∇_{x_{i2}}⟩`. -/
def crossPair {s d : ℕ} (i1 i2 : Fin s) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    MvPolynomial (Fin s × Fin d) ℝ :=
  ∑ j : Fin d, MvPolynomial.pderiv (i1, j) (MvPolynomial.pderiv (i2, j) F)

/-- Full cross operator `D_cross = ∑_{i1 ≠ i2} D_{i1, i2}`. -/
def crossOp {s d : ℕ} (F : MvPolynomial (Fin s × Fin d) ℝ) : MvPolynomial (Fin s × Fin d) ℝ :=
  ∑ i1 : Fin s, ∑ i2 ∈ Finset.univ.filter (fun i2 => i1 ≠ i2), crossPair i1 i2 F

lemma embedBlock_X {s d : ℕ} (i : Fin s) (j : Fin d) :
    embedBlock (s := s) i (MvPolynomial.X j) = MvPolynomial.X (i, j) := by
  simp [embedBlock]

lemma embedBlock_C {s d : ℕ} (i : Fin s) (r : ℝ) :
    embedBlock (s := s) (d := d) i (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [embedBlock]

lemma diagMap_X {s d : ℕ} (p : Fin s × Fin d) :
    diagMap (MvPolynomial.X p) = MvPolynomial.X p.2 := by
  simp [diagMap]

lemma diagMap_C {s d : ℕ} (r : ℝ) :
    diagMap (s := s) (d := d) (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [diagMap]

lemma diagMap_embedBlock {s d : ℕ} (i : Fin s) (P : MvPolynomial (Fin d) ℝ) :
    diagMap (embedBlock (s := s) i P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [embedBlock_C, diagMap_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, embedBlock_X, diagMap_X]

lemma pderiv_diagMap {s d : ℕ} (j : Fin d) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    MvPolynomial.pderiv j (diagMap F) = ∑ i : Fin s, diagMap (MvPolynomial.pderiv (i, j) F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [diagMap_C, MvPolynomial.pderiv_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | mul_X p q hp =>
    rw [map_mul, diagMap_X, MvPolynomial.pderiv_mul, hp]
    have hrhs : ∀ i : Fin s,
        diagMap (MvPolynomial.pderiv (i, j) (p * MvPolynomial.X q)) =
          diagMap (MvPolynomial.pderiv (i, j) p) * MvPolynomial.X q.2 +
          diagMap p * diagMap (MvPolynomial.pderiv (i, j) (MvPolynomial.X q)) := by
      intro i; rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, diagMap_X]
    simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    by_cases hq : q.2 = j
    · subst hq
      rw [MvPolynomial.pderiv_X_self, mul_one, Finset.sum_eq_single q.1]
      · simp
      · intro i _ hi
        have hne : q ≠ (i, q.2) := fun h => hi (congrArg Prod.fst h).symm
        simp [MvPolynomial.pderiv_X_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [MvPolynomial.pderiv_X_of_ne hq, mul_zero]
      symm
      rw [Finset.sum_eq_zero]
      · simp
      · intro i _
        have hne : q ≠ (i, j) := fun h => hq (congrArg Prod.snd h)
        simp [MvPolynomial.pderiv_X_of_ne hne]

lemma laplacian_diagMap {s d : ℕ} (F : MvPolynomial (Fin s × Fin d) ℝ) :
    laplacian (diagMap F) = diagMap ((∑ i : Fin s, blockLap i F) + crossOp F) := by
  simp only [laplacian, pderiv_diagMap, map_sum]
  have h1 : ∑ j : Fin d, ∑ i1 : Fin s, ∑ i2 : Fin s,
      diagMap (MvPolynomial.pderiv (i2, j) (MvPolynomial.pderiv (i1, j) F)) =
      ∑ i1 : Fin s, ∑ i2 : Fin s, ∑ j : Fin d,
        diagMap (MvPolynomial.pderiv (i1, j) (MvPolynomial.pderiv (i2, j) F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i1 _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i2 _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [pderiv_comm]
  rw [h1]
  simp only [map_add, map_sum, blockLap, crossOp, crossPair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i1 _ => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i2 : Fin s => i1 = i2)]
  have hfilt : Finset.univ.filter (fun i2 : Fin s => i1 = i2) = {i1} := by
    ext x; simp [eq_comm]
  rw [hfilt, Finset.sum_singleton]

lemma pderiv_embedBlock_ne {s d : ℕ} {i i' : Fin s} (hne : i ≠ i') (j : Fin d)
    (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv (i, j) (embedBlock i' P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [embedBlock_C, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    have hne' : (i', m) ≠ (i, j) := fun h => hne (congrArg Prod.fst h).symm
    rw [map_mul, embedBlock_X, MvPolynomial.pderiv_mul, hp, MvPolynomial.pderiv_X_of_ne hne',
        zero_mul, mul_zero, add_zero]

lemma pderiv_embedBlock_eq {s d : ℕ} (i : Fin s) (j : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv (i, j) (embedBlock (s := s) i P) = embedBlock i (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [embedBlock_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, embedBlock_X, MvPolynomial.pderiv_mul, hp, MvPolynomial.pderiv_mul,
        map_add, map_mul, map_mul, embedBlock_X]
    congr 1
    by_cases hm : m = j
    · subst hm; simp
    · have hne : (i, m) ≠ (i, j) := fun h => hm (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X_of_ne hm, MvPolynomial.pderiv_X_of_ne hne]

lemma blockLap_comm_crossOp {s d : ℕ} (i : Fin s) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    blockLap i (crossOp F) = crossOp (blockLap i F) := by
  simp only [crossOp, crossPair, blockLap, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i1 _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i2 _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [pderiv_comm (i, j) (i1, j'), pderiv_comm (i, j) (i2, j'),
      pderiv_comm (i, j) (i1, j'), pderiv_comm (i, j) (i2, j')]

lemma blockLap_prod_embedBlock {s d : ℕ} (P : Fin s → MvPolynomial (Fin d) ℝ)
    (hharm : ∀ i, laplacian (P i) = 0) (i : Fin s) :
    blockLap i (∏ u : Fin s, embedBlock u (P u)) = 0 := by
  have hsplit : (∏ u : Fin s, embedBlock u (P u)) =
      embedBlock i (P i) * ∏ u ∈ Finset.univ.erase i, embedBlock u (P u) :=
    (Finset.mul_prod_erase Finset.univ (fun u => embedBlock u (P u)) (Finset.mem_univ i)).symm
  rw [hsplit]
  have hzero_rest : ∀ j : Fin d,
      MvPolynomial.pderiv (i, j) (∏ u ∈ Finset.univ.erase i, embedBlock u (P u)) = 0 := by
    intro j
    refine pderiv_finset_prod_zero (i, j) _ _ (fun u hu => ?_)
    exact pderiv_embedBlock_ne (Finset.mem_erase.mp hu).1.symm j (P u)
  unfold blockLap
  have hterm : ∀ j : Fin d,
      MvPolynomial.pderiv (i, j) (MvPolynomial.pderiv (i, j)
        (embedBlock i (P i) * ∏ u ∈ Finset.univ.erase i, embedBlock u (P u))) =
      embedBlock i (MvPolynomial.pderiv j (MvPolynomial.pderiv j (P i))) *
        ∏ u ∈ Finset.univ.erase i, embedBlock u (P u) := by
    intro j
    rw [MvPolynomial.pderiv_mul, hzero_rest j, mul_zero, add_zero,
        MvPolynomial.pderiv_mul, hzero_rest j, mul_zero, add_zero,
        pderiv_embedBlock_eq, pderiv_embedBlock_eq]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← map_sum]
  change embedBlock i (laplacian (P i)) * _ = 0
  rw [hharm i, map_zero, zero_mul]

lemma laplacian_iter_prod_harmonic {s d : ℕ} (P : Fin s → MvPolynomial (Fin d) ℝ)
    (hharm : ∀ i, laplacian (P i) = 0) (m : ℕ) :
    laplacian^[m] (∏ i : Fin s, P i) =
      diagMap (crossOp^[m] (∏ i : Fin s, embedBlock i (P i))) := by
  have hbl : ∀ t (i : Fin s),
      blockLap i (crossOp^[t] (∏ u : Fin s, embedBlock u (P u))) = 0 := by
    intro t
    induction t with
    | zero => exact blockLap_prod_embedBlock P hharm
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply', blockLap_comm_crossOp, ih i]
      simp [crossOp, crossPair]
  induction m with
  | zero =>
    simp [map_prod, diagMap_embedBlock]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, laplacian_diagMap]
    have hsum0 : ∑ i : Fin s, blockLap i (crossOp^[m] (∏ u : Fin s, embedBlock u (P u))) = 0 :=
      Finset.sum_eq_zero (fun i _ => hbl m i)
    rw [hsum0, zero_add]

/-! ### 4-Factor Weight Induction for `crossOp` -/

inductive Fac (s : ℕ) : Type
  | same (i : Fin s) : Fac s
  | anyL (i u : Fin s) : Fac s
  | quad (i : Fin s) : Fac s
  | cross (i j : Fin s) (hij : i ≠ j) : Fac s

def facPoly {s d : ℕ} (a : Fin s → Sphere d) : Fac s → MvPolynomial (Fin s × Fin d) ℝ
  | .same i => ∑ m : Fin d, MvPolynomial.C ((a i).val.ofLp m) * MvPolynomial.X (i, m)
  | .anyL i u => ∑ m : Fin d, MvPolynomial.C ((a u).val.ofLp m) * MvPolynomial.X (i, m)
  | .quad i => ∑ m : Fin d, (MvPolynomial.X (i, m)) ^ 2
  | .cross i j _ => ∑ m : Fin d, MvPolynomial.X (i, m) * MvPolynomial.X (j, m)

def facWt (d : ℕ) (δ : ℝ) {s : ℕ} : Fac s → ℝ
  | .same _ => Real.sqrt δ
  | .anyL _ _ => (Real.sqrt δ)⁻¹
  | .quad _ => (d : ℝ) * δ
  | .cross _ _ _ => (d : ℝ)

def listPoly {s d : ℕ} (a : Fin s → Sphere d) (L : List (Fac s)) :
    MvPolynomial (Fin s × Fin d) ℝ :=
  (L.map (facPoly a)).prod

def listWt (d : ℕ) (δ : ℝ) {s : ℕ} (L : List (Fac s)) : ℝ :=
  (L.map (facWt d δ)).prod

lemma facWt_pos {d s : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (f : Fac s) :
    0 < facWt d δ f := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  cases f <;> simp only [facWt] <;> positivity

lemma listWt_pos {d s : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (L : List (Fac s)) :
    0 < listWt d δ L := by
  induction L with
  | nil => simp [listWt]
  | cons f L ih => simp only [listWt, List.map_cons, List.prod_cons]; exact mul_pos (facWt_pos hd hδ f) ih

lemma pderiv_fac_same {s d : ℕ} (a : Fin s → Sphere d) (i1 i : Fin s) (m : Fin d) :
    MvPolynomial.pderiv (i1, m) (facPoly a (.same i)) =
      if i1 = i then MvPolynomial.C ((a i).val.ofLp m) else 0 := by
  simp only [facPoly, map_sum, MvPolynomial.pderiv_C_mul]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : (i1, b) ≠ (i1, m) := fun h => hbm (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    have hne : (i, b) ≠ (i1, m) := fun heq => h (congrArg Prod.fst heq).symm
    simp [MvPolynomial.pderiv_X_of_ne hne]

lemma pderiv_fac_anyL {s d : ℕ} (a : Fin s → Sphere d) (i1 i u : Fin s) (m : Fin d) :
    MvPolynomial.pderiv (i1, m) (facPoly a (.anyL i u)) =
      if i1 = i then MvPolynomial.C ((a u).val.ofLp m) else 0 := by
  simp only [facPoly, map_sum, MvPolynomial.pderiv_C_mul]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : (i1, b) ≠ (i1, m) := fun h => hbm (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    have hne : (i, b) ≠ (i1, m) := fun heq => h (congrArg Prod.fst heq).symm
    simp [MvPolynomial.pderiv_X_of_ne hne]

lemma pderiv_fac_quad {s d : ℕ} (a : Fin s → Sphere d) (i1 i : Fin s) (m : Fin d) :
    MvPolynomial.pderiv (i1, m) (facPoly a (.quad i)) =
      if i1 = i then 2 * MvPolynomial.X (i, m) else 0 := by
  simp only [facPoly, map_sum, MvPolynomial.pderiv_pow]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      have hne : (i1, b) ≠ (i1, m) := fun h => hbm (congrArg Prod.snd h)
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    have hne : (i, b) ≠ (i1, m) := fun heq => h (congrArg Prod.fst heq).symm
    simp [MvPolynomial.pderiv_X_of_ne hne]

lemma pderiv_fac_cross {s d : ℕ} (a : Fin s → Sphere d) (i1 i j : Fin s) (hij : i ≠ j) (m : Fin d) :
    MvPolynomial.pderiv (i1, m) (facPoly a (.cross i j hij)) =
      (if i1 = i then MvPolynomial.X (j, m) else 0) +
      (if i1 = j then MvPolynomial.X (i, m) else 0) := by
  simp only [facPoly, map_sum, MvPolynomial.pderiv_mul, Finset.sum_add_distrib]
  have hpart : ∀ u v : Fin s,
      ∑ b : Fin d, MvPolynomial.X (u, b) * MvPolynomial.pderiv (i1, m) (MvPolynomial.X (v, b) :
          MvPolynomial (Fin s × Fin d) ℝ) =
        if i1 = v then MvPolynomial.X (u, m) else 0 := by
    intro u v
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        have hne : (i1, b) ≠ (i1, m) := fun h => hbm (congrArg Prod.snd h)
        simp [MvPolynomial.pderiv_X_of_ne hne]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : (v, b) ≠ (i1, m) := fun heq => h (congrArg Prod.fst heq).symm
      simp [MvPolynomial.pderiv_X_of_ne hne]
  have h1 := hpart j i
  have h2 := hpart i j
  calc ∑ b : Fin d, MvPolynomial.pderiv (i1, m) (MvPolynomial.X (i, b)) * MvPolynomial.X (j, b) +
        ∑ b : Fin d, MvPolynomial.X (i, b) * MvPolynomial.pderiv (i1, m) (MvPolynomial.X (j, b))
      = ∑ b : Fin d, MvPolynomial.X (j, b) * MvPolynomial.pderiv (i1, m) (MvPolynomial.X (i, b)) +
        ∑ b : Fin d, MvPolynomial.X (i, b) * MvPolynomial.pderiv (i1, m) (MvPolynomial.X (j, b)) := by
          congr 1; refine Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    _ = _ := by rw [h1, h2]

lemma inner_le_one_sphere {d : ℕ} (x y : Sphere d) :
    |⟪(x : Space d), (y : Space d)⟫| ≤ 1 := by
  have hx : ‖(x : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have h := abs_real_inner_le_norm (x : Space d) (y : Space d)
  rwa [hx, hy, mul_one] at h

lemma sum_C_mul_C_inner {s d : ℕ} (a : Fin s → Sphere d) (u v : Fin s) :
    (∑ m : Fin d, MvPolynomial.C ((a u).val.ofLp m) * MvPolynomial.C ((a v).val.ofLp m) :
      MvPolynomial (Fin s × Fin d) ℝ) = MvPolynomial.C ⟪(a u : Space d), (a v : Space d)⟫ := by
  simp only [← map_mul, ← map_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 1; refine Finset.sum_congr rfl (fun m _ => mul_comm _ _)

lemma sum_X_mul_X_fac {s d : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1) (a : Fin s → Sphere d) (k l : Fin s) :
    ∃ (o : Option (Fac s)),
      (∑ m : Fin d, MvPolynomial.X (k, m) * MvPolynomial.X (l, m) :
        MvPolynomial (Fin s × Fin d) ℝ) = o.elim 1 (facPoly a) ∧
      o.elim 1 (facWt d δ) ≤ (d : ℝ) := by
  by_cases hkl : k = l
  · subst hkl
    refine ⟨some (.quad k), by simp [facPoly, sq], ?_⟩
    simp only [Option.elim_some, facWt]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    nlinarith
  · exact ⟨some (.cross k l hkl), rfl, by simp [facWt]⟩

lemma crossPair_single_fac {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ)
    (a : Fin s → Sphere d) {i1 i2 : Fin s} (h12 : i1 ≠ i2) (f : Fac s) :
    ∃ (c : ℝ), crossPair i1 i2 (facPoly a f) = MvPolynomial.C c ∧ |c| ≤ facWt d δ f := by
  cases f with
  | same i =>
    refine ⟨0, ?_, by simpa using le_of_lt (facWt_pos hd hδ (.same i))⟩
    unfold crossPair; rw [map_zero]; simp only [pderiv_fac_same]
    refine Finset.sum_eq_zero (fun m _ => by split_ifs <;> simp)
  | anyL i u =>
    refine ⟨0, ?_, by simpa using le_of_lt (facWt_pos hd hδ (.anyL i u))⟩
    unfold crossPair; rw [map_zero]; simp only [pderiv_fac_anyL]
    refine Finset.sum_eq_zero (fun m _ => by split_ifs <;> simp)
  | quad i =>
    refine ⟨0, ?_, by simpa using le_of_lt (facWt_pos hd hδ (.quad i))⟩
    unfold crossPair; rw [map_zero]; simp only [pderiv_fac_quad]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    split_ifs with h
    · subst h
      have hne : (i2, m) ≠ (i1, m) := fun heq => h12 (congrArg Prod.fst heq).symm
      rw [show (2 : MvPolynomial (Fin s × Fin d) ℝ) = MvPolynomial.C (2 : ℝ) by
            exact (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin s × Fin d) ℝ) 2).symm,
          MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hne, mul_zero]
    · simp
  | cross i j hij =>
    unfold crossPair
    by_cases hmatch : (i2 = i ∧ i1 = j) ∨ (i2 = j ∧ i1 = i)
    · refine ⟨(d : ℝ), ?_, by simp [facWt]⟩
      have hterm : ∀ m : Fin d,
          MvPolynomial.pderiv (i1, m) (MvPolynomial.pderiv (i2, m) (facPoly a (.cross i j hij))) = 1 := by
        intro m
        rw [pderiv_fac_cross]
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hij, hij.symm]
        · simp [hij, hij.symm]
      simp_rw [hterm]; simp
    · refine ⟨0, ?_, by simp [facWt]⟩
      rw [map_zero]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [pderiv_fac_cross, map_add]
      have h1 : MvPolynomial.pderiv (i1, m)
          ((if i2 = i then MvPolynomial.X (j, m) else 0) : MvPolynomial (Fin s × Fin d) ℝ) = 0 := by
        split_ifs with h
        · have hne : (j, m) ≠ (i1, m) := fun heq => hmatch (Or.inl ⟨h, (congrArg Prod.fst heq).symm⟩)
          exact MvPolynomial.pderiv_X_of_ne hne
        · simp
      have h2 : MvPolynomial.pderiv (i1, m)
          ((if i2 = j then MvPolynomial.X (i, m) else 0) : MvPolynomial (Fin s × Fin d) ℝ) = 0 := by
        split_ifs with h
        · have hne : (i, m) ≠ (i1, m) := fun heq => hmatch (Or.inr ⟨h, (congrArg Prod.fst heq).symm⟩)
          exact MvPolynomial.pderiv_X_of_ne hne
        · simp
      rw [h1, h2, add_zero]

/-- Helper: contracting a constant vector `C (a u m)` on the left with `∂_{i2, m} g`. -/
lemma pair_contract_vec {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d) (i2 u : Fin s) (g : Fac s)
    (_hwt_same : ∀ (j : Fin s), j = i2 → |⟪(a u : Space d), (a j : Space d)⟫| ≤ 4 * (facWt d δ (.anyL u u) * facWt d δ (.same j)) ∨ True) :
    ∃ (T : List (ℝ × Option (Fac s))),
      (∑ m : Fin d, MvPolynomial.C ((a u).val.ofLp m) *
          MvPolynomial.pderiv (i2, m) (facPoly a g)) =
        (T.map (fun p => MvPolynomial.C p.1 * p.2.elim 1 (facPoly a))).sum ∧
      (T.map (fun p => |p.1| * p.2.elim 1 (facWt d δ))).sum ≤
        4 * ((Real.sqrt δ)⁻¹ * facWt d δ g) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_sq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ0)
  have hdδ1 : 1 ≤ (d : ℝ) * δ := by nlinarith
  have hpos_inv : 0 < (Real.sqrt δ)⁻¹ := by positivity
  cases g with
  | same j =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(⟪(a u : Space d), (a i2 : Space d)⟫, none)], ?_, ?_⟩
      · simp [pderiv_fac_same, sum_C_mul_C_inner]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_none, mul_one, facWt, inv_mul_cancel₀ (ne_of_gt hsqδ)]
        linarith [inner_le_one_sphere (a u) (a i2)]
    · exact ⟨[], by simp [pderiv_fac_same, hj], by have := facWt_pos hd hδ0 (.same j); positivity⟩
  | anyL j v =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(⟪(a u : Space d), (a v : Space d)⟫, none)], ?_, ?_⟩
      · simp [pderiv_fac_anyL, sum_C_mul_C_inner]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_none, mul_one, facWt]
        have h1 : (1 : ℝ) ≤ (Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹ := by
          rw [← mul_inv, hsqδ_sq]; exact (one_le_inv₀ hδ0).mpr hδ1
        linarith [inner_le_one_sphere (a u) (a v)]
    · exact ⟨[], by simp [pderiv_fac_anyL, hj], by have := facWt_pos hd hδ0 (.anyL j v); positivity⟩
  | quad j =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(2, some (.anyL i2 u))], ?_, ?_⟩
      · simp only [pderiv_fac_quad, ↓reduceIte]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, facPoly, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (Real.sqrt δ)⁻¹ ≤ (Real.sqrt δ)⁻¹ * ((d : ℝ) * δ) :=
          le_mul_of_one_le_right (le_of_lt hpos_inv) hdδ1
        linarith
    · exact ⟨[], by simp [pderiv_fac_quad, hj], by have := facWt_pos hd hδ0 (.quad j); positivity⟩
  | cross j k hjk =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(1, some (.anyL k u))], ?_, ?_⟩
      · simp only [pderiv_fac_cross, ↓reduceIte, hjk, add_zero]
        simp [facPoly]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, facWt, abs_one, one_mul]
        have h1 : (Real.sqrt δ)⁻¹ ≤ (Real.sqrt δ)⁻¹ * (d : ℝ) :=
          le_mul_of_one_le_right (le_of_lt hpos_inv) hd_ge1
        linarith
    · by_cases hk : i2 = k
      · subst hk
        refine ⟨[(1, some (.anyL j u))], ?_, ?_⟩
        · simp only [pderiv_fac_cross, ↓reduceIte, hj, zero_add]
          simp [facPoly]
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Option.elim_some, facWt, abs_one, one_mul]
          have h1 : (Real.sqrt δ)⁻¹ ≤ (Real.sqrt δ)⁻¹ * (d : ℝ) :=
            le_mul_of_one_le_right (le_of_lt hpos_inv) hd_ge1
          linarith
      · exact ⟨[], by simp [pderiv_fac_cross, hj, hk], by have := facWt_pos hd hδ0 (.cross j k hjk); positivity⟩

/-- Helper: contracting `X (k, m)` on the left with `∂_{i2, m} g`. -/
lemma pair_contract_X {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d) (i2 k : Fin s) (g : Fac s) :
    ∃ (T : List (ℝ × Option (Fac s))),
      (∑ m : Fin d, MvPolynomial.X (k, m) *
          MvPolynomial.pderiv (i2, m) (facPoly a g)) =
        (T.map (fun p => MvPolynomial.C p.1 * p.2.elim 1 (facPoly a))).sum ∧
      (T.map (fun p => |p.1| * p.2.elim 1 (facWt d δ))).sum ≤
        4 * ((d : ℝ) * facWt d δ g) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_sq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ0)
  have hdδ1 : 1 ≤ (d : ℝ) * δ := by nlinarith
  have hpos_inv : 0 < (Real.sqrt δ)⁻¹ := by positivity
  cases g with
  | same j =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(1, some (.anyL k i2))], ?_, ?_⟩
      · simp only [pderiv_fac_same, ↓reduceIte]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, map_one, one_mul, facPoly]
        refine Finset.sum_congr rfl (fun m _ => mul_comm _ _)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, facWt, abs_one, one_mul]
        have hle : (Real.sqrt δ)⁻¹ ≤ (d : ℝ) * Real.sqrt δ := by
          calc (Real.sqrt δ)⁻¹ = (Real.sqrt δ)⁻¹ * 1 := (mul_one _).symm
            _ ≤ (Real.sqrt δ)⁻¹ * ((d : ℝ) * δ) := mul_le_mul_of_nonneg_left hdδ1 (le_of_lt hpos_inv)
            _ = (Real.sqrt δ)⁻¹ * ((d : ℝ) * (Real.sqrt δ * Real.sqrt δ)) := by rw [hsqδ_sq]
            _ = (d : ℝ) * Real.sqrt δ := by field_simp
        linarith
    · exact ⟨[], by simp [pderiv_fac_same, hj], by have := facWt_pos hd hδ0 (.same j); positivity⟩
  | anyL j u =>
    by_cases hj : i2 = j
    · subst hj
      refine ⟨[(1, some (.anyL k u))], ?_, ?_⟩
      · simp only [pderiv_fac_anyL, ↓reduceIte]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, map_one, one_mul, facPoly]
        refine Finset.sum_congr rfl (fun m _ => mul_comm _ _)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Option.elim_some, facWt, abs_one, one_mul]
        have h1 : (Real.sqrt δ)⁻¹ ≤ (d : ℝ) * (Real.sqrt δ)⁻¹ :=
          le_mul_of_one_le_left (le_of_lt hpos_inv) hd_ge1
        linarith
    · exact ⟨[], by simp [pderiv_fac_anyL, hj], by have := facWt_pos hd hδ0 (.anyL j u); positivity⟩
  | quad j =>
    by_cases hj : i2 = j
    · subst hj
      obtain ⟨o, ho_eq, ho_wt⟩ := sum_X_mul_X_fac hδ1 a k i2
      refine ⟨[(2, o)], ?_, ?_⟩
      · simp only [pderiv_fac_quad, ↓reduceIte]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← ho_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (d : ℝ) ≤ (d : ℝ) * ((d : ℝ) * δ) := le_mul_of_one_le_right (le_of_lt hd_pos) hdδ1
        linarith
    · exact ⟨[], by simp [pderiv_fac_quad, hj], by have := facWt_pos hd hδ0 (.quad j); positivity⟩
  | cross j l hjl =>
    by_cases hj : i2 = j
    · subst hj
      obtain ⟨o, ho_eq, ho_wt⟩ := sum_X_mul_X_fac hδ1 a k l
      refine ⟨[(1, o)], ?_, ?_⟩
      · simp only [pderiv_fac_cross, ↓reduceIte, hjl, add_zero]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul]
        exact ho_eq
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          facWt, abs_one, one_mul]
        have h1 : (d : ℝ) ≤ (d : ℝ) * (d : ℝ) := le_mul_of_one_le_right (le_of_lt hd_pos) hd_ge1
        linarith
    · by_cases hl : i2 = l
      · subst hl
        obtain ⟨o, ho_eq, ho_wt⟩ := sum_X_mul_X_fac hδ1 a k j
        refine ⟨[(1, o)], ?_, ?_⟩
        · simp only [pderiv_fac_cross, ↓reduceIte, hj, zero_add]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul]
          exact ho_eq
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            facWt, abs_one, one_mul]
          have h1 : (d : ℝ) ≤ (d : ℝ) * (d : ℝ) := le_mul_of_one_le_right (le_of_lt hd_pos) hd_ge1
          linarith
      · exact ⟨[], by simp [pderiv_fac_cross, hj, hl], by simp [facWt]; positivity⟩

/-- Two-factor contraction `∑ m, ∂_{i1, m} f * ∂_{i2, m} g` for `i1 ≠ i2`. -/
lemma pair_contract_fac {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d)
    (ha : ∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ)
    {i1 i2 : Fin s} (h12 : i1 ≠ i2) (f g : Fac s) :
    ∃ (T : List (ℝ × Option (Fac s))),
      (∑ m : Fin d, MvPolynomial.pderiv (i1, m) (facPoly a f) *
          MvPolynomial.pderiv (i2, m) (facPoly a g)) =
        (T.map (fun p => MvPolynomial.C p.1 * p.2.elim 1 (facPoly a))).sum ∧
      (T.map (fun p => |p.1| * p.2.elim 1 (facWt d δ))).sum ≤
        4 * (facWt d δ f * facWt d δ g) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_sq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ0)
  have hdδ1 : 1 ≤ (d : ℝ) * δ := by nlinarith
  have hpos_inv : 0 < (Real.sqrt δ)⁻¹ := by positivity
  have hinv_le_ddelta : (Real.sqrt δ)⁻¹ ≤ Real.sqrt δ * ((d : ℝ) * δ) := by
    calc (Real.sqrt δ)⁻¹ = (Real.sqrt δ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt δ)⁻¹ * ((d : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_left hdδ (le_of_lt hpos_inv)
      _ = Real.sqrt δ * ((d : ℝ) * δ) := by
        rw [show δ ^ 2 = δ * (Real.sqrt δ * Real.sqrt δ) by rw [hsqδ_sq]; ring]; field_simp
  have hinv_le_d : (Real.sqrt δ)⁻¹ ≤ Real.sqrt δ * (d : ℝ) := by
    calc (Real.sqrt δ)⁻¹ = (Real.sqrt δ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt δ)⁻¹ * ((d : ℝ) * δ) := mul_le_mul_of_nonneg_left hdδ1 (le_of_lt hpos_inv)
      _ = (Real.sqrt δ)⁻¹ * ((d : ℝ) * (Real.sqrt δ * Real.sqrt δ)) := by rw [hsqδ_sq]
      _ = Real.sqrt δ * (d : ℝ) := by field_simp
  have hzero_ok : ∃ (T : List (ℝ × Option (Fac s))),
      (0 : MvPolynomial (Fin s × Fin d) ℝ) =
        (T.map (fun p => MvPolynomial.C p.1 * p.2.elim 1 (facPoly a))).sum ∧
      (T.map (fun p => |p.1| * p.2.elim 1 (facWt d δ))).sum ≤
        4 * (facWt d δ f * facWt d δ g) :=
    ⟨[], by simp, by have := facWt_pos hd hδ0 f; have := facWt_pos hd hδ0 g; positivity⟩
  cases f with
  | same i =>
    by_cases hi : i1 = i
    · subst hi
      cases g with
      | same j =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(⟪(a i1 : Space d), (a i2 : Space d)⟫, none)], ?_, ?_⟩
          · simp [pderiv_fac_same, sum_C_mul_C_inner]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_none, mul_one, facWt, hsqδ_sq]
            linarith [ha i1 i2 h12, hδ0]
        · simpa [pderiv_fac_same, hj] using hzero_ok
      | anyL j u =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(⟪(a i1 : Space d), (a u : Space d)⟫, none)], ?_, ?_⟩
          · simp [pderiv_fac_same, pderiv_fac_anyL, sum_C_mul_C_inner]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_none, mul_one, facWt, mul_inv_cancel₀ (ne_of_gt hsqδ)]
            linarith [inner_le_one_sphere (a i1) (a u)]
        · simpa [pderiv_fac_same, pderiv_fac_anyL, hj] using hzero_ok
      | quad j =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(2, some (.anyL i2 i1))], ?_, ?_⟩
          · simp only [pderiv_fac_same, pderiv_fac_quad, ↓reduceIte]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facPoly, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
        · simpa [pderiv_fac_same, pderiv_fac_quad, hj] using hzero_ok
      | cross j k hjk =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(1, some (.anyL k i1))], ?_, ?_⟩
          · simp only [pderiv_fac_same, pderiv_fac_cross, ↓reduceIte, hjk, add_zero]
            simp [facPoly]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facWt, abs_one, one_mul]; linarith
        · by_cases hk : i2 = k
          · subst hk
            refine ⟨[(1, some (.anyL j i1))], ?_, ?_⟩
            · simp only [pderiv_fac_same, pderiv_fac_cross, ↓reduceIte, hj, zero_add]
              simp [facPoly]
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Option.elim_some, facWt, abs_one, one_mul]; linarith
          · simpa [pderiv_fac_same, pderiv_fac_cross, hj, hk] using hzero_ok
    · simpa [pderiv_fac_same, hi] using hzero_ok
  | anyL i u =>
    by_cases hi : i1 = i
    · subst hi
      have hsub : ∀ m : Fin d, MvPolynomial.pderiv (i1, m) (facPoly a (.anyL i1 u)) =
          MvPolynomial.C ((a u).val.ofLp m) := fun m => by simp [pderiv_fac_anyL]
      simp_rw [hsub]
      exact pair_contract_vec hd hδ0 hδ1 hdδ a i2 u g (fun _ _ => Or.inr trivial)
    · simpa [pderiv_fac_anyL, hi] using hzero_ok
  | quad i =>
    by_cases hi : i1 = i
    · subst hi
      cases g with
      | same j =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(2, some (.anyL i1 i2))], ?_, ?_⟩
          · simp only [pderiv_fac_quad, pderiv_fac_same, ↓reduceIte]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facPoly, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
        · simpa [pderiv_fac_quad, pderiv_fac_same, hj] using hzero_ok
      | anyL j u =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(2, some (.anyL i1 u))], ?_, ?_⟩
          · simp only [pderiv_fac_quad, pderiv_fac_anyL, ↓reduceIte]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facPoly, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (Real.sqrt δ)⁻¹ ≤ ((d : ℝ) * δ) * (Real.sqrt δ)⁻¹ :=
              le_mul_of_one_le_left (le_of_lt hpos_inv) hdδ1
            linarith
        · simpa [pderiv_fac_quad, pderiv_fac_anyL, hj] using hzero_ok
      | quad j =>
        by_cases hj : i2 = j
        · subst hj
          refine ⟨[(4, some (.cross i1 i2 h12))], ?_, ?_⟩
          · simp only [pderiv_fac_quad, ↓reduceIte]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facPoly, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by rw [map_ofNat]; ring)
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Option.elim_some, facWt, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have h1 : (d : ℝ) ≤ ((d : ℝ) * δ) * ((d : ℝ) * δ) := by
              calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
                _ ≤ (d : ℝ) * ((d : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_left hdδ (le_of_lt hd_pos)
                _ = ((d : ℝ) * δ) * ((d : ℝ) * δ) := by ring
            linarith
        · simpa [pderiv_fac_quad, hj] using hzero_ok
      | cross j k hjk =>
        by_cases hj : i2 = j
        · subst hj
          obtain ⟨o, ho_eq, ho_wt⟩ := sum_X_mul_X_fac hδ1 a i1 k
          refine ⟨[(2, o)], ?_, ?_⟩
          · simp only [pderiv_fac_quad, pderiv_fac_cross, ↓reduceIte, hjk, hjk.symm, add_zero,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← ho_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by simp only [map_ofNat]; ring)
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (d : ℝ) ≤ ((d : ℝ) * δ) * (d : ℝ) := le_mul_of_one_le_left (le_of_lt hd_pos) hdδ1
            linarith
        · by_cases hk : i2 = k
          · subst hk
            obtain ⟨o, ho_eq, ho_wt⟩ := sum_X_mul_X_fac hδ1 a i1 j
            refine ⟨[(2, o)], ?_, ?_⟩
            · simp only [pderiv_fac_quad, pderiv_fac_cross, ↓reduceIte, hj, zero_add,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← ho_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun m _ => by simp only [map_ofNat]; ring)
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                facWt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h1 : (d : ℝ) ≤ ((d : ℝ) * δ) * (d : ℝ) := le_mul_of_one_le_left (le_of_lt hd_pos) hdδ1
              linarith
          · simpa [pderiv_fac_quad, pderiv_fac_cross, hj, hk] using hzero_ok
    · simpa [pderiv_fac_quad, hi] using hzero_ok
  | cross i j hij =>
    by_cases hi : i1 = i
    · subst hi
      have hsub : ∀ m : Fin d, MvPolynomial.pderiv (i1, m) (facPoly a (.cross i1 j hij)) =
          MvPolynomial.X (j, m) := fun m => by simp [pderiv_fac_cross, hij, hij.symm]
      simp_rw [hsub]
      exact pair_contract_X hd hδ0 hδ1 hdδ a i2 j g
    · by_cases hj : i1 = j
      · subst hj
        have hsub : ∀ m : Fin d, MvPolynomial.pderiv (i1, m) (facPoly a (.cross i i1 hij)) =
            MvPolynomial.X (i, m) := fun m => by simp [pderiv_fac_cross, hi]
        simp_rw [hsub]
        exact pair_contract_X hd hδ0 hδ1 hdδ a i2 i g
      · simpa [pderiv_fac_cross, hi, hj] using hzero_ok

/-- Single application of `crossPair i1 i2` (`i1 ≠ i2`) on `listPoly a L` preserves weight up to `4 * (L.length + 1)^2`. -/
lemma crossPair_listPoly {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d)
    (ha : ∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ)
    {i1 i2 : Fin s} (h12 : i1 ≠ i2) (L : List (Fac s)) :
    ∃ (T : List (ℝ × List (Fac s))),
      crossPair i1 i2 (listPoly a L) =
        (T.map (fun p => MvPolynomial.C p.1 * listPoly a p.2)).sum ∧
      (∀ p ∈ T, p.2.length ≤ L.length) ∧
      (T.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
        4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L := by
  induction L with
  | nil =>
    refine ⟨[], ?_, by simp, by simp [listWt]⟩
    simp [crossPair, listPoly]
  | cons f L ih =>
    have hmul : listPoly a (f :: L) = facPoly a f * listPoly a L := by simp [listPoly]
    have hsplit : crossPair i1 i2 (facPoly a f * listPoly a L) =
        crossPair i1 i2 (facPoly a f) * listPoly a L +
        facPoly a f * crossPair i1 i2 (listPoly a L) +
        (∑ m : Fin d, MvPolynomial.pderiv (i1, m) (facPoly a f) * MvPolynomial.pderiv (i2, m) (listPoly a L)) +
        (∑ m : Fin d, MvPolynomial.pderiv (i2, m) (facPoly a f) * MvPolynomial.pderiv (i1, m) (listPoly a L)) := by
      unfold crossPair
      have hterm : ∀ m : Fin d,
          MvPolynomial.pderiv (i1, m) (MvPolynomial.pderiv (i2, m) (facPoly a f * listPoly a L)) =
            MvPolynomial.pderiv (i1, m) (MvPolynomial.pderiv (i2, m) (facPoly a f)) * listPoly a L +
            facPoly a f * MvPolynomial.pderiv (i1, m) (MvPolynomial.pderiv (i2, m) (listPoly a L)) +
            MvPolynomial.pderiv (i1, m) (facPoly a f) * MvPolynomial.pderiv (i2, m) (listPoly a L) +
            MvPolynomial.pderiv (i2, m) (facPoly a f) * MvPolynomial.pderiv (i1, m) (listPoly a L) := by
        intro m; simp only [MvPolynomial.pderiv_mul, map_add]; ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have hcross_list : ∀ {u1 u2 : Fin s}, u1 ≠ u2 → ∀ (M : List (Fac s)),
        ∃ (U : List (ℝ × List (Fac s))),
          (∑ m : Fin d, MvPolynomial.pderiv (u1, m) (facPoly a f) *
              MvPolynomial.pderiv (u2, m) (listPoly a M)) =
            (U.map (fun p => MvPolynomial.C p.1 * listPoly a p.2)).sum ∧
          (∀ p ∈ U, p.2.length ≤ M.length + 1) ∧
          (U.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
            4 * (M.length : ℝ) * (facWt d δ f * listWt d δ M) := by
      intro u1 u2 hu M
      induction M with
      | nil =>
        exact ⟨[], by simp [listPoly], by simp, by simp [listWt]⟩
      | cons g M ihM =>
        have hstep : (∑ m : Fin d, MvPolynomial.pderiv (u1, m) (facPoly a f) *
            MvPolynomial.pderiv (u2, m) (listPoly a (g :: M))) =
            (∑ m : Fin d, MvPolynomial.pderiv (u1, m) (facPoly a f) * MvPolynomial.pderiv (u2, m) (facPoly a g)) *
              listPoly a M +
            facPoly a g * (∑ m : Fin d, MvPolynomial.pderiv (u1, m) (facPoly a f) *
              MvPolynomial.pderiv (u2, m) (listPoly a M)) := by
          simp only [listPoly, List.map_cons, List.prod_cons, MvPolynomial.pderiv_mul,
            mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl (fun m _ => by ring)
        obtain ⟨Tfg, hTfg_eq, hTfg_wt⟩ := pair_contract_fac hd hδ0 hδ1 hdδ a ha hu f g
        obtain ⟨UM, hUM_eq, hUM_len, hUM_wt⟩ := ihM
        let U1 : List (ℝ × List (Fac s)) :=
          Tfg.map (fun p => (p.1, p.2.elim M (fun h => h :: M)))
        let U2 : List (ℝ × List (Fac s)) :=
          UM.map (fun p => (p.1, g :: p.2))
        refine ⟨U1 ++ U2, ?_, ?_, ?_⟩
        · rw [hstep, hTfg_eq, hUM_eq, List.map_append, List.sum_append]
          congr 1
          · rw [list_sum_mul]
            simp only [U1, List.map_map, Function.comp_def]
            congr 1; refine List.map_congr_left (fun p _ => ?_)
            cases p.2 with
            | none => simp [mul_assoc]
            | some h => simp [listPoly, mul_assoc]
          · rw [list_mul_sum]
            simp only [U2, List.map_map, Function.comp_def]
            congr 1; refine List.map_congr_left (fun p _ => ?_)
            simp [listPoly]; ring
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with h1 | h2
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1
            cases q.2 <;> simp <;> omega
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            have := hUM_len q hq; simp; omega
        · rw [List.map_append, List.sum_append]
          have h1 : (U1.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
              4 * (facWt d δ f * facWt d δ g) * listWt d δ M := by
            have heq : (U1.map (fun p => |p.1| * listWt d δ p.2)).sum =
                (Tfg.map (fun p => |p.1| * p.2.elim 1 (facWt d δ))).sum * listWt d δ M := by
              rw [list_sum_mul]
              simp only [U1, List.map_map, Function.comp_def]
              congr 1; refine List.map_congr_left (fun p _ => ?_)
              cases p.2 <;> simp [listWt, mul_assoc]
            rw [heq]
            exact mul_le_mul_of_nonneg_right hTfg_wt (le_of_lt (listWt_pos hd hδ0 M))
          have h2 : (U2.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
              4 * (M.length : ℝ) * (facWt d δ f * (facWt d δ g * listWt d δ M)) := by
            have heq : (U2.map (fun p => |p.1| * listWt d δ p.2)).sum =
                facWt d δ g * (UM.map (fun p => |p.1| * listWt d δ p.2)).sum := by
              rw [list_mul_sum]
              simp only [U2, List.map_map, Function.comp_def]
              congr 1; refine List.map_congr_left (fun p _ => ?_)
              simp [listWt]; ring
            rw [heq]
            have := mul_le_mul_of_nonneg_left hUM_wt (le_of_lt (facWt_pos hd hδ0 g))
            linarith
          have hwt_cons : listWt d δ (g :: M) = facWt d δ g * listWt d δ M := by simp [listWt]
          rw [hwt_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    obtain ⟨c0, hc0_eq, hc0_wt⟩ := crossPair_single_fac hd hδ0 a h12 f
    obtain ⟨TL, hTL_eq, hTL_len, hTL_wt⟩ := ih
    obtain ⟨U12, hU12_eq, hU12_len, hU12_wt⟩ := hcross_list h12 L
    obtain ⟨U21, hU21_eq, hU21_len, hU21_wt⟩ := hcross_list h12.symm L
    let T1 : List (ℝ × List (Fac s)) := [(c0, L)]
    let T2 : List (ℝ × List (Fac s)) := TL.map (fun p => (p.1, f :: p.2))
    refine ⟨T1 ++ T2 ++ U12 ++ U21, ?_, ?_, ?_⟩
    · rw [hmul, hsplit, hc0_eq, hTL_eq, hU12_eq, hU21_eq]
      simp only [List.map_append, List.sum_append, T1, T2, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
      congr 1; congr 1; congr 1
      rw [list_mul_sum]
      congr 1; refine List.map_congr_left (fun p _ => ?_)
      simp [listPoly]; ring
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ((h1 | h2) | h3) | h4
      · simp only [T1, List.mem_singleton] at h1; rw [h1]; simp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
        have := hTL_len q hq; simp; omega
      · exact hU12_len p h3
      · exact hU21_len p h4
    · simp only [List.map_append, List.sum_append, T1, T2, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
      have hT2_eq : (TL.map (fun p => |p.1| * listWt d δ (f :: p.2))).sum =
          facWt d δ f * (TL.map (fun p => |p.1| * listWt d δ p.2)).sum := by
        rw [list_mul_sum]; congr 1; refine List.map_congr_left (fun p _ => by simp [listWt]; ring)
      rw [hT2_eq]
      have hwL := listWt_pos hd hδ0 L
      have hwf := facWt_pos hd hδ0 f
      have h1 : |c0| * listWt d δ L ≤ facWt d δ f * listWt d δ L :=
        mul_le_mul_of_nonneg_right hc0_wt (le_of_lt hwL)
      have h2 : facWt d δ f * (TL.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
          4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * (facWt d δ f * listWt d δ L) := by
        have := mul_le_mul_of_nonneg_left hTL_wt (le_of_lt hwf)
        linarith
      have hwt_cons : listWt d δ (f :: L) = facWt d δ f * listWt d δ L := by simp [listWt]
      rw [hwt_cons, List.length_cons]
      have hpoly_ineq : (1 : ℝ) + 4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 +
          4 * (L.length : ℝ) + 4 * (L.length : ℝ) ≤
          4 * ((L.length + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hprod_pos : 0 < facWt d δ f * listWt d δ L := mul_pos hwf hwL
      nlinarith

/-- Full `crossOp` on `listPoly a L` preserves weight up to `4 * s^2 * (L.length + 1)^2`. -/
lemma crossOp_listPoly {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d)
    (ha : ∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ)
    (L : List (Fac s)) :
    ∃ (T : List (ℝ × List (Fac s))),
      crossOp (listPoly a L) =
        (T.map (fun p => MvPolynomial.C p.1 * listPoly a p.2)).sum ∧
      (∀ p ∈ T, p.2.length ≤ L.length) ∧
      (T.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
        4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L := by
  classical
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hcross_eq : crossOp (listPoly a L) = ∑ p ∈ pairs, crossPair p.1 p.2 (listPoly a L) := by
    unfold crossOp
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext heq.1 (heq_of_eq heq.2)
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intro p _; rfl
  have hper : ∀ p : Fin s × Fin s, ∃ (T : List (ℝ × List (Fac s))),
      (p.1 ≠ p.2 →
        crossPair p.1 p.2 (listPoly a L) =
          (T.map (fun q => MvPolynomial.C q.1 * listPoly a q.2)).sum ∧
        (∀ q ∈ T, q.2.length ≤ L.length) ∧
        (T.map (fun q => |q.1| * listWt d δ q.2)).sum ≤
          4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L) := by
    intro p
    by_cases hne : p.1 ≠ p.2
    · obtain ⟨T, h1, h2, h3⟩ := crossPair_listPoly hd hδ0 hδ1 hdδ a ha hne L
      exact ⟨T, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => (hne h).elim⟩
  choose fT hfT using hper
  let T : List (ℝ × List (Fac s)) := pairs.toList.flatMap fT
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hcross_eq, finset_sum_eq_toList_map_sum]
    simp only [T, List.map_flatMap]
    rw [list_sum_flatMap]
    congr 1; refine List.map_congr_left (fun p hp => ?_)
    have hmem : p ∈ pairs := Finset.mem_toList.mp hp
    exact (hfT p ((Finset.mem_filter.mp hmem).2)).1
  · intro q hq
    rw [List.mem_flatMap] at hq
    obtain ⟨p, hp, hqp⟩ := hq
    have hmem : p ∈ pairs := Finset.mem_toList.mp hp
    exact (hfT p ((Finset.mem_filter.mp hmem).2)).2.1 q hqp
  · simp only [T, List.map_flatMap]
    rw [list_sum_flatMap]
    have hcard : (pairs.toList.length : ℝ) ≤ (s : ℝ) ^ 2 := by
      rw [Finset.length_toList]
      have h1 : pairs.card ≤ (Finset.univ : Finset (Fin s × Fin s)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.univ : Finset (Fin s × Fin s)).card = s * s := by
        simp [Fintype.card_prod]
      have h3 : (pairs.card : ℝ) ≤ ((s * s : ℕ) : ℝ) := by exact_mod_cast (h1.trans_eq h2)
      simpa [sq] using h3
    have hsum_le : (pairs.toList.map (fun p => ((fT p).map (fun q => |q.1| * listWt d δ q.2)).sum)).sum ≤
        (pairs.toList.length : ℝ) * (4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L) := by
      have hle_each : ∀ p ∈ pairs.toList,
          ((fT p).map (fun q => |q.1| * listWt d δ q.2)).sum ≤
            4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L := by
        intro p hp
        have hmem : p ∈ pairs := Finset.mem_toList.mp hp
        exact (hfT p ((Finset.mem_filter.mp hmem).2)).2.2
      have h1 := List.sum_le_card_nsmul _ (4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L) (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hle_each p hp)
      simpa [nsmul_eq_mul] using h1
    have hpos : 0 ≤ 4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L := by
      have := listWt_pos hd hδ0 L; positivity
    calc (pairs.toList.map (fun p => ((fT p).map (fun q => |q.1| * listWt d δ q.2)).sum)).sum
        ≤ (pairs.toList.length : ℝ) * (4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L) := hsum_le
      _ ≤ (s : ℝ) ^ 2 * (4 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L) :=
        mul_le_mul_of_nonneg_right hcard hpos
      _ = 4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * listWt d δ L := by ring

lemma crossOp_add {s d : ℕ} (F G : MvPolynomial (Fin s × Fin d) ℝ) :
    crossOp (F + G) = crossOp F + crossOp G := by
  simp only [crossOp, crossPair, map_add, Finset.sum_add_distrib]

lemma crossOp_C_mul {s d : ℕ} (c : ℝ) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    crossOp (MvPolynomial.C c * F) = MvPolynomial.C c * crossOp F := by
  simp only [crossOp, crossPair, MvPolynomial.pderiv_C_mul, Finset.mul_sum]

lemma crossOp_list_sum {s d : ℕ} (L : List (MvPolynomial (Fin s × Fin d) ℝ)) :
    crossOp L.sum = (L.map crossOp).sum := by
  induction L with
  | nil => simp [crossOp, crossPair]
  | cons x L ih => simp [crossOp_add, ih]

/-- Iterated `crossOp^[m]` preserves weight up to `(4 * s^2 * (L.length + 1)^2)^m`. -/
lemma crossOp_iter_listPoly {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d)
    (ha : ∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ)
    (m : ℕ) (L : List (Fac s)) :
    ∃ (T : List (ℝ × List (Fac s))),
      crossOp^[m] (listPoly a L) =
        (T.map (fun p => MvPolynomial.C p.1 * listPoly a p.2)).sum ∧
      (∀ p ∈ T, p.2.length ≤ L.length) ∧
      (T.map (fun p => |p.1| * listWt d δ p.2)).sum ≤
        (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) ^ m * listWt d δ L := by
  induction m with
  | zero =>
    refine ⟨[(1, L)], by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Tm, hTm_eq, hTm_len, hTm_wt⟩ := ih
    rw [Function.iterate_succ_apply', hTm_eq, crossOp_list_sum]
    have hstep : ∀ p : ℝ × List (Fac s), ∃ (U : List (ℝ × List (Fac s))),
        crossOp (MvPolynomial.C p.1 * listPoly a p.2) =
          (U.map (fun q => MvPolynomial.C q.1 * listPoly a q.2)).sum ∧
        (∀ q ∈ U, q.2.length ≤ p.2.length) ∧
        (U.map (fun q => |q.1| * listWt d δ q.2)).sum ≤
          4 * (s : ℝ) ^ 2 * ((p.2.length + 1 : ℕ) : ℝ) ^ 2 * (|p.1| * listWt d δ p.2) := by
      intro p
      obtain ⟨U0, h1, h2, h3⟩ := crossOp_listPoly hd hδ0 hδ1 hdδ a ha p.2
      refine ⟨U0.map (fun q => (p.1 * q.1, q.2)), ?_, ?_, ?_⟩
      · rw [crossOp_C_mul, h1, list_mul_sum]
        simp only [List.map_map, Function.comp_def]
        congr 1; refine List.map_congr_left (fun q _ => by simp [map_mul, mul_assoc])
      · intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        exact h2 r hr
      · simp only [List.map_map, Function.comp_def, abs_mul]
        have heq : (U0.map (fun q => |p.1| * |q.1| * listWt d δ q.2)).sum =
            |p.1| * (U0.map (fun q => |q.1| * listWt d δ q.2)).sum := by
          rw [list_mul_sum]; congr 1; refine List.map_congr_left (fun q _ => by ring)
        rw [heq]
        have := mul_le_mul_of_nonneg_left h3 (abs_nonneg p.1)
        linarith
    choose fU hfU using hstep
    refine ⟨Tm.flatMap fU, ?_, ?_, ?_⟩
    · simp only [List.map_flatMap, List.map_map, Function.comp_def]
      rw [list_sum_flatMap]
      congr 1; refine List.map_congr_left (fun p _ => (hfU p).1)
    · intro q hq
      rw [List.mem_flatMap] at hq
      obtain ⟨p, hp, hqp⟩ := hq
      exact le_trans ((hfU p).2.1 q hqp) (hTm_len p hp)
    · simp only [List.map_flatMap]
      rw [list_sum_flatMap]
      have hterm_le : ∀ p ∈ Tm,
          ((fU p).map (fun q => |q.1| * listWt d δ q.2)).sum ≤
            (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) * (|p.1| * listWt d δ p.2) := by
        intro p hp
        have hlen : ((p.2.length + 1 : ℕ) : ℝ) ^ 2 ≤ ((L.length + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : p.2.length + 1 ≤ L.length + 1 := Nat.add_le_add_right (hTm_len p hp) 1
          have h2 : ((p.2.length + 1 : ℕ) : ℝ) ≤ ((L.length + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          nlinarith
        have hpos : 0 ≤ |p.1| * listWt d δ p.2 := mul_nonneg (abs_nonneg _) (le_of_lt (listWt_pos hd hδ0 p.2))
        calc ((fU p).map (fun q => |q.1| * listWt d δ q.2)).sum
            ≤ 4 * (s : ℝ) ^ 2 * ((p.2.length + 1 : ℕ) : ℝ) ^ 2 * (|p.1| * listWt d δ p.2) := (hfU p).2.2
          _ ≤ 4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2 * (|p.1| * listWt d δ p.2) := by
            refine mul_le_mul_of_nonneg_right ?_ hpos
            exact mul_le_mul_of_nonneg_left hlen (by positivity)
      have hsum_le : (Tm.map (fun p => ((fU p).map (fun q => |q.1| * listWt d δ q.2)).sum)).sum ≤
          (Tm.map (fun p => (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) *
            (|p.1| * listWt d δ p.2))).sum := by
        clear hTm_eq hTm_wt
        induction Tm with
        | nil => simp
        | cons p rest ihR =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hterm_le p (List.mem_cons_self ..))
            (ihR (fun q hq => hTm_len q (List.mem_cons_of_mem p hq))
              (fun q hq => hterm_le q (List.mem_cons_of_mem p hq)))
      have hfactor : (Tm.map (fun p => (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) *
            (|p.1| * listWt d δ p.2))).sum =
          (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) *
            (Tm.map (fun p => |p.1| * listWt d δ p.2)).sum := by
        rw [list_mul_sum]
      rw [hfactor] at hsum_le
      calc (Tm.map (fun p => ((fU p).map (fun q => |q.1| * listWt d δ q.2)).sum)).sum
          ≤ (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) *
              ((4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) ^ m * listWt d δ L) :=
            le_trans hsum_le (mul_le_mul_of_nonneg_left hTm_wt (by positivity))
        _ = (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) ^ (m + 1) * listWt d δ L := by
            rw [pow_succ']; ring

lemma coeff_zero_listPoly {s d : ℕ} (a : Fin s → Sphere d) (L : List (Fac s)) :
    MvPolynomial.coeff 0 (listPoly a L) = if L = [] then 1 else 0 := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  cases L with
  | nil => simp [listPoly]
  | cons f L =>
    simp only [listPoly, List.map_cons, List.prod_cons, map_mul, List.cons_ne_nil, ↓reduceIte]
    have hf0 : MvPolynomial.eval 0 (facPoly a f) = 0 := by
      cases f <;> simp [facPoly]
    rw [hf0, zero_mul]

lemma coeff_zero_list_C_mul_listPoly {s d : ℕ} (a : Fin s → Sphere d) (T : List (ℝ × List (Fac s))) :
    MvPolynomial.coeff 0 ((T.map (fun p => MvPolynomial.C p.1 * listPoly a p.2)).sum) =
      (T.map (fun p => if p.2 = [] then p.1 else 0)).sum := by
  induction T with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, ih,
      MvPolynomial.coeff_C_mul, coeff_zero_listPoly]
    split_ifs <;> simp

lemma abs_sum_empty_le_listWt {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ)
    (T : List (ℝ × List (Fac s))) :
    |(T.map (fun p => if p.2 = [] then p.1 else 0)).sum| ≤
      (T.map (fun p => |p.1| * listWt d δ p.2)).sum := by
  induction T with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    split_ifs with h
    · rw [h]; simp [listWt]
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (le_of_lt (listWt_pos hd hδ0 p.2))

/-- Bound on the constant term `coeff 0 (diagMap (crossOp^[m] (listPoly a L)))`. -/
lemma abs_coeff_zero_crossOp_iter {s d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdδ : 1 ≤ (d : ℝ) * δ ^ 2)
    (a : Fin s → Sphere d)
    (ha : ∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ)
    (m : ℕ) (L : List (Fac s)) :
    |MvPolynomial.coeff 0 (diagMap (crossOp^[m] (listPoly a L)))| ≤
      (4 * (s : ℝ) ^ 2 * ((L.length + 1 : ℕ) : ℝ) ^ 2) ^ m * listWt d δ L := by
  obtain ⟨T, hT_eq, _, hT_wt⟩ := crossOp_iter_listPoly hd hδ0 hδ1 hdδ a ha m L
  have hdiag0 : MvPolynomial.coeff 0 (diagMap (crossOp^[m] (listPoly a L))) =
      MvPolynomial.coeff 0 (crossOp^[m] (listPoly a L)) := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero,
        ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    rw [show diagMap (crossOp^[m] (listPoly a L)) = MvPolynomial.aeval _ _ from rfl, eval_aeval_eq]
    refine congrArg (fun f => MvPolynomial.eval f _) ?_
    ext p; simp
  rw [hdiag0, hT_eq, coeff_zero_list_C_mul_listPoly]
  exact le_trans (abs_sum_empty_le_listWt hd hδ0 T) hT_wt

/-! ## Part 3: Gaussian Moments, Laplacian Identity, and Radial-Angular Factorization -/

/-- Standard 1D Gaussian moments `E[g^n]`. -/
def gaussMom1 : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * gaussMom1 n

lemma gaussMom1_succ (n : ℕ) : gaussMom1 (n + 1) = (n : ℝ) * gaussMom1 (n - 1) := by
  cases n with
  | zero => simp [gaussMom1]
  | succ n => simp [gaussMom1]

lemma integrable_pow_mul_exp_neg_half_sq (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2 / 2)) := by
  have h1 : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : Integrable (fun x : ℝ => |x| ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    refine h1.norm.congr (.of_forall (fun x => ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |x ^ (n : ℝ)| = |x| ^ (n : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, abs_pow]
    rw [habs]
  refine h2.mono' ?_ (.of_forall (fun x => ?_))
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, Real.rpow_natCast]
    have heq : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [heq]

lemma integral_pow_mul_exp_neg_half_sq (n : ℕ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ n * Real.exp (-x ^ 2 / 2) = gaussMom1 n := by
  have hsqpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [pow_zero, one_mul, gaussMom1]
      have h0 : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
        have hg := integral_gaussian (1 / 2 : ℝ)
        have heq : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          ext x; ring_nf
        rw [heq, hg, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      rw [h0, inv_mul_cancel₀ (ne_of_gt hsqpos)]
    | 1 =>
      simp only [pow_one, gaussMom1]
      have hodd : ∫ x : ℝ, x * Real.exp (-x ^ 2 / 2) = 0 := by
        have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2))
            (x * Real.exp (-x ^ 2 / 2)) x := by
          intro x
          have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
            have hd := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
            have hval : -((2 : ℕ) * x ^ (2 - 1)) / (2 : ℝ) = -x := by
              simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
            rwa [hval] at hd
          have h3 := h2.exp.neg
          have hval : -(Real.exp (-x ^ 2 / 2) * -x) = x * Real.exp (-x ^ 2 / 2) := by ring
          rwa [hval] at h3
        have hint0 : Integrable (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) := by
          have := (integrable_pow_mul_exp_neg_half_sq 0).neg
          simpa using this
        exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
          (by simpa using integrable_pow_mul_exp_neg_half_sq 1) hint0
      rw [hodd, mul_zero]
    | m + 2 =>
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ (m + 1) * Real.exp (-t ^ 2 / 2))
          (((m + 1 : ℕ) : ℝ) * x ^ m * Real.exp (-x ^ 2 / 2) - x ^ (m + 2) * Real.exp (-x ^ 2 / 2)) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
          simpa using hasDerivAt_pow (m + 1) x
        have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          have hd := (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)
          have hval : -((2 : ℕ) * x ^ (2 - 1)) / (2 : ℝ) = -x := by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          rwa [hval] at hd
        have h3 := h1.mul h2.exp
        have hval : ((m + 1 : ℕ) : ℝ) * x ^ m * Real.exp (-x ^ 2 / 2) +
            x ^ (m + 1) * (Real.exp (-x ^ 2 / 2) * -x) =
            ((m + 1 : ℕ) : ℝ) * x ^ m * Real.exp (-x ^ 2 / 2) -
            x ^ (m + 2) * Real.exp (-x ^ 2 / 2) := by ring
        rwa [hval] at h3
      have hint1 : Integrable (fun x : ℝ => ((m + 1 : ℕ) : ℝ) * x ^ m * Real.exp (-x ^ 2 / 2)) := by
        have := (integrable_pow_mul_exp_neg_half_sq m).const_mul ((m + 1 : ℕ) : ℝ)
        simpa [mul_assoc] using this
      have hint2 : Integrable (fun x : ℝ => x ^ (m + 2) * Real.exp (-x ^ 2 / 2)) :=
        integrable_pow_mul_exp_neg_half_sq (m + 2)
      have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.sub hint2)
        (integrable_pow_mul_exp_neg_half_sq (m + 1))
      rw [integral_sub hint1 hint2] at h0
      have hstep : ∫ x : ℝ, x ^ (m + 2) * Real.exp (-x ^ 2 / 2) =
          ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ m * Real.exp (-x ^ 2 / 2) := by
        have hcm : ∫ x : ℝ, ((m + 1 : ℕ) : ℝ) * x ^ m * Real.exp (-x ^ 2 / 2) =
            ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ m * Real.exp (-x ^ 2 / 2) := by
          simp_rw [mul_assoc]; exact integral_const_mul _ _
        linarith
      rw [hstep, gaussMom1, ← ih m (by omega)]
      ring

/-- Normalized `d`-dimensional standard Gaussian integral on `Fin d → ℝ`. -/
def stdGaussInt (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
    ∫ x : Fin d → ℝ, f x * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)

lemma prod_exp_eq_exp_neg_norm_sq {d : ℕ} (x : Space d) :
    (∏ j : Fin d, Real.exp (-(x.ofLp j) ^ 2 / 2)) = Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, ← Finset.sum_neg_distrib]

lemma integrable_monomial_mul_gauss (d : ℕ) (e : Fin d →₀ ℕ) :
    Integrable (fun x : Fin d → ℝ => (e.prod fun j n => (x j) ^ n) *
      ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) := by
  have heq : (fun x : Fin d → ℝ => (e.prod fun j n => (x j) ^ n) *
        ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) =
      fun x : Fin d → ℝ => ∏ j : Fin d, ((x j) ^ (e j) * Real.exp (-(x j) ^ 2 / 2)) := by
    ext x
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        ← Finset.prod_mul_distrib]
  rw [heq]
  exact Integrable.fintype_prod (fun j => integrable_pow_mul_exp_neg_half_sq (e j))

lemma integrable_eval_mul_gauss (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x : Fin d → ℝ => MvPolynomial.eval x P *
      ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) := by
  have heq : (fun x : Fin d → ℝ => MvPolynomial.eval x P * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) =
      fun x : Fin d → ℝ => ∑ e ∈ P.support, MvPolynomial.coeff e P *
        ((e.prod fun j n => (x j) ^ n) * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) := by
    ext x
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_mul, mul_assoc]
  rw [heq]
  exact integrable_finset_sum _ (fun e _ => (integrable_monomial_mul_gauss d e).const_mul _)

lemma stdGaussInt_add (d : ℕ) (P Q : MvPolynomial (Fin d) ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (P + Q)) =
      stdGaussInt d (fun x => MvPolynomial.eval x P) +
      stdGaussInt d (fun x => MvPolynomial.eval x Q) := by
  simp only [stdGaussInt, map_add, add_mul]
  rw [integral_add (integrable_eval_mul_gauss d P) (integrable_eval_mul_gauss d Q), mul_add]

lemma stdGaussInt_C_mul (d : ℕ) (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (MvPolynomial.C c * P)) =
      c * stdGaussInt d (fun x => MvPolynomial.eval x P) := by
  simp only [stdGaussInt, map_mul, MvPolynomial.eval_C, mul_assoc, integral_const_mul]
  ring

lemma stdGaussInt_zero (d : ℕ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (0 : MvPolynomial (Fin d) ℝ)) = 0 := by
  simp [stdGaussInt]

lemma stdGaussInt_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (∑ i ∈ s, f i)) =
      ∑ i ∈ s, stdGaussInt d (fun x => MvPolynomial.eval x (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stdGaussInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stdGaussInt_add, ih, Finset.sum_insert ha]

lemma stdGaussInt_monomial (d : ℕ) (e : Fin d →₀ ℕ) (c : ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (MvPolynomial.monomial e c)) =
      c * ∏ j : Fin d, gaussMom1 (e j) := by
  unfold stdGaussInt
  have heq : (fun x : Fin d → ℝ => MvPolynomial.eval x (MvPolynomial.monomial e c) *
        ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2)) =
      fun x : Fin d → ℝ => c * ∏ j : Fin d, ((x j) ^ (e j) * Real.exp (-(x j) ^ 2 / 2)) := by
    ext x
    rw [MvPolynomial.eval_monomial, mul_assoc,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        ← Finset.prod_mul_distrib]
  rw [heq, integral_const_mul,
      integral_fintype_prod_volume_eq_prod (f := fun j (t : ℝ) => t ^ (e j) * Real.exp (-t ^ 2 / 2))]
  have hpow : (Real.sqrt (2 * Real.pi))⁻¹ ^ d = ∏ _ : Fin d, (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp
  rw [mul_left_comm, hpow, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl (fun j _ => integral_pow_mul_exp_neg_half_sq (e j))

lemma stdGaussInt_C (d : ℕ) (c : ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (MvPolynomial.C c)) = c := by
  rw [MvPolynomial.C_apply, stdGaussInt_monomial]
  simp [gaussMom1]

/-- 1-step Gaussian integration by parts: `E[x_j * Q(x)] = E[(∂_j Q)(x)]`. -/
lemma stdGaussInt_X_mul (d : ℕ) (j : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (MvPolynomial.X j * Q)) =
      stdGaussInt d (fun x => MvPolynomial.eval x (MvPolynomial.pderiv j Q)) := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [Finset.mul_sum, map_sum, stdGaussInt_sum, stdGaussInt_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hX : MvPolynomial.X j * MvPolynomial.monomial e (MvPolynomial.coeff e Q) =
      MvPolynomial.monomial (e + Finsupp.single j 1) (MvPolynomial.coeff e Q) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
  rw [hX, stdGaussInt_monomial, MvPolynomial.pderiv_monomial, stdGaussInt_monomial]
  have hprod_lhs : ∏ i : Fin d, gaussMom1 ((e + Finsupp.single j (1 : ℕ)) i) =
      gaussMom1 (e j + 1) * ∏ i ∈ Finset.univ.erase j, gaussMom1 (e i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    congr 1; refine Finset.prod_congr rfl (fun i hi => ?_)
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [Finsupp.single_apply, if_neg hne.symm, add_zero]
  have hprod_rhs : ∏ i : Fin d, gaussMom1 ((e - Finsupp.single j (1 : ℕ)) i) =
      gaussMom1 (e j - 1) * ∏ i ∈ Finset.univ.erase j, gaussMom1 (e i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1; refine Finset.prod_congr rfl (fun i hi => ?_)
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [Finsupp.single_apply, if_neg hne.symm, Nat.sub_zero]
  rw [hprod_lhs, hprod_rhs, gaussMom1_succ (e j)]
  ring

/-- Euler's homogeneous function theorem: `∑ j, X_j * ∂_j P = k * P`. -/
lemma euler_homogeneous {d k : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    ∑ j : Fin d, MvPolynomial.X j * MvPolynomial.pderiv j P = MvPolynomial.C (k : ℝ) * P := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  have hterm : ∀ j : Fin d,
      MvPolynomial.coeff m (MvPolynomial.X j * MvPolynomial.pderiv j P) =
        (m j : ℝ) * MvPolynomial.coeff m P := by
    intro j
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [MvPolynomial.coeff_pderiv]
      have h1 : m - Finsupp.single j (1 : ℕ) + Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
      have h2 : (((m - Finsupp.single j (1 : ℕ)) j : ℝ) + 1) = (m j : ℝ) := by
        have hge : 1 ≤ m j := by have := hle j; simpa using this
        have hnat : (m - Finsupp.single j (1 : ℕ)) j + 1 = m j := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        exact_mod_cast hnat
      rw [h1, h2, one_mul, mul_comm]
    · have hm0 : m j = 0 := by
        by_contra hne
        apply hle
        intro i
        by_cases hi : i = j
        · subst hi; simp; omega
        · rw [Finsupp.single_apply, if_neg (Ne.symm hi)]; exact Nat.zero_le _
      rw [hm0]; simp
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hm : MvPolynomial.coeff m P = 0
  · simp [hm]
  · have hdeg : ∑ j : Fin d, m j = k := by
      have h1 := hP.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hm)
      have h2 : ∑ j ∈ m.support, m j = ∑ j : Fin d, m j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
      omega
    have hcast : ∑ j : Fin d, (m j : ℝ) = (k : ℝ) := by exact_mod_cast hdeg
    rw [hcast]

lemma isHomogeneous_pderiv {d k : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) (j : Fin d) :
    (MvPolynomial.pderiv j P).IsHomogeneous (k - 1) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : MvPolynomial.coeff (m + Finsupp.single j 1) P ≠ 0 := left_ne_zero_of_mul hm
  have hdeg := hP hne
  have h1 : Finsupp.weight (1 : Fin d → ℕ) (m + Finsupp.single j (1 : ℕ)) =
      Finsupp.weight (1 : Fin d → ℕ) m + 1 := by
    simp [map_add, Finsupp.weight_apply]
  rw [h1] at hdeg
  omega

lemma isHomogeneous_laplacian {d k : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    (laplacian P).IsHomogeneous (k - 2) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
  have h := isHomogeneous_pderiv (isHomogeneous_pderiv hP j) j
  rwa [Nat.sub_sub] at h

lemma stdGaussInt_homog_step {d k : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) :
    (k : ℝ) * stdGaussInt d (fun x => MvPolynomial.eval x P) =
      stdGaussInt d (fun x => MvPolynomial.eval x (laplacian P)) := by
  rw [← stdGaussInt_C_mul, ← euler_homogeneous hP, stdGaussInt_sum]
  simp_rw [stdGaussInt_X_mul]
  rw [← stdGaussInt_sum]
  rfl

lemma stdGaussInt_homog_odd {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous (2 * m + 1)) :
    stdGaussInt d (fun x => MvPolynomial.eval x P) = 0 := by
  induction m generalizing P with
  | zero =>
    have hstep := stdGaussInt_homog_step hP
    have hlap : laplacian P = 0 := by
      ext e
      rw [MvPolynomial.coeff_zero]
      unfold laplacian
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      have h0 : MvPolynomial.coeff (e + Finsupp.single j 1 + Finsupp.single j 1) P = 0 := by
        apply hP.coeff_eq_zero
        have hdeg_add : Finsupp.degree (e + Finsupp.single j (1 : ℕ) + Finsupp.single j (1 : ℕ)) =
            Finsupp.degree e + 2 := by
          rw [map_add, map_add, Finsupp.degree_single]
        omega
      rw [h0, zero_mul, zero_mul]
    rw [hlap, stdGaussInt_zero] at hstep
    simpa using hstep
  | succ m ih =>
    have hstep := stdGaussInt_homog_step hP
    have hlap_hom : (laplacian P).IsHomogeneous (2 * m + 1) := by
      have h := isHomogeneous_laplacian hP
      have heq : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      rwa [heq] at h
    rw [ih hlap_hom] at hstep
    have hne : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hstep).resolve_left hne

lemma stdGaussInt_homog_even {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous (2 * m)) :
    stdGaussInt d (fun x => MvPolynomial.eval x P) =
      ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))⁻¹ * MvPolynomial.coeff 0 (laplacian^[m] P) := by
  induction m generalizing P with
  | zero =>
    have hC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
      ext e
      by_cases he : e = 0
      · subst he; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
        apply hP.coeff_eq_zero
        intro hdeg
        apply he
        ext j
        have hle : e j ≤ Finsupp.degree e := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    conv_lhs => rw [hC]
    rw [stdGaussInt_C]; simp
  | succ m ih =>
    have hstep := stdGaussInt_homog_step hP
    have hlap_hom : (laplacian P).IsHomogeneous (2 * m) := by
      have h := isHomogeneous_laplacian hP
      have heq : 2 * (m + 1) - 2 = 2 * m := by omega
      rwa [heq] at h
    have hih := ih hlap_hom
    rw [hih] at hstep
    have hpos : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
    have hne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
    have h1 : stdGaussInt d (fun x => MvPolynomial.eval x P) =
        (((2 * (m + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)))⁻¹ *
          MvPolynomial.coeff 0 (laplacian^[m] (laplacian P)) := by
      have := congrArg (fun x => ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * x) hstep
      simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
      rw [this, mul_inv]; ring
    rw [h1, ← Function.iterate_succ_apply laplacian m P]
    congr 2
    rw [pow_succ', Nat.factorial_succ]
    push_cast; ring

lemma laplacian_iter_normSqPoly_pow (d m : ℕ) :
    MvPolynomial.coeff 0 (laplacian^[m] ((normSqPoly d) ^ m)) =
      (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ∏ r ∈ Finset.range m, ((d + 2 * r : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, laplacian_normSqPoly_pow, Nat.add_sub_cancel]
    have hcomm : ∀ t (c : ℝ) (Q : MvPolynomial (Fin d) ℝ),
        laplacian^[t] (MvPolynomial.C c * Q) = MvPolynomial.C c * laplacian^[t] Q := by
      intro t c Q
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', iht, laplacian_C_mul, Function.iterate_succ_apply']
    rw [hcomm, MvPolynomial.coeff_C_mul, ih, Finset.prod_range_succ, pow_succ', Nat.factorial_succ]
    have hsub : 2 * (m + 1) + d - 2 = d + 2 * m := by omega
    rw [hsub]
    push_cast; ring

lemma stdGaussInt_normSqPoly_pow (d m : ℕ) :
    stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) =
      ∏ r ∈ Finset.range m, ((d + 2 * r : ℕ) : ℝ) := by
  have hhom : ((normSqPoly d) ^ m).IsHomogeneous (2 * m) := (isHomogeneous_normSqPoly d).pow m
  rw [stdGaussInt_homog_even hhom, laplacian_iter_normSqPoly_pow]
  have hne : (2 : ℝ) ^ m * (Nat.factorial m : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma stdGaussInt_normSqPoly_pow_ge {d : ℕ} (m : ℕ) :
    (d : ℝ) ^ m ≤ stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) := by
  rw [stdGaussInt_normSqPoly_pow]
  calc (d : ℝ) ^ m = ∏ _r ∈ Finset.range m, (d : ℝ) := by simp
    _ ≤ ∏ r ∈ Finset.range m, ((d + 2 * r : ℕ) : ℝ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun r _ => by exact_mod_cast Nat.le_add_right d (2 * r))

lemma stdGaussInt_normSqPoly_pow_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) ≤
      ((2 * m + 1 : ℕ) : ℝ) ^ m * (d : ℝ) ^ m := by
  rw [stdGaussInt_normSqPoly_pow]
  calc ∏ r ∈ Finset.range m, ((d + 2 * r : ℕ) : ℝ)
      ≤ ∏ _r ∈ Finset.range m, (((2 * m + 1 : ℕ) : ℝ) * (d : ℝ)) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun r hr => ?_)
        have hrm : r < m := Finset.mem_range.mp hr
        have h1 : d + 2 * r ≤ (2 * m + 1) * d := by nlinarith
        exact_mod_cast h1
    _ = ((2 * m + 1 : ℕ) : ℝ) ^ m * (d : ℝ) ^ m := by
      rw [Finset.prod_const, Finset.card_range, mul_pow]

/-- Radial-angular factorization for homogeneous polynomials on `Sphere d`. -/
lemma stdGaussInt_eq_sphere_mul_radial {d K : ℕ} (hd : 2 ≤ d)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.IsHomogeneous K) :
    stdGaussInt d (fun x => MvPolynomial.eval x P) =
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
        (volume : Measure (Space d)).toSphere.real Set.univ *
        ∫ r in Ioi (0 : ℝ), r ^ (K + d - 1) * Real.exp (-r ^ 2 / 2)) *
      ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(OMA.S_mo_431918.sphereProbability d) := by
  haveI : Nontrivial (Space d) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h
    have h0 := congrArg (fun v : Space d => v.ofLp ⟨0, by omega⟩) h
    simp at h0
  have hfin : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have htoSphere_ne : (volume : Measure (Space d)).toSphere Set.univ ≠ 0 := by
    intro h0
    have := Measure.toSphere_ne_zero (μ := (volume : Measure (Space d)))
    exact this (Measure.measure_univ_eq_zero.mp h0)
  have htoSphere_top : (volume : Measure (Space d)).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  have htoSphere_pos : 0 < (volume : Measure (Space d)).toSphere.real Set.univ :=
    ENNReal.toReal_pos htoSphere_ne htoSphere_top
  -- Convert `Fin d → ℝ` integral to `Space d` integral
  have hvol : ∫ x : Fin d → ℝ, MvPolynomial.eval x P * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2) =
      ∫ x : Space d, MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2) := by
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (g := fun x : Fin d → ℝ => MvPolynomial.eval x P * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2))
    rw [← h1]
    refine integral_congr_ae (.of_forall (fun x => ?_))
    change MvPolynomial.eval x.ofLp P * ∏ j : Fin d, Real.exp (-(x.ofLp j) ^ 2 / 2) =
      MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2)
    rw [prod_exp_eq_exp_neg_norm_sq]
  -- Apply `measurePreserving_homeomorphUnitSphereProd`
  have hpolar : ∫ x : Space d, MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2) =
      (∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(volume : Measure (Space d)).toSphere) *
      (∫ r in Ioi (0 : ℝ), r ^ (K + d - 1) * Real.exp (-r ^ 2 / 2)) := by
    have h1 : ∫ x : Space d, MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2) =
        ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)),
          MvPolynomial.eval x.1.ofLp P * Real.exp (-‖x.1‖ ^ 2 / 2) ∂((volume : Measure (Space d)).comap (↑)) := by
      have hae : ∀ᵐ x : Space d ∂(volume : Measure (Space d)), x ∈ ({(0 : Space d)}ᶜ : Set (Space d)) := by
        rw [ae_iff]; simp
      rw [integral_subtype_comap (measurableSet_singleton _).compl
            (fun x : Space d => MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2)),
          Measure.restrict_eq_self_of_ae_mem hae]
    rw [h1]
    have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
    have h2 := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : Sphere d × Ioi (0 : ℝ) =>
        (MvPolynomial.eval p.1.val.ofLp P) * (p.2.1 ^ K * Real.exp (-p.2.1 ^ 2 / 2)))
    have hcomp_eq : ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)),
        MvPolynomial.eval x.1.ofLp P * Real.exp (-‖x.1‖ ^ 2 / 2) ∂((volume : Measure (Space d)).comap (↑)) =
        ∫ p : Sphere d × Ioi (0 : ℝ),
          (MvPolynomial.eval p.1.val.ofLp P) * (p.2.1 ^ K * Real.exp (-p.2.1 ^ 2 / 2))
          ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
      rw [← h2]
      refine integral_congr_ae (.of_forall (fun x => ?_))
      simp only [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe]
      have hx_eq : x.1 = ‖x.1‖ • ((homeomorphUnitSphereProd (Space d) x).1 : Space d) := by
        have hx0 : x.1 ≠ 0 := x.2
        have hnx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        simp [homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hnx]
      have hfun : x.1.ofLp = fun i => ‖x.1‖ * ((homeomorphUnitSphereProd (Space d) x).1 : Space d).ofLp i := by
        (conv_lhs => rw [hx_eq]); rfl
      rw [hfun, eval_smul_of_isHomogeneous hP]
      ring
    rw [hcomp_eq, integral_prod_mul (f := fun u : Sphere d => MvPolynomial.eval u.val.ofLp P)
          (g := fun r : Ioi (0 : ℝ) => r.1 ^ K * Real.exp (-r.1 ^ 2 / 2))]
    congr 1
    rw [hfin]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
          Real.toNNReal (a ^ (d - 1)) • (a ^ K * Real.exp (-a ^ 2 / 2))]
    · refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0 _), smul_eq_mul, ← mul_assoc,
          ← pow_add, show d - 1 + K = K + d - 1 by omega]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  -- Rewrite `sphereProbability d` integral
  have hprob : ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(OMA.S_mo_431918.sphereProbability d) =
      ((volume : Measure (Space d)).toSphere.real Set.univ)⁻¹ *
        ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(volume : Measure (Space d)).toSphere := by
    unfold OMA.S_mo_431918.sphereProbability
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
  unfold stdGaussInt
  rw [hvol, hpolar, hprob]
  have hne : (volume : Measure (Space d)).toSphere.real Set.univ ≠ 0 := ne_of_gt htoSphere_pos
  field_simp

lemma integral_radial_pos (n : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-r ^ 2 / 2)) (Ioi 0) :=
    (integrable_pow_mul_exp_neg_half_sq n).integrableOn
  have hpos_on : ∀ r ∈ Ioi (0 : ℝ), 0 < r ^ n * Real.exp (-r ^ 2 / 2) := fun r hr =>
    mul_pos (pow_pos hr n) (Real.exp_pos _)
  have hmeas : (volume : Measure ℝ) (Ioi (0 : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact le_of_lt (hpos_on r hr))
    hint |>.mpr (by
      have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ n * Real.exp (-r ^ 2 / 2)) ∩ Ioi 0 :=
        fun r hr => ⟨ne_of_gt (hpos_on r hr), hr⟩
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hmeas) (measure_mono hsub))

lemma sphereProbability_integral_odd {d m : ℕ} (hd : 2 ≤ d)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.IsHomogeneous (2 * m + 1)) :
    ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(OMA.S_mo_431918.sphereProbability d) = 0 := by
  have h := stdGaussInt_eq_sphere_mul_radial hd P hP
  rw [stdGaussInt_homog_odd hP] at h
  haveI : Nontrivial (Space d) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h0; have := congrArg (fun v : Space d => v.ofLp ⟨0, by omega⟩) h0; simp at this
  have htoSphere_pos : 0 < (volume : Measure (Space d)).toSphere.real Set.univ :=
    ENNReal.toReal_pos (fun h0 => Measure.toSphere_ne_zero (μ := (volume : Measure (Space d)))
      (Measure.measure_univ_eq_zero.mp h0)) (measure_ne_top _ _)
  have hfac_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
      (volume : Measure (Space d)).toSphere.real Set.univ *
      ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1 + d - 1) * Real.exp (-r ^ 2 / 2) :=
    mul_pos (mul_pos (by positivity) htoSphere_pos) (integral_radial_pos _)
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hfac_pos)

lemma sphereProbability_integral_even {d m : ℕ} (hd : 2 ≤ d)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.IsHomogeneous (2 * m)) :
    ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp P ∂(OMA.S_mo_431918.sphereProbability d) =
      stdGaussInt d (fun x => MvPolynomial.eval x P) /
        stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) := by
  have h1 := stdGaussInt_eq_sphere_mul_radial hd P hP
  have h2 := stdGaussInt_eq_sphere_mul_radial hd ((normSqPoly d) ^ m) ((isHomogeneous_normSqPoly d).pow m)
  have hone : ∫ u : Sphere d, MvPolynomial.eval u.val.ofLp ((normSqPoly d) ^ m)
      ∂(OMA.S_mo_431918.sphereProbability d) = 1 := by
    have hconst : (fun u : Sphere d => MvPolynomial.eval u.val.ofLp ((normSqPoly d) ^ m)) = fun _ => 1 := by
      ext u
      rw [map_pow, eval_normSqPoly, mem_sphere_zero_iff_norm.mp u.2, one_pow, one_pow]
    rw [hconst, integral_const, smul_eq_mul, mul_one]
    unfold OMA.S_mo_431918.sphereProbability
    haveI : Nontrivial (Space d) := by
      refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
      intro h0; have := congrArg (fun v : Space d => v.ofLp ⟨0, by omega⟩) h0; simp at this
    have hne : (volume : Measure (Space d)).toSphere Set.univ ≠ 0 :=
      fun h0 => Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))) (Measure.measure_univ_eq_zero.mp h0)
    have htop : (volume : Measure (Space d)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hne, htop⟩)]
  rw [hone, mul_one] at h2
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ m := by positivity
  have hden_pos : 0 < stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) :=
    lt_of_lt_of_le hd_pos (stdGaussInt_normSqPoly_pow_ge m)
  rw [h1, ← h2]
  exact (mul_div_cancel_left₀ _ (ne_of_gt hden_pos)).symm

/-! ## Part 4: Hermite Lower Bound on `E[Gpoly^2]`, Normalization of `c0`, and Main Theorem -/

/-- Probabilist's Hermite polynomial `H_n` in variable `X j` of `MvPolynomial (Fin d) ℝ`. -/
def hermiteMv (d : ℕ) (j : Fin d) : ℕ → MvPolynomial (Fin d) ℝ
  | 0 => 1
  | 1 => MvPolynomial.X j
  | n + 2 => MvPolynomial.X j * hermiteMv d j (n + 1) -
      MvPolynomial.C (((n + 1 : ℕ) : ℝ)) * hermiteMv d j n

lemma pderiv_hermiteMv (d : ℕ) (j : Fin d) (n : ℕ) :
    MvPolynomial.pderiv j (hermiteMv d j (n + 1)) =
      MvPolynomial.C (((n + 1 : ℕ) : ℝ)) * hermiteMv d j n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hermiteMv]
    | 1 =>
      change MvPolynomial.pderiv j
        (MvPolynomial.X j * MvPolynomial.X j - MvPolynomial.C (((1 : ℕ) : ℝ)) * 1) =
        MvPolynomial.C (((2 : ℕ) : ℝ)) * MvPolynomial.X j
      rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one,
          MvPolynomial.pderiv_C_mul, Derivation.map_one_eq_zero, mul_zero, sub_zero]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [hermiteMv, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
          MvPolynomial.pderiv_C_mul, ih1, ih0]
      have hrec : MvPolynomial.X j * hermiteMv d j (k + 1) -
          MvPolynomial.C (((k + 1 : ℕ) : ℝ)) * hermiteMv d j k = hermiteMv d j (k + 2) := rfl
      have hcomb : hermiteMv d j (k + 2) +
          MvPolynomial.X j * (MvPolynomial.C (((k + 2 : ℕ) : ℝ)) * hermiteMv d j (k + 1)) -
          MvPolynomial.C (((k + 2 : ℕ) : ℝ)) * (MvPolynomial.C (((k + 1 : ℕ) : ℝ)) * hermiteMv d j k) =
          hermiteMv d j (k + 2) +
          MvPolynomial.C (((k + 2 : ℕ) : ℝ)) *
            (MvPolynomial.X j * hermiteMv d j (k + 1) -
              MvPolynomial.C (((k + 1 : ℕ) : ℝ)) * hermiteMv d j k) := by ring
      rw [hcomb, hrec]
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_ofNat, map_one]
      ring

lemma pderiv_iter_C_mul {σ : Type*} [DecidableEq σ] (j : σ) (n : ℕ) (c : ℝ)
    (P : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv j)^[n] (MvPolynomial.C c * P) =
      MvPolynomial.C c * (MvPolynomial.pderiv j)^[n] P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_C_mul, ih, Function.iterate_succ_apply]

lemma pderiv_iter_add {σ : Type*} [DecidableEq σ] (j : σ) (n : ℕ)
    (P Q : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv j)^[n] (P + Q) =
      (MvPolynomial.pderiv j)^[n] P + (MvPolynomial.pderiv j)^[n] Q := by
  induction n generalizing P Q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, map_add, ih, Function.iterate_succ_apply,
        Function.iterate_succ_apply]

lemma pderiv_iter_sum {σ ι : Type*} [DecidableEq σ] (j : σ) (n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv j)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (MvPolynomial.pderiv j)^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pderiv_iter_add, ih, Finset.sum_insert ha]

lemma pderiv_iter_mul_const {σ : Type*} [DecidableEq σ] (j : σ) (n : ℕ)
    (P R : MvPolynomial σ ℝ) (hR : MvPolynomial.pderiv j R = 0) :
    (MvPolynomial.pderiv j)^[n] (P * R) = ((MvPolynomial.pderiv j)^[n] P) * R := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_mul, hR, mul_zero, add_zero, ih,
        Function.iterate_succ_apply]

lemma pderiv_iter_X_pow_self {σ : Type*} [DecidableEq σ] (j : σ) (k : ℕ) :
    (MvPolynomial.pderiv j)^[k] ((MvPolynomial.X j : MvPolynomial σ ℝ) ^ k) =
      MvPolynomial.C ((k.factorial : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
        Nat.add_sub_cancel]
    have hcast : (((k + 1 : ℕ) : MvPolynomial σ ℝ)) = MvPolynomial.C (((k + 1 : ℕ) : ℝ)) := by
      simp
    rw [hcast, pderiv_iter_C_mul, ih, ← map_mul, Nat.factorial_succ]
    push_cast; rfl

lemma pderiv_iter_X_pow_of_lt {σ : Type*} [DecidableEq σ] (j : σ) {m k : ℕ} (hmk : m < k) :
    (MvPolynomial.pderiv j)^[k] ((MvPolynomial.X j : MvPolynomial σ ℝ) ^ m) = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, pow_zero, Derivation.map_one_eq_zero]
      clear hmk
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
          Nat.add_sub_cancel]
      have hcast : (((m + 1 : ℕ) : MvPolynomial σ ℝ)) = MvPolynomial.C (((m + 1 : ℕ) : ℝ)) := by
        simp
      rw [hcast, pderiv_iter_C_mul, ih (by omega), mul_zero]

lemma stdGaussInt_hermiteMv_mul (d : ℕ) (j : Fin d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (hermiteMv d j k * Q)) =
      stdGaussInt d (fun x => MvPolynomial.eval x ((MvPolynomial.pderiv j)^[k] Q)) := by
  induction k generalizing Q with
  | zero => simp [hermiteMv]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [hermiteMv, Function.iterate_one]
      exact stdGaussInt_X_mul d j Q
    | succ k =>
      have hsub : hermiteMv d j (k + 2) * Q =
          MvPolynomial.X j * (hermiteMv d j (k + 1) * Q) +
          MvPolynomial.C (-(((k + 1 : ℕ) : ℝ))) * (hermiteMv d j k * Q) := by
        simp only [hermiteMv, map_neg]; ring
      rw [hsub, stdGaussInt_add, stdGaussInt_X_mul, stdGaussInt_C_mul,
          MvPolynomial.pderiv_mul, pderiv_hermiteMv, mul_assoc, stdGaussInt_add, stdGaussInt_C_mul,
          ih (MvPolynomial.pderiv j Q)]
      have hiter : (MvPolynomial.pderiv j)^[k + 2] Q =
          (MvPolynomial.pderiv j)^[k + 1] (MvPolynomial.pderiv j Q) :=
        Function.iterate_succ_apply _ (k + 1) Q
      rw [hiter]
      ring

lemma pderiv_iter_hermiteMv (d : ℕ) (j : Fin d) (k : ℕ) :
    (MvPolynomial.pderiv j)^[k] (hermiteMv d j k) = MvPolynomial.C ((k.factorial : ℕ) : ℝ) := by
  induction k with
  | zero => simp [hermiteMv]
  | succ k ih =>
    rw [Function.iterate_succ_apply, pderiv_hermiteMv, pderiv_iter_C_mul, ih, ← map_mul,
        Nat.factorial_succ]
    push_cast; rfl

lemma stdGaussInt_hermiteMv_sq (d : ℕ) (j : Fin d) (k : ℕ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (hermiteMv d j k ^ 2)) =
      (k.factorial : ℝ) := by
  rw [sq, stdGaussInt_hermiteMv_mul, pderiv_iter_hermiteMv, stdGaussInt_C]

lemma stdGaussInt_sq_nonneg (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    0 ≤ stdGaussInt d (fun x => MvPolynomial.eval x (P ^ 2)) := by
  unfold stdGaussInt
  refine mul_nonneg (by positivity) (integral_nonneg (fun x => ?_))
  dsimp only
  rw [map_pow]
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))

lemma stdGaussInt_cauchy_schwarz (d : ℕ) (P Q : MvPolynomial (Fin d) ℝ) :
    (stdGaussInt d (fun x => MvPolynomial.eval x (P * Q))) ^ 2 ≤
      stdGaussInt d (fun x => MvPolynomial.eval x (P ^ 2)) *
        stdGaussInt d (fun x => MvPolynomial.eval x (Q ^ 2)) := by
  set A := stdGaussInt d (fun x => MvPolynomial.eval x (P ^ 2))
  set B := stdGaussInt d (fun x => MvPolynomial.eval x (P * Q))
  set C' := stdGaussInt d (fun x => MvPolynomial.eval x (Q ^ 2))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C' := by
    intro t
    have h0 := stdGaussInt_sq_nonneg d (MvPolynomial.C t * P + Q)
    have hexp : (MvPolynomial.C t * P + Q) ^ 2 =
        MvPolynomial.C (t ^ 2) * (P ^ 2) +
          (MvPolynomial.C (2 * t) * (P * Q) + Q ^ 2) := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, stdGaussInt_add, stdGaussInt_add, stdGaussInt_C_mul, stdGaussInt_C_mul] at h0
    linarith
  have hA : 0 ≤ A := stdGaussInt_sq_nonneg d P
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad (-(C' + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h1
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have hcalc : 2 * (-(C' + 1) / (2 * B)) * B + C' = -1 := by field_simp; ring
      linarith
    rw [hA0, hB0]; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C' = (A * C' - B ^ 2) / A := by
      field_simp; ring
    rw [hcalc] at h1
    have h2 : 0 ≤ A * C' - B ^ 2 := by
      have := mul_nonneg h1 (le_of_lt hApos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hApos)] at this
    linarith

/-- First coordinate unit vector in `Sphere d` for `d ≥ 2`. -/
noncomputable def e0Sphere {d : ℕ} (hd : 2 ≤ d) : Sphere d :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single, norm_one]⟩

lemma linPoly_e0Sphere {d : ℕ} (hd : 2 ≤ d) :
    linPoly (e0Sphere hd).val = MvPolynomial.X ⟨0, by omega⟩ := by
  unfold linPoly e0Sphere
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hi
    have : (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp i = 0 := by
      simp [EuclideanSpace.single_apply, hi]
    rw [this, map_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma pderiv_iter_Gpoly_e0 {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (MvPolynomial.pderiv ⟨0, by omega⟩)^[k] (Gpoly (e0Sphere hd) k) =
      MvPolynomial.C ((k.factorial : ℝ) * ∑ r ∈ Finset.range (k / 2 + 1), beta d k r) := by
  set j0 : Fin d := ⟨0, by omega⟩
  set R : MvPolynomial (Fin d) ℝ := ∑ j ∈ Finset.univ.erase j0, (MvPolynomial.X j) ^ 2
  have hR_deriv : MvPolynomial.pderiv j0 R = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne, mul_zero]
  have hnsq : normSqPoly d = (MvPolynomial.X j0) ^ 2 + R := by
    unfold normSqPoly
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  unfold Gpoly
  rw [linPoly_e0Sphere hd, pderiv_iter_sum]
  have hterm : ∀ r ∈ Finset.range (k / 2 + 1),
      (MvPolynomial.pderiv j0)^[k]
        (MvPolynomial.C (beta d k r) * (MvPolynomial.X j0) ^ (k - 2 * r) * (normSqPoly d) ^ r) =
      MvPolynomial.C (beta d k r * (k.factorial : ℝ)) := by
    intro r hr
    have hrk : 2 * r ≤ k := by
      have := Finset.mem_range.mp hr; omega
    rw [mul_assoc, pderiv_iter_C_mul, hnsq, add_pow, Finset.mul_sum, pderiv_iter_sum]
    have hinner : ∑ t ∈ Finset.range (r + 1),
        (MvPolynomial.pderiv j0)^[k]
          ((MvPolynomial.X j0) ^ (k - 2 * r) *
            (((MvPolynomial.X j0) ^ 2) ^ t * R ^ (r - t) * (r.choose t : MvPolynomial (Fin d) ℝ))) =
        MvPolynomial.C (k.factorial : ℝ) := by
      rw [Finset.sum_eq_single r]
      · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [← pow_mul, ← pow_add, show k - 2 * r + 2 * r = k by omega]
        exact pderiv_iter_X_pow_self j0 k
      · intro t ht htr
        have htr_lt : t < r := by
          have := Finset.mem_range.mp ht; omega
        have hre : (MvPolynomial.X j0) ^ (k - 2 * r) *
            (((MvPolynomial.X j0) ^ 2) ^ t * R ^ (r - t) * (r.choose t : MvPolynomial (Fin d) ℝ)) =
            MvPolynomial.C ((r.choose t : ℕ) : ℝ) *
              ((MvPolynomial.X j0) ^ (k - 2 * r + 2 * t) * R ^ (r - t)) := by
          rw [← pow_mul, pow_add]; simp only [map_natCast]; ring
        have hRpow : MvPolynomial.pderiv j0 (R ^ (r - t)) = 0 := by
          cases hrt : r - t with
          | zero => simp
          | succ m => rw [MvPolynomial.pderiv_pow, hR_deriv, mul_zero]
        rw [hre, pderiv_iter_C_mul, pderiv_iter_mul_const j0 k _ _ hRpow,
            pderiv_iter_X_pow_of_lt j0 (by omega), zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim
    rw [hinner, ← map_mul]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, mul_comm]

/-- Householder linear map reflecting across `(ℝ ∙ w)ᗮ`. -/
noncomputable def householderMap {d : ℕ} (w : Space d) : Space d →ₗ[ℝ] Space d where
  toFun x := x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w
  map_add' x y := by rw [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' r x := by
    simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]
    have hmul : 2 * (r * ⟪x, w⟫) / ‖w‖ ^ 2 = r * (2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by ring
    rw [hmul, mul_smul, ← smul_sub]

lemma householderMap_norm {d : ℕ} {w : Space d} (hw : w ≠ 0) (x : Space d) :
    ‖householderMap w x‖ = ‖x‖ := by
  have hwn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  set t : ℝ := 2 * ⟪x, w⟫ / ‖w‖ ^ 2
  have ht : t * ‖w‖ ^ 2 = 2 * ⟪x, w⟫ := div_mul_cancel₀ _ hwn2
  have ht2 : t ^ 2 * ‖w‖ ^ 2 = 2 * (t * ⟪x, w⟫) := by rw [sq, mul_assoc, ht]; ring
  have hsq : ‖householderMap w x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - t • w‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    linarith
  nlinarith [norm_nonneg (householderMap w x), norm_nonneg x]

lemma householderMap_invol {d : ℕ} {w : Space d} (hw : w ≠ 0) (x : Space d) :
    householderMap w (householderMap w x) = x := by
  have hwn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  change (x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w) -
      (2 * ⟪x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w, w⟫ / ‖w‖ ^ 2) • w = x
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hcoef : 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by
    field_simp; ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder reflection on `Space d` mapping `e0Sphere hd` to `a`. -/
noncomputable def householderEquiv {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  if h : a = e0Sphere hd then LinearIsometryEquiv.refl ℝ (Space d)
  else
    let w : Space d := a.val - (e0Sphere hd).val
    have hw : w ≠ 0 := fun h0 => h (Subtype.ext (sub_eq_zero.mp h0))
    { toLinearEquiv := LinearEquiv.ofLinear (householderMap w) (householderMap w)
        (LinearMap.ext (householderMap_invol hw)) (LinearMap.ext (householderMap_invol hw))
      norm_map' := householderMap_norm hw }

lemma householderEquiv_e0 {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) :
    householderEquiv hd a (e0Sphere hd).val = a.val := by
  unfold householderEquiv
  split_ifs with h
  · rw [h]; rfl
  · set w : Space d := a.val - (e0Sphere hd).val
    have hw : w ≠ 0 := fun h0 => h (Subtype.ext (sub_eq_zero.mp h0))
    have hwn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have ha1 : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
    have he1 : ‖(e0Sphere hd).val‖ = 1 := mem_sphere_zero_iff_norm.mp (e0Sphere hd).2
    have hw_sq : ‖w‖ ^ 2 = 2 - 2 * ⟪(e0Sphere hd).val, a.val⟫ := by
      change ‖a.val - (e0Sphere hd).val‖ ^ 2 = _
      rw [norm_sub_sq_real, ha1, he1, real_inner_comm]
      ring
    have hew : ⟪(e0Sphere hd).val, w⟫ = ⟪(e0Sphere hd).val, a.val⟫ - 1 := by
      change ⟪(e0Sphere hd).val, a.val - (e0Sphere hd).val⟫ = _
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he1]; ring
    have hcoef : 2 * ⟪(e0Sphere hd).val, w⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hw_sq] at hwn2
      have h1ne : 1 - ⟪(e0Sphere hd).val, a.val⟫ ≠ 0 := by intro h0; apply hwn2; linarith
      rw [hew, hw_sq]
      field_simp; ring
    change (e0Sphere hd).val - (2 * ⟪(e0Sphere hd).val, w⟫ / ‖w‖ ^ 2) • w = a.val
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    change (e0Sphere hd).val + (a.val - (e0Sphere hd).val) = a.val
    abel

lemma stdGaussInt_Gpoly_sq_eq_e0 {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) (k : ℕ) :
    stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly a k ^ 2)) =
      stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := by
  let U := householderEquiv hd a
  have hvol_mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have hU_mp := U.measurePreserving
  have hconv : ∀ (P : MvPolynomial (Fin d) ℝ),
      stdGaussInt d (fun x => MvPolynomial.eval x P) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          ∫ x : Space d, MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2) := by
    intro P
    unfold stdGaussInt
    congr 1
    rw [← hvol_mp.integral_comp' (g := fun x : Fin d → ℝ =>
      MvPolynomial.eval x P * ∏ j : Fin d, Real.exp (-(x j) ^ 2 / 2))]
    refine integral_congr_ae (.of_forall (fun x => ?_))
    change MvPolynomial.eval x.ofLp P * ∏ j : Fin d, Real.exp (-(x.ofLp j) ^ 2 / 2) =
      MvPolynomial.eval x.ofLp P * Real.exp (-‖x‖ ^ 2 / 2)
    rw [prod_exp_eq_exp_neg_norm_sq]
  rw [hconv, hconv]
  congr 1
  rw [← hU_mp.integral_comp U.toHomeomorph.measurableEmbedding (fun x : Space d =>
    MvPolynomial.eval x.ofLp (Gpoly a k ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))]
  refine integral_congr_ae (.of_forall (fun x => ?_))
  simp only [Function.comp_def, LinearIsometryEquiv.norm_map, map_pow]
  congr 2
  unfold Gpoly
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, eval_linPoly, eval_normSqPoly,
    LinearIsometryEquiv.norm_map]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hlin : ⟪U x, a.val⟫ = ⟪x, (e0Sphere hd).val⟫ := by
    rw [← householderEquiv_e0 hd a]
    exact U.inner_map_map x (e0Sphere hd).val
  rw [hlin]

lemma stdGaussInt_Gpoly_e0_sq_large {d : ℕ} (hd : 2 ≤ d) {k : ℕ}
    (hd_big : 2 * (k + 1) ^ 3 ≤ d) :
    (1 / 4 : ℝ) ≤ stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := by
  set j0 : Fin d := ⟨0, by omega⟩
  have hsum_ge : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.range (k / 2 + 1), beta d k r := by
    have hsplit : ∑ r ∈ Finset.range (k / 2 + 1), beta d k r =
        1 + ∑ r ∈ Finset.range (k / 2), beta d k (r + 1) := by
      rw [Finset.sum_range_succ']; simp [beta]; ring
    rw [hsplit]
    have htail : |∑ r ∈ Finset.range (k / 2), beta d k (r + 1)| ≤ 1 / 2 := by
      calc |∑ r ∈ Finset.range (k / 2), beta d k (r + 1)|
          ≤ ∑ r ∈ Finset.range (k / 2), |beta d k (r + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (k / 2), (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hrk : 2 * (r + 1) ≤ k := by
              have := Finset.mem_range.mp hr; omega
            have hab := abs_beta_le hd hrk
            have hkd : (k : ℝ) ^ 2 * (d : ℝ)⁻¹ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
              have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              have hd_cast : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) := by exact_mod_cast hd_big
              rw [div_eq_mul_inv, one_mul]
              have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                nlinarith
              calc (k : ℝ) ^ 2 * (d : ℝ)⁻¹
                  ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
                    mul_le_mul hk_le (inv_anti₀ (by positivity) hd_cast) (by positivity) (by positivity)
                _ = (2 * ((k + 1 : ℕ) : ℝ))⁻¹ := by field_simp
            have hle1 : (k : ℝ) ^ 2 * (d : ℝ)⁻¹ ≤ 1 := by
              have : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
                rw [div_le_one (by positivity)]
                have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
                linarith
              exact le_trans hkd this
            calc |beta d k (r + 1)|
                ≤ ((k : ℝ) ^ 2) ^ (r + 1) * ((d : ℝ)⁻¹) ^ (r + 1) := hab
              _ = ((k : ℝ) ^ 2 * (d : ℝ)⁻¹) ^ (r + 1) := by rw [mul_pow]
              _ ≤ ((k : ℝ) ^ 2 * (d : ℝ)⁻¹) ^ 1 :=
                  pow_le_pow_of_le_one (by positivity) hle1 (by omega)
              _ = (k : ℝ) ^ 2 * (d : ℝ)⁻¹ := pow_one _
              _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := hkd
        _ = ((k / 2 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by simp
        _ ≤ 1 / 2 := by
            have hk2 : ((k / 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k / 2 ≤ k + 1)
            have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            calc ((k / 2 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ)))
                ≤ ((k + 1 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hk2 (by positivity)
              _ = 1 / 2 := by field_simp
    linarith [neg_abs_le (∑ r ∈ Finset.range (k / 2), beta d k (r + 1))]
  have hinner : stdGaussInt d (fun x => MvPolynomial.eval x (hermiteMv d j0 k * Gpoly (e0Sphere hd) k)) =
      (k.factorial : ℝ) * ∑ r ∈ Finset.range (k / 2 + 1), beta d k r := by
    rw [stdGaussInt_hermiteMv_mul, pderiv_iter_Gpoly_e0 hd k, stdGaussInt_C]
  have hcs := stdGaussInt_cauchy_schwarz d (hermiteMv d j0 k) (Gpoly (e0Sphere hd) k)
  rw [hinner, stdGaussInt_hermiteMv_sq] at hcs
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlb : ((k.factorial : ℝ) * (1 / 2)) ^ 2 ≤
      (k.factorial : ℝ) * stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := by
    calc ((k.factorial : ℝ) * (1 / 2)) ^ 2
        ≤ ((k.factorial : ℝ) * ∑ r ∈ Finset.range (k / 2 + 1), beta d k r) ^ 2 := by
          gcongr
      _ ≤ (k.factorial : ℝ) * stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := hcs
  nlinarith

lemma exists_eval_Gpoly_e0_ne_zero {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ x : Fin d → ℝ, MvPolynomial.eval x (Gpoly (e0Sphere hd) k) ≠ 0 := by
  set j0 : Fin d := ⟨0, by omega⟩
  set j1 : Fin d := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  let P1 : Polynomial ℝ :=
    ∑ r ∈ Finset.range (k / 2 + 1),
      Polynomial.C (beta d k r) * (1 + Polynomial.X ^ 2) ^ r
  have hP1_ne : P1 ≠ 0 := by
    intro h0
    have hcoeff : P1.coeff (2 * (k / 2)) = beta d k (k / 2) := by
      rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single (k / 2)]
      · rw [Polynomial.coeff_C_mul]
        have hmonic : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (k / 2)).coeff (2 * (k / 2)) = 1 := by
          have hdeg : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
            rw [add_comm]; compute_degree!
          have hmon : (1 + Polynomial.X ^ 2 : Polynomial ℝ).Monic := by
            rw [add_comm]
            exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
          have hmonp := hmon.pow (k / 2)
          have hdegp : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (k / 2)).natDegree = 2 * (k / 2) := by
            rw [hmon.natDegree_pow, hdeg, mul_comm]
          rw [← hdegp]; exact hmonp.leadingCoeff
        rw [hmonic, mul_one]
      · intro r hr hrne
        have hrlt : r < k / 2 := by
          have := Finset.mem_range.mp hr; omega
        rw [Polynomial.coeff_C_mul]
        have hdeg : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
          rw [add_comm]; compute_degree!
        have hmon : (1 + Polynomial.X ^ 2 : Polynomial ℝ).Monic := by
          rw [add_comm]
          exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
        have hdegp : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ r).natDegree < 2 * (k / 2) := by
          rw [hmon.natDegree_pow, hdeg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdegp, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact beta_ne_zero hd (by omega) hcoeff.symm
  have hex_s : ∃ s : ℝ, Polynomial.eval s P1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub : (Set.univ : Set ℝ) ⊆ (P1.roots.toFinset : Set ℝ) := by
      intro s _
      simp [Polynomial.mem_roots hP1_ne, hall s]
    exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
  obtain ⟨s, hs⟩ := hex_s
  let x : Fin d → ℝ := fun j => if j = j0 then 1 else if j = j1 then s else 0
  refine ⟨x, ?_⟩
  have heval : MvPolynomial.eval x (Gpoly (e0Sphere hd) k) = Polynomial.eval s P1 := by
    unfold Gpoly
    rw [linPoly_e0Sphere hd, map_sum]
    simp only [P1, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hx0 : x j0 = 1 := by simp [x]
    have hnsq : MvPolynomial.eval x (normSqPoly d) = 1 + s ^ 2 := by
      unfold normSqPoly
      rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
          MvPolynomial.eval x ((MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ 2) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [x, hj0, hj1]
      rw [hrest, add_zero]
      simp [x, hj01.symm]
    rw [hx0, one_pow, mul_one, hnsq]
  rwa [heval]

lemma stdGaussInt_Gpoly_e0_sq_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    0 < stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := by
  unfold stdGaussInt
  refine mul_pos (by positivity) ?_
  set f : (Fin d → ℝ) → ℝ := fun x =>
    MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2) *
      ∏ i : Fin d, Real.exp (-x i ^ 2 / 2)
  have hf_cont : Continuous f := by
    refine Continuous.mul (MvPolynomial.continuous_eval _) ?_
    exact continuous_finset_prod _ (fun i _ =>
      Real.continuous_exp.comp (((continuous_apply i).pow 2).neg.div_const 2))
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; rw [map_pow]
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  have hf_int : Integrable f := integrable_eval_mul_gauss d (Gpoly (e0Sphere hd) k ^ 2)
  obtain ⟨x0, hx0⟩ := exists_eval_Gpoly_e0_ne_zero hd k
  have hf_x0 : 0 < f x0 := by
    dsimp only [f]; rw [map_pow]
    exact mul_pos (sq_pos_of_ne_zero hx0) (Finset.prod_pos (fun _ _ => Real.exp_pos _))
  rw [integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hopen : IsOpen {x : Fin d → ℝ | 0 < f x} := isOpen_lt continuous_const hf_cont
  have hsub : {x : Fin d → ℝ | 0 < f x} ⊆ Function.support f := fun x hx => ne_of_gt hx
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x0, hf_x0⟩) (measure_mono hsub)

lemma exists_Gpoly_sq_lower_bound (k : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (d : ℕ) (hd : 2 ≤ d) (a : Sphere d),
      m ≤ stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly a k ^ 2)) := by
  let D := 2 * (k + 1) ^ 3 + 2
  let S := Finset.Ico 2 D
  have hSne : S.Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl,
    Nat.lt_add_of_pos_left (by positivity : 0 < 2 * (k + 1) ^ 3)⟩⟩
  let f : ℕ → ℝ := fun d =>
    if hd : 2 ≤ d then stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2))
    else 1
  let mfin := S.inf' hSne f
  have hmfin_pos : 0 < mfin := by
    rw [Finset.lt_inf'_iff]
    intro d hdS
    have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hdS).1
    simp only [f, dif_pos hd2]
    exact stdGaussInt_Gpoly_e0_sq_pos hd2 k
  refine ⟨min (1 / 4) mfin, lt_min (by norm_num) hmfin_pos, fun d hd a => ?_⟩
  rw [stdGaussInt_Gpoly_sq_eq_e0 hd a k]
  by_cases hlt : d < D
  · have hdS : d ∈ S := Finset.mem_Ico.mpr ⟨hd, hlt⟩
    calc min (1 / 4) mfin ≤ mfin := min_le_right _ _
      _ ≤ f d := Finset.inf'_le f hdS
      _ = stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly (e0Sphere hd) k ^ 2)) := by
          simp only [f, dif_pos hd]
  · have hbig : 2 * (k + 1) ^ 3 ≤ d := by omega
    exact le_trans (min_le_left _ _) (stdGaussInt_Gpoly_e0_sq_large hd hbig)

lemma exists_zonal_coeff_bound (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d : ℕ) (_hd : 2 ≤ d) (a : Sphere d) (Z : Sphere d → ℝ),
      OMA.S_mo_431918.IsZonal a k Z →
        ∃ c0 : ℝ, (∀ x : Sphere d, Z x = c0 * MvPolynomial.eval x.val.ofLp (Gpoly a k)) ∧
          |c0| ≤ M * (Real.sqrt d) ^ k := by
  obtain ⟨m, hm_pos, hm_lb⟩ := exists_Gpoly_sq_lower_bound k
  let M : ℝ := Real.sqrt (((2 * k + 1 : ℕ) : ℝ) ^ k / m)
  have hM_pos : 0 < M := by
    refine Real.sqrt_pos.mpr (div_pos ?_ hm_pos)
    exact pow_pos (by positivity) k
  refine ⟨M, hM_pos, fun d hd a Z hZ => ?_⟩
  rcases hZ with ⟨⟨P, hPhom, hPharm, hPZ⟩, hZzon, hZL2⟩
  have hPzon : ∀ x y : Sphere d,
      ⟪(x : Space d), (a : Space d)⟫ = ⟪(y : Space d), (a : Space d)⟫ →
        MvPolynomial.eval x.val.ofLp P = MvPolynomial.eval y.val.ofLp P := by
    intro x y hxy
    rw [← hPZ x, ← hPZ y]
    exact hZzon x y hxy
  obtain ⟨c0, hP_eq⟩ := zonal_harmonic_eq_smul_Gpoly hd a k P hPhom hPharm hPzon
  refine ⟨c0, ?_, ?_⟩
  · intro x
    rw [hPZ x, hP_eq, map_mul, MvPolynomial.eval_C]
  · have hP2_hom : (P ^ 2).IsHomogeneous (2 * k) := by
      rw [sq, two_mul]; exact hPhom.mul hPhom
    have hL2_P : ∫ x : Sphere d, MvPolynomial.eval x.val.ofLp (P ^ 2)
        ∂(OMA.S_mo_431918.sphereProbability d) = 1 := by
      have : (fun x : Sphere d => MvPolynomial.eval x.val.ofLp (P ^ 2)) = fun x => Z x ^ 2 := by
        ext x; rw [map_pow, hPZ x]
      rw [this]; exact hZL2
    rw [sphereProbability_integral_even hd (P ^ 2) hP2_hom] at hL2_P
    have hden_pos : 0 < stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ k)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ k := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        positivity
      exact lt_of_lt_of_le hd_pos (stdGaussInt_normSqPoly_pow_ge k)
    have hnum_eq : stdGaussInt d (fun x => MvPolynomial.eval x (P ^ 2)) =
        stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ k)) := by
      exact (div_eq_one_iff_eq (ne_of_gt hden_pos)).mp hL2_P
    have hP2_c0 : P ^ 2 = MvPolynomial.C (c0 ^ 2) * (Gpoly a k ^ 2) := by
      rw [hP_eq, mul_pow, map_pow]
    rw [hP2_c0, stdGaussInt_C_mul] at hnum_eq
    have hnum_ub := stdGaussInt_normSqPoly_pow_le hd k
    have hG_lb := hm_lb d hd a
    have hc0_sq : c0 ^ 2 * m ≤ ((2 * k + 1 : ℕ) : ℝ) ^ k * (d : ℝ) ^ k := by
      calc c0 ^ 2 * m
          ≤ c0 ^ 2 * stdGaussInt d (fun x => MvPolynomial.eval x (Gpoly a k ^ 2)) :=
            mul_le_mul_of_nonneg_left hG_lb (sq_nonneg c0)
        _ = stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ k)) := hnum_eq
        _ ≤ ((2 * k + 1 : ℕ) : ℝ) ^ k * (d : ℝ) ^ k := hnum_ub
    have hc0_sq' : c0 ^ 2 ≤ (M * (Real.sqrt d) ^ k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hm_pos)),
          ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d), div_mul_eq_mul_div]
      exact (le_div_iff₀ hm_pos).mpr hc0_sq
    have hRHS_nn : 0 ≤ M * (Real.sqrt d) ^ k := by positivity
    nlinarith [sq_abs c0, abs_nonneg c0]

/-! ### Expansion of `∏ i, embedBlock i (Gpoly (a i) (k i))` into `listPoly` terms -/

lemma embedBlock_linPoly {s d : ℕ} (i : Fin s) (a : Fin s → Sphere d) :
    embedBlock i (linPoly (a i).val) = facPoly a (.same i) := by
  unfold linPoly facPoly
  simp [map_sum, map_mul, embedBlock_C, embedBlock_X]

lemma embedBlock_normSqPoly {s d : ℕ} (i : Fin s) (a : Fin s → Sphere d) :
    embedBlock i (normSqPoly d) = facPoly a (.quad i) := by
  unfold normSqPoly facPoly
  simp [map_sum, map_pow, embedBlock_X]

lemma listPoly_append {s d : ℕ} (a : Fin s → Sphere d) (L1 L2 : List (Fac s)) :
    listPoly a (L1 ++ L2) = listPoly a L1 * listPoly a L2 := by
  unfold listPoly; simp [List.map_append, List.prod_append]

lemma listWt_append {d s : ℕ} {δ : ℝ} (L1 L2 : List (Fac s)) :
    listWt d δ (L1 ++ L2) = listWt d δ L1 * listWt d δ L2 := by
  unfold listWt; simp [List.map_append, List.prod_append]

lemma listPoly_replicate {s d : ℕ} (a : Fin s → Sphere d) (n : ℕ) (f : Fac s) :
    listPoly a (List.replicate n f) = (facPoly a f) ^ n := by
  unfold listPoly; simp [List.map_replicate, List.prod_replicate]

lemma listWt_replicate {d s : ℕ} {δ : ℝ} (n : ℕ) (f : Fac s) :
    listWt d δ (List.replicate n f) = (facWt d δ f) ^ n := by
  unfold listWt; simp [List.map_replicate, List.prod_replicate]

lemma listPoly_flatten_fin {s d : ℕ} (a : Fin s → Sphere d) (L : Fin s → List (Fac s)) :
    listPoly a ((List.finRange s).flatMap L) = ∏ i : Fin s, listPoly a (L i) := by
  have h1 : ∀ (l : List (Fin s)), listPoly a (l.flatMap L) = (l.map (fun i => listPoly a (L i))).prod := by
    intro l
    induction l with
    | nil => simp [listPoly]
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons, listPoly_append, ih]
  rw [h1, ← Fin.prod_univ_def]

lemma listWt_flatten_fin {d s : ℕ} {δ : ℝ} (L : Fin s → List (Fac s)) :
    listWt d δ ((List.finRange s).flatMap L) = ∏ i : Fin s, listWt d δ (L i) := by
  have h1 : ∀ (l : List (Fin s)), listWt d δ (l.flatMap L) = (l.map (fun i => listWt d δ (L i))).prod := by
    intro l
    induction l with
    | nil => simp [listWt]
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons, listWt_append, ih]
  rw [h1, ← Fin.prod_univ_def]

lemma length_flatten_fin {s : ℕ} (L : Fin s → List (Fac s)) :
    ((List.finRange s).flatMap L).length = ∑ i : Fin s, (L i).length := by
  have h1 : ∀ (l : List (Fin s)), (l.flatMap L).length = (l.map (fun i => (L i).length)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  rw [h1, ← Fin.sum_univ_def]

lemma crossOp_iter_add {s d : ℕ} (m : ℕ) (F G : MvPolynomial (Fin s × Fin d) ℝ) :
    crossOp^[m] (F + G) = crossOp^[m] F + crossOp^[m] G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, crossOp_add]

lemma crossOp_iter_sum {s d : ℕ} {ι : Type*} (m : ℕ) (t : Finset ι)
    (f : ι → MvPolynomial (Fin s × Fin d) ℝ) :
    crossOp^[m] (∑ i ∈ t, f i) = ∑ i ∈ t, crossOp^[m] (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [crossOp, crossPair]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, crossOp_iter_add, ih]

lemma crossOp_iter_C_mul {s d : ℕ} (m : ℕ) (c : ℝ) (F : MvPolynomial (Fin s × Fin d) ℝ) :
    crossOp^[m] (MvPolynomial.C c * F) = MvPolynomial.C c * crossOp^[m] F := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, crossOp_C_mul]

/-- Core bound on `|∫ ∏ Z_i|` with explicit exponent `c = 1/2`. -/
lemma main_theorem_proof :
    ∃ c : ℝ, 0 < c ∧
      ∀ (s : ℕ) (k : Fin s → ℕ), 0 < s →
        ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (δ : ℝ), 2 ≤ d →
          (Real.sqrt d)⁻¹ ≤ δ → (s : ℝ) * δ ≤ 1 / 2 →
          ∀ (a : Fin s → Sphere d) (Z : Fin s → Sphere d → ℝ),
            (∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ) →
            (∀ i, OMA.S_mo_431918.IsZonal (a i) (k i) (Z i)) →
            |∫ x, ∏ i, Z i x ∂(OMA.S_mo_431918.sphereProbability d)| ≤
              C * ((s : ℝ) * δ) ^ (c * ∑ i, (k i : ℝ)) := by
  refine ⟨(1 / 2 : ℝ), by norm_num, fun s k hs => ?_⟩
  choose M hM_pos hM_spec using fun i : Fin s => exists_zonal_coeff_bound (k i)
  let K : ℕ := ∑ i : Fin s, k i
  let B_prod : ℝ := ∏ i : Fin s, M i
  let C_terms : ℝ := ∏ i : Fin s, (((k i / 2 + 1 : ℕ) : ℝ) * (((k i : ℝ) ^ 2 + 1) ^ (k i / 2)))
  let C_cross : ℝ := (4 * (s : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (K / 2)
  let C : ℝ := max 1 (B_prod * C_terms * C_cross)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun d δ hd hδ_lb hsδ a Z ha hZ => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hδ0 : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hsqd_pos) hδ_lb
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hδ1 : δ ≤ 1 := by nlinarith
  have hdδ : 1 ≤ (d : ℝ) * δ ^ 2 := by
    have h1 : 1 ≤ Real.sqrt d * δ := by
      have := mul_le_mul_of_nonneg_left hδ_lb (le_of_lt hsqd_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hsqd_pos)] at this
    have h2 : (1 : ℝ) ^ 2 ≤ (Real.sqrt d * δ) ^ 2 := by nlinarith
    rwa [one_pow, mul_pow, Real.sq_sqrt (le_of_lt hd_pos)] at h2
  choose c0 hc0_eq hc0_le using fun i : Fin s => hM_spec i d hd (a i) (Z i) (hZ i)
  set Q : MvPolynomial (Fin d) ℝ := ∏ i : Fin s, Gpoly (a i) (k i)
  have hQ_hom : Q.IsHomogeneous K :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ (fun i _ => isHomogeneous_Gpoly (a i) (k i))
  have hprod_Z : (fun x : Sphere d => ∏ i : Fin s, Z i x) =
      fun x : Sphere d => (∏ i : Fin s, c0 i) * MvPolynomial.eval x.val.ofLp Q := by
    ext x
    simp only [hc0_eq, Finset.prod_mul_distrib, Q, map_prod]
  rw [hprod_Z, integral_const_mul, abs_mul]
  rcases Nat.even_or_odd K with ⟨m, hmK⟩ | ⟨m, hmK⟩
  · -- Even total degree `K = 2 * m`
    have hK2m : K = 2 * m := by omega
    have hQ_hom2 : Q.IsHomogeneous (2 * m) := hK2m ▸ hQ_hom
    rw [sphereProbability_integral_even hd Q hQ_hom2, abs_div]
    have hden_ge : (d : ℝ) ^ m ≤ stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) :=
      stdGaussInt_normSqPoly_pow_ge m
    have hden_pos : 0 < stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)) :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [abs_of_pos hden_pos]
    -- Bound prefactor `|∏ c0 i|`
    have hc0_prod : |∏ i : Fin s, c0 i| ≤ B_prod * (d : ℝ) ^ m := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin s, |c0 i|
          ≤ ∏ i : Fin s, (M i * (Real.sqrt d) ^ (k i)) :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hc0_le i)
        _ = B_prod * ∏ i : Fin s, (Real.sqrt d) ^ (k i) := Finset.prod_mul_distrib
        _ = B_prod * (Real.sqrt d) ^ K := by rw [Finset.prod_pow_eq_pow_sum]
        _ = B_prod * (d : ℝ) ^ m := by
            rw [hK2m, pow_mul, Real.sq_sqrt (le_of_lt hd_pos)]
    -- Expand `stdGaussInt d (eval · Q)` via Laplacian and `crossOp`
    rw [stdGaussInt_homog_even hQ_hom2, abs_mul]
    have hinv_le1 : |((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹| ≤ 1 := by
      have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        nlinarith
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hpos
    rw [laplacian_iter_prod_harmonic (fun i => Gpoly (a i) (k i))
        (fun i => laplacian_Gpoly hd (a i) (k i)) m]
    -- Expand `∏ i, embedBlock i (Gpoly (a i) (k i))` as sum over `r : ∀ i, Fin (k i / 2 + 1)`
    let Lfun : (∀ i : Fin s, Fin (k i / 2 + 1)) → List (Fac s) := fun r =>
      (List.finRange s).flatMap (fun i =>
        List.replicate (k i - 2 * (r i).1) (.same i) ++ List.replicate (r i).1 (.quad i))
    have hexpand : (∏ i : Fin s, embedBlock i (Gpoly (a i) (k i))) =
        ∑ r : (∀ i : Fin s, Fin (k i / 2 + 1)),
          MvPolynomial.C (∏ i : Fin s, beta d (k i) (r i).1) * listPoly a (Lfun r) := by
      have hfac : ∀ i : Fin s, embedBlock i (Gpoly (a i) (k i)) =
          ∑ r : Fin (k i / 2 + 1),
            MvPolynomial.C (beta d (k i) r.1) *
              listPoly a (List.replicate (k i - 2 * r.1) (.same i) ++ List.replicate r.1 (.quad i)) := by
        intro i
        unfold Gpoly
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [map_mul, map_mul, embedBlock_C, map_pow, map_pow,
            embedBlock_linPoly i a, embedBlock_normSqPoly i a,
            listPoly_append, listPoly_replicate, listPoly_replicate, mul_assoc]
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.prod_mul_distrib, map_prod, listPoly_flatten_fin]
    have hcoeff_bound :
        |MvPolynomial.coeff 0 (diagMap (crossOp^[m] (∏ i : Fin s, embedBlock i (Gpoly (a i) (k i)))))| ≤
          C_terms * C_cross * δ ^ m := by
      rw [hexpand, crossOp_iter_sum, map_sum, MvPolynomial.coeff_sum]
      calc |∑ r : (∀ i : Fin s, Fin (k i / 2 + 1)),
              MvPolynomial.coeff 0 (diagMap (crossOp^[m]
                (MvPolynomial.C (∏ i : Fin s, beta d (k i) (r i).1) * listPoly a (Lfun r))))|
          ≤ ∑ r : (∀ i : Fin s, Fin (k i / 2 + 1)),
              |MvPolynomial.coeff 0 (diagMap (crossOp^[m]
                (MvPolynomial.C (∏ i : Fin s, beta d (k i) (r i).1) * listPoly a (Lfun r))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : (∀ i : Fin s, Fin (k i / 2 + 1)),
              (∏ i : Fin s, ((k i : ℝ) ^ 2 + 1) ^ (k i / 2)) * C_cross * δ ^ m := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [crossOp_iter_C_mul, map_mul, diagMap_C, MvPolynomial.coeff_C_mul, abs_mul]
            have hterm_wt := abs_coeff_zero_crossOp_iter hd hδ0 hδ1 hdδ a ha m (Lfun r)
            have hlen_le : (Lfun r).length ≤ K := by
              rw [length_flatten_fin]
              refine Finset.sum_le_sum (fun i _ => ?_)
              simp only [List.length_append, List.length_replicate]
              have hri : 2 * (r i).1 ≤ k i := by have := (r i).2; omega
              omega
            have hpow_cross : (4 * (s : ℝ) ^ 2 * (((Lfun r).length + 1 : ℕ) : ℝ) ^ 2) ^ m ≤ C_cross := by
              have hKm : m = K / 2 := by omega
              rw [hKm]
              dsimp only [C_cross]
              gcongr
            have hwt_calc : listWt d δ (Lfun r) =
                (∏ i : Fin s, (d : ℝ) ^ (r i).1) * δ ^ m := by
              rw [listWt_flatten_fin]
              have hfac_wt : ∀ i : Fin s,
                  listWt d δ (List.replicate (k i - 2 * (r i).1) (.same i) ++
                    List.replicate (r i).1 (.quad i)) =
                  (d : ℝ) ^ (r i).1 * (Real.sqrt δ) ^ (k i) := by
                intro i
                rw [listWt_append, listWt_replicate, listWt_replicate]
                simp only [facWt]
                have hri : 2 * (r i).1 ≤ k i := by have := (r i).2; omega
                rw [mul_pow]
                have hδsq : δ ^ (r i).1 = (Real.sqrt δ) ^ (2 * (r i).1) := by
                  rw [pow_mul, Real.sq_sqrt (le_of_lt hδ0)]
                rw [hδsq]
                calc (Real.sqrt δ) ^ (k i - 2 * (r i).1) * ((d : ℝ) ^ (r i).1 * (Real.sqrt δ) ^ (2 * (r i).1))
                    = (d : ℝ) ^ (r i).1 * ((Real.sqrt δ) ^ (k i - 2 * (r i).1) * (Real.sqrt δ) ^ (2 * (r i).1)) := by ring
                  _ = (d : ℝ) ^ (r i).1 * (Real.sqrt δ) ^ (k i - 2 * (r i).1 + 2 * (r i).1) := by rw [← pow_add]
                  _ = (d : ℝ) ^ (r i).1 * (Real.sqrt δ) ^ (k i) := by rw [Nat.sub_add_cancel hri]
              simp_rw [hfac_wt]
              rw [Finset.prod_mul_distrib]
              congr 1
              rw [Finset.prod_pow_eq_pow_sum]
              change (Real.sqrt δ) ^ K = δ ^ m
              rw [hK2m, pow_mul, Real.sq_sqrt (le_of_lt hδ0)]
            have hbeta_d : |∏ i : Fin s, beta d (k i) (r i).1| * (∏ i : Fin s, (d : ℝ) ^ (r i).1) ≤
                ∏ i : Fin s, ((k i : ℝ) ^ 2 + 1) ^ (k i / 2) := by
              rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
              have hri : 2 * (r i).1 ≤ k i := by have := (r i).2; omega
              have hri_le : (r i).1 ≤ k i / 2 := by omega
              have hab := abs_beta_le hd hri
              calc |beta d (k i) (r i).1| * (d : ℝ) ^ (r i).1
                  ≤ (((k i : ℝ) ^ 2) ^ (r i).1 * ((d : ℝ)⁻¹) ^ (r i).1) * (d : ℝ) ^ (r i).1 :=
                    mul_le_mul_of_nonneg_right hab (by positivity)
                _ = ((k i : ℝ) ^ 2) ^ (r i).1 * (((d : ℝ)⁻¹ * (d : ℝ)) ^ (r i).1) := by
                    rw [mul_assoc, ← mul_pow]
                _ = ((k i : ℝ) ^ 2) ^ (r i).1 := by
                    rw [inv_mul_cancel₀ (ne_of_gt hd_pos), one_pow, mul_one]
                _ ≤ ((k i : ℝ) ^ 2 + 1) ^ (r i).1 :=
                    pow_le_pow_left₀ (by positivity) (by linarith) _
                _ ≤ ((k i : ℝ) ^ 2 + 1) ^ (k i / 2) :=
                    pow_le_pow_right₀ (by nlinarith) hri_le
            calc |∏ i : Fin s, beta d (k i) (r i).1| *
                  |MvPolynomial.coeff 0 (diagMap (crossOp^[m] (listPoly a (Lfun r))))|
                ≤ |∏ i : Fin s, beta d (k i) (r i).1| *
                  ((4 * (s : ℝ) ^ 2 * (((Lfun r).length + 1 : ℕ) : ℝ) ^ 2) ^ m * listWt d δ (Lfun r)) :=
                  mul_le_mul_of_nonneg_left hterm_wt (abs_nonneg _)
              _ ≤ |∏ i : Fin s, beta d (k i) (r i).1| * (C_cross * listWt d δ (Lfun r)) := by
                  gcongr
                  exact le_of_lt (listWt_pos hd hδ0 (Lfun r))
              _ = (|∏ i : Fin s, beta d (k i) (r i).1| * (∏ i : Fin s, (d : ℝ) ^ (r i).1)) *
                    C_cross * δ ^ m := by
                  rw [hwt_calc]; ring
              _ ≤ (∏ i : Fin s, ((k i : ℝ) ^ 2 + 1) ^ (k i / 2)) * C_cross * δ ^ m := by
                  gcongr
        _ = C_terms * C_cross * δ ^ m := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
            simp only [Fintype.card_fin, Nat.cast_prod]
            dsimp only [C_terms]
            rw [Finset.prod_mul_distrib]
            ring
    have hpow_sδ : δ ^ m ≤ ((s : ℝ) * δ) ^ ((1 / 2 : ℝ) * ∑ i : Fin s, (k i : ℝ)) := by
      have hexp : (1 / 2 : ℝ) * ∑ i : Fin s, (k i : ℝ) = (m : ℝ) := by
        have hsum_cast : (∑ i : Fin s, (k i : ℝ)) = (K : ℝ) := by exact_mod_cast rfl
        rw [hsum_cast, hK2m]; push_cast; ring
      rw [hexp, Real.rpow_natCast]
      exact pow_le_pow_left₀ (le_of_lt hδ0) (le_mul_of_one_le_left (le_of_lt hδ0) hs_ge1) m
    have hC_ge : B_prod * C_terms * C_cross ≤ C := le_max_right _ _
    have hB_nn : 0 ≤ B_prod := Finset.prod_nonneg (fun i _ => le_of_lt (hM_pos i))
    have hCt_nn : 0 ≤ C_terms := Finset.prod_nonneg (fun _ _ => by positivity)
    have hCc_nn : 0 ≤ C_cross := by positivity
    calc |∏ i : Fin s, c0 i| *
          (|((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹| *
            |MvPolynomial.coeff 0 (diagMap (crossOp^[m] (∏ i : Fin s, embedBlock i (Gpoly (a i) (k i)))))| /
              stdGaussInt d (fun x => MvPolynomial.eval x ((normSqPoly d) ^ m)))
        ≤ (B_prod * (d : ℝ) ^ m) * (1 * (C_terms * C_cross * δ ^ m) / (d : ℝ) ^ m) := by
          refine mul_le_mul hc0_prod ?_ (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul hinv_le1 hcoeff_bound (abs_nonneg _) zero_le_one)
            (by positivity) hden_ge
      _ = B_prod * C_terms * C_cross * δ ^ m := by
          have hdm_ne : (d : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hd_pos)
          field_simp
      _ ≤ C * ((s : ℝ) * δ) ^ ((1 / 2 : ℝ) * ∑ i : Fin s, (k i : ℝ)) :=
          mul_le_mul hC_ge hpow_sδ (by positivity) (le_of_lt hC_pos)
  · -- Odd total degree `K = 2 * m + 1`
    have hQ_hom2 : Q.IsHomogeneous (2 * m + 1) := hmK ▸ hQ_hom
    rw [sphereProbability_integral_odd hd Q hQ_hom2, abs_zero, mul_zero]
    positivity

end MO431918

theorem OMA.solution : type_of% @OMA.S_mo_431918.main :=
  MO431918.main_theorem_proof

