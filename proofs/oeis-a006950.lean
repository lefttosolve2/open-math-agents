import OMAStatements.S_oeis_a006950

/-!
# Proof of OEIS A006950 (Gauss triangular-number identity with q ↦ -q)

We prove that the Euler product generating function `genPoly n` for A006950
satisfies the triangular-shift recurrence defining `col2`, via a purely
polynomial finite Jacobi triple product and Euler odd/distinct identity in `ℤ[X]`.
-/

namespace OMA_oeis_a006950

open Finset Polynomial OMA.S_oeis_a006950

/-! ### Part 1: Congruence modulo X^(N+1) in ℤ[X] -/

private def CongMod (N : ℕ) (f g : ℤ[X]) : Prop :=
  ∀ k ≤ N, f.coeff k = g.coeff k

private lemma CongMod.refl {N : ℕ} (f : ℤ[X]) : CongMod N f f :=
  fun _ _ => rfl

private lemma CongMod.symm {N : ℕ} {f g : ℤ[X]} (h : CongMod N f g) : CongMod N g f :=
  fun k hk => (h k hk).symm

private lemma CongMod.trans {N : ℕ} {f g h : ℤ[X]}
    (h1 : CongMod N f g) (h2 : CongMod N g h) : CongMod N f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma CongMod.mono {M N : ℕ} {f g : ℤ[X]} (hMN : M ≤ N) (h : CongMod N f g) :
    CongMod M f g :=
  fun k hk => h k (hk.trans hMN)

private lemma CongMod.add {N : ℕ} {f₁ g₁ f₂ g₂ : ℤ[X]}
    (h1 : CongMod N f₁ g₁) (h2 : CongMod N f₂ g₂) :
    CongMod N (f₁ + f₂) (g₁ + g₂) := by
  intro k hk
  simp [h1 k hk, h2 k hk]

private lemma CongMod.mul {N : ℕ} {f₁ g₁ f₂ g₂ : ℤ[X]}
    (h1 : CongMod N f₁ g₁) (h2 : CongMod N f₂ g₂) :
    CongMod N (f₁ * f₂) (g₁ * g₂) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma CongMod.sum {α : Type*} {N : ℕ} (s : Finset α) {f g : α → ℤ[X]}
    (h : ∀ i ∈ s, CongMod N (f i) (g i)) :
    CongMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CongMod.refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma CongMod.prod {α : Type*} {N : ℕ} (s : Finset α) {f g : α → ℤ[X]}
    (h : ∀ i ∈ s, CongMod N (f i) (g i)) :
    CongMod N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CongMod.refl _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma CongMod.of_mul_cancel {N : ℕ} {g f₁ f₂ : ℤ[X]}
    (hg : g.coeff 0 = 1) (h : CongMod N (g * f₁) (g * f₂)) :
    CongMod N f₁ f₂ := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff : (g * (f₁ - f₂)).coeff k = 0 := by
      rw [mul_sub, Polynomial.coeff_sub, h k hk, sub_self]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => g.coeff i * (f₁ - f₂).coeff j) k] at hcoeff
    rw [Finset.sum_range_succ'] at hcoeff
    have hrest : ∑ i ∈ range k, g.coeff (i + 1) * (f₁ - f₂).coeff (k - (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt : k - (i + 1) < k := by omega
      have hle : k - (i + 1) ≤ N := by omega
      rw [Polynomial.coeff_sub, ih _ hlt hle, sub_self, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, hg, one_mul, Polynomial.coeff_sub] at hcoeff
    omega

private lemma CongMod.X_pow_zero {N d : ℕ} (hd : N < d) :
    CongMod N ((X : ℤ[X]) ^ d) 0 := by
  intro k hk
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_zero, if_neg (by omega)]

private lemma CongMod.one_sub_X_pow {N d : ℕ} (hd : N < d) :
    CongMod N (1 - (X : ℤ[X]) ^ d) 1 := by
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma CongMod.one_add_X_pow {N d : ℕ} (hd : N < d) :
    CongMod N (1 + (X : ℤ[X]) ^ d) 1 := by
  intro k hk
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), add_zero]

private lemma CongMod.X_pow_mul_prod_one_sub {α : Type*} {N a : ℕ} (s : Finset α) (d : α → ℕ)
    (hd : ∀ i ∈ s, N < a + d i) :
    CongMod N ((X : ℤ[X]) ^ a * ∏ i ∈ s, (1 - (X : ℤ[X]) ^ d i)) ((X : ℤ[X]) ^ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact CongMod.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hstep : CongMod N
        ((X : ℤ[X]) ^ a * ((1 - (X : ℤ[X]) ^ d i) * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j)))
        ((X : ℤ[X]) ^ a * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j)) := by
      intro k hk
      have hring : (X : ℤ[X]) ^ a * ((1 - (X : ℤ[X]) ^ d i) * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j)) =
          (X : ℤ[X]) ^ a * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j) -
          (X : ℤ[X]) ^ (a + d i) * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j) := by
        rw [pow_add]; ring
      have hzero : ((X : ℤ[X]) ^ (a + d i) * ∏ j ∈ s, (1 - (X : ℤ[X]) ^ d j)).coeff k = 0 := by
        rw [Polynomial.coeff_X_pow_mul', if_neg]
        have := hd i (Finset.mem_insert_self i s)
        omega
      rw [hring, Polynomial.coeff_sub, hzero, sub_zero]
    exact hstep.trans (ih fun j hj => hd j (Finset.mem_insert_of_mem hj))

/-! ### Part 2: Finite Euler products P, Q and their relation to genPoly -/

private noncomputable def P (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, (1 + (X : ℤ[X]) ^ (2 * i + 1))

private noncomputable def Q (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, (1 - (X : ℤ[X]) ^ (2 * (i + 1)))

private lemma coeff_zero_Q (n : ℕ) : (Q n).coeff 0 = 1 := by
  unfold Q
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, ih, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
      if_neg (by omega), sub_zero]

private lemma Q_mul_genPoly_cong_P (n : ℕ) :
    CongMod n (Q n * genPoly n) (P n) := by
  have hprod : Q n * genPoly n =
      P n * ∏ i ∈ range n, (1 - (X : ℤ[X]) ^ (2 * (i + 1) * (n + 1))) := by
    unfold Q genPoly P
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hgeom : (1 - ((X : ℤ[X]) ^ (2 * (i + 1)))) *
        (∑ r ∈ range (n + 1), ((X : ℤ[X]) ^ (2 * (i + 1))) ^ r) =
        1 - ((X : ℤ[X]) ^ (2 * (i + 1))) ^ (n + 1) := by
      rw [mul_comm]
      exact geom_sum_mul_neg ((X : ℤ[X]) ^ (2 * (i + 1))) (n + 1)
    have hsum : ∑ r ∈ range (n + 1), (X : ℤ[X]) ^ (2 * (i + 1) * r) =
        ∑ r ∈ range (n + 1), ((X : ℤ[X]) ^ (2 * (i + 1))) ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_mul]
    rw [hsum]
    calc (1 - (X : ℤ[X]) ^ (2 * (i + 1))) *
            ((1 + (X : ℤ[X]) ^ (2 * i + 1)) * ∑ r ∈ range (n + 1), ((X : ℤ[X]) ^ (2 * (i + 1))) ^ r)
        = (1 + (X : ℤ[X]) ^ (2 * i + 1)) *
            ((1 - (X : ℤ[X]) ^ (2 * (i + 1))) * ∑ r ∈ range (n + 1), ((X : ℤ[X]) ^ (2 * (i + 1))) ^ r) := by ring
      _ = (1 + (X : ℤ[X]) ^ (2 * i + 1)) * (1 - ((X : ℤ[X]) ^ (2 * (i + 1))) ^ (n + 1)) := by rw [hgeom]
      _ = (1 + (X : ℤ[X]) ^ (2 * i + 1)) * (1 - (X : ℤ[X]) ^ (2 * (i + 1) * (n + 1))) := by rw [← pow_mul]
  rw [hprod]
  have h1 : CongMod n (∏ i ∈ range n, (1 - (X : ℤ[X]) ^ (2 * (i + 1) * (n + 1)))) 1 := by
    have := CongMod.prod (N := n) (range n)
      (f := fun i => 1 - (X : ℤ[X]) ^ (2 * (i + 1) * (n + 1)))
      (g := fun _ => 1) fun i _ => CongMod.one_sub_X_pow (N := n) (by nlinarith)
    simpa using this
  simpa only [mul_one] using (CongMod.refl (P n)).mul h1

private lemma genPoly_cong_of_le {k n : ℕ} (hkn : k ≤ n) :
    CongMod k (genPoly n) (genPoly k) := by
  have hPk : CongMod k (P n) (P k) := by
    unfold P
    rw [← Finset.prod_range_mul_prod_Ico _ hkn]
    have h1 : CongMod k (∏ i ∈ Ico k n, (1 + (X : ℤ[X]) ^ (2 * i + 1))) 1 := by
      have := CongMod.prod (N := k) (Ico k n) (f := fun i => 1 + (X : ℤ[X]) ^ (2 * i + 1))
        (g := fun _ => 1) fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact CongMod.one_add_X_pow (N := k) (by omega)
      simpa using this
    simpa only [mul_one] using (CongMod.refl _).mul h1
  have hQk : CongMod k (Q n) (Q k) := by
    unfold Q
    rw [← Finset.prod_range_mul_prod_Ico _ hkn]
    have h1 : CongMod k (∏ i ∈ Ico k n, (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) 1 := by
      have := CongMod.prod (N := k) (Ico k n) (f := fun i => 1 - (X : ℤ[X]) ^ (2 * (i + 1)))
        (g := fun _ => 1) fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact CongMod.one_sub_X_pow (N := k) (by omega)
      simpa using this
    simpa only [mul_one] using (CongMod.refl _).mul h1
  have h1 : CongMod k (Q k * genPoly n) (P k) :=
    ((hQk.symm.mul (CongMod.refl (genPoly n))).trans
      ((Q_mul_genPoly_cong_P n).mono hkn)).trans hPk
  exact CongMod.of_mul_cancel (coeff_zero_Q k) (h1.trans (Q_mul_genPoly_cong_P k).symm)

/-! ### Part 3: Finite Jacobi triple product in (ℤ[X])[Y] -/

private noncomputable def zVar : (ℤ[X])[X] := Polynomial.X

private noncomputable def qPow (k : ℕ) : (ℤ[X])[X] := Polynomial.C ((X : ℤ[X]) ^ k)

private noncomputable def facA (k : ℕ) : (ℤ[X])[X] := 1 + qPow (2 * k + 1) * zVar

private noncomputable def facB (k : ℕ) : (ℤ[X])[X] := zVar + qPow (2 * k + 1)

private noncomputable def prodA (M : ℕ) : (ℤ[X])[X] := ∏ k ∈ range M, facA k

private noncomputable def prodB (M : ℕ) : (ℤ[X])[X] := ∏ k ∈ range M, facB k

private noncomputable def F (M : ℕ) : (ℤ[X])[X] := prodA M * prodB M

private noncomputable def compQ2 (p : (ℤ[X])[X]) : (ℤ[X])[X] :=
  p.comp (qPow 2 * zVar)

private lemma coeff_compQ2 (p : (ℤ[X])[X]) (n : ℕ) :
    (compQ2 p).coeff n = (X : ℤ[X]) ^ (2 * n) * p.coeff n := by
  unfold compQ2 qPow zVar
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, mul_pow,
      ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h
      simp only [↓reduceIte]
      rw [← pow_mul, mul_comm]
    · have h' : n ≠ m := Ne.symm h
      simp [h, h']

private lemma facA_mul_facB (k : ℕ) :
    facA k * facB k =
      qPow (2 * k + 1) * zVar ^ 2 +
      Polynomial.C (1 + (X : ℤ[X]) ^ (4 * k + 2)) * zVar +
      qPow (2 * k + 1) := by
  unfold facA facB qPow zVar
  have hq : Polynomial.C ((X : ℤ[X]) ^ (2 * k + 1)) * Polynomial.C ((X : ℤ[X]) ^ (2 * k + 1)) =
      Polynomial.C ((X : ℤ[X]) ^ (4 * k + 2)) := by
    rw [← Polynomial.C_mul, ← pow_add]
    congr 2; omega
  rw [map_add, map_one]
  linear_combination hq * Polynomial.X

private lemma natDegree_F_le_and_coeff_top (M : ℕ) :
    (F M).natDegree ≤ 2 * M ∧ (F M).coeff (2 * M) = (X : ℤ[X]) ^ (M ^ 2) := by
  induction M with
  | zero =>
    simp [F, prodA, prodB]
  | succ M ih =>
    have hF : F (M + 1) = F M * (facA M * facB M) := by
      unfold F prodA prodB
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      ring
    have hfac := facA_mul_facB M
    have hdeg_fac : (facA M * facB M).natDegree ≤ 2 := by
      rw [hfac]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · unfold qPow zVar
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · unfold zVar
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · unfold qPow
        simp
    have hcoeff2 : (facA M * facB M).coeff 2 = (X : ℤ[X]) ^ (2 * M + 1) := by
      rw [hfac]
      unfold qPow zVar
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C]
      simp
    rw [hF]
    constructor
    · exact (Polynomial.natDegree_mul_le).trans (by omega)
    · rw [show 2 * (M + 1) = 2 * M + 2 by omega, Polynomial.coeff_mul,
        Finset.sum_eq_single (2 * M, 2)]
      · rw [ih.2, hcoeff2, ← pow_add]
        congr 1; ring
      · intro x hx hne
        have hsum : x.1 + x.2 = 2 * M + 2 := by simpa using hx
        by_cases h1 : 2 * M < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 h1), zero_mul]
        · have h2 : 2 < x.2 := by
            rcases x with ⟨x1, x2⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne
            simp only at hsum h1 ⊢
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_fac h2), mul_zero]
      · intro h
        exact absurd (by simp) h

private lemma F_palindromic (M : ℕ) :
    ∀ i ≤ 2 * M, (F M).coeff (2 * M - i) = (F M).coeff i := by
  induction M with
  | zero =>
    intro i hi
    interval_cases i
    rfl
  | succ M ih =>
    have hF : F (M + 1) = F M * (facA M * facB M) := by
      unfold F prodA prodB
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      ring
    have hdeg := (natDegree_F_le_and_coeff_top M).1
    have hzero : ∀ j, 2 * M < j → (F M).coeff j = 0 :=
      fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
    have hfac := facA_mul_facB M
    have hcoeff_mul : ∀ j, (F (M + 1)).coeff j =
        (X : ℤ[X]) ^ (2 * M + 1) * (if 2 ≤ j then (F M).coeff (j - 2) else 0) +
        (1 + (X : ℤ[X]) ^ (4 * M + 2)) * (if 1 ≤ j then (F M).coeff (j - 1) else 0) +
        (X : ℤ[X]) ^ (2 * M + 1) * (F M).coeff j := by
      intro j
      rw [hF, hfac, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      unfold qPow zVar
      have t1 : (F M * (Polynomial.C ((X : ℤ[X]) ^ (2 * M + 1)) * Polynomial.X ^ 2)).coeff j =
          (X : ℤ[X]) ^ (2 * M + 1) * (if 2 ≤ j then (F M).coeff (j - 2) else 0) := by
        rw [show F M * (Polynomial.C ((X : ℤ[X]) ^ (2 * M + 1)) * Polynomial.X ^ 2) =
            Polynomial.C ((X : ℤ[X]) ^ (2 * M + 1)) * (F M * Polynomial.X ^ 2) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      have t2 : (F M * (Polynomial.C (1 + (X : ℤ[X]) ^ (4 * M + 2)) * Polynomial.X)).coeff j =
          (1 + (X : ℤ[X]) ^ (4 * M + 2)) * (if 1 ≤ j then (F M).coeff (j - 1) else 0) := by
        rw [show F M * (Polynomial.C (1 + (X : ℤ[X]) ^ (4 * M + 2)) * Polynomial.X) =
            Polynomial.C (1 + (X : ℤ[X]) ^ (4 * M + 2)) * (F M * Polynomial.X ^ 1) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      have t3 : (F M * Polynomial.C ((X : ℤ[X]) ^ (2 * M + 1))).coeff j =
          (X : ℤ[X]) ^ (2 * M + 1) * (F M).coeff j := by
        rw [mul_comm, Polynomial.coeff_C_mul]
      rw [t1, t2, t3]
    intro i hi
    rw [hcoeff_mul (2 * (M + 1) - i), hcoeff_mul i]
    have hA : (if 2 ≤ 2 * (M + 1) - i then (F M).coeff (2 * (M + 1) - i - 2) else 0) =
        (F M).coeff i := by
      split_ifs with h
      · rw [show 2 * (M + 1) - i - 2 = 2 * M - i by omega]
        exact ih i (by omega)
      · symm; exact hzero i (by omega)
    have hB : (if 1 ≤ 2 * (M + 1) - i then (F M).coeff (2 * (M + 1) - i - 1) else 0) =
        (if 1 ≤ i then (F M).coeff (i - 1) else 0) := by
      split_ifs with h1 h2
      · rw [show 2 * (M + 1) - i - 1 = 2 * M - (i - 1) by omega]
        exact ih (i - 1) (by omega)
      · exact hzero _ (by omega)
      · symm; exact hzero _ (by omega)
      · rfl
    have hC : (F M).coeff (2 * (M + 1) - i) =
        (if 2 ≤ i then (F M).coeff (i - 2) else 0) := by
      split_ifs with h
      · rw [show 2 * (M + 1) - i = 2 * M - (i - 2) by omega]
        exact ih (i - 2) (by omega)
      · exact hzero _ (by omega)
    rw [hA, hB, hC]
    ring

private lemma functional_eq_F (m : ℕ) :
    (zVar + qPow (2 * m + 1)) * compQ2 (F (m + 1)) =
      qPow (2 * m + 1) * (1 + qPow (2 * m + 3) * zVar) * F (m + 1) := by
  have hA : facA 0 * compQ2 (prodA (m + 1)) = facA (m + 1) * prodA (m + 1) := by
    have hcomp : compQ2 (prodA (m + 1)) = ∏ k ∈ range (m + 1), facA (k + 1) := by
      unfold compQ2 prodA
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold facA qPow zVar
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, ← pow_add,
        show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
    rw [hcomp]
    calc facA 0 * ∏ k ∈ range (m + 1), facA (k + 1)
        = ∏ k ∈ range (m + 1 + 1), facA k := by rw [Finset.prod_range_succ' facA (m + 1), mul_comm]
      _ = facA (m + 1) * prodA (m + 1) := by
          unfold prodA
          rw [Finset.prod_range_succ, mul_comm]
  have hB : (zVar + qPow (2 * m + 1)) * compQ2 (prodB (m + 1)) =
      qPow (2 * m + 1) * facA 0 * prodB (m + 1) := by
    have hcomp : compQ2 (prodB (m + 1)) = qPow (2 * m + 1) * facA 0 * prodB m := by
      unfold compQ2 prodB
      rw [Polynomial.prod_comp, Finset.prod_range_succ']
      have h0 : (facB 0).comp (qPow 2 * zVar) = qPow 1 * facA 0 := by
        unfold facB facA qPow zVar
        simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, ← pow_add]
        simp [add_comm]
      have hrest : ∏ k ∈ range m, (facB (k + 1)).comp (qPow 2 * zVar) =
          qPow (2 * m) * ∏ k ∈ range m, facB k := by
        have hstep : ∀ k, (facB (k + 1)).comp (qPow 2 * zVar) = qPow 2 * facB k := by
          intro k
          unfold facB qPow zVar
          simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
          rw [mul_add (Polynomial.C ((X : ℤ[X]) ^ 2)), ← Polynomial.C_mul, ← pow_add,
            show 2 + (2 * k + 1) = 2 * (k + 1) + 1 by omega]
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        unfold qPow
        rw [← map_pow, ← pow_mul]
      rw [h0, hrest]
      have hq : qPow (2 * m) * qPow 1 = qPow (2 * m + 1) := by
        unfold qPow
        rw [← Polynomial.C_mul, ← pow_add]
      linear_combination hq * facA 0 * (∏ k ∈ range m, facB k)
    rw [hcomp]
    unfold prodB
    rw [Finset.prod_range_succ]
    unfold facB
    ring
  have hfac0_ne : facA 0 ≠ 0 := by
    intro h
    have hc := congr_arg (fun p => p.coeff 0) h
    unfold facA qPow zVar at hc
    simp at hc
  have hmul : facA 0 * ((zVar + qPow (2 * m + 1)) * compQ2 (F (m + 1))) =
      facA 0 * (qPow (2 * m + 1) * (1 + qPow (2 * m + 3) * zVar) * F (m + 1)) := by
    have hcompF : compQ2 (F (m + 1)) = compQ2 (prodA (m + 1)) * compQ2 (prodB (m + 1)) := by
      unfold compQ2 F
      exact Polynomial.mul_comp _ _ _
    rw [hcompF]
    have hfac_m1 : facA (m + 1) = 1 + qPow (2 * m + 3) * zVar := by
      unfold facA
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    unfold F
    calc facA 0 * ((zVar + qPow (2 * m + 1)) * (compQ2 (prodA (m + 1)) * compQ2 (prodB (m + 1))))
        = (facA 0 * compQ2 (prodA (m + 1))) * ((zVar + qPow (2 * m + 1)) * compQ2 (prodB (m + 1))) := by ring
      _ = (facA (m + 1) * prodA (m + 1)) * (qPow (2 * m + 1) * facA 0 * prodB (m + 1)) := by rw [hA, hB]
      _ = facA 0 * (qPow (2 * m + 1) * (1 + qPow (2 * m + 3) * zVar) * (prodA (m + 1) * prodB (m + 1))) := by
          rw [hfac_m1]; ring
  exact mul_left_cancel₀ hfac0_ne hmul

private lemma F_coeff_recurrence (m j : ℕ) (hj : j < m + 1) :
    (1 - (X : ℤ[X]) ^ (2 * (m + 1 + j + 1))) * (F (m + 1)).coeff (m + 1 + (j + 1)) =
      (X : ℤ[X]) ^ (2 * j + 1) * (1 - (X : ℤ[X]) ^ (2 * (m + 1 - j))) *
        (F (m + 1)).coeff (m + 1 + j) := by
  have heq := congr_arg (fun p => p.coeff (m + 1 + j + 1)) (functional_eq_F m)
  have hLHS : ((zVar + qPow (2 * m + 1)) * compQ2 (F (m + 1))).coeff (m + 1 + j + 1) =
      (X : ℤ[X]) ^ (2 * (m + 1 + j)) * (F (m + 1)).coeff (m + 1 + j) +
      (X : ℤ[X]) ^ (2 * m + 1) * (X : ℤ[X]) ^ (2 * (m + 1 + j + 1)) *
        (F (m + 1)).coeff (m + 1 + j + 1) := by
    rw [add_mul, Polynomial.coeff_add]
    unfold zVar qPow
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_compQ2, coeff_compQ2]
    ring
  have hRHS : (qPow (2 * m + 1) * (1 + qPow (2 * m + 3) * zVar) * F (m + 1)).coeff (m + 1 + j + 1) =
      (X : ℤ[X]) ^ (2 * m + 1) * (F (m + 1)).coeff (m + 1 + j + 1) +
      (X : ℤ[X]) ^ (2 * m + 1) * (X : ℤ[X]) ^ (2 * m + 3) *
        (F (m + 1)).coeff (m + 1 + j) := by
    have hring : qPow (2 * m + 1) * (1 + qPow (2 * m + 3) * zVar) * F (m + 1) =
        qPow (2 * m + 1) * F (m + 1) +
        qPow (2 * m + 1) * (qPow (2 * m + 3) * (zVar * F (m + 1))) := by ring
    rw [hring, Polynomial.coeff_add]
    unfold zVar qPow
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
    ring
  rw [hLHS, hRHS] at heq
  have hXne : (X : ℤ[X]) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hXne
  have hp1 : (X : ℤ[X]) ^ (2 * m + 1) * (X : ℤ[X]) ^ (2 * j + 1) =
      (X : ℤ[X]) ^ (2 * (m + 1 + j)) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (X : ℤ[X]) ^ (2 * m + 1) * (X : ℤ[X]) ^ (2 * j + 1) *
      (X : ℤ[X]) ^ (2 * (m + 1 - j)) =
      (X : ℤ[X]) ^ (2 * m + 1) * (X : ℤ[X]) ^ (2 * m + 3) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  linear_combination -heq - hp1 * (F (m + 1)).coeff (m + 1 + j) +
    hp2 * (F (m + 1)).coeff (m + 1 + j)

private lemma F_coeff_closed (m : ℕ) :
    ∀ d ≤ m + 1,
      (F (m + 1)).coeff (m + 1 + (m + 1 - d)) *
        ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (i + 1))) =
      (X : ℤ[X]) ^ ((m + 1 - d) ^ 2) *
        ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (m + 1 + (m + 1 - d) + i + 1))) := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, Finset.prod_range_zero, mul_one]
    rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega]
    exact (natDegree_F_le_and_coeff_top (m + 1)).2
  | succ d ih =>
    have hd' : d ≤ m + 1 := by omega
    set r := m + 1 - (d + 1)
    have hr_lt : r < m + 1 := by omega
    have hr1 : m + 1 - d = r + 1 := by omega
    have ih' := ih hd'
    rw [hr1] at ih'
    have hrec := F_coeff_recurrence m r hr_lt
    have hmr : m + 1 - r = d + 1 := by omega
    rw [hmr] at hrec
    have hprod_rhs :
        (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + 1))) *
          ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (m + 1 + (r + 1) + i + 1))) =
        ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1))) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show 2 * (m + 1 + (r + 1) + i + 1) = 2 * (m + 1 + r + (i + 1) + 1) by omega]
    have hprod_lhs :
        (1 - (X : ℤ[X]) ^ (2 * (d + 1))) * ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (i + 1))) =
        ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by
      rw [Finset.prod_range_succ, mul_comm]
    have hmul : (X : ℤ[X]) ^ (2 * r + 1) *
        ((F (m + 1)).coeff (m + 1 + r) * ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) =
        (X : ℤ[X]) ^ (2 * r + 1) *
        ((X : ℤ[X]) ^ (r ^ 2) * ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1)))) := by
      have hsq : (X : ℤ[X]) ^ (2 * r + 1) * (X : ℤ[X]) ^ (r ^ 2) = (X : ℤ[X]) ^ ((r + 1) ^ 2) := by
        rw [← pow_add]; congr 1; ring
      calc (X : ℤ[X]) ^ (2 * r + 1) *
            ((F (m + 1)).coeff (m + 1 + r) * ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1))))
          = ((X : ℤ[X]) ^ (2 * r + 1) * (1 - (X : ℤ[X]) ^ (2 * (d + 1))) *
              (F (m + 1)).coeff (m + 1 + r)) * ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by
              rw [← hprod_lhs]; ring
        _ = ((1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + 1))) * (F (m + 1)).coeff (m + 1 + (r + 1))) *
              ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by rw [← hrec]
        _ = (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + 1))) *
              ((F (m + 1)).coeff (m + 1 + (r + 1)) * ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) := by ring
        _ = (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + 1))) *
              ((X : ℤ[X]) ^ ((r + 1) ^ 2) *
                ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (m + 1 + (r + 1) + i + 1)))) := by rw [ih']
        _ = (X : ℤ[X]) ^ ((r + 1) ^ 2) *
              ((1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + 1))) *
                ∏ i ∈ range d, (1 - (X : ℤ[X]) ^ (2 * (m + 1 + (r + 1) + i + 1)))) := by ring
        _ = (X : ℤ[X]) ^ ((r + 1) ^ 2) *
              ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1))) := by rw [hprod_rhs]
        _ = (X : ℤ[X]) ^ (2 * r + 1) *
              ((X : ℤ[X]) ^ (r ^ 2) *
                ∏ i ∈ range (d + 1), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1)))) := by
              rw [← mul_assoc, hsq]
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hmul

private lemma F_coeff_mul_Q (m r : ℕ) (hr : r ≤ m + 1) :
    (F (m + 1)).coeff (m + 1 + r) * Q (m + 1) =
      (X : ℤ[X]) ^ (r ^ 2) *
        (∏ i ∈ Ico (m + 1 - r) (m + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) *
        (∏ i ∈ range (m + 1 - r), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1)))) := by
  have hc := F_coeff_closed m (m + 1 - r) (by omega)
  rw [show m + 1 - (m + 1 - r) = r by omega] at hc
  unfold Q
  rw [← Finset.prod_range_mul_prod_Ico (fun i => 1 - (X : ℤ[X]) ^ (2 * (i + 1)))
    (show m + 1 - r ≤ m + 1 by omega)]
  calc (F (m + 1)).coeff (m + 1 + r) *
        ((∏ i ∈ range (m + 1 - r), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) *
          (∏ i ∈ Ico (m + 1 - r) (m + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))))
      = ((F (m + 1)).coeff (m + 1 + r) *
          ∏ i ∈ range (m + 1 - r), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) *
          ∏ i ∈ Ico (m + 1 - r) (m + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by ring
    _ = ((X : ℤ[X]) ^ (r ^ 2) *
          ∏ i ∈ range (m + 1 - r), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1)))) *
          ∏ i ∈ Ico (m + 1 - r) (m + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by rw [hc]
    _ = (X : ℤ[X]) ^ (r ^ 2) *
          (∏ i ∈ Ico (m + 1 - r) (m + 1), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) *
          (∏ i ∈ range (m + 1 - r), (1 - (X : ℤ[X]) ^ (2 * (m + 1 + r + i + 1)))) := by ring

/-! ### Part 4: Specializing at q = X^2, z = -X to get Gauss identity -/

private noncomputable def T (M : ℕ) : ℤ[X] :=
  ∑ k ∈ range (M + 1), ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k

private noncomputable def errProd (M r : ℕ) : ℤ[X] :=
  (∏ i ∈ Ico (M - r) M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
  (∏ i ∈ range (M - r), (1 - (X : ℤ[X]) ^ (4 * (M + r + i + 1))))

private lemma eval_F_product (M : ℕ) :
    Polynomial.eval₂ (Polynomial.compRingHom ((X : ℤ[X]) ^ 2)) (-(X : ℤ[X])) (F M) =
      (-(X : ℤ[X])) ^ M * ∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (2 * i + 1)) := by
  set φ := Polynomial.eval₂RingHom (Polynomial.compRingHom ((X : ℤ[X]) ^ 2)) (-(X : ℤ[X]))
  change φ (F M) = _
  unfold F prodA prodB
  rw [map_mul, map_prod, map_prod, ← Finset.prod_mul_distrib]
  have hterm : ∀ k, φ (facA k) * φ (facB k) =
      (-(X : ℤ[X])) * ((1 - (X : ℤ[X]) ^ (4 * k + 1)) * (1 - (X : ℤ[X]) ^ (4 * k + 3))) := by
    intro k
    have hq : φ (qPow (2 * k + 1)) = (X : ℤ[X]) ^ (2 * (2 * k + 1)) := by
      change Polynomial.eval₂ (Polynomial.compRingHom ((X : ℤ[X]) ^ 2)) (-(X : ℤ[X]))
        (Polynomial.C ((X : ℤ[X]) ^ (2 * k + 1))) = _
      rw [Polynomial.eval₂_C]
      change ((X : ℤ[X]) ^ (2 * k + 1)).comp ((X : ℤ[X]) ^ 2) = _
      rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    have hz : φ zVar = -(X : ℤ[X]) := by
      change Polynomial.eval₂ (Polynomial.compRingHom ((X : ℤ[X]) ^ 2)) (-(X : ℤ[X])) Polynomial.X = _
      exact Polynomial.eval₂_X _ _
    have hA : φ (facA k) = 1 - (X : ℤ[X]) ^ (4 * k + 3) := by
      unfold facA
      rw [map_add, map_one, map_mul, hq, hz]
      have : (X : ℤ[X]) ^ (2 * (2 * k + 1)) * X = (X : ℤ[X]) ^ (4 * k + 3) := by
        rw [← pow_succ]; congr 1; omega
      linear_combination -this
    have hB : φ (facB k) = -X * (1 - (X : ℤ[X]) ^ (4 * k + 1)) := by
      unfold facB
      rw [map_add, hq, hz]
      have : X * (X : ℤ[X]) ^ (4 * k + 1) = (X : ℤ[X]) ^ (2 * (2 * k + 1)) := by
        rw [← pow_succ']; congr 1; omega
      linear_combination this
    rw [hA, hB]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  clear hterm φ
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 2 by omega,
      Finset.prod_range_succ (fun i => 1 - (X : ℤ[X]) ^ (2 * i + 1)),
      Finset.prod_range_succ (fun i => 1 - (X : ℤ[X]) ^ (2 * i + 1)),
      Finset.prod_range_succ (fun k => 1 - (X : ℤ[X]) ^ (4 * k + 1)),
      Finset.prod_range_succ (fun k => 1 - (X : ℤ[X]) ^ (4 * k + 3))]
    have h1 : 2 * (2 * M) + 1 = 4 * M + 1 := by omega
    have h2 : 2 * (2 * M + 1) + 1 = 4 * M + 3 := by omega
    rw [h1, h2]
    linear_combination (1 - (X : ℤ[X]) ^ (4 * M + 1)) * (1 - (X : ℤ[X]) ^ (4 * M + 3)) * ih

private lemma eval_F_sum (M : ℕ) :
    Polynomial.eval₂ (Polynomial.compRingHom ((X : ℤ[X]) ^ 2)) (-(X : ℤ[X])) (F M) =
      ∑ i ∈ range (2 * M + 1), ((F M).coeff i).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ i :=
  Polynomial.eval₂_eq_sum_range' (f := Polynomial.compRingHom ((X : ℤ[X]) ^ 2))
    (x := -(X : ℤ[X])) (lt_of_le_of_lt (natDegree_F_le_and_coeff_top M).1 (Nat.lt_succ_self _))

private lemma comp_X_sq_F_coeff_mul_Q (m r : ℕ) (hr : r ≤ m + 1) :
    ((F (m + 1)).coeff (m + 1 + r)).comp ((X : ℤ[X]) ^ 2) *
      (∏ i ∈ range (m + 1), (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) =
      (X : ℤ[X]) ^ (2 * r ^ 2) * errProd (m + 1) r := by
  have hsub : ∀ d : ℕ, (1 - (X : ℤ[X]) ^ (2 * d)).comp ((X : ℤ[X]) ^ 2) =
      1 - (X : ℤ[X]) ^ (4 * d) := by
    intro d
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    congr 2; omega
  have hQ : (Q (m + 1)).comp ((X : ℤ[X]) ^ 2) =
      ∏ i ∈ range (m + 1), (1 - (X : ℤ[X]) ^ (4 * (i + 1))) := by
    unfold Q
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => hsub (i + 1)
  rw [← hQ, ← Polynomial.mul_comp, F_coeff_mul_Q m r hr,
    Polynomial.mul_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
    Polynomial.prod_comp, Polynomial.prod_comp]
  unfold errProd
  rw [mul_assoc]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun i _ => hsub (i + 1)
  · refine Finset.prod_congr rfl fun i _ => hsub (m + 1 + r + i + 1)

private lemma gauss_core_cong (m : ℕ) :
    CongMod (m + 1)
      ((∏ i ∈ range (m + 1), (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
        (∏ i ∈ range (2 * (m + 1)), (1 - (X : ℤ[X]) ^ (2 * i + 1))))
      (T (m + 1)) := by
  set M := m + 1
  have hQ4_eq :
      (-(X : ℤ[X])) ^ M *
        ((∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
          (∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (2 * i + 1)))) =
      (-(X : ℤ[X])) ^ M *
        ((∑ r ∈ range (M + 1), ((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ (2 * r ^ 2 + r) * errProd M r) +
         (∑ s ∈ Ico 1 (M + 1), ((-1 : ℤ) ^ s : ℤ[X]) * (X : ℤ[X]) ^ (2 * s ^ 2 - s) * errProd M s)) := by
    have hev := (eval_F_product M).symm.trans (eval_F_sum M)
    have hmul := congr_arg (fun p => p * ∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) hev
    rw [Finset.sum_mul] at hmul
    have hsplit :
        ∑ i ∈ range (2 * M + 1),
          ((F M).coeff i).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ i *
            (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1)))) =
        (∑ r ∈ range (M + 1),
          ((F M).coeff (M + r)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M + r) *
            (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))) +
        (∑ s ∈ Ico 1 (M + 1),
          ((F M).coeff (M - s)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M - s) *
            (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))) := by
      rw [show 2 * M + 1 = M + (M + 1) by omega, Finset.sum_range_add, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => M - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro s hs; rw [Finset.mem_Ico] at hs
        exact ⟨M - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi
        rw [show M - (M - i) = i by omega]
    have hpart1 :
        ∑ r ∈ range (M + 1),
          ((F M).coeff (M + r)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M + r) *
            (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1)))) =
        (-(X : ℤ[X])) ^ M *
          ∑ r ∈ range (M + 1), ((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ (2 * r ^ 2 + r) * errProd M r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hcr := comp_X_sq_F_coeff_mul_Q m r (by omega)
      have hnegX : (-(X : ℤ[X])) ^ (M + r) = (-(X : ℤ[X])) ^ M * (((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ r) := by
        rw [pow_add]
        congr 1
        push_cast
        rw [← mul_pow]
        congr 1; ring
      calc ((F M).coeff (M + r)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M + r) *
              (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))
          = (((F M).coeff (M + r)).comp ((X : ℤ[X]) ^ 2) *
              (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))) * (-(X : ℤ[X])) ^ (M + r) := by ring
        _ = ((X : ℤ[X]) ^ (2 * r ^ 2) * errProd M r) *
              ((-(X : ℤ[X])) ^ M * (((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ r)) := by rw [hcr, hnegX]
        _ = (-(X : ℤ[X])) ^ M *
              (((-1 : ℤ) ^ r : ℤ[X]) * ((X : ℤ[X]) ^ (2 * r ^ 2) * (X : ℤ[X]) ^ r) * errProd M r) := by ring
        _ = (-(X : ℤ[X])) ^ M *
              (((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ (2 * r ^ 2 + r) * errProd M r) := by rw [← pow_add]
    have hpart2 :
        ∑ s ∈ Ico 1 (M + 1),
          ((F M).coeff (M - s)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M - s) *
            (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1)))) =
        (-(X : ℤ[X])) ^ M *
          ∑ s ∈ Ico 1 (M + 1), ((-1 : ℤ) ^ s : ℤ[X]) * (X : ℤ[X]) ^ (2 * s ^ 2 - s) * errProd M s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      have hpal : (F M).coeff (M - s) = (F M).coeff (M + s) := by
        have hp := F_palindromic M (M + s) (by omega)
        rw [show 2 * M - (M + s) = M - s by omega] at hp
        exact hp
      rw [hpal]
      have hcr := comp_X_sq_F_coeff_mul_Q m s (by omega)
      have hneg1 : ((-1 : ℤ[X]) ^ (M - s)) = (-1 : ℤ[X]) ^ M * (-1 : ℤ[X]) ^ s := by
        have h1 : (-1 : ℤ[X]) ^ (M - s) * (-1 : ℤ[X]) ^ s = (-1 : ℤ[X]) ^ M := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h2 : (-1 : ℤ[X]) ^ s * (-1 : ℤ[X]) ^ s = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℤ[X]) ^ (M - s)
            = (-1 : ℤ[X]) ^ (M - s) * ((-1 : ℤ[X]) ^ s * (-1 : ℤ[X]) ^ s) := by rw [h2, mul_one]
          _ = ((-1 : ℤ[X]) ^ (M - s) * (-1 : ℤ[X]) ^ s) * (-1 : ℤ[X]) ^ s := by ring
          _ = (-1 : ℤ[X]) ^ M * (-1 : ℤ[X]) ^ s := by rw [h1]
      have hpowX : (X : ℤ[X]) ^ (2 * s ^ 2) * (-(X : ℤ[X])) ^ (M - s) =
          (-(X : ℤ[X])) ^ M * (((-1 : ℤ) ^ s : ℤ[X]) * (X : ℤ[X]) ^ (2 * s ^ 2 - s)) := by
        rw [show -(X : ℤ[X]) = (-1 : ℤ[X]) * X by ring, mul_pow, mul_pow, hneg1]
        have hexp : (X : ℤ[X]) ^ (2 * s ^ 2) * (X : ℤ[X]) ^ (M - s) =
            (X : ℤ[X]) ^ M * (X : ℤ[X]) ^ (2 * s ^ 2 - s) := by
          rw [← pow_add, ← pow_add]
          congr 1
          have : s ≤ 2 * s ^ 2 := by nlinarith
          omega
        push_cast
        linear_combination (-1 : ℤ[X]) ^ M * (-1 : ℤ[X]) ^ s * hexp
      calc ((F M).coeff (M + s)).comp ((X : ℤ[X]) ^ 2) * (-(X : ℤ[X])) ^ (M - s) *
              (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))
          = (((F M).coeff (M + s)).comp ((X : ℤ[X]) ^ 2) *
              (∏ j ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (j + 1))))) * (-(X : ℤ[X])) ^ (M - s) := by ring
        _ = ((X : ℤ[X]) ^ (2 * s ^ 2) * errProd M s) * (-(X : ℤ[X])) ^ (M - s) := by rw [hcr]
        _ = ((X : ℤ[X]) ^ (2 * s ^ 2) * (-(X : ℤ[X])) ^ (M - s)) * errProd M s := by ring
        _ = (-(X : ℤ[X])) ^ M * (((-1 : ℤ) ^ s : ℤ[X]) * (X : ℤ[X]) ^ (2 * s ^ 2 - s) * errProd M s) := by
            rw [hpowX]; ring
    rw [hsplit, hpart1, hpart2, ← mul_add] at hmul
    linear_combination hmul
  have hnegX_ne : (-(X : ℤ[X])) ^ M ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Polynomial.X_ne_zero)
  have hexact := mul_left_cancel₀ hnegX_ne hQ4_eq
  rw [hexact]
  have herr : ∀ a s, s ≤ M → 2 * s ^ 2 - s ≤ a →
      CongMod M ((X : ℤ[X]) ^ a * errProd M s) ((X : ℤ[X]) ^ a) := by
    intro a s hs ha
    unfold errProd
    rw [← mul_assoc]
    have h1 : CongMod M
        ((X : ℤ[X]) ^ a * ∏ i ∈ Ico (M - s) M, (1 - (X : ℤ[X]) ^ (4 * (i + 1))))
        ((X : ℤ[X]) ^ a) := by
      refine CongMod.X_pow_mul_prod_one_sub (N := M) _ _ fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hstep : M < (2 * s ^ 2 - s) + 4 * (M - s + 1) := by
        rcases s with _ | _ | _ | s
        · omega
        · omega
        · omega
        · have : 5 * (s + 1 + 1 + 1) ≤ 2 * (s + 1 + 1 + 1) ^ 2 := by nlinarith
          omega
      omega
    have h2 : CongMod M
        ((X : ℤ[X]) ^ a * ∏ i ∈ range (M - s), (1 - (X : ℤ[X]) ^ (4 * (M + s + i + 1))))
        ((X : ℤ[X]) ^ a) := by
      refine CongMod.X_pow_mul_prod_one_sub (N := M) _ _ fun i _ => by omega
    exact (h1.mul (CongMod.refl _)).trans h2
  have hsum1 : CongMod M
      (∑ r ∈ range (M + 1), ((-1 : ℤ) ^ r : ℤ[X]) * (X : ℤ[X]) ^ (2 * r ^ 2 + r) * errProd M r)
      (∑ r ∈ range (M + 1), ((-1 : ℤ) ^ tri (2 * r) : ℤ[X]) * (X : ℤ[X]) ^ tri (2 * r)) := by
    refine CongMod.sum _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    have htri : tri (2 * r) = 2 * r ^ 2 + r := by
      unfold tri
      have : 2 * r * (2 * r + 1) = 2 * (2 * r ^ 2 + r) := by ring
      omega
    have hsign : (((-1 : ℤ) : ℤ[X]) ^ tri (2 * r)) = ((-1 : ℤ) : ℤ[X]) ^ r := by
      rw [htri, pow_add, show 2 * r ^ 2 = 2 * (r ^ 2) by ring, pow_mul]
      norm_num
    rw [hsign, htri, mul_assoc]
    exact (CongMod.refl _).mul (herr _ r (by omega) (by omega))
  have hsum2 : CongMod M
      (∑ s ∈ Ico 1 (M + 1), ((-1 : ℤ) ^ s : ℤ[X]) * (X : ℤ[X]) ^ (2 * s ^ 2 - s) * errProd M s)
      (∑ s ∈ Ico 1 (M + 1), ((-1 : ℤ) ^ tri (2 * s - 1) : ℤ[X]) * (X : ℤ[X]) ^ tri (2 * s - 1)) := by
    refine CongMod.sum _ fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have htri : tri (2 * s - 1) = 2 * s ^ 2 - s := by
      unfold tri
      have h1 : 2 * s - 1 + 1 = 2 * s := by omega
      rw [h1]
      have h2 : (2 * s - 1) * (2 * s) = 2 * (2 * s ^ 2 - s) := by
        zify [show 1 ≤ 2 * s by omega, show s ≤ 2 * s ^ 2 by nlinarith]
        ring
      omega
    have hsign : (((-1 : ℤ) : ℤ[X]) ^ tri (2 * s - 1)) = ((-1 : ℤ) : ℤ[X]) ^ s := by
      rw [htri]
      have h1 : ((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2 - s) * ((-1 : ℤ) : ℤ[X]) ^ s =
          ((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2) := by
        rw [← pow_add, Nat.sub_add_cancel (by nlinarith)]
      have h2 : ((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2) = 1 := by
        rw [pow_mul]; norm_num
      have h3 : ((-1 : ℤ) : ℤ[X]) ^ s * ((-1 : ℤ) : ℤ[X]) ^ s = 1 := by
        rw [← mul_pow]; norm_num
      calc ((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2 - s)
          = ((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2 - s) * (((-1 : ℤ) : ℤ[X]) ^ s * ((-1 : ℤ) : ℤ[X]) ^ s) := by
              rw [h3, mul_one]
        _ = (((-1 : ℤ) : ℤ[X]) ^ (2 * s ^ 2 - s) * ((-1 : ℤ) : ℤ[X]) ^ s) * ((-1 : ℤ) : ℤ[X]) ^ s := by ring
        _ = ((-1 : ℤ) : ℤ[X]) ^ s := by rw [h1, h2, one_mul]
    rw [hsign, htri, mul_assoc]
    exact (CongMod.refl _).mul (herr _ s (by omega) le_rfl)
  have hcombine :
      (∑ r ∈ range (M + 1), ((-1 : ℤ) ^ tri (2 * r) : ℤ[X]) * (X : ℤ[X]) ^ tri (2 * r)) +
      (∑ s ∈ Ico 1 (M + 1), ((-1 : ℤ) ^ tri (2 * s - 1) : ℤ[X]) * (X : ℤ[X]) ^ tri (2 * s - 1)) =
      ∑ k ∈ range (2 * M + 1), ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k := by
    set g : ℕ → ℤ[X] := fun k => ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k
    change (∑ r ∈ range (M + 1), g (2 * r)) + (∑ s ∈ Ico 1 (M + 1), g (2 * s - 1)) =
      ∑ k ∈ range (2 * M + 1), g k
    have hshift : ∑ s ∈ Ico 1 (M + 1), g (2 * s - 1) = ∑ r ∈ range M, g (2 * r + 1) := by
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨r + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro s hs; rw [Finset.mem_Ico] at hs
        congr 1; omega
    rw [hshift]
    clear hshift hQ4_eq hexact herr hsum1 hsum2 hnegX_ne
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega,
        Finset.sum_range_succ g, Finset.sum_range_succ g,
        Finset.sum_range_succ (fun r => g (2 * r)),
        Finset.sum_range_succ (fun r => g (2 * r + 1)), ← ih]
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1]
      ring
  have htrunc : CongMod M
      (∑ k ∈ range (2 * M + 1), ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k)
      (T M) := by
    unfold T
    rw [← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ 2 * M + 1 by omega)]
    have htail : CongMod M
        (∑ k ∈ Ico (M + 1) (2 * M + 1), ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k) 0 := by
      have := CongMod.sum (N := M) (Ico (M + 1) (2 * M + 1))
        (f := fun k => ((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k)
        (g := fun _ => 0) fun k hk => by
          rw [Finset.mem_Ico] at hk
          have htri_gt : M < tri k := by
            unfold tri
            have : 2 * M + 2 ≤ k * (k + 1) := by nlinarith
            omega
          simpa only [mul_zero] using (CongMod.refl _).mul (CongMod.X_pow_zero (N := M) htri_gt)
      simpa using this
    simpa only [add_zero] using (CongMod.refl _).add htail
  refine (hsum1.add hsum2).trans ?_
  rw [hcombine]
  exact htrunc

/-! ### Part 5: Euler finite identity and final recurrence for a n -/

private lemma euler_finite_identity (M : ℕ) :
    P M * ((∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
      (∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1)))) =
      Q M * ∏ i ∈ Ico M (2 * M), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by
  have hsplit_prod : ∀ f : ℕ → ℤ[X],
      (∏ i ∈ range M, f (2 * i + 1)) * (∏ i ∈ range M, f (2 * (i + 1))) =
      ∏ i ∈ range (2 * M), f (i + 1) := by
    intro f
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega,
        Finset.prod_range_succ (fun i => f (i + 1)),
        Finset.prod_range_succ (fun i => f (i + 1)),
        Finset.prod_range_succ (fun i => f (2 * i + 1)),
        Finset.prod_range_succ (fun i => f (2 * (i + 1)))]
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1]
      linear_combination f (2 * k + 1) * f (2 * (k + 1)) * ih
  have hQ4 : ∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1))) =
      Q M * ∏ i ∈ range M, (1 + (X : ℤ[X]) ^ (2 * (i + 1))) := by
    unfold Q
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h4 : (X : ℤ[X]) ^ (4 * (i + 1)) = ((X : ℤ[X]) ^ (2 * (i + 1))) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [h4]; ring
  have hplus : P M * ∏ i ∈ range M, (1 + (X : ℤ[X]) ^ (2 * (i + 1))) =
      ∏ i ∈ range (2 * M), (1 + (X : ℤ[X]) ^ (i + 1)) :=
    hsplit_prod (fun k => 1 + (X : ℤ[X]) ^ k)
  have hminus : (∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1))) * Q M =
      ∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (i + 1)) :=
    hsplit_prod (fun k => 1 - (X : ℤ[X]) ^ k)
  have hdiff : (∏ i ∈ range (2 * M), (1 + (X : ℤ[X]) ^ (i + 1))) *
      (∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (i + 1))) =
      ∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : (X : ℤ[X]) ^ (2 * (i + 1)) = ((X : ℤ[X]) ^ (i + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [h2]; ring
  calc P M * ((∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
          (∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1))))
      = (P M * ∏ i ∈ range M, (1 + (X : ℤ[X]) ^ (2 * (i + 1)))) *
          ((∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1))) * Q M) := by rw [hQ4]; ring
    _ = (∏ i ∈ range (2 * M), (1 + (X : ℤ[X]) ^ (i + 1))) *
          (∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (i + 1))) := by rw [hplus, hminus]
    _ = ∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := hdiff
    _ = Q M * ∏ i ∈ Ico M (2 * M), (1 - (X : ℤ[X]) ^ (2 * (i + 1))) := by
        unfold Q
        exact (Finset.prod_range_mul_prod_Ico _ (by omega)).symm

private lemma T_mul_genPoly_cong_one (m : ℕ) :
    CongMod (m + 1) (T (m + 1) * genPoly (m + 1)) 1 := by
  set M := m + 1
  have hodd_trunc : CongMod M
      (∏ i ∈ range (2 * M), (1 - (X : ℤ[X]) ^ (2 * i + 1)))
      (∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1))) := by
    rw [← Finset.prod_range_mul_prod_Ico _ (show M ≤ 2 * M by omega)]
    have h1 : CongMod M (∏ i ∈ Ico M (2 * M), (1 - (X : ℤ[X]) ^ (2 * i + 1))) 1 := by
      have := CongMod.prod (N := M) (Ico M (2 * M))
        (f := fun i => 1 - (X : ℤ[X]) ^ (2 * i + 1))
        (g := fun _ => 1) fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact CongMod.one_sub_X_pow (N := M) (by omega)
      simpa using this
    simpa only [mul_one] using (CongMod.refl _).mul h1
  have hPT_Q : CongMod M (P M * T M) (Q M) := by
    have h1 : CongMod M (P M * T M)
        (P M * ((∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (4 * (i + 1)))) *
          (∏ i ∈ range M, (1 - (X : ℤ[X]) ^ (2 * i + 1))))) :=
      (CongMod.refl (P M)).mul
        ((gauss_core_cong m).symm.trans ((CongMod.refl _).mul hodd_trunc))
    rw [euler_finite_identity M] at h1
    have h2 : CongMod M (∏ i ∈ Ico M (2 * M), (1 - (X : ℤ[X]) ^ (2 * (i + 1)))) 1 := by
      have := CongMod.prod (N := M) (Ico M (2 * M))
        (f := fun i => 1 - (X : ℤ[X]) ^ (2 * (i + 1)))
        (g := fun _ => 1) fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact CongMod.one_sub_X_pow (N := M) (by omega)
      simpa using this
    exact h1.trans (by simpa only [mul_one] using (CongMod.refl (Q M)).mul h2)
  have hQT : CongMod M (Q M * (T M * genPoly M)) (Q M * 1) := by
    have h1 : CongMod M (Q M * (T M * genPoly M)) (T M * (Q M * genPoly M)) := by
      rw [show Q M * (T M * genPoly M) = T M * (Q M * genPoly M) by ring]
      exact CongMod.refl _
    have h2 : CongMod M (T M * (Q M * genPoly M)) (T M * P M) :=
      (CongMod.refl (T M)).mul (Q_mul_genPoly_cong_P M)
    have h3 : CongMod M (T M * P M) (Q M * 1) := by
      rw [mul_comm (T M) (P M), mul_one]
      exact hPT_Q
    exact (h1.trans h2).trans h3
  exact CongMod.of_mul_cancel (coeff_zero_Q M) hQT

private lemma a_recurrence (n : ℕ) :
    a (n + 1) = ∑ j ∈ range (n + 1),
      if 0 < tri (j + 1) ∧ tri (j + 1) ≤ n + 1 then
        sign (j + 1) * a (n + 1 - tri (j + 1)) else 0 := by
  have h0 : (T (n + 1) * genPoly (n + 1)).coeff (n + 1) = 0 := by
    rw [T_mul_genPoly_cong_one n (n + 1) le_rfl, Polynomial.coeff_one]
    simp
  unfold T at h0
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff] at h0
  have hterm : ∀ k ∈ range (n + 2),
      (((-1 : ℤ) ^ tri k : ℤ[X]) * (X : ℤ[X]) ^ tri k * genPoly (n + 1)).coeff (n + 1) =
      if tri k ≤ n + 1 then (-1 : ℤ) ^ tri k * a (n + 1 - tri k) else 0 := by
    intro k _
    have hc : (((-1 : ℤ) : ℤ[X]) ^ tri k) = Polynomial.C ((-1 : ℤ) ^ tri k) := by simp
    rw [mul_assoc, hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · congr 1
      unfold a
      exact genPoly_cong_of_le (show n + 1 - tri k ≤ n + 1 by omega) _ le_rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at h0
  have hzero : (if tri 0 ≤ n + 1 then (-1 : ℤ) ^ tri 0 * a (n + 1 - tri 0) else 0) = a (n + 1) := by
    simp [tri]
  rw [hzero] at h0
  have hneg : a (n + 1) = -(∑ j ∈ range (n + 1),
      if tri (j + 1) ≤ n + 1 then (-1 : ℤ) ^ tri (j + 1) * a (n + 1 - tri (j + 1)) else 0) := by
    linarith
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpos : 0 < tri (j + 1) := by
    unfold tri
    have : 2 ≤ (j + 1) * (j + 1 + 1) := by nlinarith
    omega
  simp only [hpos, true_and]
  split_ifs
  · unfold sign; ring
  · simp

private lemma a_eq_col2 (n : ℕ) : a n = col2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [a, genPoly, col2]
    | succ n =>
      rw [a_recurrence n, col2]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [ih _ (by omega)]
      · rfl

end OMA_oeis_a006950

theorem OMA.solution : type_of% @OMA.S_oeis_a006950.main := by
  refine ⟨?_, fun n => ⟨?_, ?_, OMA_oeis_a006950.a_eq_col2 n⟩⟩
  · rw [OMA_oeis_a006950.a_eq_col2 0]
    simp [OMA.S_oeis_a006950.col2]
  · rw [OMA_oeis_a006950.a_eq_col2 (n + 1), OMA.S_oeis_a006950.col2]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold OMA.S_oeis_a006950.entry
    have hpos : 0 < OMA.S_oeis_a006950.tri (j + 1) := by
      unfold OMA.S_oeis_a006950.tri
      have : 2 ≤ (j + 1) * (j + 1 + 1) := by nlinarith
      omega
    simp [hpos]
  · rw [OMA_oeis_a006950.a_eq_col2 n]
    simp [OMA.S_oeis_a006950.entry, OMA.S_oeis_a006950.tri, OMA.S_oeis_a006950.sign]
