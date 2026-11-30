import OMAStatements.S_oeis_a249120

namespace OMA.Aux249120

/-- Triangular numbers by recursion. -/
def tri : ℕ → ℕ
  | 0 => 0
  | (k+1) => tri k + (k+1)

section PartA
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def Q (q : R) : ℕ → R[X]
  | 0 => 1 - X
  | (n+1) => Q q n * (1 - C (q^(n+1)) * X) * (X - C (q^(n+1)))

noncomputable def S (q : R) : ℕ → R[X]
  | 0 => 1
  | (n+1) => S q n * (1 - C (q^(n+1)) * X) * (X - C (q^(n+1)))

theorem comp_coeff (a : R) (p : R[X]) (j : ℕ) :
    (p.comp (C a * X)).coeff j = a ^ j * p.coeff j := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p r hp hr
    rw [add_comp, coeff_add, coeff_add, hp, hr, mul_add]
  · intro n c
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

theorem Q_feq (q : R) (n : ℕ) :
    (X - C (q^n)) * (Q q n).comp (C q * X)
      = -(C (q^n) * ((1 - C (q^(n+1)) * X) * Q q n)) := by
  induction n with
  | zero =>
    simp only [Q, pow_zero, zero_add, pow_one, map_one, sub_comp, one_comp, X_comp]
    ring
  | succ n ih =>
    have h : (Q q (n+1)).comp (C q * X) = (Q q n).comp (C q * X)
        * (1 - C (q^(n+1)) * (C q * X)) * (C q * X - C (q^(n+1))) := by
      simp [Q]
    rw [h]
    simp only [Q, map_pow] at ih ⊢
    linear_combination (C q * (X - (C q)^(n+1)) * (1 - (C q)^(n+1+1) * X)) * ih

theorem raw (q : R) (n j : ℕ) :
    q^j * (Q q n).coeff j - q^n * (q^(j+1) * (Q q n).coeff (j+1))
      = -(q^n * ((Q q n).coeff (j+1) - q^(n+1) * (Q q n).coeff j)) := by
  have h := congrArg (fun p => p.coeff (j+1)) (Q_feq q n)
  simp only [sub_mul, mul_sub, one_mul, coeff_sub, coeff_neg, coeff_X_mul, coeff_C_mul,
    comp_coeff, mul_assoc] at h
  linear_combination h

theorem seq_mod (q : R) (n : ℕ) (s : ℕ → R)
    (hs : ∀ k, k < n → (1 - q^(n+k+2)) * s (k+1) = -(q^(k+1) * s k) + q^(n+1) * s k) :
    ∀ k, k ≤ n → q^(n+1) ∣ s k - (-1)^k * q^(tri k) * s 0 := by
  intro k
  induction k with
  | zero => intro _; simp [tri]
  | succ k ih =>
    intro hk
    obtain ⟨c, hc⟩ := ih (by omega)
    refine ⟨-(q^(k+1)) * c + (q^(k+1) * s (k+1) + s k), ?_⟩
    have h := hs k (by omega)
    simp only [tri]
    linear_combination h + (-(q^(k+1))) * hc

theorem seq_exact (q : R) (n : ℕ) (s : ℕ → R)
    (hs : ∀ k, k < n → (1 - q^(n+k+2)) * s (k+1) = -(q^(k+1) * s k) + q^(n+1) * s k) :
    ∀ k, k ≤ n → s k * ∏ i ∈ Finset.range k, (1 - q^(n+i+2))
      = (-1)^k * (∏ i ∈ Finset.range k, (q^(i+1) - q^(n+1))) * s 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := hs k (by omega)
    have e := ih (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    linear_combination (∏ i ∈ Finset.range k, (1 - q^(n+i+2))) * h + (-(q^(k+1) - q^(n+1))) * e

theorem prod_pow_tri (q : R) (n : ℕ) : ∏ i ∈ Finset.range n, q^(i+1) = q^(tri n) := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [Finset.prod_range_succ, ih, tri, ← pow_add]

theorem prodN (q : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (q^(i+1) - q^(n+1))
      = q^(tri n) * ∏ i ∈ Finset.range n, (1 - q^(i+1)) := by
  rw [← prod_pow_tri q n, ← Finset.prod_range_reflect (fun i => 1 - q^(i+1)) n,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have e : i + 1 + (n - 1 - i + 1) = n + 1 := by omega
  show q^(i+1) - q^(n+1) = q^(i+1) * (1 - q^(n - 1 - i + 1))
  rw [mul_sub, mul_one, ← pow_add, e]

theorem prodD_mod (q : R) (n k : ℕ) :
    q^(n+1) ∣ ∏ i ∈ Finset.range k, (1 - q^(n+i+2)) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.prod_range_succ]
    exact ⟨c * (1 - q^(n+k+2)) - q^(k+1), by linear_combination (1 - q^(n+k+2)) * hc⟩

theorem Q_eq_S (q : R) (n : ℕ) : Q q n = (1 - X) * S q n := by
  induction n with
  | zero => simp [Q, S]
  | succ n ih => rw [Q, S, ih]; ring

theorem S_eval_one (q : R) (n : ℕ) :
    (S q n).eval 1 = (∏ i ∈ Finset.range n, (1 - q^(i+1)))^2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S, eval_mul, eval_mul, ih, Finset.prod_range_succ]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring

theorem Q_deriv (q : R) (n : ℕ) :
    (derivative (Q q n)).eval 1 = -(∏ i ∈ Finset.range n, (1 - q^(i+1)))^2 := by
  rw [Q_eq_S, ← S_eval_one, derivative_mul]
  simp

theorem Q_coeff_zero (q : R) (n : ℕ) : (Q q n).coeff 0 = (-1)^n * q^(tri n) := by
  rw [coeff_zero_eq_eval_zero]
  induction n with
  | zero => simp [Q, tri]
  | succ n ih =>
    rw [Q, eval_mul, eval_mul, ih, tri]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring

theorem Q_natDegree (q : R) (n : ℕ) : (Q q n).natDegree ≤ 2*n+1 := by
  induction n with
  | zero =>
    rw [Q]
    have h : (1 - X : R[X]).natDegree ≤ 1 := by compute_degree
    exact h.trans (by norm_num)
  | succ n ih =>
    rw [Q]
    have h1 : (1 - C (q^(n+1)) * X : R[X]).natDegree ≤ 1 := by compute_degree
    have h2 : (X - C (q^(n+1)) : R[X]).natDegree ≤ 1 := by compute_degree
    have e1 : (Q q n * (1 - C (q^(n+1)) * X) * (X - C (q^(n+1)))).natDegree
        ≤ (Q q n * (1 - C (q^(n+1)) * X)).natDegree + (X - C (q^(n+1)) : R[X]).natDegree :=
      natDegree_mul_le
    have e2 : (Q q n * (1 - C (q^(n+1)) * X)).natDegree
        ≤ (Q q n).natDegree + (1 - C (q^(n+1)) * X : R[X]).natDegree :=
      natDegree_mul_le
    omega

theorem Q_deriv_sum (q : R) (n : ℕ) :
    (derivative (Q q n)).eval 1
      = ∑ j ∈ Finset.range (2*n+2), (Q q n).coeff j * (j : R) := by
  have h := (Q q n).as_sum_range' (2*n+2) (by have := Q_natDegree q n; omega)
  conv_lhs => rw [h]
  simp [derivative_monomial, eval_finset_sum, eval_monomial]

theorem beta_rec (q : R) (hq : q ≠ 0) (n k : ℕ) (hk : k < n) :
    (1 - q^(n+k+2)) * (Q q n).coeff (n-(k+1))
      = -(q^(k+1) * (Q q n).coeff (n-k)) + q^(n+1) * (Q q n).coeff (n-k) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k + 1 := ⟨n - k - 1, by omega⟩
  have e1 : j + k + 1 - (k+1) = j := by omega
  have e2 : j + k + 1 - k = j + 1 := by omega
  rw [e1, e2]
  have h := raw q (j+k+1) j
  apply mul_left_cancel₀ (pow_ne_zero j hq)
  linear_combination h

theorem gamma_rec (q : R) (hq : q ≠ 0) (n k : ℕ) :
    (1 - q^(n+k+2)) * (Q q n).coeff (n+1+(k+1))
      = -(q^(k+1) * (Q q n).coeff (n+1+k)) + q^(n+1) * (Q q n).coeff (n+1+k) := by
  have h := raw q n (n+1+k)
  rw [show n+1+(k+1) = n+1+k+1 from rfl]
  apply mul_left_cancel₀ (pow_ne_zero n hq)
  linear_combination h

theorem base_rel (q : R) (hq : q ≠ 0) (n : ℕ) :
    (Q q n).coeff n + (Q q n).coeff (n+1)
      = q^(n+1) * ((Q q n).coeff n + (Q q n).coeff (n+1)) := by
  have h := raw q n n
  apply mul_left_cancel₀ (pow_ne_zero n hq)
  linear_combination h

/-- Jacobi's identity `∏ (1-q^i)^3 = ∑ (-1)^k (2k+1) q^(k(k+1)/2)` modulo `q^(n+1)`. -/
theorem jacobi_mod (q : R) (hq : q ≠ 0) (n : ℕ) :
    q^(n+1) ∣ (∏ i ∈ Finset.range n, (1 - q^(i+1)))^3
      - ∑ k ∈ Finset.range (n+1), (-1)^k * ((2*k+1 : ℕ) : R) * q^(tri k) := by
  have hβ := seq_mod q n (fun k => (Q q n).coeff (n-k)) (fun k hk => beta_rec q hq n k hk)
  have hγ := seq_mod q n (fun k => (Q q n).coeff (n+1+k)) (fun k _ => gamma_rec q hq n k)
  have hex := seq_exact q n (fun k => (Q q n).coeff (n-k))
    (fun k hk => beta_rec q hq n k hk) n le_rfl
  simp only [Nat.sub_self, Nat.sub_zero, add_zero] at hβ hγ hex
  rw [Q_coeff_zero, prodN] at hex
  have hne : (-1 : R)^n * q^(tri n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hq)
  have hD : ∏ i ∈ Finset.range n, (1 - q^(n+i+2))
      = (∏ i ∈ Finset.range n, (1 - q^(i+1))) * (Q q n).coeff n := by
    apply mul_left_cancel₀ hne
    linear_combination hex
  obtain ⟨d, hd⟩ := prodD_mod q n n
  have h0 := base_rel q hq n
  have hsum : -(∏ i ∈ Finset.range n, (1 - q^(i+1)))^2
      = ∑ k ∈ Finset.range (n+1), ((Q q n).coeff (n-k) * ((n-k : ℕ) : R)
          + (Q q n).coeff (n+1+k) * ((n+1+k : ℕ) : R)) := by
    rw [← Q_deriv, Q_deriv_sum, show 2*n+2 = (n+1)+(n+1) by ring, Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun j => (Q q n).coeff j * (j : R)) (n+1),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    show (Q q n).coeff (n+1-1-k) * ((n+1-1-k : ℕ) : R) + _ = _
    rw [Nat.add_sub_cancel]
  have key : q^(n+1) ∣ ∑ k ∈ Finset.range (n+1), ((Q q n).coeff (n-k) * ((n-k : ℕ) : R)
          + (Q q n).coeff (n+1+k) * ((n+1+k : ℕ) : R)
          + (Q q n).coeff n * ((-1)^k * ((2*k+1 : ℕ) : R) * q^(tri k))) := by
    apply Finset.dvd_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    obtain ⟨c1, h1⟩ := hβ k hkn
    obtain ⟨c2, h2⟩ := hγ k hkn
    refine ⟨((n:R) - k) * c1 + ((n:R) + 1 + k) * c2
      + ((n:R) + 1 + k) * ((-1)^k * q^(tri k)) * ((Q q n).coeff n + (Q q n).coeff (n+1)), ?_⟩
    push_cast [Nat.cast_sub hkn]
    linear_combination ((n:R) - k) * h1 + ((n:R) + 1 + k) * h2
      + (((n:R) + 1 + k) * ((-1)^k * q^(tri k))) * h0
  rw [Finset.sum_add_distrib, ← hsum, ← Finset.mul_sum] at key
  obtain ⟨e, he⟩ := key
  refine ⟨-((∏ i ∈ Finset.range n, (1 - q^(i+1))) * e)
    + d * ∑ k ∈ Finset.range (n+1), (-1)^k * ((2*k+1 : ℕ) : R) * q^(tri k), ?_⟩
  linear_combination (-(∏ i ∈ Finset.range n, (1 - q^(i+1)))) * he
    + (∑ k ∈ Finset.range (n+1), (-1)^k * ((2*k+1 : ℕ) : R) * q^(tri k)) * hd
    - (∑ k ∈ Finset.range (n+1), (-1)^k * ((2*k+1 : ℕ) : R) * q^(tri k)) * hD

end PartA

section PartB
open PowerSeries OMA.S_oeis_a249120

theorem Icc_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, f k = ∏ i ∈ Finset.range m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

theorem Icc_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem dvd_sub_iff (k m : ℕ) (h : k ≤ m) : k ∣ m - k ↔ k ∣ m := by
  have e : k + (m - k) = m := by omega
  constructor
  · intro h'
    have := (Nat.dvd_add_right (dvd_refl k)).mpr h'
    rwa [e] at this
  · intro h'
    rw [← e] at h'
    exact (Nat.dvd_add_right (dvd_refl k)).mp h'

theorem geom_mul (k : ℕ) (hk : 0 < k) : geomSeries k * (1 - (X : ℤ⟦X⟧)^k) = 1 := by
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [geomSeries, coeff_mk]
  by_cases hkm : k ≤ m
  · have hm : m ≠ 0 := by omega
    simp [hkm, dvd_sub_iff k m hkm, hm]
  · by_cases hm : m = 0
    · subst hm; simp [hkm]
    · have hnd : ¬ k ∣ m := fun h => hkm (Nat.le_of_dvd (by omega) h)
      simp [hkm, hnd, hm]

noncomputable def E (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Finset.range n, (1 - X^(i+1))
noncomputable def H (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Finset.range n, geomSeries (i+1)
noncomputable def L (n : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ Finset.range n, C (((i+1 : ℕ)) : ℤ) * (X^(i+1) * geomSeries (i+1))
noncomputable def Wf (n : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ Finset.range (n+1), C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)

theorem E_succ (n : ℕ) : E (n+1) = E n * (1 - X^(n+1)) := Finset.prod_range_succ _ _
theorem H_succ (n : ℕ) : H (n+1) = H n * geomSeries (n+1) := Finset.prod_range_succ _ _
theorem L_succ (n : ℕ) :
    L (n+1) = L n + C (((n+1 : ℕ)) : ℤ) * (X^(n+1) * geomSeries (n+1)) :=
  Finset.sum_range_succ _ _

theorem EH (n : ℕ) : E n * H n = 1 := by
  induction n with
  | zero => simp [E, H]
  | succ n ih =>
    rw [E_succ, H_succ]
    linear_combination (geomSeries (n+1) * (1 - X^(n+1))) * ih + geom_mul (n+1) (by omega)

theorem H_trunc (j d : ℕ) : coeff j ((H (j+d))^3) = coeff j ((H j)^3) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hg := geom_mul (j+d+1) (by omega)
    have hH : H (j+(d+1)) = H (j+d) * geomSeries (j+d+1) := Finset.prod_range_succ _ _
    have e : (H (j+(d+1)))^3 = (H (j+d))^3 + X^(j+d+1) * ((H (j+d))^3
        * (geomSeries (j+d+1) * (geomSeries (j+d+1)^2 + geomSeries (j+d+1) + 1))) := by
      rw [hH]
      linear_combination ((H (j+d))^3 * (geomSeries (j+d+1)^2 + geomSeries (j+d+1) + 1)) * hg
    rw [e, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, ih]

theorem a716_eq (n j : ℕ) (hj : j ≤ n) : a000716 j = coeff j (H n ^ 3) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [H_trunc]
  unfold a000716 H
  rw [Icc_prod, Finset.prod_pow]

theorem coeff_mul_g1 (F : ℤ⟦X⟧) (t : ℕ) :
    coeff t (F * geomSeries 1) = ∑ j ∈ Finset.range (t+1), coeff j F := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geomSeries]

theorem L_coeff (n m : ℕ) (hm : m ≤ n) :
    coeff m (L n) = ((ArithmeticFunction.sigma 1 m : ℕ) : ℤ) := by
  rw [ArithmeticFunction.sigma_one_apply, L, map_sum, Nat.cast_sum]
  have hD : m.divisors = (Finset.Icc 1 n).filter (fun d => d ∈ m.divisors) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans hm⟩, h⟩
    · rintro ⟨_, h⟩
      exact h
  rw [hD, Finset.sum_filter, Icc_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul, coeff_X_pow_mul']
  simp only [geomSeries, coeff_mk]
  by_cases h : i + 1 ≤ m
  · have hm0 : m ≠ 0 := by omega
    rw [if_pos h]
    by_cases hd : (i+1) ∣ m
    · rw [if_pos ((dvd_sub_iff (i+1) m h).mpr hd), if_pos (Nat.mem_divisors.mpr ⟨hd, hm0⟩),
        mul_one]
    · rw [if_neg (fun h' => hd ((dvd_sub_iff (i+1) m h).mp h')),
        if_neg (fun h' => hd (Nat.mem_divisors.mp h').1), mul_zero]
  · have hnd : ¬ (i+1) ∈ m.divisors := fun h' => h (Nat.divisor_le h')
    rw [if_neg h, mul_zero, if_neg hnd]

/-- The operator `x d/dx` on power series. -/
noncomputable def th : ℤ⟦X⟧ →+ ℤ⟦X⟧ where
  toFun F := PowerSeries.mk fun m => (m : ℤ) * coeff m F
  map_zero' := by ext m; simp
  map_add' F G := by ext m; simp [mul_add]

theorem th_coeff (F : ℤ⟦X⟧) (m : ℕ) : coeff m (th F) = (m : ℤ) * coeff m F := by
  simp [th]

theorem th_mul (F G : ℤ⟦X⟧) : th (F * G) = th F * G + F * th G := by
  ext m
  rw [th_coeff, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hm : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simp only [th_coeff]
  subst hm
  push_cast
  ring

theorem th_C_mul (a : ℤ) (F : ℤ⟦X⟧) : th (C a * F) = C a * th F := by
  ext m
  rw [th_coeff, coeff_C_mul, coeff_C_mul, th_coeff]
  ring

theorem th_X_pow (k : ℕ) : th ((X : ℤ⟦X⟧)^k) = C (k : ℤ) * X^k := by
  ext m
  rw [th_coeff, coeff_C_mul, coeff_X_pow]
  by_cases h : m = k
  · subst h; simp
  · simp [h]

theorem th_one : th (1 : ℤ⟦X⟧) = 0 := by
  have h := th_X_pow 0
  simpa using h

theorem th_dvd (N : ℕ) (F : ℤ⟦X⟧) (h : (X : ℤ⟦X⟧)^N ∣ F) : (X : ℤ⟦X⟧)^N ∣ th F := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [th_coeff, h m hm, mul_zero]

theorem th_E (n : ℕ) : th (E n) = -(L n * E n) := by
  induction n with
  | zero => simp [E, L, th_one]
  | succ n ih =>
    rw [E_succ, L_succ, th_mul, map_sub, th_one, th_X_pow, ih]
    linear_combination (C (((n+1 : ℕ)) : ℤ) * X^(n+1) * E n) * geom_mul (n+1) (by omega)

theorem th_E3 (n : ℕ) :
    th (E n ^ 3) = -(L n * E n ^ 3) - (L n * E n ^ 3) - (L n * E n ^ 3) := by
  have h : E n ^ 3 = E n * E n * E n := by ring
  rw [h, th_mul, th_mul, th_E]
  ring

theorem tri_eq : ∀ k : ℕ, a000217 k = tri k
  | 0 => by simp [a000217, tri]
  | (k+1) => by
    have ih := tri_eq k
    have e : (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 := by ring
    simp only [a000217] at ih ⊢
    rw [e, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), ih, tri]

theorem two_tri (k : ℕ) : 2 * tri k = k * (k+1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => rw [tri, mul_add, ih]; ring

theorem s_rec (k : ℕ) : a000330 (k+1) = a000330 k + (k+1)^2 := by
  have e : (k+1)*(k+1+1)*(2*(k+1)+1) = k*(k+1)*(2*k+1) + (k+1)^2*6 := by ring
  simp only [a000330]
  rw [e, Nat.add_mul_div_right _ _ (by norm_num : 0 < 6)]

theorem three_s (k : ℕ) : 3 * (a000330 k : ℤ) = (2*(k:ℤ)+1) * (tri k : ℤ) := by
  induction k with
  | zero => simp [a000330, tri]
  | succ k ih =>
    have h2 : 2 * (tri k : ℤ) = (k:ℤ) * ((k:ℤ)+1) := by exact_mod_cast two_tri k
    rw [s_rec, tri]
    push_cast
    linear_combination ih - h2

theorem core (n : ℕ) : (X : ℤ⟦X⟧)^(n+1) ∣ Wf n * H n ^ 3 - L n := by
  have hj : (X : ℤ⟦X⟧)^(n+1) ∣ E n ^ 3
      - ∑ k ∈ Finset.range (n+1), (-1)^k * ((2*k+1 : ℕ) : ℤ⟦X⟧) * X^(tri k) :=
    jacobi_mod (X : ℤ⟦X⟧) X_ne_zero n
  have hj' := th_dvd _ _ hj
  rw [map_sub, map_sum] at hj'
  have hterm : ∀ k : ℕ, th ((-1)^k * ((2*k+1 : ℕ) : ℤ⟦X⟧) * X^(tri k))
      = -(C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)
          + C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)
          + C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)) := by
    intro k
    have hc : ((-1 : ℤ⟦X⟧)^k * ((2*k+1 : ℕ) : ℤ⟦X⟧)) = C ((-1)^k * ((2*k+1 : ℕ) : ℤ)) := by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [hc, th_C_mul, th_X_pow]
    have hz : (-1)^k * ((2*k+1 : ℕ) : ℤ) * ((tri k : ℕ) : ℤ) + -((-1)^k * (a000330 k : ℤ))
        + -((-1)^k * (a000330 k : ℤ)) + -((-1)^k * (a000330 k : ℤ)) = 0 := by
      push_cast
      linear_combination (-(-1 : ℤ)^k) * three_s k
    have h4 : C ((-1)^k * ((2*k+1 : ℕ) : ℤ)) * (C ((tri k : ℕ) : ℤ) * (X : ℤ⟦X⟧)^(tri k))
        + (C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)
          + C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k)
          + C (-((-1)^k * (a000330 k : ℤ))) * X^(tri k))
        = C ((-1)^k * ((2*k+1 : ℕ) : ℤ) * ((tri k : ℕ) : ℤ) + -((-1)^k * (a000330 k : ℤ))
        + -((-1)^k * (a000330 k : ℤ)) + -((-1)^k * (a000330 k : ℤ))) * X^(tri k) := by
      simp only [map_add, map_mul, map_neg]
      ring
    rw [hz, map_zero, zero_mul] at h4
    exact eq_neg_of_add_eq_zero_left h4
  have hsum : th (E n ^ 3)
      - ∑ k ∈ Finset.range (n+1), th ((-1)^k * ((2*k+1 : ℕ) : ℤ⟦X⟧) * X^(tri k))
      = (Wf n - L n * E n ^ 3) + (Wf n - L n * E n ^ 3) + (Wf n - L n * E n ^ 3) := by
    have hW : ∑ k ∈ Finset.range (n+1), th ((-1)^k * ((2*k+1 : ℕ) : ℤ⟦X⟧) * X^(tri k))
        = -(Wf n + Wf n + Wf n) := by
      rw [Wf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => hterm k)
    rw [hW, th_E3]
    ring
  rw [hsum] at hj'
  have hM : (X : ℤ⟦X⟧)^(n+1) ∣ Wf n - L n * E n ^ 3 := by
    rw [X_pow_dvd_iff] at hj' ⊢
    intro m hm
    have h := hj' m hm
    rw [map_add, map_add] at h
    omega
  have hfin : Wf n * H n ^ 3 - L n = (Wf n - L n * E n ^ 3) * H n ^ 3 := by
    linear_combination (L n * ((E n * H n)^2 + E n * H n + 1)) * EH n
  rw [hfin]
  exact Dvd.dvd.mul_right hM _

theorem T_eq (n k : ℕ) (hk : 1 ≤ k) (hT : tri k ≤ n) :
    (-1 : ℤ)^(k-1) * T n k
      = coeff n (C (-((-1)^k * (a000330 k : ℤ))) * (X^(tri k) * (H n ^ 3 * geomSeries 1))) := by
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos hT, coeff_mul_g1]
  unfold T a210843
  rw [tri_eq]
  have hs : ∑ j ∈ Finset.range (n - tri k + 1), a000716 j
      = ∑ j ∈ Finset.range (n - tri k + 1), coeff j (H n ^ 3) :=
    Finset.sum_congr rfl
      (fun j hj => a716_eq n j (by have := Finset.mem_range.mp hj; omega))
  rw [hs]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

end PartB

end OMA.Aux249120

open PowerSeries OMA.S_oeis_a249120 OMA.Aux249120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249120.main := by
  intro n hn
  have hr_le : a003056 n ≤ n := Nat.findGreatest_le n
  have hPr : a000217 (a003056 n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => a000217 k ≤ n) (Nat.zero_le n) (by simp [a000217])
  have hsub : Finset.Icc 1 (a003056 n) ⊆ Finset.range (n+1) := by
    intro k hk
    have := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hmono : ∀ k, k ≤ a003056 n → tri k ≤ n := by
    intro k hk
    rw [← tri_eq]
    refine le_trans ?_ hPr
    unfold a000217
    exact Nat.div_le_div_right (Nat.mul_le_mul hk (by omega))
  have hzero : ∀ k ∈ Finset.range (n+1), k ∉ Finset.Icc 1 (a003056 n) →
      coeff n (C (-((-1)^k * (a000330 k : ℤ))) * (X^(tri k) * (H n ^ 3 * geomSeries 1))) = 0 := by
    intro k hk hnk
    by_cases h0 : k = 0
    · subst h0; simp [a000330]
    · have hk1 : a003056 n < k := by
        by_contra hcon
        exact hnk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hk1' : Nat.findGreatest (fun k => a000217 k ≤ n) n < k := hk1
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hnP : ¬ a000217 k ≤ n :=
        Nat.findGreatest_is_greatest (P := fun k => a000217 k ≤ n) hk1' hkn
      rw [tri_eq] at hnP
      rw [coeff_C_mul, coeff_X_pow_mul', if_neg hnP, mul_zero]
  have h1 : ∑ k ∈ Finset.Icc 1 (a003056 n), (-1 : ℤ)^(k-1) * T n k
      = coeff n (Wf n * (H n ^ 3 * geomSeries 1)) := by
    calc ∑ k ∈ Finset.Icc 1 (a003056 n), (-1 : ℤ)^(k-1) * T n k
        = ∑ k ∈ Finset.Icc 1 (a003056 n),
            coeff n (C (-((-1)^k * (a000330 k : ℤ))) * (X^(tri k) * (H n ^ 3 * geomSeries 1))) :=
          Finset.sum_congr rfl (fun k hk => by
            have hk' := Finset.mem_Icc.mp hk
            exact T_eq n k hk'.1 (hmono k hk'.2))
      _ = ∑ k ∈ Finset.range (n+1),
            coeff n (C (-((-1)^k * (a000330 k : ℤ))) * (X^(tri k) * (H n ^ 3 * geomSeries 1))) :=
          Finset.sum_subset hsub hzero
      _ = coeff n (Wf n * (H n ^ 3 * geomSeries 1)) := by
          rw [Wf, Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl (fun k _ => by rw [mul_assoc])
  have h2 : (a024916 n : ℤ) = coeff n (L n * geomSeries 1) := by
    rw [coeff_mul_g1, Finset.sum_range_succ']
    have e0 : coeff 0 (L n) = 0 := by
      rw [L_coeff n 0 (Nat.zero_le n)]; simp
    rw [e0, add_zero, a024916, Icc_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i hi =>
      (L_coeff n (i+1) (by have := Finset.mem_range.mp hi; omega)).symm)
  have h3 : coeff n ((Wf n * H n ^ 3 - L n) * geomSeries 1) = 0 :=
    (X_pow_dvd_iff.mp (Dvd.dvd.mul_right (core n) _)) n (Nat.lt_succ_self n)
  have h4 : (Wf n * H n ^ 3 - L n) * geomSeries 1
      = Wf n * (H n ^ 3 * geomSeries 1) - L n * geomSeries 1 := by ring
  rw [h4, map_sub, sub_eq_zero] at h3
  rw [h1, h2, h3]
