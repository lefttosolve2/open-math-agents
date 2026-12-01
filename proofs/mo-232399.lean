import OMAStatements.S_mo_232399
import Mathlib

namespace OMA.S_mo_232399

section Disproof232399

private noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (t s : ℝ) : e (t + s) = e t * e s := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑n = ↑n * (2 * ↑Real.pi * Complex.I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  simpa using e_int (n : ℤ)

private lemma e_pow (t : ℝ) (n : ℕ) : (e t) ^ n = e (n * t) := by
  simp only [e, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1; ring

private lemma e_conj (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma gcd_mod_eq (n m : ℕ) : Nat.gcd (n % m) m = Nat.gcd n m :=
  (Nat.gcd_rec m n).symm.trans (Nat.gcd_comm m n)

private lemma norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
  set θ : ℝ := 2 * Real.pi * t
  have he : e t = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [e, θ, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring
  rw [he, Complex.exp_mul_I]
  have hsq : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      linarith
    have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq_le : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 ≤
      (2 * Real.pi * |t|) ^ 2 := by
    rw [hsq]
    have habs : |θ| = 2 * Real.pi * |t| := by
      simp only [θ, abs_mul, abs_of_pos Real.two_pi_pos]
    have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have h2 : 4 * (θ / 2) ^ 2 = |θ| ^ 2 := by rw [sq_abs]; ring
    linarith [habs ▸ h2]
  have hnn : 0 ≤ 2 * Real.pi * |t| := by positivity
  nlinarith [norm_nonneg (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1)]

private lemma geom_sum_e (m : ℕ) (hm : 0 < m) (k : ℤ) :
    ∑ a ∈ Finset.range m, e ((a : ℝ) * (k : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ a ∈ Finset.range m, e ((a : ℝ) * ((m : ℤ) * q : ℤ) / (m : ℝ)) = 1 := by
      intro a _
      have h1 : (a : ℝ) * (((m : ℤ) * q : ℤ) : ℝ) / (m : ℝ) = ((a : ℤ) * q : ℤ) := by
        push_cast; field_simp
      rw [h1, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set r : ℂ := e ((k : ℝ) / (m : ℝ))
    have hsum : ∑ a ∈ Finset.range m, e ((a : ℝ) * (k : ℝ) / (m : ℝ)) =
        ∑ a ∈ Finset.range m, r ^ a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e_pow]
      congr 1; ring
    rw [hsum]
    have hr1 : r ≠ 1 := by
      intro h1
      rw [show r = Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (m : ℝ) : ℝ) : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkm : (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination hn
      have hkm' : (k : ℝ) / (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
      have hkm'' : (k : ℝ) = (m : ℝ) * (n : ℝ) := by
        have := (div_eq_iff hm0).mp hkm'; linarith
      have hkz : k = (m : ℤ) * n := by exact_mod_cast hkm''
      exact hdvd ⟨n, hkz⟩
    have hmul : (r - 1) * ∑ a ∈ Finset.range m, r ^ a = r ^ m - 1 := by
      rw [mul_comm]; exact geom_sum_mul r m
    have hrm : r ^ m = 1 := by
      rw [e_pow]
      have h1 : (m : ℝ) * ((k : ℝ) / (m : ℝ)) = (k : ℝ) := by field_simp
      rw [h1, e_int]
    rw [hrm, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr1)

private lemma parseval_range (P : ℕ) (hP : 0 < P) (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range P, ‖∑ x ∈ Finset.range P, f x * e ((a * x : ℕ) / (P : ℝ))‖ ^ 2 =
      (P : ℝ) * ∑ x ∈ Finset.range P, ‖f x‖ ^ 2 := by
  have hterm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hlhs : (∑ a ∈ Finset.range P,
      ‖∑ x ∈ Finset.range P, f x * e ((a * x : ℕ) / (P : ℝ))‖ ^ 2 : ℝ) =
      (∑ a ∈ Finset.range P,
        (∑ x ∈ Finset.range P, f x * e ((a * x : ℕ) / (P : ℝ))) *
        starRingEnd ℂ (∑ y ∈ Finset.range P, f y * e ((a * y : ℕ) / (P : ℝ)))).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => hterm _
  rw [hlhs]
  have hexpand : ∑ a ∈ Finset.range P,
        (∑ x ∈ Finset.range P, f x * e ((a * x : ℕ) / (P : ℝ))) *
        starRingEnd ℂ (∑ y ∈ Finset.range P, f y * e ((a * y : ℕ) / (P : ℝ))) =
      ∑ x ∈ Finset.range P, ∑ y ∈ Finset.range P,
        f x * starRingEnd ℂ (f y) *
          ∑ a ∈ Finset.range P, e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) := by
    calc ∑ a ∈ Finset.range P,
          (∑ x ∈ Finset.range P, f x * e ((a * x : ℕ) / (P : ℝ))) *
          starRingEnd ℂ (∑ y ∈ Finset.range P, f y * e ((a * y : ℕ) / (P : ℝ)))
      _ = ∑ a ∈ Finset.range P, ∑ x ∈ Finset.range P, ∑ y ∈ Finset.range P,
          f x * starRingEnd ℂ (f y) * e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, e_conj]
        have harg : ((a * x : ℕ) : ℝ) / (P : ℝ) + -(((a * y : ℕ) : ℝ) / (P : ℝ)) =
            (a : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (P : ℝ) := by
          push_cast; ring
        calc f x * e ((a * x : ℕ) / (P : ℝ)) * (starRingEnd ℂ (f y) * e (-((a * y : ℕ) / (P : ℝ))))
          _ = f x * starRingEnd ℂ (f y) * (e ((a * x : ℕ) / (P : ℝ)) * e (-((a * y : ℕ) / (P : ℝ)))) := by ring
          _ = f x * starRingEnd ℂ (f y) * e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) := by
            rw [← e_add, harg]
      _ = ∑ x ∈ Finset.range P, ∑ a ∈ Finset.range P, ∑ y ∈ Finset.range P,
          f x * starRingEnd ℂ (f y) * e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) :=
        Finset.sum_comm
      _ = ∑ x ∈ Finset.range P, ∑ y ∈ Finset.range P, ∑ a ∈ Finset.range P,
          f x * starRingEnd ℂ (f y) * e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ Finset.range P, ∑ y ∈ Finset.range P,
          f x * starRingEnd ℂ (f y) *
            ∑ a ∈ Finset.range P, e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hexpand]
  have hdiag : ∀ x ∈ Finset.range P,
      ∑ y ∈ Finset.range P,
        f x * starRingEnd ℂ (f y) *
          ∑ a ∈ Finset.range P, e ((a : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (P : ℝ)) =
      (P : ℂ) * (f x * starRingEnd ℂ (f x)) := by
    intro x hx
    rw [Finset.sum_eq_single x]
    · rw [geom_sum_e P hP]
      simp only [sub_self, dvd_zero, ↓reduceIte]
      ring
    · intro y hy hyx
      rw [geom_sum_e P hP]
      have hndvd : ¬ ((P : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
        intro h
        have hxlt : x < P := Finset.mem_range.mp hx
        have hylt : y < P := Finset.mem_range.mp hy
        obtain ⟨q, hq⟩ := h
        have hq0 : q = 0 := by nlinarith
        subst hq0
        omega
      simp [hndvd]
    · intro hx'; exact absurd hx hx'
  rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (hterm (f x)).symm

private def chi3 (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private lemma chi3_mod (a b : ℕ) (h : a % 3 = b % 3) : chi3 a = chi3 b := by
  simp only [chi3, h]

private lemma chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  rw [chi3, chi3, chi3, Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> decide

private lemma chi3_neg_mod (P n : ℕ) (h3 : 3 ∣ P) (hn : n ≤ P) :
    chi3 (P - n) = -chi3 n := by
  obtain ⟨k, rfl⟩ := h3
  have hmod : (3 * k - n) % 3 = (3 - n % 3) % 3 := by omega
  simp only [chi3, hmod]
  have : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 3) <;> decide

private lemma chi_eq (y n : ℕ) :
    chi y n = if Nat.gcd n (primeProduct y) = 1 then chi3 n else 0 := rfl

private lemma primeProduct_pos (y : ℕ) : 0 < primeProduct y := by
  unfold primeProduct
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

private lemma three_dvd_primeProduct (y : ℕ) (hy : 3 ≤ y) : 3 ∣ primeProduct y := by
  unfold primeProduct
  have hmem : (3 : ℕ) ∈ (Finset.range (y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  exact Finset.dvd_prod_of_mem id hmem

private lemma chi_zero (y : ℕ) (hy : 3 ≤ y) : chi y 0 = 0 := by
  have h3 : 3 ∣ primeProduct y := three_dvd_primeProduct y hy
  have hne : primeProduct y ≠ 1 := by
    intro h1; rw [h1] at h3; omega
  unfold chi
  simp only [Nat.gcd_zero_left, hne, ↓reduceIte]

private lemma chi_period (y : ℕ) (hy : 3 ≤ y) : chi y (primeProduct y) = 0 := by
  have h3 : 3 ∣ primeProduct y := three_dvd_primeProduct y hy
  have hne : primeProduct y ≠ 1 := by
    intro h1; rw [h1] at h3; omega
  unfold chi
  simp only [Nat.gcd_self, hne, ↓reduceIte]

private lemma characterSum_period (y : ℕ) (hy : 3 ≤ y) :
    characterSum y (primeProduct y) = 0 := by
  set P := primeProduct y
  have h3 : 3 ∣ P := three_dvd_primeProduct y hy
  have hPpos : 0 < P := primeProduct_pos y
  have hsum_eq : characterSum y P = ∑ n ∈ Finset.Icc 1 (P - 1), chi y n := by
    unfold characterSum
    have hIcc : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), chi_period y hy, zero_add]
  rw [hsum_eq]
  have hpair : ∑ n ∈ Finset.Icc 1 (P - 1), chi y (P - n) =
      ∑ n ∈ Finset.Icc 1 (P - 1), chi y n := by
    refine Finset.sum_nbij (fun n => P - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab; omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_Icc] at hb
      exact ⟨P - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
    · intro _ _; rfl
  have hneg : ∀ n ∈ Finset.Icc 1 (P - 1), chi y (P - n) = -chi y n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [chi_eq]
    have hgcd : Nat.gcd (P - n) P = Nat.gcd n P := by
      have h1 : P = (P - n) + n := by omega
      calc Nat.gcd (P - n) P = Nat.gcd (P - n) ((P - n) + n) := by rw [← h1]
        _ = Nat.gcd (P - n) n := Nat.gcd_self_add_right (P - n) n
        _ = Nat.gcd n (P - n) := Nat.gcd_comm _ _
        _ = Nat.gcd n (n + (P - n)) := (Nat.gcd_self_add_right n (P - n)).symm
        _ = Nat.gcd n P := by rw [add_comm, ← h1]
    change (if Nat.gcd (P - n) P = 1 then chi3 (P - n) else 0) =
      -(if Nat.gcd n P = 1 then chi3 n else 0)
    simp only [hgcd]
    split_ifs
    · exact chi3_neg_mod P n h3 (by omega)
    · simp
  have h2 : ∑ n ∈ Finset.Icc 1 (P - 1), chi y n = -∑ n ∈ Finset.Icc 1 (P - 1), chi y n := by
    calc ∑ n ∈ Finset.Icc 1 (P - 1), chi y n
      _ = ∑ n ∈ Finset.Icc 1 (P - 1), chi y (P - n) := hpair.symm
      _ = ∑ n ∈ Finset.Icc 1 (P - 1), -chi y n := Finset.sum_congr rfl hneg
      _ = -∑ n ∈ Finset.Icc 1 (P - 1), chi y n := Finset.sum_neg_distrib (fun n => chi y n)
  omega

private lemma sum_by_parts (y a : ℕ) (hy : 3 ≤ y) :
    (e ((a : ℝ) / (primeProduct y : ℝ)) - 1) *
      (∑ x ∈ Finset.range (primeProduct y),
        (characterSum y x : ℂ) * e ((a * x : ℕ) / (primeProduct y : ℝ))) =
    - ∑ n ∈ Finset.range (primeProduct y),
        (chi y n : ℂ) * e ((a * n : ℕ) / (primeProduct y : ℝ)) := by
  set P := primeProduct y
  have hS0 : characterSum y 0 = 0 := by simp [characterSum]
  have hSP : characterSum y P = 0 := characterSum_period y hy
  have hstep : ∀ x : ℕ, characterSum y (x + 1) - characterSum y x = chi y (x + 1) := fun x => by
    unfold characterSum
    have hIcc : Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ x ∈ Finset.range P,
      e ((a : ℝ) / (P : ℝ)) * ((characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ))) =
      ∑ x ∈ Finset.range P,
        (characterSum y x : ℂ) * e ((a * (x + 1) : ℕ) / (P : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have harg : (a : ℝ) / (P : ℝ) + ((a * x : ℕ) : ℝ) / (P : ℝ) =
        ((a * (x + 1) : ℕ) : ℝ) / (P : ℝ) := by push_cast; ring
    calc e ((a : ℝ) / (P : ℝ)) * ((characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ)))
      _ = (characterSum y x : ℂ) * (e ((a : ℝ) / (P : ℝ)) * e ((a * x : ℕ) / (P : ℝ))) := by ring
      _ = (characterSum y x : ℂ) * e ((a * (x + 1) : ℕ) / (P : ℝ)) := by rw [← e_add, harg]
  rw [hshift]
  have h1 : ∑ x ∈ Finset.range P, (characterSum y x : ℂ) * e ((a * (x + 1) : ℕ) / (P : ℝ)) -
      ∑ x ∈ Finset.range P, (characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ)) =
      ∑ x ∈ Finset.range P,
        ((characterSum y x : ℂ) - (characterSum y (x + 1) : ℂ)) *
          e ((a * (x + 1) : ℕ) / (P : ℝ)) := by
    have hreidx : ∑ x ∈ Finset.range P,
        (characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ)) =
        ∑ x ∈ Finset.range P,
          (characterSum y (x + 1) : ℂ) * e ((a * (x + 1) : ℕ) / (P : ℝ)) := by
      have hA := Finset.sum_range_succ'
        (fun x => (characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ))) P
      have hB := Finset.sum_range_succ
        (fun x => (characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ))) P
      rw [hS0, Int.cast_zero, zero_mul, add_zero] at hA
      rw [hSP, Int.cast_zero, zero_mul, add_zero] at hB
      rw [← hB, hA]
    rw [hreidx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  have h2 : ∑ x ∈ Finset.range P,
        ((characterSum y x : ℂ) - (characterSum y (x + 1) : ℂ)) *
          e ((a * (x + 1) : ℕ) / (P : ℝ)) =
      - ∑ x ∈ Finset.range P, (chi y (x + 1) : ℂ) * e ((a * (x + 1) : ℕ) / (P : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs := hstep x
    have hsc : (characterSum y (x + 1) : ℂ) - (characterSum y x : ℂ) = (chi y (x + 1) : ℂ) := by
      exact_mod_cast hs
    linear_combination -e ((a * (x + 1) : ℕ) / (P : ℝ)) * hsc
  rw [h2]
  congr 1
  have hA := Finset.sum_range_succ'
    (fun n => (chi y n : ℂ) * e ((a * n : ℕ) / (P : ℝ))) P
  have hB := Finset.sum_range_succ
    (fun n => (chi y n : ℂ) * e ((a * n : ℕ) / (P : ℝ))) P
  rw [chi_zero y hy, Int.cast_zero, zero_mul, add_zero] at hA
  rw [chi_period y hy, Int.cast_zero, zero_mul, add_zero] at hB
  rw [← hB, hA]

private noncomputable def gaussSum (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (3 * d),
    (if Nat.gcd k (3 * d) = 1 then (chi3 k : ℂ) else 0) * e ((k : ℝ) / ((3 * d : ℕ) : ℝ))

private lemma norm_gaussSum_one : ‖gaussSum 1‖ = Real.sqrt 3 := by
  unfold gaussSum
  rw [mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have hg0 : Nat.gcd 0 3 ≠ 1 := by decide
  have hg1 : Nat.gcd 1 3 = 1 := by decide
  have hg2 : Nat.gcd 2 3 = 1 := by decide
  have hc1 : chi3 1 = 1 := by decide
  have hc2 : chi3 2 = -1 := by decide
  simp only [hg0, hg1, hg2, hc1, hc2, ↓reduceIte, zero_mul, zero_add, Int.cast_one, Int.cast_neg,
    one_mul, neg_mul]
  have h1 : e ((1 : ℕ) / ((3 : ℕ) : ℝ)) =
      (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    simp only [e, Nat.cast_one, Nat.cast_ofNat]
    congr 1; push_cast; ring
  have h2 : e ((2 : ℕ) / ((3 : ℕ) : ℝ)) =
      (Real.cos (4 * Real.pi / 3) : ℂ) + (Real.sin (4 * Real.pi / 3) : ℂ) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    simp only [e, Nat.cast_ofNat]
    congr 1; push_cast; ring
  have hdiff : e ((1 : ℕ) / ((3 : ℕ) : ℝ)) + -e ((2 : ℕ) / ((3 : ℕ) : ℝ)) =
      (Real.sqrt 3 : ℂ) * Complex.I := by
    rw [h1, h2]
    have hc1r : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs1r : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hc2r : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    have hs2r : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hc1r, hs1r, hc2r, hs2r]
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]

private lemma ramanujan_prime (p : ℕ) (hp : p.Prime) :
    ∑ v ∈ Finset.range p, (if Nat.gcd v p = 1 then e ((v : ℝ) / (p : ℝ)) else 0) = -1 := by
  have hsum := geom_sum_e p hp.pos 1
  have hndvd : ¬ ((p : ℤ) ∣ 1) := by
    intro h
    have := Int.le_of_dvd zero_lt_one h
    have := hp.two_le
    omega
  simp only [hndvd, ↓reduceIte, Int.cast_one, mul_one] at hsum
  have hsplit : ∑ v ∈ Finset.range p, e ((v : ℝ) / (p : ℝ)) =
      e 0 + ∑ v ∈ Finset.range p, (if Nat.gcd v p = 1 then e ((v : ℝ) / (p : ℝ)) else 0) := by
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    · simp [e_zero]
    · rw [← Finset.add_sum_erase _ _ h0]
      have hg0 : Nat.gcd 0 p ≠ 1 := by simp [hp.ne_one]
      simp only [hg0, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      have hvlt : v < p := Finset.mem_range.mp (Finset.mem_erase.mp hv).2
      have hcop : Nat.gcd v p = 1 :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv0) hvlt)).symm
      simp [hcop]
  rw [hsum, e_zero] at hsplit
  linear_combination -hsplit

private lemma gaussSum_mul_prime (d p : ℕ) (hd : 0 < d) (hp : p.Prime)
    (hcop : Nat.Coprime (3 * d) p) :
    gaussSum (p * d) = -(chi3 p : ℂ) * gaussSum d := by
  unfold gaussSum
  have h3dp : 3 * (p * d) = 3 * d * p := by ring
  have h3dp_pos : 0 < 3 * d * p := mul_pos (mul_pos (by norm_num) hd) hp.pos
  rw [h3dp]
  have hbij : ∑ k ∈ Finset.range (3 * d * p),
        (if Nat.gcd k (3 * d * p) = 1 then (chi3 k : ℂ) else 0) *
          e ((k : ℝ) / ((3 * d * p : ℕ) : ℝ)) =
      ∑ x ∈ Finset.range (3 * d) ×ˢ Finset.range p,
        (if Nat.gcd (p * x.1 + 3 * d * x.2) (3 * d * p) = 1 then
            (chi3 (p * x.1 + 3 * d * x.2) : ℂ) else 0) *
          e (((p * x.1 + 3 * d * x.2 : ℕ) : ℝ) / ((3 * d * p : ℕ) : ℝ)) := by
    symm
    let S : Finset (ℕ × ℕ) := Finset.range (3 * d) ×ˢ Finset.range p
    let f : ℕ × ℕ → ℕ := fun x => (p * x.1 + 3 * d * x.2) % (3 * d * p)
    have hmaps : Set.MapsTo f (S : Set (ℕ × ℕ)) (Finset.range (3 * d * p) : Set ℕ) := by
      intro x _
      exact Finset.mem_range.mpr (Nat.mod_lt _ h3dp_pos)
    have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hy
      dsimp only [f] at hxy
      have hmod1 : (p * x.1) % (3 * d) = (p * y.1) % (3 * d) := by
        have h1 : (p * x.1 + 3 * d * x.2) % (3 * d) = (p * y.1 + 3 * d * y.2) % (3 * d) := by
          have := congrArg (· % (3 * d)) hxy
          rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
            Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at this
        simpa [Nat.add_mul_mod_self_left] using h1
      have hmod2 : (3 * d * x.2) % p = (3 * d * y.2) % p := by
        have h2 : (p * x.1 + 3 * d * x.2) % p = (p * y.1 + 3 * d * y.2) % p := by
          have := congrArg (· % p) hxy
          rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),
            Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)] at this
        simpa [Nat.mul_add_mod] using h2
      have hx1 : x.1 = y.1 := by
        have h1 : p * x.1 ≡ p * y.1 [MOD 3 * d] := hmod1
        have h2 : x.1 ≡ y.1 [MOD 3 * d] := h1.cancel_left_of_coprime hcop
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h2
      have hx2 : x.2 = y.2 := by
        have h1 : 3 * d * x.2 ≡ 3 * d * y.2 [MOD p] := hmod2
        have h2 : x.2 ≡ y.2 [MOD p] := h1.cancel_left_of_coprime hcop.symm
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at h2
      exact Prod.ext hx1 hx2
    have hsurj : Set.SurjOn f (S : Set (ℕ × ℕ)) (Finset.range (3 * d * p) : Set ℕ) := by
      have himg : S.image f = Finset.range (3 * d * p) := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          exact hmaps hx
        · rw [Finset.card_image_of_injOn hinj]
          simp [S, Finset.card_product]
      intro k hk
      rw [Finset.mem_coe, ← himg, Finset.mem_image] at hk
      obtain ⟨x, hx, rfl⟩ := hk
      exact ⟨x, hx, rfl⟩
    refine Finset.sum_nbij f (fun x hx => hmaps hx) hinj hsurj ?_
    intro x _
    dsimp only [f]
    set m := 3 * d * p
    set n := p * x.1 + 3 * d * x.2
    have hgcd : Nat.gcd (n % m) m = Nat.gcd n m := gcd_mod_eq n m
    have hchi3 : chi3 (n % m) = chi3 n := by
      apply chi3_mod
      exact Nat.mod_mod_of_dvd n ⟨d * p, by ring⟩
    have he : e (((n % m : ℕ) : ℝ) / (m : ℝ)) = e ((n : ℝ) / (m : ℝ)) := by
      have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast h3dp_pos.ne'
      have harg : (n : ℝ) / (m : ℝ) = ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) / (m : ℝ) := by
        have : (n : ℝ) = (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) := by exact_mod_cast hdiv
        rw [this]; field_simp
      rw [harg, e_add, e_nat, one_mul]
    simp only [hgcd, hchi3, he]
  rw [hbij, Finset.sum_product]
  have hfactor : ∀ u ∈ Finset.range (3 * d), ∀ v ∈ Finset.range p,
      (if Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 then
          (chi3 (p * u + 3 * d * v) : ℂ) else 0) *
        e (((p * u + 3 * d * v : ℕ) : ℝ) / ((3 * d * p : ℕ) : ℝ)) =
      (chi3 p : ℂ) *
        ((if Nat.gcd u (3 * d) = 1 then (chi3 u : ℂ) else 0) * e ((u : ℝ) / ((3 * d : ℕ) : ℝ))) *
        (if Nat.gcd v p = 1 then e ((v : ℝ) / (p : ℝ)) else 0) := by
    intro u _ v _
    have hcop_iff : Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 ↔
        Nat.gcd u (3 * d) = 1 ∧ Nat.gcd v p = 1 := by
      change Nat.Coprime (p * u + 3 * d * v) (3 * d * p) ↔
        Nat.Coprime u (3 * d) ∧ Nat.Coprime v p
      rw [Nat.coprime_mul_iff_right]
      have h1 : Nat.Coprime (p * u + 3 * d * v) (3 * d) ↔ Nat.Coprime u (3 * d) := by
        rw [mul_comm (3 * d) v, Nat.coprime_add_mul_right_left, Nat.coprime_mul_iff_left]
        exact and_iff_right hcop.symm
      have h2 : Nat.Coprime (p * u + 3 * d * v) p ↔ Nat.Coprime v p := by
        rw [add_comm, mul_comm p u, Nat.coprime_add_mul_right_left, Nat.coprime_mul_iff_left]
        exact and_iff_right hcop
      rw [h1, h2]
    have hchi : chi3 (p * u + 3 * d * v) = chi3 p * chi3 u := by
      rw [← chi3_mul]
      apply chi3_mod
      rw [show p * u + 3 * d * v = p * u + 3 * (d * v) by ring, Nat.add_mul_mod_self_left]
    have he_split : e (((p * u + 3 * d * v : ℕ) : ℝ) / ((3 * d * p : ℕ) : ℝ)) =
        e ((u : ℝ) / ((3 * d : ℕ) : ℝ)) * e ((v : ℝ) / (p : ℝ)) := by
      rw [← e_add]
      congr 1
      have h3d0 : ((3 * d : ℕ) : ℝ) ≠ 0 := by positivity
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      push_cast; field_simp
    rw [he_split]
    by_cases hu : Nat.gcd u (3 * d) = 1 <;> by_cases hv : Nat.gcd v p = 1
    · have hboth : Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 := hcop_iff.mpr ⟨hu, hv⟩
      simp only [hboth, hu, hv, ↓reduceIte, hchi, Int.cast_mul]
      ring
    · have hnot : ¬ Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 := fun h => hv (hcop_iff.mp h).2
      simp [hnot, hv]
    · have hnot : ¬ Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 := fun h => hu (hcop_iff.mp h).1
      simp [hnot, hu]
    · have hnot : ¬ Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 := fun h => hu (hcop_iff.mp h).1
      simp [hnot, hu]
  calc ∑ u ∈ Finset.range (3 * d), ∑ v ∈ Finset.range p,
        (if Nat.gcd (p * u + 3 * d * v) (3 * d * p) = 1 then
            (chi3 (p * u + 3 * d * v) : ℂ) else 0) *
          e (((p * u + 3 * d * v : ℕ) : ℝ) / ((3 * d * p : ℕ) : ℝ))
    _ = ∑ u ∈ Finset.range (3 * d), ∑ v ∈ Finset.range p,
        (chi3 p : ℂ) *
          ((if Nat.gcd u (3 * d) = 1 then (chi3 u : ℂ) else 0) * e ((u : ℝ) / ((3 * d : ℕ) : ℝ))) *
          (if Nat.gcd v p = 1 then e ((v : ℝ) / (p : ℝ)) else 0) :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hfactor u hu v hv
    _ = ∑ u ∈ Finset.range (3 * d),
        ((chi3 p : ℂ) *
          ((if Nat.gcd u (3 * d) = 1 then (chi3 u : ℂ) else 0) * e ((u : ℝ) / ((3 * d : ℕ) : ℝ)))) *
          ∑ v ∈ Finset.range p, (if Nat.gcd v p = 1 then e ((v : ℝ) / (p : ℝ)) else 0) :=
      Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = -(chi3 p : ℂ) * ∑ u ∈ Finset.range (3 * d),
        (if Nat.gcd u (3 * d) = 1 then (chi3 u : ℂ) else 0) * e ((u : ℝ) / ((3 * d : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ramanujan_prime p hp]; ring

private lemma norm_gaussSum_prod (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ p ≠ 3) :
    ‖gaussSum (A.prod id)‖ = Real.sqrt 3 := by
  induction A using Finset.induction with
  | empty => simpa using norm_gaussSum_one
  | insert p s hps ih =>
    have hp : p.Prime := (hA p (Finset.mem_insert_self p s)).1
    have hp3 : p ≠ 3 := (hA p (Finset.mem_insert_self p s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ q ≠ 3 := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hds : 0 < s.prod id := Finset.prod_pos fun q hq => (hs q hq).1.pos
    have hcop : Nat.Coprime (3 * s.prod id) p := by
      apply Nat.Coprime.mul_left
      · exact (hp.coprime_iff_not_dvd.mpr (by
          intro h
          have : p ≤ 3 := Nat.le_of_dvd (by norm_num) h
          have := hp.two_le
          interval_cases p <;> omega)).symm
      · apply Nat.Coprime.prod_left
        intro q hq
        have hqp : q ≠ p := fun h => hps (h ▸ hq)
        exact ((hs q hq).1.coprime_iff_not_dvd.mpr (fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq (hs q hq).1 hp).mp hd)))
    rw [Finset.prod_insert hps, id_eq, gaussSum_mul_prime (s.prod id) p hds hp hcop,
      norm_mul, norm_neg]
    have hchi3_norm : ‖(chi3 p : ℂ)‖ = 1 := by
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
        have hndvd : ¬ (3 ∣ p) := fun hd =>
          hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd).symm
        omega
      rcases hmod with h1 | h2
      · simp [chi3, h1]
      · simp [chi3, h2]
    rw [hchi3_norm, one_mul, ih hs]

private lemma hat_chi_eq (y : ℕ) (A : Finset ℕ) (hy : 3 ≤ y)
    (hA : A ⊆ ((Finset.range (y + 1)).filter Nat.Prime).erase 3) :
    let T := ((Finset.range (y + 1)).filter Nat.Prime).erase 3
    let d := A.prod id
    let r := (T \ A).prod id
    ∑ n ∈ Finset.range (primeProduct y),
      (chi y n : ℂ) * e ((r * n : ℕ) / (primeProduct y : ℝ)) =
    (Nat.totient r : ℂ) * gaussSum d := by
  intro T d r
  set P := primeProduct y
  have h3mem : (3 : ℕ) ∈ (Finset.range (y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have hPT : P = 3 * T.prod id := by
    unfold P primeProduct T
    rw [← Finset.mul_prod_erase _ _ h3mem]
    rfl
  have hQ : T.prod id = d * r := by
    dsimp only [d, r]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA]
  have hPeq : P = 3 * d * r := by rw [hPT, hQ]; ring
  have hcop : Nat.Coprime (3 * d) r := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
    have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hqT).2).2
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hqT).1
    apply Nat.Coprime.mul_left
    · exact ((Nat.prime_three.coprime_iff_not_dvd.mpr fun hd =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd).symm))
    · apply Nat.Coprime.prod_left
      intro p hp
      have hpT : p ∈ T := hA hp
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hpT).2).2
      have hpq : p ≠ q := fun h => hqA (h ▸ hp)
      exact hpp.coprime_iff_not_dvd.mpr fun hd =>
        hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd)
  have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hA hp)).2).2.pos
  have hr_pos : 0 < r := Finset.prod_pos fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2).2.pos
  have hsplit : ∑ n ∈ Finset.range P, (chi y n : ℂ) * e ((r * n : ℕ) / (P : ℝ)) =
      ∑ k ∈ Finset.range (3 * d), ∑ j ∈ Finset.range r,
        (chi y (k + j * (3 * d)) : ℂ) *
          e ((r * (k + j * (3 * d)) : ℕ) / (P : ℝ)) := by
    rw [hPeq]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun n => (n % (3 * d), n / (3 * d))) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range] at hn
      exact ⟨Nat.mod_lt n (by positivity), Nat.div_lt_of_lt_mul (by linarith)⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := Nat.div_add_mod a (3 * d)
      have hb := Nat.div_add_mod b (3 * d)
      rw [← ha, ← hb, hab.1, hab.2]
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      refine ⟨x.1 + x.2 * (3 * d), Finset.mem_range.mpr ?_, ?_⟩
      · nlinarith
      · dsimp only
        have h1 : (x.1 + x.2 * (3 * d)) % (3 * d) = x.1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1]
        have h2 : (x.1 + x.2 * (3 * d)) / (3 * d) = x.2 := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx.1, zero_add]
        exact Prod.ext h1 h2
    · intro n _
      dsimp only
      have hdiv : n % (3 * d) + n / (3 * d) * (3 * d) = n := by
        have := Nat.div_add_mod n (3 * d); linarith
      rw [hdiv]
  rw [hsplit]
  unfold gaussSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he_eq : ∀ j : ℕ,
      e ((r * (k + j * (3 * d)) : ℕ) / (P : ℝ)) = e ((k : ℝ) / ((3 * d : ℕ) : ℝ)) := fun j => by
    have harg : ((r * (k + j * (3 * d)) : ℕ) : ℝ) / (P : ℝ) =
        (j : ℝ) + (k : ℝ) / ((3 * d : ℕ) : ℝ) := by
      rw [hPeq]; push_cast
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      have h3d0 : (3 : ℝ) * (d : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [harg, e_add, e_nat, one_mul]
  have hchi_eq : ∀ j : ℕ,
      (chi y (k + j * (3 * d)) : ℂ) =
        (if Nat.gcd (k + j * (3 * d)) r = 1 then (1 : ℂ) else 0) *
        (if Nat.gcd k (3 * d) = 1 then (chi3 k : ℂ) else 0) := fun j => by
    simp only [chi_eq]
    have hP' : primeProduct y = 3 * d * r := hPeq
    rw [hP']
    have hcop_iff : Nat.gcd (k + j * (3 * d)) (3 * d * r) = 1 ↔
        Nat.gcd k (3 * d) = 1 ∧ Nat.gcd (k + j * (3 * d)) r = 1 := by
      change Nat.Coprime (k + j * (3 * d)) (3 * d * r) ↔
        Nat.Coprime k (3 * d) ∧ Nat.Coprime (k + j * (3 * d)) r
      rw [Nat.coprime_mul_iff_right]
      have : Nat.Coprime (k + j * (3 * d)) (3 * d) ↔ Nat.Coprime k (3 * d) := by
        rw [Nat.coprime_add_mul_right_left]
      rw [this]
    have hchi3 : chi3 (k + j * (3 * d)) = chi3 k := by
      apply chi3_mod
      rw [show k + j * (3 * d) = k + 3 * (j * d) by ring, Nat.add_mul_mod_self_left]
    by_cases h1 : Nat.gcd k (3 * d) = 1 <;> by_cases h2 : Nat.gcd (k + j * (3 * d)) r = 1
    · have hb : Nat.gcd (k + j * (3 * d)) (3 * d * r) = 1 := hcop_iff.mpr ⟨h1, h2⟩
      simp [hb, h1, h2, hchi3]
    · have hn : ¬ Nat.gcd (k + j * (3 * d)) (3 * d * r) = 1 := fun h => h2 (hcop_iff.mp h).2
      simp [hn, h2]
    · have hn : ¬ Nat.gcd (k + j * (3 * d)) (3 * d * r) = 1 := fun h => h1 (hcop_iff.mp h).1
      simp [hn, h1]
    · have hn : ¬ Nat.gcd (k + j * (3 * d)) (3 * d * r) = 1 := fun h => h1 (hcop_iff.mp h).1
      simp [hn, h1]
  have hcount : ∑ j ∈ Finset.range r,
      (if Nat.gcd (k + j * (3 * d)) r = 1 then (1 : ℂ) else 0) = (Nat.totient r : ℂ) := by
    have hbij_j : ∑ j ∈ Finset.range r,
        (if Nat.gcd (k + j * (3 * d)) r = 1 then (1 : ℂ) else 0) =
        ∑ m ∈ Finset.range r, (if Nat.gcd m r = 1 then (1 : ℂ) else 0) := by
      let g : ℕ → ℕ := fun j => (k + j * (3 * d)) % r
      have hmaps : Set.MapsTo g (Finset.range r : Set ℕ) (Finset.range r : Set ℕ) :=
        fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr_pos)
      have hinj : Set.InjOn g (Finset.range r : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hjj
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only [g] at hjj
        have h1 : k + j₁ * (3 * d) ≡ k + j₂ * (3 * d) [MOD r] := hjj
        have h2 : j₁ * (3 * d) ≡ j₂ * (3 * d) [MOD r] := Nat.ModEq.add_left_cancel' k h1
        have h3 : j₁ ≡ j₂ [MOD r] := h2.cancel_right_of_coprime hcop.symm
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h3
      have hsurj : Set.SurjOn g (Finset.range r : Set ℕ) (Finset.range r : Set ℕ) := by
        have himg : (Finset.range r).image g = Finset.range r := by
          apply Finset.eq_of_subset_of_card_le
          · intro m hm
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
            exact hmaps hj
          · rw [Finset.card_image_of_injOn hinj]
        intro m hm
        rw [Finset.mem_coe, ← himg, Finset.mem_image] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        exact ⟨j, hj, rfl⟩
      refine Finset.sum_nbij g (fun j hj => hmaps hj) hinj hsurj ?_
      intro j _
      dsimp only [g]
      simp only [gcd_mod_eq]
    rw [hbij_j, Finset.sum_boole]
    congr 1
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext m
    simp [Nat.Coprime, Nat.gcd_comm]
  calc ∑ j ∈ Finset.range r,
        (chi y (k + j * (3 * d)) : ℂ) * e ((r * (k + j * (3 * d)) : ℕ) / (P : ℝ))
    _ = ∑ j ∈ Finset.range r,
        (if Nat.gcd (k + j * (3 * d)) r = 1 then (1 : ℂ) else 0) *
        ((if Nat.gcd k (3 * d) = 1 then (chi3 k : ℂ) else 0) * e ((k : ℝ) / ((3 * d : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_eq j, hchi_eq j, mul_assoc]
    _ = (∑ j ∈ Finset.range r, (if Nat.gcd (k + j * (3 * d)) r = 1 then (1 : ℂ) else 0)) *
        ((if Nat.gcd k (3 * d) = 1 then (chi3 k : ℂ) else 0) * e ((k : ℝ) / ((3 * d : ℕ) : ℝ))) :=
      (Finset.sum_mul _ _ _).symm
    _ = (Nat.totient r : ℂ) *
        ((if Nat.gcd k (3 * d) = 1 then (chi3 k : ℂ) else 0) * e ((k : ℝ) / ((3 * d : ℕ) : ℝ))) := by
      rw [hcount]

private lemma maxAbsSum_sq_ge (y : ℕ) (hy : 3 ≤ y) :
    let T := ((Finset.range (y + 1)).filter Nat.Prime).erase 3
    (3 / (4 * Real.pi ^ 2)) * ∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) ≤
      ((maxAbsSum y : ℝ)) ^ 2 := by
  intro T
  set P := primeProduct y
  have hPpos : 0 < P := primeProduct_pos y
  have h3mem : (3 : ℕ) ∈ (Finset.range (y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have hPT : P = 3 * T.prod id := by
    unfold P primeProduct T
    rw [← Finset.mul_prod_erase _ _ h3mem]; rfl
  let hatS : ℕ → ℂ := fun a =>
    ∑ x ∈ Finset.range P, (characterSum y x : ℂ) * e ((a * x : ℕ) / (P : ℝ))
  have hparseval : ∑ a ∈ Finset.range P, ‖hatS a‖ ^ 2 ≤ (P : ℝ) ^ 2 * (maxAbsSum y : ℝ) ^ 2 := by
    rw [parseval_range P hPpos (fun x => (characterSum y x : ℂ))]
    have hle : ∑ x ∈ Finset.range P, ‖(characterSum y x : ℂ)‖ ^ 2 ≤
        (P : ℝ) * (maxAbsSum y : ℝ) ^ 2 := by
      calc ∑ x ∈ Finset.range P, ‖(characterSum y x : ℂ)‖ ^ 2
        _ ≤ ∑ _x ∈ Finset.range P, (maxAbsSum y : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx3 : x ∈ Finset.range (3 * P + 1) := by
            rw [Finset.mem_range] at hx ⊢; omega
          have hsup : (characterSum y x).natAbs ≤ maxAbsSum y :=
            Finset.le_sup (f := fun x => (characterSum y x).natAbs) hx3
          have hnorm : ‖(characterSum y x : ℂ)‖ = ((characterSum y x).natAbs : ℝ) := by
            rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hnorm]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsup) 2
        _ = (P : ℝ) * (maxAbsSum y : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith
  let rFn : Finset ℕ → ℕ := fun A => (T \ A).prod id
  have hr_inj : Set.InjOn rFn (T.powerset : Set (Finset ℕ)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hA₁ hA₂
    have hsdiff : T \ A₁ = T \ A₂ := by
      ext p
      by_cases hpT : p ∈ T
      · have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hpT).2).2
        have hiff : ∀ B : Finset ℕ, p ∣ rFn B ↔ p ∈ T \ B := fun B => by
          dsimp only [rFn]
          rw [hpp.prime.dvd_finsetProd_iff]
          constructor
          · rintro ⟨q, hq, hqp⟩
            have hqp' : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2).2
            rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp').mp hqp]
          · intro hpB; exact ⟨p, hpB, dvd_refl p⟩
        rw [← hiff A₁, ← hiff A₂, heq]
      · simp [hpT]
    ext p
    by_cases hpT : p ∈ T
    · have := Finset.ext_iff.mp hsdiff p
      simp only [Finset.mem_sdiff, hpT, true_and] at this
      tauto
    · exact ⟨fun h => absurd (hA₁ h) hpT, fun h => absurd (hA₂ h) hpT⟩
  have hr_mem : ∀ A ∈ T.powerset, rFn A ∈ Finset.range P := by
    intro A hA
    rw [Finset.mem_range]
    have hQ : T.prod id = A.prod id * rFn A := by
      dsimp only [rFn]
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)]
    have hd_pos : 1 ≤ A.prod id :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hA hp)).2).2.pos).ne'
    have hr_pos : 0 < rFn A := Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).2.pos
    have : rFn A ≤ T.prod id := by nlinarith
    omega
  have hterm_ge : ∀ A ∈ T.powerset,
      (3 / (4 * Real.pi ^ 2)) * (P : ℝ) ^ 2 * (((Nat.totient (rFn A) : ℝ) / (rFn A : ℝ)) ^ 2) ≤
        ‖hatS (rFn A)‖ ^ 2 := by
    intro A hA
    have hAsub : A ⊆ T := Finset.mem_powerset.mp hA
    set d := A.prod id
    set r := rFn A
    have hr_pos : 0 < r := Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).2.pos
    have hsbp := sum_by_parts y r hy
    have hhat := hat_chi_eq y A hy hAsub
    dsimp only at hhat
    have hnorm_eq : ‖e ((r : ℝ) / (P : ℝ)) - 1‖ * ‖hatS r‖ =
        (Nat.totient r : ℝ) * Real.sqrt 3 := by
      rw [← norm_mul, hsbp, norm_neg, hhat, norm_mul, Complex.norm_natCast]
      have hAp : ∀ p ∈ A, p.Prime ∧ p ≠ 3 := fun p hp =>
        ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp (hAsub hp)).2).2,
         (Finset.mem_erase.mp (hAsub hp)).1⟩
      rw [norm_gaussSum_prod A hAp]
    have hden_le : ‖e ((r : ℝ) / (P : ℝ)) - 1‖ ≤ 2 * Real.pi * ((r : ℝ) / (P : ℝ)) := by
      have := norm_e_sub_one_le ((r : ℝ) / (P : ℝ))
      rwa [abs_of_pos (by positivity)] at this
    have hnum_le : (Nat.totient r : ℝ) * Real.sqrt 3 ≤
        (2 * Real.pi * ((r : ℝ) / (P : ℝ))) * ‖hatS r‖ := by
      rw [← hnorm_eq]
      exact mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)
    have hsq : ((Nat.totient r : ℝ) * Real.sqrt 3) ^ 2 ≤
        ((2 * Real.pi * ((r : ℝ) / (P : ℝ))) * ‖hatS r‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnum_le 2
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hkey : 3 * (Nat.totient r : ℝ) ^ 2 ≤
        4 * Real.pi ^ 2 * ((r : ℝ) ^ 2 / (P : ℝ) ^ 2) * ‖hatS r‖ ^ 2 := by
      calc 3 * (Nat.totient r : ℝ) ^ 2
        _ = ((Nat.totient r : ℝ) * Real.sqrt 3) ^ 2 := by rw [mul_pow, h3sq]; ring
        _ ≤ ((2 * Real.pi * ((r : ℝ) / (P : ℝ))) * ‖hatS r‖) ^ 2 := hsq
        _ = 4 * Real.pi ^ 2 * ((r : ℝ) ^ 2 / (P : ℝ) ^ 2) * ‖hatS r‖ ^ 2 := by ring
    rw [div_pow]
    have hdiv : (3 / (4 * Real.pi ^ 2)) * (P : ℝ) ^ 2 * ((Nat.totient r : ℝ) ^ 2 / (r : ℝ) ^ 2) =
        (3 * (Nat.totient r : ℝ) ^ 2) / (4 * Real.pi ^ 2 * ((r : ℝ) ^ 2 / (P : ℝ) ^ 2)) := by
      field_simp
    rw [hdiv, div_le_iff₀ (by positivity)]
    linarith
  have htot_prod : ∀ B : Finset ℕ, B ⊆ T →
      ((Nat.totient (B.prod id) : ℝ) / ((B.prod id : ℕ) : ℝ)) ^ 2 =
        ∏ p ∈ B, ((p - 1 : ℝ) / (p : ℝ)) ^ 2 := by
    intro B hB
    induction B using Finset.induction with
    | empty => simp
    | insert p s hps ih =>
      have hpT : p ∈ T := hB (Finset.mem_insert_self p s)
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hpT).2).2
      have hsT : s ⊆ T := Finset.Subset.trans (Finset.subset_insert p s) hB
      have hcop : Nat.Coprime p (s.prod id) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp (hsT hq)).2).2
        have hne : p ≠ q := fun h => hps (h ▸ hq)
        exact hpp.coprime_iff_not_dvd.mpr fun hd =>
          hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd)
      rw [Finset.prod_insert hps, id_eq, Nat.totient_mul hcop, Nat.totient_prime hpp,
        Finset.prod_insert hps]
      rw [← ih hsT]
      have hp1 : 1 ≤ p := hpp.one_le
      push_cast [hp1]
      ring
  have hsum_powerset : ∑ A ∈ T.powerset, (((Nat.totient (rFn A) : ℝ) / (rFn A : ℝ)) ^ 2) =
      ∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) := by
    have hreidx : ∑ A ∈ T.powerset, (((Nat.totient (rFn A) : ℝ) / (rFn A : ℝ)) ^ 2) =
        ∑ B ∈ T.powerset, ∏ p ∈ B, ((p - 1 : ℝ) / (p : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun A => T \ A) ?_ ?_ ?_ ?_
      · intro A _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hA₁ hA₂
        dsimp only at heq
        ext p
        by_cases hpT : p ∈ T
        · have := Finset.ext_iff.mp heq p
          simp only [Finset.mem_sdiff, hpT, true_and] at this; tauto
        · exact ⟨fun h => absurd (hA₁ h) hpT, fun h => absurd (hA₂ h) hpT⟩
      · intro B hB
        rw [Finset.mem_coe, Finset.mem_powerset] at hB
        refine ⟨T \ B, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        dsimp only; exact Finset.sdiff_sdiff_eq_self hB
      · intro A _; exact htot_prod (T \ A) Finset.sdiff_subset
    rw [hreidx, Finset.prod_one_add]
  have hsub_sum : ∑ A ∈ T.powerset, ‖hatS (rFn A)‖ ^ 2 ≤ ∑ a ∈ Finset.range P, ‖hatS a‖ ^ 2 := by
    have himg : ∑ a ∈ T.powerset.image rFn, ‖hatS a‖ ^ 2 =
        ∑ A ∈ T.powerset, ‖hatS (rFn A)‖ ^ 2 :=
      Finset.sum_image (fun A₁ hA₁ A₂ hA₂ heq => hr_inj hA₁ hA₂ heq)
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro a ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    exact hr_mem A hA
  have hchain : (3 / (4 * Real.pi ^ 2)) * (P : ℝ) ^ 2 *
        (∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2)) ≤
      (P : ℝ) ^ 2 * (maxAbsSum y : ℝ) ^ 2 := by
    calc (3 / (4 * Real.pi ^ 2)) * (P : ℝ) ^ 2 * (∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2))
      _ = ∑ A ∈ T.powerset,
          (3 / (4 * Real.pi ^ 2)) * (P : ℝ) ^ 2 * (((Nat.totient (rFn A) : ℝ) / (rFn A : ℝ)) ^ 2) := by
        rw [← hsum_powerset, Finset.mul_sum]
      _ ≤ ∑ A ∈ T.powerset, ‖hatS (rFn A)‖ ^ 2 := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ a ∈ Finset.range P, ‖hatS a‖ ^ 2 := hsub_sum
      _ ≤ (P : ℝ) ^ 2 * (maxAbsSum y : ℝ) ^ 2 := hparseval
  have hP2 : (0 : ℝ) < (P : ℝ) ^ 2 := by positivity
  nlinarith

private lemma exists_many_primes_ge5 (k : ℕ) :
    ∃ B : ℕ, 5 ≤ B ∧ k ≤ ((((Finset.range (B + 1)).filter Nat.Prime).erase 2).erase 3).card := by
  induction k with
  | zero => exact ⟨5, le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨B, hB5, hcard⟩ := ih
    obtain ⟨p, hpB, hpp⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, by omega, ?_⟩
    have hsub : ((((Finset.range (B + 1)).filter Nat.Prime).erase 2).erase 3) ⊂
        ((((Finset.range (p + 1)).filter Nat.Prime).erase 2).erase 3) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨p, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, by omega, hpp⟩
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
          omega
      · intro q hq
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨hq.1, hq.2.1, by omega, hq.2.2.2⟩
    have hlt := Finset.card_lt_card hsub
    omega

theorem w_disproof : ¬ (∃ M : ℕ, ∀ B : ℕ, ∃ y : ℕ, y.Prime ∧ B ≤ y ∧ maxAbsSum y < M) := by
  rintro ⟨M, hM⟩
  have hpi : Real.pi < 4 := Real.pi_lt_four
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (64 * (M + 1 : ℝ) ^ 2) ≤ (3 / 2 : ℝ) ^ k := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).eventually_ge_atTop
      (64 * (M + 1 : ℝ) ^ 2)
    exact ht.exists
  obtain ⟨B, hB5, hcardB⟩ := exists_many_primes_ge5 k
  obtain ⟨y, _, hyB, hymax⟩ := hM B
  have hy3 : 3 ≤ y := by omega
  have hmain := maxAbsSum_sq_ge y hy3
  dsimp only at hmain
  set T := ((Finset.range (y + 1)).filter Nat.Prime).erase 3
  set T5 := (((Finset.range (B + 1)).filter Nat.Prime).erase 2).erase 3
  have hT5_sub : T5 ⊆ T := by
    intro p hp
    simp only [T5, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1, by omega, hp.2.2.2⟩
  have hprod_ge : (3 / 2 : ℝ) ^ k ≤ ∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) := by
    calc (3 / 2 : ℝ) ^ k
      _ ≤ (3 / 2 : ℝ) ^ T5.card :=
        pow_le_pow_right₀ (by norm_num) hcardB
      _ = ∏ _p ∈ T5, (3 / 2 : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T5, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) := by
        refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp5 : (5 : ℝ) ≤ p := by
          have : 5 ≤ p := by
            have := hpp.two_le
            have : p ≠ 4 := fun h => by subst h; norm_num at hpp
            omega
          exact_mod_cast this
        have hdiv : (4 / 5 : ℝ) ≤ (p - 1 : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        nlinarith
      _ ≤ ∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) := by
        rw [← Finset.prod_sdiff hT5_sub]
        have h1 : 1 ≤ ∏ p ∈ T \ T5, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) :=
          Finset.one_le_prod fun p _ => by nlinarith [sq_nonneg ((p - 1 : ℝ) / (p : ℝ))]
        have h2 : 0 ≤ ∏ p ∈ T5, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) :=
          Finset.prod_nonneg fun p _ => by positivity
        nlinarith
  have hM_le : ((maxAbsSum y : ℝ)) ^ 2 < (M : ℝ) ^ 2 := by
    have hlt : (maxAbsSum y : ℝ) < (M : ℝ) := by exact_mod_cast hymax
    nlinarith
  have hpi2 : 4 * Real.pi ^ 2 < 64 := by nlinarith [Real.pi_pos]
  have hcoeff : (0 : ℝ) < 3 / (4 * Real.pi ^ 2) := by positivity
  have hlb : (M + 1 : ℝ) ^ 2 ≤ (3 / (4 * Real.pi ^ 2)) * (3 / 2 : ℝ) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hlb2 : (3 / (4 * Real.pi ^ 2)) * (3 / 2 : ℝ) ^ k ≤
      (3 / (4 * Real.pi ^ 2)) * ∏ p ∈ T, (1 + ((p - 1 : ℝ) / (p : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hprod_ge hcoeff.le
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

end Disproof232399

end OMA.S_mo_232399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232399.main) := OMA.S_mo_232399.w_disproof

