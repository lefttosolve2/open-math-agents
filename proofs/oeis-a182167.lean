import OMAStatements.S_oeis_a182167
import Mathlib

namespace OMA.P_oeis_a182167

private lemma fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Nat.fib_zero]
    | 1 => simp [Nat.fib_one]
    | k + 2 =>
      rw [Nat.fib_add_two]
      have h1 : Nat.fib k ≤ 2 ^ k := ih k (by omega)
      have h2 : Nat.fib (k + 1) ≤ 2 ^ (k + 1) := ih (k + 1) (by omega)
      have h3 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega

private lemma fib_cassini_int (r : ℕ) :
    (Nat.fib (r + 1) : ℤ) ^ 2 - (Nat.fib r : ℤ) * (Nat.fib (r + 1) : ℤ) -
      (Nat.fib r : ℤ) ^ 2 = (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ r ih =>
    have hrec : (Nat.fib (r + 2) : ℤ) = (Nat.fib r : ℤ) + (Nat.fib (r + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    rw [show r + 1 + 1 = r + 2 from rfl, hrec, pow_succ]
    linear_combination -ih

private lemma fib_cassini_zmod (p r : ℕ) :
    (2 * (Nat.fib (r + 1) : ZMod p) - (Nat.fib r : ZMod p)) ^ 2 =
      5 * (Nat.fib r : ZMod p) ^ 2 + 4 * (-1 : ZMod p) ^ r := by
  have h := congr_arg (Int.cast : ℤ → ZMod p) (fib_cassini_int r)
  push_cast at h
  linear_combination 4 * h

private lemma charP_qa (p : ℕ) : CharP (QuadraticAlgebra (ZMod p) 1 1) p :=
  ⟨fun n => by
    simp [QuadraticAlgebra.ext_iff, ZMod.natCast_eq_zero_iff]⟩

private lemma omega_pow_succ (p n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (n + 1) =
      ⟨(Nat.fib n : ZMod p), (Nat.fib (n + 1) : ZMod p)⟩ := by
  induction n with
  | zero =>
    ext <;> simp [QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      Nat.fib_zero, Nat.fib_one]
  | succ n ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk, show n + 1 + 1 = n + 2 from rfl,
      Nat.fib_add_two]
    ext <;> simp

private lemma omega_pow_p_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (p ^ 2 - 1) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  letI : CharP (QuadraticAlgebra (ZMod p) 1 1) p := charP_qa p
  let R := QuadraticAlgebra (ZMod p) 1 1
  let α : R := QuadraticAlgebra.omega
  let β : R := 2 * α - 1
  have hα2 : α * α = 1 + α := by
    change QuadraticAlgebra.omega * QuadraticAlgebra.omega = 1 + QuadraticAlgebra.omega
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im]
  have hαinv : α * (⟨-1, 1⟩ : R) = 1 := by
    change QuadraticAlgebra.omega * ⟨-1, 1⟩ = 1
    rw [QuadraticAlgebra.omega_mul_mk]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hβ2 : β ^ 2 = QuadraticAlgebra.C (5 : ZMod p) := by
    have h5 : (QuadraticAlgebra.C (5 : ZMod p) : R) = 5 := QuadraticAlgebra.C_ofNat 5
    rw [h5]
    dsimp only [β]
    linear_combination 4 * hα2
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let k : ℕ := (p - 1) / 2
  have hk : 2 * k + 1 = p := by omega
  have h2k : 2 * k = p - 1 := by omega
  have hway1 : β ^ p = QuadraticAlgebra.C ((5 : ZMod p) ^ k) * β := by
    calc
      β ^ p = β ^ (2 * k + 1) := by rw [hk]
      _ = β ^ (2 * k) * β := pow_succ β (2 * k)
      _ = (β ^ 2) ^ k * β := by rw [pow_mul]
      _ = (QuadraticAlgebra.C (5 : ZMod p)) ^ k * β := by rw [hβ2]
      _ = QuadraticAlgebra.C ((5 : ZMod p) ^ k) * β := by rw [← QuadraticAlgebra.C_pow]
  have h2pow : (2 : R) ^ p = 2 := by
    have h2z : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
    calc
      (2 : R) ^ p = (QuadraticAlgebra.C (2 : ZMod p) : R) ^ p := by
        rw [QuadraticAlgebra.C_ofNat 2]
      _ = QuadraticAlgebra.C ((2 : ZMod p) ^ p) := (QuadraticAlgebra.C_pow p 2).symm
      _ = QuadraticAlgebra.C (2 : ZMod p) := by rw [h2z]
      _ = 2 := QuadraticAlgebra.C_ofNat 2
  have hodd_p : Odd p := ⟨k, by omega⟩
  have hway2 : β ^ p = 2 * α ^ p - 1 := by
    calc
      β ^ p = (2 * α + (-1)) ^ p := by dsimp only [β]; rw [sub_eq_add_neg]
      _ = (2 * α) ^ p + (-1 : R) ^ p := add_pow_char (2 * α) (-1) p
      _ = (2 : R) ^ p * α ^ p + (-1 : R) ^ p := by rw [mul_pow]
      _ = 2 * α ^ p + (-1 : R) := by rw [h2pow, hodd_p.neg_one_pow]
      _ = 2 * α ^ p - 1 := (sub_eq_add_neg _ _).symm
  have hboth : 2 * α ^ p - 1 = QuadraticAlgebra.C ((5 : ZMod p) ^ k) * (2 * α - 1) :=
    hway2.symm.trans hway1
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2inv : (2 : R) * QuadraticAlgebra.C ((2 : ZMod p)⁻¹) = 1 := by
    rw [← QuadraticAlgebra.C_ofNat 2, ← QuadraticAlgebra.C_mul, mul_inv_cancel₀ h2ne,
      QuadraticAlgebra.C_one]
  have cancel2 : ∀ x y : R, 2 * x = 2 * y → x = y := by
    intro x y hxy
    have hmul := congr_arg (fun z : R => QuadraticAlgebra.C ((2 : ZMod p)⁻¹) * z) hxy
    dsimp only at hmul
    linear_combination hmul - x * h2inv + y * h2inv
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h5sq : ((5 : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, h2k]
    exact ZMod.pow_card_sub_one_eq_one h5ne
  have h5fac : ((5 : ZMod p) ^ k - 1) * ((5 : ZMod p) ^ k + 1) = 0 := by
    linear_combination h5sq
  rcases mul_eq_zero.1 h5fac with h5 | h5
  · have h5eq : (5 : ZMod p) ^ k = 1 := eq_of_sub_eq_zero h5
    rw [h5eq, QuadraticAlgebra.C_one, one_mul] at hboth
    have hαp : α ^ p = α := cancel2 _ _ (by linear_combination hboth)
    have hαpm1 : α ^ (p - 1) = 1 := by
      have hp1 : p - 1 + 1 = p := by omega
      have hmul : α ^ (p - 1) * α = 1 * α := by
        rw [← pow_succ, hp1, hαp, one_mul]
      have hmul' := congr_arg (fun z : R => z * (⟨-1, 1⟩ : R)) hmul
      dsimp only at hmul'
      linear_combination hmul' - α ^ (p - 1) * hαinv + hαinv
    have hmul_eq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := by nlinarith
      zify [h1, h2]
      ring
    change α ^ (p ^ 2 - 1) = 1
    rw [← hmul_eq, pow_mul, hαpm1, one_pow]
  · have h5eq : (5 : ZMod p) ^ k = -1 := eq_neg_of_add_eq_zero_left h5
    rw [h5eq, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_one] at hboth
    have hαp : α ^ p = 1 - α := cancel2 _ _ (by linear_combination hboth)
    have hαpp1 : α ^ (p + 1) = -1 := by
      rw [pow_succ, hαp]
      linear_combination -hα2
    have hα2pp1 : α ^ (2 * (p + 1)) = 1 := by
      rw [mul_comm, pow_mul, hαpp1]
      ring
    have hmul_eq : 2 * (p + 1) * k = p ^ 2 - 1 := by
      have h2 : 1 ≤ p ^ 2 := by nlinarith
      zify [h2]
      rw [← hk]
      push_cast
      ring
    change α ^ (p ^ 2 - 1) = 1
    rw [← hmul_eq, pow_mul, hα2pp1, one_pow]

private lemma prime_div_freq_bound {p K : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hK : 0 < K) (hpK : 2 ^ K < p) (m N : ℕ) :
    (((Finset.Icc 1 (N + 1)).filter
      (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card : ℝ) ≤
      ((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) + 1) * 8 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let R := QuadraticAlgebra (ZMod p) 1 1
  let α : R := QuadraticAlgebra.omega
  have hex : ∃ d : ℕ, 0 < d ∧ α ^ d = 1 :=
    ⟨p ^ 2 - 1, by nlinarith, omega_pow_p_sq_sub_one hp hp5⟩
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ α ^ d = 1 := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  have hd_pow : α ^ d = 1 := hd_spec.2
  have hd_min : ∀ t : ℕ, 0 < t → t < d → α ^ t ≠ 1 := fun t ht htd h =>
    Nat.find_min hex htd ⟨ht, h⟩
  have hd_dvd : d ∣ p ^ 2 - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hpos : 0 < (p ^ 2 - 1) % d := Nat.pos_of_ne_zero hne
    have hlt : (p ^ 2 - 1) % d < d := Nat.mod_lt _ hd_pos
    have hpow : α ^ ((p ^ 2 - 1) % d) = 1 := by
      have h1 : α ^ (p ^ 2 - 1) = 1 := omega_pow_p_sq_sub_one hp hp5
      rw [← Nat.div_add_mod (p ^ 2 - 1) d, pow_add, pow_mul, hd_pow, one_pow, one_mul] at h1
      exact h1
    exact hd_min _ hpos hlt hpow
  have hcop_sq : Nat.Coprime p (p ^ 2 - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hsq : p ^ 2 = p * p := sq p
    have hle1 : 1 ≤ p ^ 2 := by nlinarith
    have hq1 : p * q + 1 = p * p := by omega
    have hqp : q < p := by nlinarith
    have hsub_pos : 1 ≤ p - q := by omega
    have hmul : p * (p - q) = 1 := by
      have : p * (p - q) + p * q = p * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hqp.le]
      omega
    nlinarith
  have hcop : Nat.Coprime p d := hcop_sq.of_dvd_right hd_dvd
  have hp_le : p ≤ 2 ^ d := by
    have hαd : α ^ d = ⟨(Nat.fib (d - 1) : ZMod p), (Nat.fib d : ZMod p)⟩ := by
      have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      simpa [α, hd1] using omega_pow_succ p (d - 1)
    have him : (Nat.fib d : ZMod p) = 0 := by
      have h := congr_arg QuadraticAlgebra.im (hαd.symm.trans hd_pow)
      simpa [QuadraticAlgebra.im_one] using h
    have hdvd_fib : p ∣ Nat.fib d := (ZMod.natCast_eq_zero_iff (Nat.fib d) p).1 him
    have hfib_pos : 0 < Nat.fib d := Nat.pos_of_ne_zero (by rw [Nat.fib_eq_zero]; omega)
    exact (Nat.le_of_dvd hfib_pos hdvd_fib).trans (fib_le_two_pow d)
  have hKd : K < d := by
    by_contra hle
    push_neg at hle
    have : 2 ^ d ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hle
    omega
  have hfib_mod : ∀ n : ℕ, (Nat.fib n : ZMod p) = (Nat.fib (n % d) : ZMod p) := by
    intro n
    have h1 : α ^ (n + 1) = α ^ (n % d + 1) := by
      calc
        α ^ (n + 1) = α ^ (d * (n / d) + (n % d + 1)) := by
          rw [← add_assoc, Nat.div_add_mod]
        _ = (α ^ d) ^ (n / d) * α ^ (n % d + 1) := by rw [pow_add, pow_mul]
        _ = α ^ (n % d + 1) := by rw [hd_pow, one_pow, one_mul]
    have hre := congr_arg QuadraticAlgebra.re h1
    simpa [α, omega_pow_succ] using hre
  have hα_inj : ∀ r₁ r₂ : ℕ, r₁ < d → r₂ < d → α ^ (r₁ + 1) = α ^ (r₂ + 1) → r₁ = r₂ := by
    have hαinv : α * (⟨-1, 1⟩ : R) = 1 := by
      change QuadraticAlgebra.omega * ⟨-1, 1⟩ = 1
      rw [QuadraticAlgebra.omega_mul_mk]
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hstep : ∀ a b : ℕ, a ≤ b → b < d → α ^ (a + 1) = α ^ (b + 1) → a = b := by
      intro a b hab hbd heq
      have hsub : α ^ (b - a) = 1 := by
        have hsplit : α ^ (b + 1) = α ^ (a + 1) * α ^ (b - a) := by
          rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega]
        have hmul : α ^ (a + 1) * (⟨-1, 1⟩ : R) ^ (a + 1) = 1 := by
          rw [← mul_pow, hαinv, one_pow]
        have h2 := congr_arg (fun z : R => z * (⟨-1, 1⟩ : R) ^ (a + 1)) (heq.trans hsplit)
        dsimp only at h2
        calc
          α ^ (b - a) = 1 * α ^ (b - a) := (one_mul _).symm
          _ = (α ^ (a + 1) * (⟨-1, 1⟩ : R) ^ (a + 1)) * α ^ (b - a) := by rw [hmul]
          _ = (α ^ (a + 1) * α ^ (b - a)) * (⟨-1, 1⟩ : R) ^ (a + 1) := by ring
          _ = α ^ (a + 1) * (⟨-1, 1⟩ : R) ^ (a + 1) := h2.symm
          _ = 1 := hmul
      by_contra hne
      exact hd_min (b - a) (by omega) (by omega) hsub
    intro r₁ r₂ hr₁ hr₂ heq
    rcases le_total r₁ r₂ with h | h
    · exact hstep r₁ r₂ h hr₂ heq
    · exact (hstep r₂ r₁ h hr₁ heq.symm).symm
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd2
    omega
  let T : ZMod p → ZMod p → Finset ℕ := fun u s =>
    (Finset.range d).filter (fun r =>
      (Nat.fib r : ZMod p) = u ∧ (2 * (Nat.fib (r + 1) : ZMod p) - u) ^ 2 = s)
  have hT_le : ∀ u s : ZMod p, (T u s).card ≤ 2 := by
    intro u s
    by_contra hgt
    push_neg at hgt
    rw [Finset.two_lt_card] at hgt
    rcases hgt with ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩
    simp only [T, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂ hr₃
    have hpair : ∀ a b : ℕ, a < d → b < d →
        (Nat.fib a : ZMod p) = u → (Nat.fib b : ZMod p) = u →
        2 * (Nat.fib (a + 1) : ZMod p) - u = 2 * (Nat.fib (b + 1) : ZMod p) - u → a = b := by
      intro a b ha hb hfa hfb hv
      have h2eq : (2 : ZMod p) * (Nat.fib (a + 1) : ZMod p) =
          (2 : ZMod p) * (Nat.fib (b + 1) : ZMod p) := by linear_combination hv
      have hf1 : (Nat.fib (a + 1) : ZMod p) = (Nat.fib (b + 1) : ZMod p) :=
        mul_left_cancel₀ h2ne h2eq
      apply hα_inj a b ha hb
      change (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (a + 1) =
        (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1) ^ (b + 1)
      rw [omega_pow_succ, omega_pow_succ, hfa, hfb, hf1]
    set v₁ : ZMod p := 2 * (Nat.fib (r₁ + 1) : ZMod p) - u
    set v₂ : ZMod p := 2 * (Nat.fib (r₂ + 1) : ZMod p) - u
    set v₃ : ZMod p := 2 * (Nat.fib (r₃ + 1) : ZMod p) - u
    have h12sq : (v₁ - v₂) * (v₁ + v₂) = 0 := by linear_combination hr₁.2.2 - hr₂.2.2
    have h13sq : (v₁ - v₃) * (v₁ + v₃) = 0 := by linear_combination hr₁.2.2 - hr₃.2.2
    rcases mul_eq_zero.1 h12sq with h | h
    · exact h12 (hpair r₁ r₂ hr₁.1 hr₂.1 hr₁.2.1 hr₂.2.1 (sub_eq_zero.1 h))
    · rcases mul_eq_zero.1 h13sq with h' | h'
      · exact h13 (hpair r₁ r₃ hr₁.1 hr₃.1 hr₁.2.1 hr₃.2.1 (sub_eq_zero.1 h'))
      · have hv23 : v₂ = v₃ := by linear_combination h - h'
        exact h23 (hpair r₂ r₃ hr₂.1 hr₃.1 hr₂.2.1 hr₃.2.1 hv23)
  let Sm : Finset ℕ := (Finset.range d).filter (fun r =>
    (Nat.fib r : ZMod p) = (m : ZMod p) ∨ (Nat.fib r : ZMod p) = -(m : ZMod p))
  have hSm_le : Sm.card ≤ 8 := by
    let u₀ : ZMod p := (m : ZMod p)
    let s₁ : ZMod p := 5 * u₀ ^ 2 + 4
    let s₂ : ZMod p := 5 * u₀ ^ 2 - 4
    have hsub : Sm ⊆ (T u₀ s₁ ∪ T u₀ s₂) ∪ (T (-u₀) s₁ ∪ T (-u₀) s₂) := by
      intro r hr
      simp only [Sm, Finset.mem_filter, Finset.mem_range] at hr
      have hcas := fib_cassini_zmod p r
      rcases Nat.even_or_odd r with hev | hodd
      · have hneg : (-1 : ZMod p) ^ r = 1 := hev.neg_one_pow
        rw [hneg, mul_one] at hcas
        rcases hr.2 with hfr | hfr
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          simp only [T, Finset.mem_filter, Finset.mem_range]
          rw [hfr] at hcas
          dsimp only [u₀, s₁]
          exact ⟨hr.1, hfr, hcas⟩
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          simp only [T, Finset.mem_filter, Finset.mem_range]
          rw [hfr] at hcas
          dsimp only [u₀, s₁]
          exact ⟨hr.1, hfr, by linear_combination hcas⟩
      · have hneg : (-1 : ZMod p) ^ r = -1 := hodd.neg_one_pow
        rw [hneg] at hcas
        rcases hr.2 with hfr | hfr
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          simp only [T, Finset.mem_filter, Finset.mem_range]
          rw [hfr] at hcas
          dsimp only [u₀, s₂]
          exact ⟨hr.1, hfr, by linear_combination hcas⟩
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          simp only [T, Finset.mem_filter, Finset.mem_range]
          rw [hfr] at hcas
          dsimp only [u₀, s₂]
          exact ⟨hr.1, hfr, by linear_combination hcas⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T u₀ s₁ ∪ T u₀ s₂) (T (-u₀) s₁ ∪ T (-u₀) s₂)
    have h3 := Finset.card_union_le (T u₀ s₁) (T u₀ s₂)
    have h4 := Finset.card_union_le (T (-u₀) s₁) (T (-u₀) s₂)
    have ht1 := hT_le u₀ s₁
    have ht2 := hT_le u₀ s₂
    have ht3 := hT_le (-u₀) s₁
    have ht4 := hT_le (-u₀) s₂
    omega
  let Ap : Finset ℕ := (Finset.Icc 1 (N + 1)).filter
    (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)
  let B : Finset (ℕ × ℕ) := Finset.range ((N + 1) / (p * d) + 1) ×ˢ Sm
  have hmaps : Set.MapsTo (fun n : ℕ => (n / (p * d), n % d)) (Ap : Set ℕ) (B : Set (ℕ × ℕ)) := by
    intro n hn
    simp only [Finset.mem_coe, Ap, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_range, Sm, Finset.mem_filter]
    have hdiv_le : n / (p * d) ≤ (N + 1) / (p * d) := Nat.div_le_div_right hn.1.2
    refine ⟨by omega, Nat.mod_lt n hd_pos, ?_⟩
    have hn_zero : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hn.2.2
    have ha : min (Nat.fib n % n) (n - Nat.fib n % n) = m := hn.2.1
    rw [← hfib_mod n]
    rcases le_total (Nat.fib n % n) (n - Nat.fib n % n) with hle | hle
    · left
      rw [min_eq_left hle] at ha
      have hdiv := Nat.div_add_mod (Nat.fib n) n
      have hc := congr_arg (Nat.cast : ℕ → ZMod p) hdiv
      push_cast at hc
      rw [hn_zero, zero_mul, zero_add, ha] at hc
      exact hc.symm
    · right
      rw [min_eq_right hle] at ha
      have hlt : Nat.fib n % n < n := Nat.mod_lt _ (by omega)
      have hdiv := Nat.div_add_mod (Nat.fib n) n
      have hsum : Nat.fib n + m = n * (Nat.fib n / n) + n := by omega
      have hc := congr_arg (Nat.cast : ℕ → ZMod p) hsum
      push_cast at hc
      rw [hn_zero, zero_mul, add_zero] at hc
      exact eq_neg_of_add_eq_zero_left hc
  have hinj : Set.InjOn (fun n : ℕ => (n / (p * d), n % d)) (Ap : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Ap, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hq : n₁ / (p * d) = n₂ / (p * d) := congr_arg Prod.fst heq
    have hm : n₁ % d = n₂ % d := congr_arg Prod.snd heq
    have hpd_pos : 0 < p * d := mul_pos hp.pos hd_pos
    set r₁ : ℕ := n₁ % (p * d)
    set r₂ : ℕ := n₂ % (p * d)
    have hr₁_lt : r₁ < p * d := Nat.mod_lt n₁ hpd_pos
    have hr₂_lt : r₂ < p * d := Nat.mod_lt n₂ hpd_pos
    have hdvd_r : ∀ n : ℕ, p ∣ n → p ∣ n % (p * d) := by
      intro n hpn
      rcases hpn with ⟨t, ht⟩
      have hdiv := Nat.div_add_mod n (p * d)
      have hassoc : p * d * (n / (p * d)) = p * (d * (n / (p * d))) := by ring
      have hle : d * (n / (p * d)) ≤ t := by
        have : p * (d * (n / (p * d))) ≤ p * t := by omega
        nlinarith
      refine ⟨t - d * (n / (p * d)), ?_⟩
      have hadd : p * (t - d * (n / (p * d))) + p * (d * (n / (p * d))) = p * t := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega
    have hr₁_p : p ∣ r₁ := hdvd_r n₁ hn₁.2.2
    have hr₂_p : p ∣ r₂ := hdvd_r n₂ hn₂.2.2
    have hr_mod : r₁ % d = r₂ % d := by
      rw [Nat.mod_mod_of_dvd n₁ (dvd_mul_left d p), Nat.mod_mod_of_dvd n₂ (dvd_mul_left d p), hm]
    have hstep_r : ∀ a b : ℕ, a ≤ b → b < p * d → p ∣ a → p ∣ b → a % d = b % d → a = b := by
      intro a b hab hblt hpa hpb hmd
      have hp_sub : p ∣ b - a := by
        rcases hpa with ⟨x, rfl⟩
        rcases hpb with ⟨y, rfl⟩
        have hxy : x ≤ y := by nlinarith
        refine ⟨y - x, ?_⟩
        have hadd : p * (y - x) + p * x = p * y := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hxy]
        omega
      have hd_sub : d ∣ b - a := by
        have ha_div := Nat.div_add_mod a d
        have hb_div := Nat.div_add_mod b d
        have hqle : a / d ≤ b / d := by
          have : d * (a / d) ≤ d * (b / d) := by omega
          nlinarith
        refine ⟨b / d - a / d, ?_⟩
        have hadd : d * (b / d - a / d) + d * (a / d) = d * (b / d) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
        omega
      rcases hp_sub with ⟨u, hu⟩
      have hdu : d ∣ u := (hcop.symm.dvd_mul_left).1 (hu ▸ hd_sub)
      rcases hdu with ⟨v, hv⟩
      have hba : b - a = p * d * v := by rw [hu, hv]; ring
      by_cases hv0 : v = 0
      · rw [hv0, mul_zero] at hba
        omega
      · have hv1 : 1 ≤ v := by omega
        have : p * d ≤ p * d * v := by nlinarith
        omega
    have hr_eq : r₁ = r₂ := by
      rcases le_total r₁ r₂ with h | h
      · exact hstep_r r₁ r₂ h hr₂_lt hr₁_p hr₂_p hr_mod
      · exact (hstep_r r₂ r₁ h hr₁_lt hr₂_p hr₁_p hr_mod.symm).symm
    calc
      n₁ = p * d * (n₁ / (p * d)) + r₁ := (Nat.div_add_mod n₁ (p * d)).symm
      _ = p * d * (n₂ / (p * d)) + r₂ := by rw [hq, hr_eq]
      _ = n₂ := Nat.div_add_mod n₂ (p * d)
  have hcard_nat : Ap.card ≤ ((N + 1) / (p * d) + 1) * 8 := by
    calc
      Ap.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = ((N + 1) / (p * d) + 1) * Sm.card := by
        simp [B, Finset.card_product, Finset.card_range]
      _ ≤ ((N + 1) / (p * d) + 1) * 8 := Nat.mul_le_mul_left _ hSm_le
  have hpd_pos_r : (0 : ℝ) < (p : ℝ) * (d : ℝ) := by positivity
  have hpK_pos_r : (0 : ℝ) < (p : ℝ) * (K : ℝ) := by positivity
  have hdiv_le : (((N + 1) / (p * d) : ℕ) : ℝ) ≤ (N + 1 : ℝ) / ((p : ℝ) * (d : ℝ)) := by
    rw [le_div_iff₀ hpd_pos_r]
    have hnat : (N + 1) / (p * d) * (p * d) ≤ N + 1 := by
      have := Nat.div_add_mod (N + 1) (p * d)
      have : p * d * ((N + 1) / (p * d)) = (N + 1) / (p * d) * (p * d) := by ring
      omega
    exact_mod_cast hnat
  have hK_le_d : (K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hKd.le
  have hdiv_K : (N + 1 : ℝ) / ((p : ℝ) * (d : ℝ)) ≤ (N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) := by
    rw [div_le_iff₀ hpd_pos_r]
    calc
      (N + 1 : ℝ) = ((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ))) * ((p : ℝ) * (K : ℝ)) :=
        (div_mul_cancel₀ _ hpK_pos_r.ne').symm
      _ ≤ ((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ))) * ((p : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_le_d (by positivity))
          (by positivity)
  have hcard_r : (Ap.card : ℝ) ≤ ((((N + 1) / (p * d) : ℕ) : ℝ) + 1) * 8 := by
    exact_mod_cast hcard_nat
  change (Ap.card : ℝ) ≤ ((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) + 1) * 8
  linarith

private lemma coprime_prod_left (S : Finset ℕ) (n : ℕ) (h : ∀ p ∈ S, Nat.Coprime p n) :
    Nat.Coprime (∏ p ∈ S, p) n :=
  Nat.coprime_prod_left_iff.2 h

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.totient_one]
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      (coprime_prod_left s p fun q hq => by
        have hne : q ≠ p := fun h => hp (h ▸ hq)
        exact (Nat.coprime_primes (hs_prime q hq) hp_prime).2 hne).symm
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_prime]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_mul, hsub, mul_div_mul_comm, ih hs_prime]
    congr 1
    exact same_sub_div hp0

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_one_sub_le_exp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ S, (1 / (p : ℝ)))) := by
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
    apply prod_le_prod_nonneg
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).one_le
      have hdiv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  calc
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := h1
    _ = Real.exp (∑ p ∈ S, -(1 / (p : ℝ))) := (Real.exp_sum S _).symm
    _ = Real.exp (-(∑ p ∈ S, (1 / (p : ℝ)))) := by rw [Finset.sum_neg_distrib]

private lemma exists_prime_set_sum_ge (n k : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ k ≤ p) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  induction n with
  | zero =>
    exact ⟨∅, by simp, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨S₁, hS₁, hsum₁⟩
    let k' : ℕ := max k (S₁.sup id + 1)
    let S₂ : Finset ℕ := (4 ^ (k'.primesBelow.card + 1)).succ.primesBelow \ k'.primesBelow
    have hS₂ : ∀ p ∈ S₂, p.Prime ∧ k' ≤ p := by
      intro p hp
      simp only [S₂, Finset.mem_sdiff, Nat.mem_primesBelow] at hp
      refine ⟨hp.1.2, ?_⟩
      by_contra hlt
      push_neg at hlt
      exact hp.2 ⟨hlt, hp.1.2⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hle1 : p ≤ S₁.sup id := Finset.le_sup (f := id) hp₁
      have hge2 : k' ≤ p := (hS₂ p hp₂).2
      have hk' : S₁.sup id + 1 ≤ k' := le_max_right _ _
      omega
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.1 hp with h1 | h2
      · exact hS₁ p h1
      · exact ⟨(hS₂ p h2).1, le_trans (le_max_left _ _) (hS₂ p h2).2⟩
    · rw [Finset.sum_union hdisj]
      have hsum₂ : (1 / 2 : ℝ) ≤ ∑ p ∈ S₂, (1 / (p : ℝ)) :=
        one_half_le_sum_primes_ge_one_div k'
      push_cast
      linarith

private lemma trim_sum_le_add_one (S : Finset ℕ) (f : ℕ → ℝ) (M : ℕ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) (hsum : (M : ℝ) ≤ ∑ p ∈ S, f p) :
    ∃ T ⊆ S, (M : ℝ) ≤ ∑ p ∈ T, f p ∧ ∑ p ∈ T, f p ≤ (M : ℝ) + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    exact ⟨∅, Finset.Subset.refl _, by rw [Finset.sum_empty]; linarith,
      by rw [Finset.sum_empty]; linarith⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hs : (M : ℝ) ≤ ∑ p ∈ s, f p
    · rcases ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)) hs with ⟨T, hTs, hlo, hhi⟩
      exact ⟨T, hTs.trans (Finset.subset_insert a s), hlo, hhi⟩
    · push_neg at hs
      have hfa : f a ≤ 1 := (hf a (Finset.mem_insert_self a s)).2
      refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact hsum
      · rw [Finset.sum_insert ha]
        linarith

private lemma card_filter_exists_dvd_le (U T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (U.filter (fun n => P n ∧ ∃ p ∈ T, p ∣ n)).card ≤
      ∑ p ∈ T, (U.filter (fun n => P n ∧ p ∣ n)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hsub : U.filter (fun n => P n ∧ ∃ q ∈ insert p s, q ∣ n) ⊆
        U.filter (fun n => P n ∧ p ∣ n) ∪ U.filter (fun n => P n ∧ ∃ q ∈ s, q ∣ n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      rcases hn.2.2 with ⟨q, hq, hqn⟩
      rcases Finset.mem_insert.1 hq with rfl | hqs
      · exact Or.inl ⟨hn.1, hn.2.1, hqn⟩
      · exact Or.inr ⟨hn.1, hn.2.1, q, hqs, hqn⟩
    rw [Finset.sum_insert hp]
    calc
      (U.filter (fun n => P n ∧ ∃ q ∈ insert p s, q ∣ n)).card
          ≤ (U.filter (fun n => P n ∧ p ∣ n) ∪
              U.filter (fun n => P n ∧ ∃ q ∈ s, q ∣ n)).card := Finset.card_le_card hsub
      _ ≤ (U.filter (fun n => P n ∧ p ∣ n)).card +
            (U.filter (fun n => P n ∧ ∃ q ∈ s, q ∣ n)).card := Finset.card_union_le _ _
      _ ≤ (U.filter (fun n => P n ∧ p ∣ n)).card +
            ∑ q ∈ s, (U.filter (fun n => P n ∧ q ∣ n)).card := Nat.add_le_add_left ih _

private lemma card_coprime_Icc_le (Q N : ℕ) (hQ : 0 < Q) :
    ((Finset.Icc 1 (N + 1)).filter (fun n => Nat.Coprime Q n)).card ≤
      ((N + 1) / Q + 1) * Q.totient := by
  let A₀ : Finset ℕ := (Finset.Icc 1 (N + 1)).filter (fun n => Nat.Coprime Q n)
  let B₀ : Finset (ℕ × ℕ) :=
    Finset.range ((N + 1) / Q + 1) ×ˢ (Finset.range Q).filter Q.Coprime
  have hmaps : Set.MapsTo (fun n : ℕ => (n / Q, n % Q)) (A₀ : Set ℕ) (B₀ : Set (ℕ × ℕ)) := by
    intro n hn
    simp only [Finset.mem_coe, A₀, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, B₀, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    have hdiv_le : n / Q ≤ (N + 1) / Q := Nat.div_le_div_right hn.1.2
    refine ⟨by omega, Nat.mod_lt n hQ, ?_⟩
    have hcop : Nat.Coprime Q n := hn.2
    rwa [← Nat.div_add_mod n Q, Nat.coprime_mul_left_add_right] at hcop
  have hinj : Set.InjOn (fun n : ℕ => (n / Q, n % Q)) (A₀ : Set ℕ) := by
    intro n₁ _ n₂ _ heq
    have hq : n₁ / Q = n₂ / Q := congr_arg Prod.fst heq
    have hm : n₁ % Q = n₂ % Q := congr_arg Prod.snd heq
    calc
      n₁ = Q * (n₁ / Q) + n₁ % Q := (Nat.div_add_mod n₁ Q).symm
      _ = Q * (n₂ / Q) + n₂ % Q := by rw [hq, hm]
      _ = n₂ := Nat.div_add_mod n₂ Q
  calc
    A₀.card ≤ B₀.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = ((N + 1) / Q + 1) * Q.totient := by
      simp [B₀, Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]

private lemma eventually_freq_div_le (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) / (N + 1 : ℝ) ≤ ε := by
  classical
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 / ε)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
  have hM_inv : 1 / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hM_pos_r]
    have : 4 < (M : ℝ) * ε := (div_lt_iff₀ hε).1 hM_gt
    nlinarith
  let K : ℕ := 8 * (M + 1) * M + 1
  have hK_pos : 0 < K := by omega
  let P₀ : ℕ := max 6 (2 ^ K + 1)
  obtain ⟨S, hS, hS_sum⟩ := exists_prime_set_sum_ge (2 * M) P₀
  have hS_sum' : (M : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
    have hcast : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
    linarith
  have hS_unit : ∀ p ∈ S, 0 ≤ (1 / (p : ℝ)) ∧ (1 / (p : ℝ)) ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.one_le
    exact ⟨by positivity, div_le_one_of_le₀ hp1 (by positivity)⟩
  obtain ⟨T, hTS, hT_lo, hT_hi⟩ := trim_sum_le_add_one S (fun p => 1 / (p : ℝ)) M hS_unit hS_sum'
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (hS p (hTS hp)).1
  have hT_ge : ∀ p ∈ T, P₀ ≤ p := fun p hp => (hS p (hTS hp)).2
  let Q : ℕ := ∏ p ∈ T, p
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => (hT_prime p hp).pos)
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hterm1 : (Q.totient : ℝ) / (Q : ℝ) ≤ ε / 4 := by
    have h1 : (Q.totient : ℝ) / (Q : ℝ) = ∏ p ∈ T, (1 - 1 / (p : ℝ)) :=
      totient_prod_primes T hT_prime
    have h2 : ∏ p ∈ T, (1 - 1 / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ T, (1 / (p : ℝ)))) :=
      prod_one_sub_le_exp T hT_prime
    have h3 : Real.exp (-(∑ p ∈ T, (1 / (p : ℝ)))) ≤ Real.exp (-(M : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg hT_lo)
    have h4 : Real.exp (-(M : ℝ)) ≤ 1 / (M : ℝ) := by
      rw [Real.exp_neg, one_div]
      have hexp : (M : ℝ) ≤ Real.exp (M : ℝ) := by
        have := Real.add_one_le_exp (M : ℝ)
        linarith
      exact inv_anti₀ hM_pos_r hexp
    linarith
  have hterm2 : (8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ))) ≤ ε / 4 := by
    have hK_r : (K : ℝ) = 8 * ((M : ℝ) + 1) * (M : ℝ) + 1 := by
      dsimp only [K]
      push_cast
      ring
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by positivity
    have hmul : (8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ))) ≤
        (8 / (K : ℝ)) * ((M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hT_hi (by positivity)
    have hfrac : (8 / (K : ℝ)) * ((M : ℝ) + 1) ≤ 1 / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos_r,
        show (8 / (K : ℝ)) * ((M : ℝ) + 1) * (M : ℝ) =
          (8 * ((M : ℝ) + 1) * (M : ℝ)) / (K : ℝ) by ring,
        div_le_iff₀ hK_pos_r, hK_r]
      linarith
    linarith
  let C : ℝ := (Q.totient : ℝ) + 8 * (T.card : ℝ)
  have hC_nonneg : 0 ≤ C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hsplit : (Finset.Icc 1 (N + 1)).filter (fun n => OMA.S_oeis_a182167.a n = m) ⊆
      (Finset.Icc 1 (N + 1)).filter (fun n => Nat.Coprime Q n) ∪
      (Finset.Icc 1 (N + 1)).filter
        (fun n => OMA.S_oeis_a182167.a n = m ∧ ∃ p ∈ T, p ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases hex : ∃ p ∈ T, p ∣ n
    · exact Or.inr ⟨hn.1, hn.2, hex⟩
    · left
      refine ⟨hn.1, coprime_prod_left T n fun p hp => ?_⟩
      rw [(hT_prime p hp).coprime_iff_not_dvd]
      intro hdvd
      exact hex ⟨p, hp, hdvd⟩
  have hcard_total : OMA.S_oeis_a182167.freq m (N + 1) ≤
      ((N + 1) / Q + 1) * Q.totient +
      ∑ p ∈ T, ((Finset.Icc 1 (N + 1)).filter
        (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card := by
    unfold OMA.S_oeis_a182167.freq
    calc
      ((Finset.Icc 1 (N + 1)).filter (fun n => OMA.S_oeis_a182167.a n = m)).card
          ≤ (((Finset.Icc 1 (N + 1)).filter (fun n => Nat.Coprime Q n)) ∪
              ((Finset.Icc 1 (N + 1)).filter
                (fun n => OMA.S_oeis_a182167.a n = m ∧ ∃ p ∈ T, p ∣ n))).card :=
            Finset.card_le_card hsplit
      _ ≤ ((Finset.Icc 1 (N + 1)).filter (fun n => Nat.Coprime Q n)).card +
            ((Finset.Icc 1 (N + 1)).filter
              (fun n => OMA.S_oeis_a182167.a n = m ∧ ∃ p ∈ T, p ∣ n)).card :=
            Finset.card_union_le _ _
      _ ≤ ((N + 1) / Q + 1) * Q.totient +
            ∑ p ∈ T, ((Finset.Icc 1 (N + 1)).filter
              (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card :=
            Nat.add_le_add (card_coprime_Icc_le Q N hQ_pos)
              (card_filter_exists_dvd_le (Finset.Icc 1 (N + 1)) T
                (fun n => OMA.S_oeis_a182167.a n = m))
  have hcop_r : ((((N + 1) / Q + 1) * Q.totient : ℕ) : ℝ) ≤
      (N + 1 : ℝ) * ((Q.totient : ℝ) / (Q : ℝ)) + (Q.totient : ℝ) := by
    have hdiv_Q : (((N + 1) / Q : ℕ) : ℝ) ≤ (N + 1 : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos_r]
      have hnat : (N + 1) / Q * Q ≤ N + 1 := by
        have := Nat.div_add_mod (N + 1) Q
        have : Q * ((N + 1) / Q) = (N + 1) / Q * Q := by ring
        omega
      exact_mod_cast hnat
    have hQt_nonneg : (0 : ℝ) ≤ (Q.totient : ℝ) := by positivity
    push_cast
    rw [add_mul, one_mul]
    have : (((N + 1) / Q : ℕ) : ℝ) * (Q.totient : ℝ) ≤
        ((N + 1 : ℝ) / (Q : ℝ)) * (Q.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_Q hQt_nonneg
    have heq : ((N + 1 : ℝ) / (Q : ℝ)) * (Q.totient : ℝ) =
        (N + 1 : ℝ) * ((Q.totient : ℝ) / (Q : ℝ)) := by ring
    linarith
  have hsum_p_r :
      (∑ p ∈ T, (((Finset.Icc 1 (N + 1)).filter
        (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card : ℝ)) ≤
      (N + 1 : ℝ) * ((8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ)))) + 8 * (T.card : ℝ) := by
    have hle_each :
        ∑ p ∈ T, (((Finset.Icc 1 (N + 1)).filter
          (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card : ℝ) ≤
        ∑ p ∈ T, (((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) + 1) * 8) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp_ge := hT_ge p hp
      have hp5 : 5 < p := lt_of_lt_of_le (by omega : 5 < 6) (le_trans (le_max_left _ _) hp_ge)
      have hpK : 2 ^ K < p :=
        lt_of_lt_of_le (by omega : 2 ^ K < 2 ^ K + 1) (le_trans (le_max_right _ _) hp_ge)
      exact prime_div_freq_bound (hT_prime p hp) hp5 hK_pos hpK m N
    have hrew :
        ∑ p ∈ T, (((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) + 1) * 8) =
        (N + 1 : ℝ) * ((8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ)))) + 8 * (T.card : ℝ) := by
      have hpoint : ∀ p ∈ T, (((N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) + 1) * 8) =
          (N + 1 : ℝ) * (8 / (K : ℝ)) * (1 / (p : ℝ)) + 8 := by
        intro p hp
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hT_prime p hp).ne_zero
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK_pos.ne'
        have hdiv : (N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) =
            (N + 1 : ℝ) * (1 / (K : ℝ)) * (1 / (p : ℝ)) := by
          have h1 : (N + 1 : ℝ) / ((p : ℝ) * (K : ℝ)) * ((p : ℝ) * (K : ℝ)) =
              (N + 1 : ℝ) * (1 / (K : ℝ)) * (1 / (p : ℝ)) * ((p : ℝ) * (K : ℝ)) := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hp0 hK0)]
            calc
              (N + 1 : ℝ) = (N + 1 : ℝ) * (1 / (K : ℝ) * (K : ℝ)) * (1 / (p : ℝ) * (p : ℝ)) := by
                rw [div_mul_cancel₀ 1 hK0, div_mul_cancel₀ 1 hp0, mul_one, mul_one]
              _ = (N + 1 : ℝ) * (1 / (K : ℝ)) * (1 / (p : ℝ)) * ((p : ℝ) * (K : ℝ)) := by ring
          exact mul_right_cancel₀ (mul_ne_zero hp0 hK0) h1
        rw [hdiv]
        ring
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hfreq_r : (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) ≤
      (N + 1 : ℝ) * ((Q.totient : ℝ) / (Q : ℝ) +
        (8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ)))) + C := by
    have hcast0 : (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) ≤
        ((((N + 1) / Q + 1) * Q.totient +
          ∑ p ∈ T, ((Finset.Icc 1 (N + 1)).filter
            (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card : ℕ) : ℝ) :=
      Nat.cast_le.2 hcard_total
    have hcast : (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) ≤
        ((((N + 1) / Q + 1) * Q.totient : ℕ) : ℝ) +
        ∑ p ∈ T, (((Finset.Icc 1 (N + 1)).filter
          (fun n => OMA.S_oeis_a182167.a n = m ∧ p ∣ n)).card : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_sum] using hcast0
    dsimp only [C]
    rw [mul_add]
    linarith
  have hterm3' : C ≤ (ε / 2) * (N + 1 : ℝ) := by
    have hN_r : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hC_lt : 2 * C < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).1 hN₀
    nlinarith
  have hmul_terms : (N + 1 : ℝ) * ((Q.totient : ℝ) / (Q : ℝ) +
      (8 / (K : ℝ)) * (∑ p ∈ T, (1 / (p : ℝ)))) ≤ (N + 1 : ℝ) * (ε / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hN1_pos.le
  have hsum_eps : (N + 1 : ℝ) * (ε / 2) + (ε / 2) * (N + 1 : ℝ) = ε * (N + 1 : ℝ) := by ring
  rw [div_le_iff₀ hN1_pos]
  linarith

private lemma limsup_freq_eq_zero (m : ℕ) :
    Filter.limsup (fun N : ℕ => (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) / (N + 1))
      Filter.atTop = 0 := by
  let u : ℕ → ℝ := fun N => (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) / (N + 1 : ℝ)
  have hu_nonneg : ∀ N : ℕ, 0 ≤ u N := fun N => by
    dsimp only [u]
    positivity
  have hu_le_one : ∀ N : ℕ, u N ≤ 1 := fun N => by
    dsimp only [u]
    have hcard : OMA.S_oeis_a182167.freq m (N + 1) ≤ N + 1 := by
      unfold OMA.S_oeis_a182167.freq
      calc
        ((Finset.Icc 1 (N + 1)).filter (fun n => OMA.S_oeis_a182167.a n = m)).card
            ≤ (Finset.Icc 1 (N + 1)).card := Finset.card_filter_le _ _
        _ = N + 1 := by simp [Nat.card_Icc]
    have hcard_r : (OMA.S_oeis_a182167.freq m (N + 1) : ℝ) ≤ (N + 1 : ℝ) := by
      exact_mod_cast hcard
    exact div_le_one_of_le₀ hcard_r (by positivity)
  have hu_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of ⟨1, hu_le_one⟩
  have hu_cobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu_nonneg
  have hle : Filter.limsup u Filter.atTop ≤ 0 := by
    by_contra hgt
    push_neg at hgt
    have hhalf : Filter.limsup u Filter.atTop ≤ Filter.limsup u Filter.atTop / 2 :=
      Filter.limsup_le_of_le hu_cobdd (eventually_freq_div_le m (by linarith))
    linarith
  have hge : 0 ≤ Filter.limsup u Filter.atTop := by
    apply Filter.le_limsup_of_le hu_bdd
    intro b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
    exact le_trans (hu_nonneg N) (hN N le_rfl)
  exact le_antisymm hle hge

end OMA.P_oeis_a182167

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182167.main) := by
  intro hmain
  have h4 : ∃ i : ℕ, 4 = Nat.fib i := hmain 4 (fun m => by
    rw [OMA.P_oeis_a182167.limsup_freq_eq_zero 4,
      OMA.P_oeis_a182167.limsup_freq_eq_zero m]
    exact le_rfl)
  rcases h4 with ⟨i, hi⟩
  match i, hi with
  | 0, h | 1, h | 2, h | 3, h | 4, h =>
    exact absurd h (by decide)
  | k + 5, h =>
    have hfib5 : Nat.fib 5 = 5 := by decide
    have hge : 5 ≤ Nat.fib (k + 5) := hfib5 ▸ Nat.fib_mono (by omega : 5 ≤ k + 5)
    omega
