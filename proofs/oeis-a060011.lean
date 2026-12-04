import OMAStatements.S_oeis_a060011
import Mathlib

open OMA.S_oeis_a060011
open scoped BigOperators

noncomputable def a060011C (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k

noncomputable def a060011P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => a060011P k x + (a060011C (k+1) - a060011C k) * x^(k+1)

noncomputable def a060011D : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => a060011D k x +
      (a060011C (k+1) - a060011C k) * ((k : ℝ)+1) * x^k

lemma a060011_cpos (k : ℕ) : 0 < a060011C k := by
  unfold a060011C Nat.centralBinom
  exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : k ≤ 2*k)) (by positivity)

lemma a060011_crec (k : ℕ) :
    2 * ((k : ℝ)+1) * a060011C (k+1) = (2*(k : ℝ)+1) * a060011C k := by
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k : ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
      2*(2*(k : ℝ)+1)*(Nat.centralBinom k : ℝ) := by exact_mod_cast h
  simp only [a060011C, pow_succ]
  field_simp
  linarith

lemma a060011_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (a060011P k) (a060011D k x) x := by
  induction k with
  | zero => exact hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    change HasDerivAt (a060011P k + fun y => (a060011C (k+1) - a060011C k) * y^(k+1)) _ x
    simpa [a060011D, Nat.cast_succ, mul_assoc] using
      ih.add (((hasDerivAt_id x).pow (k+1)).const_mul (a060011C (k+1) - a060011C k))

lemma a060011_resid (k : ℕ) (x : ℝ) :
    (1-x) * a060011D k x + a060011P k x / 2 = a060011C k / 2 * x^k := by
  induction k with
  | zero => norm_num [a060011C, a060011D, a060011P, Nat.centralBinom]
  | succ k ih =>
    have h := a060011_crec k
    simp only [a060011D, a060011P, pow_succ]
    linear_combination ih + (1-x)*x^k/2 * h

lemma a060011_atZero (k : ℕ) : a060011P k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [a060011P, ih]

lemma a060011_error (k : ℕ) (x : ℝ) (hx : 0 < x) (hhalf : x ≤ 1/2) :
    0 < a060011P k x - Real.sqrt (1-x) ∧
      a060011P k x - Real.sqrt (1-x) ≤ 4 * a060011C k * x^(k+1) := by
  let f := fun t : ℝ => a060011P k t / Real.sqrt (1-t)
  have hc : ContinuousOn f (Set.Icc 0 x) := by
    apply ContinuousOn.div
    · exact fun t _ => (a060011_deriv k t).continuousAt.continuousWithinAt
    · fun_prop
    · intro t ht
      exact ne_of_gt (Real.sqrt_pos.2 (by linarith [ht.2]))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 x) :
      HasDerivAt f (a060011C k * t^k / (2 * Real.sqrt (1-t)^3)) t := by
    have hp : 0 < 1-t := by linarith [ht.2]
    have hs := Real.sqrt_pos.2 hp
    have hs2 := Real.sq_sqrt hp.le
    have hd' : HasDerivAt (fun y : ℝ => Real.sqrt (1-y))
        ((0-1)/(2*Real.sqrt (1-t))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).sqrt (ne_of_gt hp)
    have hcoef : a060011C k * t^k / (2 * Real.sqrt (1-t)^3) =
        (a060011D k t * Real.sqrt (1-t) - a060011P k t *
          ((0-1)/(2*Real.sqrt (1-t)))) / Real.sqrt (1-t)^2 := by
      field_simp [hs.ne']
      rw [hs2]
      linarith only [a060011_resid k t]
    rw [hcoef]
    exact (a060011_deriv k t).div hd' hs.ne'
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f _ hx hc hd
  have hf0 : f 0 = 1 := by simp [f, a060011_atZero]
  have hfx : 0 < Real.sqrt (1-x) := Real.sqrt_pos.2 (by linarith)
  have hfx1 : Real.sqrt (1-x) ≤ 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-x by linarith), Real.sqrt_nonneg (1-x)]
  have hs : (1/2 : ℝ) ≤ Real.sqrt (1-t) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-t by linarith [ht.2]), Real.sqrt_nonneg (1-t), ht.2]
  have hden : (1/8 : ℝ) ≤ Real.sqrt (1-t)^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hs 3
    norm_num at hh ⊢
    exact hh
  have hnum := mul_pos (a060011_cpos k) (pow_pos ht.1 k)
  have hq : 0 < a060011C k * t^k / (2 * Real.sqrt (1-t)^3) := by positivity
  have hb : a060011C k * t^k / (2 * Real.sqrt (1-t)^3) ≤ 4 * a060011C k * x^k := by
    calc
      _ ≤ a060011C k * t^k / (1/4) := by
        apply div_le_div_of_nonneg_left hnum.le (by norm_num)
        linarith
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le k) (a060011_cpos k).le
        linarith
  rw [hf0, sub_zero, eq_div_iff hx.ne'] at he
  have he' : a060011P k x - Real.sqrt (1-x) =
      a060011C k * t^k / (2 * Real.sqrt (1-t)^3) * x * Real.sqrt (1-x) := by
    calc
      _ = (f x - 1) * Real.sqrt (1-x) := by
        dsimp [f]
        field_simp [hfx.ne']
      _ = _ := by rw [← he]
  rw [he']
  refine ⟨mul_pos (mul_pos hq hx) hfx, ?_⟩
  calc
    _ ≤ (4 * a060011C k * x^k * x) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb hx.le) hfx1 hfx.le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (a060011_cpos k).le) (pow_nonneg hx.le _)) hx.le)
    _ = _ := by rw [pow_succ]; ring

def a060011U : ℕ → ℕ
  | 0 => 1
  | n+1 => a060011U n * (3*n+1) * (3*n+2)

lemma a060011_fact (n : ℕ) :
    (3*n).factorial = 3^n * n.factorial * a060011U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1) = ((3*n+1)+1)+1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ih]
    simp only [pow_succ, Nat.factorial_succ, a060011U]
    ring

lemma a060011_Umod (n : ℕ) : (a060011U n : ZMod 9) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast [a060011U]
    rw [ih, pow_succ]
    have hh : (3*(n : ZMod 9)+1)*(3*(n : ZMod 9)+2) = 2 := by
      calc
        _ = 9*((n : ZMod 9)^2+(n : ZMod 9))+2 := by ring
        _ = _ := by rw [show (9 : ZMod 9) = 0 by decide]; simp
    rw [mul_assoc, hh]

lemma a060011_bin (k : ℕ) :
    Nat.centralBinom (3*k) * a060011U k^2 =
      Nat.centralBinom k * a060011U (2*k) := by
  have hh (n : ℕ) : Nat.centralBinom n * n.factorial * n.factorial = (2*n).factorial := by
    unfold Nat.centralBinom
    simpa only [show 2*n-n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have h := hh (3*k)
  rw [show 2*(3*k) = 3*(2*k) by ring, a060011_fact (2*k), a060011_fact k, ← hh k,
    show 2*k = k+k by omega, pow_add, ← show 2*k = k+k by omega] at h
  apply mul_right_cancel₀ (show (3^k * k.factorial : ℕ)^2 ≠ 0 by positivity)
  calc
    _ = Nat.centralBinom (3*k) * (3^k * k.factorial * a060011U k) *
        (3^k * k.factorial * a060011U k) := by ring
    _ = _ := h.trans (by ring)

lemma a060011_binmod (k : ℕ) :
    (Nat.centralBinom (3*k) : ZMod 9) = Nat.centralBinom k := by
  have h := congrArg (fun n : ℕ => (n : ZMod 9)) (a060011_bin k)
  push_cast at h
  rw [a060011_Umod, a060011_Umod, ← pow_mul, mul_comm k 2] at h
  have h' := congrArg (fun a : ZMod 9 => a * 5^(2*k)) h
  simpa only [mul_assoc, ← mul_pow, show (2 : ZMod 9)*5=1 by decide, one_pow, mul_one] using h'

lemma a060011_7pow (k : ℕ) : (7 : ZMod 9)^k = 1 - 3*(k : ZMod 9) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 - 3*((k : ZMod 9)+1) + 9*(1-2*(k : ZMod 9)) := by ring
      _ = _ := by rw [show (9 : ZMod 9) = 0 by decide]; ring

lemma a060011_unit (k : ℕ) : (3*(k : ZMod 9)+1)*7^k = 1 := by
  rw [a060011_7pow]
  calc
    _ = 1 - 9*(k : ZMod 9)^2 := by ring
    _ = _ := by rw [show (9 : ZMod 9) = 0 by decide]; ring

lemma a060011_root (a : ℕ) (ha : 0 < a) :
    1 ≤ digitalRoot a ∧ digitalRoot a ≤ 9 ∧
      (digitalRoot a : ZMod 9) = (a : ZMod 9) := by
  have hm := Nat.mod_lt (a-1) (by decide : 0 < 9)
  have he := Nat.mod_add_div (a-1) 9
  have hh : (a-1)%9+1+9*((a-1)/9) = a := by omega
  have hz := congrArg (fun n : ℕ => (n : ZMod 9)) hh
  push_cast at hz
  simp [digitalRoot, ha.ne', show (9 : ZMod 9) = 0 by decide] at hz ⊢
  exact ⟨by omega, hz⟩

lemma a060011_block_range (k : ℕ) :
    1 ≤ blockDigit k ∧ blockDigit k ≤ 9 ∧
      (blockDigit k : ZMod 9) = (Nat.centralBinom k : ZMod 9) * 7^k := by
  unfold blockDigit
  have hp : 0 < (2*k).choose k * 7^k :=
    mul_pos (Nat.choose_pos (by omega)) (by positivity)
  simpa [Nat.centralBinom] using a060011_root _ hp

def a060011T : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, b => 4 * (b : ℤ) * a060011T k b +
      (Nat.centralBinom (k+1) : ℤ) - 4 * (Nat.centralBinom k : ℤ)

lemma a060011_scale (k b : ℕ) (hb : b ≠ 0) :
    (b : ℝ)^k * 4^k * a060011P k (1/(b : ℝ)) = (a060011T k b : ℝ) := by
  induction k with
  | zero => norm_num [a060011P, a060011T]
  | succ k ih =>
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast [a060011T]
    simp only [a060011P, a060011C, pow_succ, one_div, inv_pow]
    rw [← ih]
    field_simp
    ring

lemma a060011_Tmod (k b : ℕ) (hb : (b : ZMod 9) = 1) :
    (a060011T k b : ZMod 9) = Nat.centralBinom k := by
  induction k with
  | zero => simp [a060011T, Nat.centralBinom]
  | succ k ih =>
    push_cast [a060011T]
    rw [hb, ih]
    ring

lemma a060011_floor (y : ℝ) (A : ℤ) (d : ℕ)
    (hy : 0 ≤ y) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9)
    (h9 : (A : ZMod 9) = (d : ZMod 9)) (h10 : 10 ∣ A)
    (hl : (A : ℝ) - 1 < 9*y) (hu : 9*y < (A : ℝ)) :
    ⌊y⌋₊ % 10 = d := by
  let m := (A-(d : ℤ))/9
  have hh : A % 9 = (d : ℤ) % 9 := by
    exact (ZMod.intCast_eq_intCast_iff A (d : ℤ) 9).mp (by simpa using h9)
  have he : A = 9*m + (d : ℤ) := by dsimp [m]; omega
  have he' : (A : ℝ) = 9*(m : ℝ)+(d : ℝ) := by exact_mod_cast he
  have hm₁ : (m : ℝ) ≤ y := by
    have hh' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₁
    linarith
  have hm₂ : y < (m : ℝ)+1 := by
    have hh' : (d : ℝ) ≤ 9 := by exact_mod_cast hd₂
    linarith
  have hm : 0 ≤ m := by
    by_contra! h
    have hh' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith
  rw [← Int.floor_toNat, Int.floor_eq_iff.mpr ⟨hm₁,hm₂⟩]
  have hcast := Int.toNat_of_nonneg hm
  omega

lemma a060011_repeat (k : ℕ) : repeatsInBlock k (blockDigit k) := by
  intro q hq
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * a060011C k)
  have hpow (m : ℕ) : m ≤ 10^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hp : 0 < (10 : ℕ)^m := by positivity
      omega
  have hM' : 4 * a060011C k < (10 : ℝ)^M :=
    hM.trans_le (by exact_mod_cast hpow M)
  let L := 2*k+1+M
  refine ⟨q*L, ?_⟩
  intro n hn r hr₁ hr₂
  have hq' : 0 < q := by omega
  have hLr : L ≤ r := by
    exact Nat.le_of_mul_le_mul_left (hn.trans hr₁) hq'
  have hrL : r+L ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hq'
    rw [Nat.mul_add]
    omega
  have hn' : 1 ≤ n := by dsimp [L] at hrL; omega
  have hrM : r+M ≤ n := by dsimp [L] at hrL; omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, r = 2*k + (s+1) := by
    refine ⟨r-(2*k+1), ?_⟩
    dsimp [L] at hLr
    omega
  let x : ℝ := 1/(10 : ℝ)^n
  have hx : 0 < x := by dsimp [x]; positivity
  have hxhalf : x ≤ 1/2 := by
    dsimp [x]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact (by norm_num : (2 : ℝ) ≤ 10^1).trans
      (pow_le_pow_right₀ (by norm_num) hn')
  obtain ⟨he₁, he₂⟩ := a060011_error k x hx hxhalf
  let A : ℤ := a060011T k (10^n) * (25 : ℤ)^k * (10 : ℤ)^(s+1)
  have hA : (A : ℝ) = (10 : ℝ)^(k*n+r) * a060011P k x := by
    have hh := a060011_scale k (10^n) (by positivity)
    push_cast at hh
    dsimp [A, x]
    push_cast
    rw [← hh, hs, pow_add (10 : ℝ) (k*n), pow_add (10 : ℝ) (2*k),
      mul_comm k n, pow_mul (10 : ℝ) n k, pow_mul (10 : ℝ) 2 k,
      show (10 : ℝ)^2 = 4*25 by norm_num, mul_pow]
    ring
  have hA9 : (A : ZMod 9) = (blockDigit k : ZMod 9) := by
    have hb : ((10^n : ℕ) : ZMod 9) = 1 := by
      push_cast
      rw [show (10 : ZMod 9) = 1 by decide, one_pow]
    dsimp [A]
    push_cast
    rw [a060011_Tmod k (10^n) hb, show (25 : ZMod 9) = 7 by decide,
      show (10 : ZMod 9) = 1 by decide, one_pow, mul_one, (a060011_block_range k).2.2]
  have hA10 : 10 ∣ A := by
    refine ⟨a060011T k (10^n) * (25 : ℤ)^k * (10 : ℤ)^s, ?_⟩
    dsimp [A]
    rw [pow_succ]
    ring
  have hsmall : (10 : ℝ)^(k*n+r) * (a060011P k x - Real.sqrt (1-x)) < 1 := by
    have hp : (10 : ℝ)^(r+M) ≤ 10^n :=
      pow_le_pow_right₀ (by norm_num) hrM
    have hh : (10 : ℝ)^(k*n+r) * x^(k+1) = 10^r / 10^n := by
      dsimp [x]
      rw [pow_add, mul_comm k n, pow_mul, pow_succ, div_pow]
      field_simp
      simp
    calc
      _ ≤ (10 : ℝ)^(k*n+r) * (4 * a060011C k * x^(k+1)) :=
        mul_le_mul_of_nonneg_left he₂ (by positivity)
      _ = 4 * a060011C k * (10^r / 10^n) := by rw [← hh]; ring
      _ < 10^M * ((10 : ℝ)^r / 10^n) := mul_lt_mul_of_pos_right hM' (by positivity)
      _ ≤ 1 := by
        rw [← mul_div_assoc, ← pow_add, add_comm M r]
        exact (div_le_one (by positivity)).2 hp
  have hpos : 0 < (10 : ℝ)^(k*n+r) * (a060011P k x - Real.sqrt (1-x)) :=
    mul_pos (by positivity) he₁
  rw [mul_sub, ← hA] at hpos hsmall
  unfold decimalDigit bala
  apply a060011_floor _ A _ (by positivity) (a060011_block_range k).1
    (a060011_block_range k).2.1 hA9 hA10
  · change (A : ℝ)-1 < 9*((10 : ℝ)^(k*n+r)*(Real.sqrt (1-x)/9))
    linarith
  · change 9*((10 : ℝ)^(k*n+r)*(Real.sqrt (1-x)/9)) < (A : ℝ)
    linarith

lemma a060011_catalan (k : ℕ) :
    blockDigit k = digitalRoot (catalan (3*k)) := by
  have hc := succ_mul_catalan_eq_centralBinom (3*k)
  have hcpos : 0 < catalan (3*k) := by
    have hp : 0 < Nat.centralBinom (3*k) := by
      unfold Nat.centralBinom
      exact Nat.choose_pos (by omega)
    rw [← hc] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hz := congrArg (fun a : ℕ => (a : ZMod 9)) hc
  push_cast at hz
  rw [a060011_binmod] at hz
  have he : (catalan (3*k) : ZMod 9) = (Nat.centralBinom k : ZMod 9)*7^k := by
    calc
      _ = ((3*(k : ZMod 9)+1) * 7^k) * (catalan (3*k) : ZMod 9) := by
        rw [a060011_unit, one_mul]
      _ = ((3*(k : ZMod 9)+1) * (catalan (3*k) : ZMod 9)) * 7^k := by ring
      _ = _ := by rw [hz]
  obtain ⟨hl,hu,hd⟩ := a060011_block_range k
  obtain ⟨hl',hu',hd'⟩ := a060011_root _ hcpos
  have hh : (blockDigit k : ZMod 9) = (digitalRoot (catalan (3*k)) : ZMod 9) :=
    hd.trans (hd'.trans he).symm
  have hm := (ZMod.natCast_eq_natCast_iff _ _ 9).mp hh
  change blockDigit k % 9 = digitalRoot (catalan (3*k)) % 9 at hm
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main := by
  intro k
  exact ⟨a060011_repeat k, a060011_catalan k⟩
