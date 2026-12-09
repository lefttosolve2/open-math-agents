-- Credit: @vincentkoc (OpenAI Codex)
import OMAReductions.R_oeis_a178790_R1
import Mathlib

/-!
The inert-prime branch of Zhi-Wei Sun's Apéry-number conjecture.
Chen Wang and Zhi-Wei Sun proved it in Theorem 2.1 of
https://arxiv.org/abs/1910.06856. We follow their binomial reduction and
evaluate the required terminating sum by a rational two-step recurrence.
The recurrence exhibits a numerator divisible by the inert prime.

The public statement was contributed by @azmiozgen. The proof below concerns
the inert-prime step of the existing reduction.
-/

open Finset

namespace AperyInert

private theorem reflectedPair {p : ℕ} (hp : p.Prime) (s : ℕ) (hs : s < p) :
    ((p+s).choose s : ZMod (p^2)) * ((p-1).choose s : ZMod (p^2)) = (-1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have unit : IsUnit ((s+1 : ℕ) : ZMod (p^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2
        (Nat.not_dvd_of_pos_of_lt (by omega) hs)
    have pos : 1 ≤ p := by have := hp.pos; omega
    have ss : s ≤ p-1 := by omega
    have hL := congrArg (fun v : ℕ => (v : ZMod (p^2))) (Nat.add_one_mul_choose_eq (p+s) s).symm
    have hR := congrArg (fun v : ℕ => (v : ZMod (p^2))) (Nat.choose_succ_right_eq (p-1) s)
    push_cast [Nat.cast_sub ss, Nat.cast_sub pos] at hL hR
    have hp0 : (p : ZMod (p^2))^2 = 0 := by
      exact_mod_cast (ZMod.natCast_self (p^2))
    rw [pow_succ (-1 : ZMod (p^2)) s]
    apply (show IsUnit ((s : ZMod (p^2))+1) by simpa using unit).mul_right_cancel
    apply (show IsUnit ((s : ZMod (p^2))+1) by simpa using unit).mul_right_cancel
    calc
      _ = (((p+s+1).choose (s+1) : ZMod (p^2)) * (s+1)) *
          (((p-1).choose (s+1) : ZMod (p^2)) * (s+1)) := by ac_rfl
      _ = _ := by
        rw [hL, hR]
        have prev := ih (show s < p by omega)
        linear_combination ((p : ZMod (p^2)) + s + 1) * ((p : ZMod (p^2))-1-s) * prev +
          (-1 : ZMod (p^2))^s * hp0

private theorem highIndex {p j s : ℕ} (hp : p.Prime) (hj : j < p)
    (hs : j ≤ s) (h : p ≤ 2*j) : p ∣ (2*j).choose s * s.choose j := by
  rw [Nat.choose_mul hs, show 2*j-j=j by omega]
  exact dvd_mul_of_dvd_left (by simpa [two_mul] using hp.dvd_choose_add hj hj (by omega)) _

-- The binomial basis B(m,k) and its recurrences in both indices.
private def B (m k : ℕ) : ℚ := (m.choose k : ℚ) * ((m+k).choose k : ℚ)

private theorem B_step (m k : ℕ) : B m (k+1) * (k+1)^2 =
    B m k * ((m : ℚ)-k) * (m+k+1) := by
  by_cases h : k ≤ m
  · have h1 := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_succ_right_eq m k)
    have h2 := congrArg (fun v : ℕ => (v : ℚ)) (Nat.add_one_mul_choose_eq (m+k) k).symm
    push_cast [Nat.cast_sub h] at h1 h2
    unfold B
    calc
      _ = ((m.choose (k+1) : ℚ) * (k+1)) * (((m+k+1).choose (k+1) : ℚ) * (k+1)) := by ring
      _ = _ := by rw [h1, h2]; ring
  · simp [B, Nat.choose_eq_zero_of_lt (show m < k by omega),
      Nat.choose_eq_zero_of_lt (show m < k+1 by omega)]

private theorem B_vertical (m k : ℕ) : B (m+1) k * ((m : ℚ)+1-k) =
    B m k * ((m : ℚ)+1+k) := by
  by_cases h : k ≤ m+1
  · have h1 := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_mul_succ_eq m k).symm
    have h2 := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_mul_succ_eq (m+k) k)
    rw [show m+k+1-k=m+1 by omega] at h2
    push_cast [Nat.cast_sub h] at h1 h2
    unfold B
    rw [show m+1+k=m+k+1 by omega]
    linear_combination (((m+k+1).choose k : ℚ)) * h1 - (m.choose k : ℚ) * h2
  · simp [B, Nat.choose_eq_zero_of_lt (show m+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show m < k by omega)]

private def weight : ℕ → ℚ
  | 0 => 1
  | k+1 => weight k * (-8) * (2*(k : ℚ)+1) * (k+1) / ((4*k+3)*(4*k+5))

private def term (m k : ℕ) : ℚ := B m k * weight k

private theorem term_step (m k : ℕ) : term m (k+1) * (4*k+3) * (4*k+5) * (k+1) =
    term m k * 8 * ((k : ℚ)-m) * (k+m+1) * (2*k+1) := by
  unfold term
  have hw : weight (k+1) * ((4*(k : ℚ)+3)*(4*k+5)) =
      weight k * (-8) * (2*k+1) * (k+1) :=
    (eq_div_iff (by positivity)).1 rfl
  calc
    _ = B m (k+1) * (weight (k+1) * ((4*(k : ℚ)+3)*(4*k+5))) * (k+1) := by ring
    _ = _ := by
      rw [hw]
      linear_combination -8 * weight k * (2*(k : ℚ)+1) * B_step m k

private theorem term_vertical (m k : ℕ) : term (m+1) k * ((m : ℚ)+1-k) =
    term m k * ((m : ℚ)+1+k) := by
  unfold term
  linear_combination weight k * B_vertical m k

private theorem term_two (m k : ℕ) : term (m+2) k * ((m : ℚ)+1-k) * (m+2-k) =
    term m k * (m+1+k) * (m+2+k) := by
  have h := term_vertical (m+1) k
  push_cast at h
  linear_combination ((m : ℚ)+1-k) * h + ((m : ℚ)+2+k) * term_vertical m k

-- A rational telescoping certificate for the terminating series in Wang–Sun.
private def boundary (m k : ℕ) : ℚ :=
  (-2)*(2*(m : ℚ)+3)*k*(4*k-1)*(4*k+1)*term (m+2) k /
    ((m+k+2)*(m+k+1))

private theorem telescopes (m k : ℕ) :
    boundary m (k+1) - boundary m k =
      (4*(m : ℚ)+7)*(4*m+9)*term (m+2) k -
      (4*m+3)*(4*m+5)*term m k := by
  let M : ℚ := (m : ℚ)+2
  let K : ℚ := k
  have one : M + K > 0 := by dsimp [M, K]; positivity
  have two : M + K - 1 > 0 := by dsimp [M, K]; linarith [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) k]
  have three : M + K + 1 > 0 := by linarith
  have st : term (m+2) (k+1) * (4*K+3) * (4*K+5) * (K+1) =
      term (m+2) k * 8 * (K-M) * (K+M+1) * (2*K+1) := by
    simpa [K, M, Nat.cast_add] using term_step (m+2) k
  have vt : term (m+2) k * (M-1-K) * (M-K) =
      term m k * (M-1+K) * (M+K) := by
    dsimp [K, M]
    linear_combination term_two m k
  have cf : ∀ j : ℕ, boundary m j =
      (-2)*(2*M-1)*j*(4*j-1)*(4*j+1)*term (m+2) j /
        ((M+j)*(M+j-1)) := by
    intro j
    dsimp [boundary, M]
    ring
  rw [cf, cf]
  push_cast
  have rem : (4*(m : ℚ)+7)*(4*m+9) = (4*M-1)*(4*M+1) := by dsimp [M]; ring
  have rem' : (4*(m : ℚ)+3)*(4*m+5) = (4*M-5)*(4*M-3) := by dsimp [M]; ring
  rw [rem, rem']
  change (-2)*(2*M-1)*(K+1)*(4*(K+1)-1)*(4*(K+1)+1)*term (m+2) (k+1) /
      ((M+(K+1))*(M+(K+1)-1)) -
    (-2)*(2*M-1)*K*(4*K-1)*(4*K+1)*term (m+2) k / ((M+K)*(M+K-1)) = _
  rw [show M+(K+1) = M+K+1 by ring, show M+K+1-1 = M+K by ring]
  field_simp [ne_of_gt one, ne_of_gt two, ne_of_gt three]
  linear_combination -2 * (2*M-1) * (M+K-1) * st -
    (4*M-5)*(4*M-3)*(M+K+1) * vt


private def total (m : ℕ) : ℚ := ∑ k ∈ range (m+1), term m k

private theorem noTerm (m k : ℕ) (hk : m < k) : term m k = 0 := by
  simp [term, B, Nat.choose_eq_zero_of_lt hk]

private theorem whipple (m : ℕ) :
    (4*(m : ℚ)+7)*(4*m+9)*total (m+2) = (4*m+3)*(4*m+5)*total m := by
  have tel (n : ℕ) : boundary m n - boundary m 0 =
      (4*(m : ℚ)+7)*(4*m+9)*(∑ k ∈ range n, term (m+2) k) -
      (4*m+3)*(4*m+5)*(∑ k ∈ range n, term m k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      linear_combination ih + telescopes m n
  have endzero : boundary m (m+3) = 0 := by
    simp [boundary, noTerm (m+2) (m+3) (by omega)]
  have cutoff : ∑ k ∈ range (m+3), term m k = total m := by
    rw [show m+3=m+1+1+1 by omega, sum_range_succ, sum_range_succ]
    simp [noTerm m (m+1) (by omega), noTerm m (m+1+1) (by omega), total]
  have h := tel (m+3)
  rw [endzero, cutoff] at h
  simpa [boundary, total, sub_eq_zero] using h.symm


-- Product linearization, followed by the alternating moment in Lemma 2.2.
private def C (n k : ℕ) : ℚ := n.choose k

private theorem c_right (n k : ℕ) :
    C n (k+1) * (k+1) = C n k * ((n : ℚ)-k) := by
  by_cases hk : k ≤ n
  · have h := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_succ_right_eq n k)
    simpa [C, Nat.cast_sub hk] using h
  · simp [C, Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

private theorem c_top (n k : ℕ) :
    C (n+1) k * ((n : ℚ)+1-k) = ((n : ℚ)+1) * C n k := by
  by_cases hk : k ≤ n+1
  · have h := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_mul_succ_eq n k).symm
    simpa [C, Nat.cast_sub hk, mul_comm] using h
  · simp [C, Nat.choose_eq_zero_of_lt (show n+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

private theorem c_pascal (n k : ℕ) : C (n+1) (k+1) = C n k + C n (k+1) := by
  simp [C, Nat.choose_succ_succ]

private def coeff (i j s : ℕ) := C s i * C s j * C (i+j) s

private theorem coeff_step (i j s : ℕ) :
    ((j : ℚ)+1)^2 * coeff i (j+1) (s+1) =
      ((s : ℚ)+1-j)*(s+j+2)*coeff i j (s+1) + (s+1)^2*coeff i j s := by
  unfold coeff
  rw [show i+(j+1)=i+j+1 by omega, c_pascal (i+j) s]
  have jc := c_right (s+1) j
  have ic := c_top s i
  have sc := c_top s j
  have ij := c_right (i+j) s
  push_cast at jc ij
  linear_combination ((j : ℚ)+1)*C (s+1) i*(C (i+j) s+C (i+j) (s+1))*jc -
    ((s : ℚ)+1-j)*C (s+1) i*C (s+1) j*ij +
    C (s+1) j*((s : ℚ)+1-j)*C (i+j) s*ic +
    ((s : ℚ)+1)*C s i*C (i+j) s*sc

private theorem coeff_zero (i j : ℕ) :
    ((j : ℚ)+1)^2*coeff i (j+1) 0 = (-j : ℚ)*(j+1)*coeff i j 0 := by
  cases j <;> simp [coeff, C]

private def partialSum (k i j n : ℕ) : ℚ := ∑ s ∈ range n, coeff i j s * B k s

private theorem partial_step (k i j n : ℕ) :
    ((j : ℚ)+1)^2 * partialSum k i (j+1) (n+1) +
      (n+1)^2 * coeff i j n * B k (n+1) =
    ((k : ℚ)-j)*(k+j+1)*partialSum k i j (n+1) := by
  induction n with
  | zero =>
    simp only [partialSum, sum_range_one, Nat.cast_zero, zero_add, one_pow, one_mul]
    linear_combination B k 0 * coeff_zero i j + coeff i j 0 * B_step k 0
  | succ s ih =>
    have cs := coeff_step i j s
    have bs := B_step k (s+1)
    push_cast at bs ⊢
    simp only [partialSum, sum_range_succ _ (s+1)] at ih ⊢
    linear_combination ih + B k (s+1) * cs + coeff i j (s+1) * bs

private theorem linearize (k i j : ℕ) : B k i * B k j = partialSum k i j (k+1) := by
  induction j with
  | zero =>
    have h (s : ℕ) : coeff i 0 s = if s = i then 1 else 0 := by
      rcases lt_trichotomy s i with h | rfl | h
      · simp [coeff, C, Nat.choose_eq_zero_of_lt h, h.ne]
      · simp [coeff, C]
      · simp [coeff, C, Nat.choose_eq_zero_of_lt h, h.ne']
    by_cases hi : i ≤ k
    · simp [partialSum, h, hi, B, ite_mul]
    · simp [partialSum, h, hi, B, ite_mul,
        Nat.choose_eq_zero_of_lt (show k < i by omega)]
  | succ j ih =>
    have h := partial_step k i j k
    have h0 : B k (k+1) = 0 := by simp [B]
    rw [h0, mul_zero, add_zero, ← ih] at h
    apply mul_right_cancel₀ (show ((j : ℚ)+1)^2 ≠ 0 by positivity)
    linear_combination B k i * B_step k j - h


private def F (j : ℕ) (a : ℚ) : ℚ := ∑ k ∈ range (j+1), (-1)^k * B j k / (a+k)

private def altBoundary (j k : ℕ) : ℚ :=
    (-1)^k * (-2)*(k:ℚ)^2*B (j+1) k / (((j:ℚ)+1)*(j+1+k))

private theorem altStep (j k : ℕ) :
    altBoundary j (k+1) - altBoundary j k = (-1)^k * (B (j+1) k + B j k) := by
  unfold altBoundary
  push_cast
  rw [pow_succ (-1 : ℚ) k]
  have b := B_step (j+1) k
  push_cast at b
  have v := B_vertical j k
  have pos : (0:ℚ)<j+1 := by positivity
  have pos' : (0:ℚ)<j+1+k := by positivity
  have pos'' : (0:ℚ)<j+1+(k+1) := by positivity
  field_simp [ne_of_gt pos, ne_of_gt pos', ne_of_gt pos'']
  linear_combination 2*((j:ℚ)+1+k)*b +
    ((j:ℚ)+1)*((j:ℚ)+1+(k+1))*v

private theorem F_step (j : ℕ) {a : ℚ} (ha : 0 < a) :
    (j+1+a)*F (j+1) a = ((j:ℚ)+1-a)*F j a := by
  have each (k : ℕ) :
      ((j:ℚ)+1+a)*((-1)^k*B (j+1) k/(a+k)) -
      (j+1-a)*((-1)^k*B j k/(a+k)) = altBoundary j (k+1) - altBoundary j k := by
    rw [altStep]
    field_simp [show (a+k:ℚ) ≠ 0 by positivity]
    linear_combination B_vertical j k
  have tel (n : ℕ) :
      ((j:ℚ)+1+a)*(∑ k ∈ range n, (-1)^k*B (j+1) k/(a+k)) -
      (j+1-a)*(∑ k ∈ range n, (-1)^k*B j k/(a+k)) =
        altBoundary j n - altBoundary j 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      linear_combination ih + each n
  have h := tel (j+2)
  have h0 (i k : ℕ) (hk : i < k) : B i k = 0 := by
    simp [B, Nat.choose_eq_zero_of_lt hk]
  have tr : ∑ k ∈ range (j+2), (-1)^k*B j k/(a+k) = F j a := by
    rw [sum_range_succ]
    simp [F, h0 j (j+1) (by omega)]
  rw [tr] at h
  simpa [F, altBoundary, h0 (j+1) (j+2) (by omega), sub_eq_zero] using h

private theorem F_shift (j : ℕ) {a : ℚ} (ha : 0 < a) :
    ((j:ℚ)-a)*(j+a+1)*F j (a+1) = -a^2*F j a := by
  induction j with
  | zero =>
    simp [F, B]
    field_simp
  | succ j ih =>
    have h := F_step j ha
    have hp := F_step j (a := a+1) (by positivity)
    push_cast
    apply mul_left_cancel₀ (show (j+1+a : ℚ) ≠ 0 by positivity)
    linear_combination ((j:ℚ)+1+a)*((j:ℚ)+1-a)*hp +
      ((j:ℚ)+1-a)*ih + a^2*h


private def W (j : ℕ) : ℚ := (-1)^j*C (2*j) j * F j (j+1/2) / 2

private theorem middleStep (j : ℕ) :
    C (2*(j+1)) (j+1)*(j+1) = 2*(2*(j:ℚ)+1)*C (2*j) j := by
  have h := c_top (2*j) j
  have e : C (2*j+1) (j+1) = C (2*j+1) j := by
    unfold C
    rw [← Nat.choose_symm_of_eq_add (show 2*j+1=j+(j+1) by omega)]
  rw [show 2*(j+1)=2*j+1+1 by omega, c_pascal, e]
  push_cast at h
  linear_combination 2*h

private theorem W_step (j : ℕ) : W (j+1) * (j+1)*(4*j+3)*(4*j+5) =
    2*(2*(j:ℚ)+1)^3*W j := by
  let a : ℚ := (j:ℚ)+1/2
  have hr := F_step j (a:=a+1) (by dsimp [a]; positivity)
  have hs := F_shift j (a:=a) (by dsimp [a]; positivity)
  have hf : (4*(j:ℚ)+3)*(4*j+5)*F (j+1) (a+1) = -(2*j+1)^2*F j a := by
    dsimp [a] at *
    linear_combination 2*(4*(j:ℚ)+3)*hr + 4*hs
  unfold W
  push_cast
  rw [pow_succ, show (j:ℚ)+1+1/2 = a+1 by dsimp [a]; ring]
  linear_combination -(-1:ℚ)^j/2 * ((j:ℚ)+1) * C (2*(j+1)) (j+1) * hf +
    (-1:ℚ)^j/2 * (2*(j:ℚ)+1)^2 * F j a * middleStep j

private theorem coeff_shift (j r : ℕ) : coeff j j (j+r) =
    C (2*j) j * B j r := by
  have h := Nat.choose_mul (n:=2*j) (k:=j+r) (s:=j) (by omega)
  rw [show 2*j-j=j by omega, show j+r-j=r by omega] at h
  have h' : (j+r).choose j = (j+r).choose r := Nat.choose_symm_of_eq_add rfl
  unfold coeff C B
  rw [← two_mul, ← h']
  exact_mod_cast (by linear_combination (j+r).choose j * h :
    (j+r).choose j * (j+r).choose j * (2*j).choose (j+r) =
    (2*j).choose j * (j.choose r * (j+r).choose j))

private theorem W_sum (j : ℕ) :
    ∑ s ∈ range (2*j+1), coeff j j s*(-1)^s/(2*s+1) = W j := by
  rw [show 2*j+1=j+(j+1) by omega, sum_range_add]
  have zero : ∑ s ∈ range j, coeff j j s*(-1)^s/(2*s+1) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [coeff, C, Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  rw [zero, zero_add]
  unfold W F
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  rw [coeff_shift, pow_add]
  push_cast
  have hk' : (0:ℚ)<j+1/2+k := by positivity
  have hk'' : (0:ℚ)<2*(j+k)+1 := by positivity
  field_simp [ne_of_gt hk', ne_of_gt hk'']
  ring


private def perturb (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => perturb p j * (1-((p:ℚ)/(2*j+1))^2)

private theorem perturbed (m j : ℕ) : term m j = W j * perturb (2*m+1) j := by
  induction j with
  | zero => simp [term, B, weight, W, C, F, perturb]
  | succ j ih =>
    have ht := term_step m j
    have hw := W_step j
    rw [ih] at ht
    have eq : 1-(((2*m+1:ℕ):ℚ)/(2*j+1))^2 =
        4*((j:ℚ)-m)*(j+m+1)/(2*j+1)^2 := by
      push_cast
      field_simp
      ring
    rw [perturb, eq]
    apply mul_right_cancel₀ (show ((4*(j:ℚ)+3)*(4*j+5)*(j+1)*(2*j+1)^2) ≠ 0 by positivity)
    have hden : (2*(j:ℚ)+1)^2 ≠ 0 := by positivity
    calc
      _ = ((2*(j:ℚ)+1)^2) * (term m (j+1)*(4*j+3)*(4*j+5)*(j+1)) := by ring
      _ = _ := by
        rw [ht]
        symm
        calc
          _ = (W (j+1)*(j+1)*(4*j+3)*(4*j+5)) *
              (4*((j:ℚ)-m)*(j+m+1)*perturb (2*m+1) j) := by field_simp
          _ = _ := by rw [hw]; ring

private theorem B_zero (i k : ℕ) (hk : i < k) : B i k = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt hk]

private theorem prefixB (n s : ℕ) :
    (2*(s:ℚ)+1)*(∑ k ∈ range n, B k s) = ((n:ℚ)-s)*B n s := by
  induction n with
  | zero =>
    cases s <;> simp [B]
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih - B_vertical n s

private theorem summedB {p : ℕ} (hp : 0 < p) (s : ℕ) :
    ∑ k ∈ range p, B k s = p * C (p+s) s * C (p-1) s / (2*s+1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  apply (eq_div_iff (by positivity)).2
  have h := prefixB (n+1) s
  have v := c_top n s
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  push_cast at h ⊢
  unfold B at h ⊢
  unfold C at v ⊢
  linear_combination h + ((n+1+s).choose s : ℚ) * v

private theorem aperyRow (k p : ℕ) (hk : k < p) :
    (OMA.S_oeis_a178790.apery k : ℚ) =
    ∑ j ∈ range p, ∑ s ∈ range p, coeff j j s * B k s := by
  have extend (f : ℕ → ℚ) (hf : ∀ i, k < i → f i = 0) :
      ∑ i ∈ range p, f i = ∑ i ∈ range (k+1), f i := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono (show k+1 ≤ p by omega)) _ (fun _ _ => rfl)
    intro i hi
    exact hf i (by have := (mem_sdiff.mp hi).2; simp [mem_range] at this; omega)
  calc
    _ = ∑ j ∈ range (k+1), B k j * B k j := by
      unfold OMA.S_oeis_a178790.apery B
      push_cast
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ j ∈ range p, B k j * B k j := by
      exact (extend _ (fun i hi => by simp [B_zero k i hi])).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [linearize]
      exact (extend _ (fun i hi => by simp [B_zero k i hi])).symm


-- A bound of p⁻² on the p-adic norm certifies the required congruence.
private def cap (p : ℕ) : ℚ := ((p:ℚ)⁻¹)^2

private theorem qnat (p n : ℕ) [Fact p.Prime] : padicNorm p (n:ℚ) ≤ 1 := by
  exact_mod_cast padicNorm.of_int (p:=p) (n:ℤ)

private theorem qunit {p n : ℕ} [Fact p.Prime] (hn : ¬p ∣ n) :
    padicNorm p (n:ℚ) = 1 := by
  have nz : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by rintro rfl; simp at hn)
  rw [padicNorm.eq_zpow_of_nonzero nz, ← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hn]
  simp

private theorem qsum {p : ℕ} [Fact p.Prime] {n : ℕ} {r : ℚ} (hr : 0 ≤ r) (f : ℕ → ℚ)
    (h : ∀ k < n, padicNorm p (f k) ≤ r) : padicNorm p (∑ k ∈ range n, f k) ≤ r := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    rw [sum_range_succ]
    exact padicNorm.nonarchimedean.trans (max_le (ih (fun k hk => h k (by omega))) (h n (by omega)))

private theorem qscale {p : ℕ} [Fact p.Prime] {r x y : ℚ}
    (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ r) : padicNorm p (x*y) ≤ r := by
  rw [padicNorm.mul]
  exact (mul_le_mul_of_nonneg_right hx (padicNorm.nonneg y)).trans (by simpa using hy)

private theorem kernelBound {p : ℕ} [Fact p.Prime] (s : ℕ) (hs : s < p) :
    padicNorm p (C (p+s) s * C (p-1) s - (-1)^s) ≤ cap p := by
  let z : ℤ := ((p+s).choose s : ℤ)*((p-1).choose s : ℤ)-(-1)^s
  have hz : (z : ZMod (p^2)) = 0 := by
    dsimp [z]
    push_cast
    rw [reflectedPair Fact.out s hs]
    ring
  have h := (padicNorm.dvd_iff_norm_le (p:=p) (n:=2) (z:=z)).mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  simpa [z, C, cap, zpow_neg, inv_pow] using h

private theorem smallFrac {p : ℕ} [Fact p.Prime] (s : ℕ) (hs : s < p) :
    padicNorm p ((p:ℚ)/(2*s+1)) ≤ 1 := by
  by_cases h : p ∣ 2*s+1
  · have e : 2*s+1 = p := by
      obtain ⟨r, hr⟩ := h
      have hp : 0<p := (Fact.out : p.Prime).pos
      rcases r with _|_|r <;> simp [Nat.mul_succ] at hr <;> omega
    have eq : 2*(s:ℚ)+1 = p := by exact_mod_cast e
    rw [eq, div_self (by exact_mod_cast (Fact.out : p.Prime).ne_zero), padicNorm.one]
  · have norm : padicNorm p (2*(s:ℚ)+1) = 1 := by exact_mod_cast qunit h
    rw [padicNorm.div, norm, div_one]
    exact qnat _ _

private theorem perturbNorm {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : 2*j < p) :
    padicNorm p (perturb p j - 1) ≤ cap p := by
  induction j with
  | zero => simp [perturb, cap]
  | succ j ih =>
    have prev := ih (show 2*j < p by omega)
    have cp : cap p ≤ 1 := by
      have hp := qnat p p
      rw [padicNorm.padicNorm_p_of_prime] at hp
      exact pow_le_one₀ (by positivity) hp
    have integ : padicNorm p (perturb p j) ≤ 1 := by
      have h : perturb p j = (perturb p j-1)+1 := by ring
      rw [h]
      exact padicNorm.nonarchimedean.trans (max_le (prev.trans cp) (le_of_eq padicNorm.one))
    have un : padicNorm p (2*(j:ℚ)+1) = 1 := by
      exact_mod_cast qunit (p:=p) (n:=2*j+1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have bound : padicNorm p (((p:ℚ)/(2*j+1))^2) ≤ cap p := by
      simp [sq, padicNorm.div, un, cap]
    rw [perturb, show perturb p j*(1-((p:ℚ)/(2*j+1))^2)-1 =
        (perturb p j-1) - perturb p j*((p:ℚ)/(2*j+1))^2 by ring]
    exact padicNorm.sub.trans (max_le prev (qscale integ bound))


private theorem smallMultiple {n p : ℕ} (hn : 0 < n) (h : n < 2*p) (dv : p ∣ n) : n = p := by
  obtain ⟨r, hr⟩ := dv
  rcases r with _|_|r <;> simp [Nat.mul_succ] at hr <;> omega

private theorem stepNorm {p : ℕ} [Fact p.Prime] (m : ℕ)
    (h₁ : ¬p ∣ 4*m+7) (h₂ : ¬p ∣ 4*m+9) :
    padicNorm p (total (m+2)) =
      padicNorm p ((4*m+3:ℕ):ℚ)*padicNorm p ((4*m+5:ℕ):ℚ)*padicNorm p (total m) := by
  have h := congrArg (padicNorm p) (whipple m)
  have u : padicNorm p (4*(m:ℚ)+7) = 1 := by exact_mod_cast qunit h₁
  have v : padicNorm p (4*(m:ℚ)+9) = 1 := by exact_mod_cast qunit h₂
  simpa [u,v] using h

-- On an inert prime the Whipple denominators are units and one numerator is p.
private theorem endpoint {p : ℕ} [Fact p.Prime] (t e : ℕ) (he : e ≤ 1)
    (hp : p = 8*t+5+2*e) :
    padicNorm p (total (2*(2*t+1)+e)) ≤ (p:ℚ)⁻¹ := by
  have steps (i : ℕ) (hi : i ≤ 2*t+1) :
      padicNorm p (total (2*i+e)) ≤ if t < i then (p:ℚ)⁻¹ else 1 := by
    induction i with
    | zero =>
      simp only [mul_zero, zero_add, Nat.not_lt_zero, if_false]
      interval_cases e
      · norm_num [total, term, B, weight, padicNorm.one]
      · have hn : ¬p ∣ 15 := by
          have prim : p.Prime := Fact.out
          intro h
          have hv : p ∣ 3 ∨ p ∣ 5 := prim.dvd_mul.mp (by simpa using h : p ∣ 3*5)
          rcases hv with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
        have hq : total 1 = -1/15 := by norm_num [total, sum_range_succ, term, B, weight, Nat.choose]
        rw [hq, padicNorm.div, padicNorm.neg, padicNorm.one, show padicNorm p (15:ℚ) = 1 by exact_mod_cast qunit hn]
        norm_num
    | succ i ih =>
      let b := 2*i+e
      have r1 : ¬p ∣ 4*b+7 := by
        intro h
        have v := smallMultiple (n:=4*b+7) (by omega) (by dsimp [b]; omega) h
        dsimp [b] at v
        interval_cases e <;> omega
      have r2 : ¬p ∣ 4*b+9 := by
        intro h
        have v := smallMultiple (n:=4*b+9) (by omega) (by dsimp [b]; omega) h
        dsimp [b] at v
        interval_cases e <;> omega
      rw [show 2*(i+1)+e = b+2 by dsimp [b]; omega, stepNorm b r1 r2]
      have pre := ih (show i ≤ 2*t+1 by omega)
      have bd : padicNorm p ((4*b+3:ℕ):ℚ)*padicNorm p ((4*b+5:ℕ):ℚ) ≤ 1 :=
        mul_le_one₀ (qnat _ _) (padicNorm.nonneg _) (qnat _ _)
      by_cases mid : i=t
      · subst i
        simp only [lt_self_iff_false, if_false] at pre
        simp only [Nat.lt_succ_self, if_true]
        have bnd : padicNorm p ((4*b+3:ℕ):ℚ)*padicNorm p ((4*b+5:ℕ):ℚ) ≤ (p:ℚ)⁻¹ := by
          rcases (show e = 0 ∨ e = 1 by omega) with hE | hE
          · rw [show 4*b+5=p by dsimp [b]; omega, padicNorm.padicNorm_p_of_prime]
            simpa using mul_le_mul_of_nonneg_right (qnat p (4*b+3)) (show 0 ≤ (p:ℚ)⁻¹ by positivity)
          · rw [show 4*b+3=p by dsimp [b]; omega, padicNorm.padicNorm_p_of_prime]
            simpa using mul_le_mul_of_nonneg_left (qnat p (4*b+5)) (show 0 ≤ (p:ℚ)⁻¹ by positivity)
        exact (mul_le_mul_of_nonneg_right bnd (padicNorm.nonneg _)).trans
          (by simpa using mul_le_mul_of_nonneg_left pre (show 0≤(p:ℚ)⁻¹ by positivity))
      · have equ : (t < i.succ) ↔ t < i := by omega
        rw [if_congr equ rfl rfl]
        exact ((mul_le_mul_of_nonneg_right bd (padicNorm.nonneg _)).trans (by simpa [b] using pre))
  simpa only [if_pos (show t < 2*t+1 by omega)] using steps (2*t+1) (by omega)


-- Return from the terminating sum to the original Apéry numbers.
private def raw (p j : ℕ) : ℚ :=
  ∑ s ∈ range p, coeff j j s * (∑ k ∈ range p, B k s)

private def model (p j : ℕ) : ℚ :=
  ∑ s ∈ range p, (p : ℚ)/(2*s+1) * coeff j j s * (-1)^s

private theorem rearrange (p : ℕ) :
    ((∑ k ∈ range p, OMA.S_oeis_a178790.apery k : ℕ) : ℚ) = ∑ j ∈ range p, raw p j := by
  push_cast
  calc
    _ = ∑ k ∈ range p, ∑ j ∈ range p, ∑ s ∈ range p, coeff j j s * B k s :=
      sum_congr rfl (fun k hk => aperyRow k p (mem_range.mp hk))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      unfold raw
      simp_rw [mul_sum]
      rw [sum_comm]

private theorem coeffInt (p i j s : ℕ) [Fact p.Prime] : padicNorm p (coeff i j s) ≤ 1 := by
  simpa [coeff, C] using qnat p (s.choose i*s.choose j*(i+j).choose s)

private theorem signNorm (p s : ℕ) [Fact p.Prime] : padicNorm p ((-1:ℚ)^s) ≤ 1 := by
  exact_mod_cast padicNorm.of_int (p:=p) ((-1:ℤ)^s)

private theorem rawBound {p : ℕ} [Fact p.Prime] (j : ℕ) :
    padicNorm p (raw p j - model p j) ≤ cap p := by
  unfold raw model
  rw [← sum_sub_distrib]
  apply qsum (by unfold cap; positivity)
  intro s hs
  rw [summedB (Fact.out : p.Prime).pos]
  have h := qscale (smallFrac s hs) (qscale (coeffInt p j j s) (kernelBound s hs))
  convert h using 2
  ring

private theorem modelSmall {p j : ℕ} (hj : 2*j < p) : model p j = p*W j := by
  unfold model
  rw [← W_sum, mul_sum]
  calc
    _ = ∑ s ∈ range (2*j+1), (p:ℚ)/(2*s+1)*coeff j j s*(-1)^s := by
      symm
      apply sum_subset (range_mono (by omega))
      intro s _ h
      have hs : 2*j < s := by simpa [mem_range] using h
      simp [coeff, C, ← two_mul, Nat.choose_eq_zero_of_lt hs]
    _ = _ := by
      apply sum_congr rfl
      intro s _
      ring

private theorem modelInt {p : ℕ} [Fact p.Prime] (j : ℕ) :
    padicNorm p (model p j) ≤ 1 := by
  apply qsum (by decide)
  intro s hs
  rw [mul_assoc]
  exact qscale (smallFrac s hs) (qscale (coeffInt p j j s) (signNorm p s))

private theorem modelLarge {p j : ℕ} [Fact p.Prime] (hj : j < p) (h : p ≤ 2*j) :
    padicNorm p (model p j) ≤ cap p := by
  apply qsum (by unfold cap; positivity)
  intro s hs
  by_cases le : j ≤ s
  · have hd : ¬p ∣ 2*s+1 := by
      intro dv
      have eq := smallMultiple (by omega) (show 2*s+1 < 2*p by omega) dv
      omega
    have hc : p ∣ s.choose j * s.choose j * (j+j).choose s := by
      rw [← two_mul, show s.choose j * s.choose j * (2*j).choose s =
        ((2*j).choose s * s.choose j) * s.choose j by ring]
      exact dvd_mul_of_dvd_left (highIndex Fact.out hj le h) _
    obtain ⟨r, hr⟩ := hc
    have hr' : coeff j j s = (p:ℚ)*r := by unfold coeff C; exact_mod_cast hr
    have un : padicNorm p (2*(s:ℚ)+1)=1 := by exact_mod_cast qunit hd
    rw [hr', show (p:ℚ)/(2*s+1)*(p*r)*(-1)^s = (r*(-1)^s)*(p/(2*s+1)*p) by ring]
    apply qscale (qscale (qnat p r) (signNorm p s))
    simp [cap, sq, un]
  · simp [coeff, C, Nat.choose_eq_zero_of_lt (lt_of_not_ge le), cap]

private theorem comparison {p : ℕ} [Fact p.Prime] (m : ℕ) (hp : p=2*m+1) :
    padicNorm p (((∑ k ∈ range p, OMA.S_oeis_a178790.apery k : ℕ):ℚ) - p * total m) ≤ cap p := by
  rw [rearrange, total, mul_sum]
  have ex : ∑ j ∈ range (m+1), (p:ℚ)*term m j = ∑ j ∈ range p, (p:ℚ)*term m j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp [noTerm m j (by simpa [mem_range] using hj)]
  rw [ex, ← sum_sub_distrib]
  apply qsum (by unfold cap; positivity)
  intro j hj
  have bound : padicNorm p (model p j - p*term m j) ≤ cap p := by
    by_cases low : 2*j < p
    · have hin := modelInt (p:=p) j
      rw [modelSmall low] at hin ⊢
      rw [perturbed, ← hp]
      have h := qscale hin (perturbNorm j low)
      rw [show (p:ℚ)*W j-p*(W j*perturb p j) = -((p*W j)*(perturb p j-1)) by ring, padicNorm.neg]
      exact h
    · simpa [noTerm m j (by omega)] using modelLarge hj (by omega : p ≤ 2*j)
  have id : raw p j-p*term m j = (raw p j-model p j)+(model p j-p*term m j) := by ring
  rw [id]
  exact padicNorm.nonarchimedean.trans (max_le (rawBound _) bound)


private theorem inert (p : ℕ) (hprime : p.Prime) (res : p%8=5 ∨ p%8=7) :
    p^2 ∣ ∑ k ∈ range p, OMA.S_oeis_a178790.apery k := by
  let : Fact p.Prime := ⟨hprime⟩
  let t := p/8
  obtain ⟨e, he, hp⟩ : ∃ e : ℕ, e ≤ 1 ∧ p = 8*t+5+2*e := by
    rcases res with h | h
    · exact ⟨0, by decide, by dsimp [t]; omega⟩
    · exact ⟨1, by decide, by dsimp [t]; omega⟩
  let m := 2*(2*t+1)+e
  have hp' : p=2*m+1 := by dsimp [m]; omega
  have hc := comparison m hp'
  let S : ℕ := ∑ k ∈ range p, OMA.S_oeis_a178790.apery k
  have hs : padicNorm p (S:ℚ) ≤ cap p := by
    have h : (S:ℚ) = ((S:ℚ)-p*total m)+(p*total m) := by ring
    rw [h]
    apply padicNorm.nonarchimedean.trans <| max_le hc ?_
    rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime, cap, sq]
    exact mul_le_mul_of_nonneg_left (endpoint t e he hp) (by positivity)
  have hd := (padicNorm.dvd_iff_norm_le (p:=p) (n:=2) (z:=(S:ℤ))).2
    (by simpa [cap, zpow_neg, inv_pow] using hs)
  exact_mod_cast hd

end AperyInert

/-- Wang–Sun's inert-prime supercongruence for the catalogued Apéry numbers. -/
theorem OMA.solution : OMA.R_oeis_a178790_R1.H1 := AperyInert.inert

