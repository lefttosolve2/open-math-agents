import OMAReductions.R_oeis_a242169_R1
import Mathlib

/-!
# Testing the small prime factors of a Franel number

Zhi-Wei Sun proposed the primitive-divisor conjecture. @azmiozgen formalized
it; @julianibarz reduced it to three steps and supplied the telescoping
certificate for Franel's recurrence in PR #131209. The reflection argument
is due to Frazer Jarvis and Helena Verrill. The digit congruence specializes
Lucas's theorem. Additional proofs and this reduction are by @follperson
with OpenAI Codex.
Éric Delaygue proved a stronger digit-valuation bound for the Franel numbers.
The prime-power density proof below uses separated digit blocks.

The small-prime test H1 is proved here. The open estimate H2 bounds the
product of the full prime powers from its local tests. The final equivalence
proves that this estimate holds exactly when the parent large-prime claim
holds. The proof also shows every primitive prime at index n > 1 exceeds 2n.
-/
namespace OMA.R_oeis_a242169_R1_H2_R1

namespace FranelLocal
open OMA.S_oeis_a242169

theorem recurrence (j : ℕ) : (j+2)^2 * franel (j+2) =
    (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j := by
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

end FranelLocal

namespace FranelLocal
open Finset OMA.S_oeis_a242169

lemma sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    ∑ k ∈ range (p*m), f k = ∑ i ∈ range m, ∑ j ∈ range p, f (p*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma franel_extend (n N : ℕ) (h : n+1 ≤ N) :
    franel n = ∑ k ∈ range N, n.choose k ^ 3 := by
  unfold franel
  apply sum_subset (range_mono h)
  intro k hk hn
  simp only [mem_range, not_lt] at hn
  simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem franel_lucas {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    Nat.ModEq p (franel (p*a+b)) (franel a * franel b) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [franel_extend (p*a+b) (p*(a+1)) (by nlinarith [hp.pos])]
  push_cast
  rw [sum_blocks]
  have term (i j : ℕ) (hj : j < p) :
      ((p*a+b).choose (p*i+j) : ZMod p) = (b.choose j : ZMod p) * (a.choose i : ZMod p) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p*a+b) (k := p*i+j) (p := p)
    have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj,
      Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj, hp.ne_zero] using h'
  calc
    ∑ i ∈ range (a+1), ∑ j ∈ range p,
        (((p*a+b).choose (p*i+j) : ZMod p) ^ 3) =
        ∑ i ∈ range (a+1), ∑ j ∈ range p,
          (a.choose i : ZMod p)^3 * (b.choose j : ZMod p)^3 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [term i j (mem_range.mp hj), mul_pow, mul_comm]
    _ = (franel a : ZMod p) * (franel b : ZMod p) := by
      rw [franel_extend b p (by omega)]
      simp only [franel, Nat.cast_sum, Nat.cast_pow]
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]

theorem smaller_divisor {p n : ℕ} (hp : p.Prime) (hn : p ≤ n)
    (hd : p ∣ franel n) : ∃ m < n, p ∣ franel m := by
  have h := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  rw [Nat.div_add_mod] at h
  have hd' : p ∣ franel (n/p) * franel (n%p) :=
    (h.dvd_iff (dvd_refl p)).mp hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact ⟨n/p, Nat.div_lt_self (lt_of_lt_of_le hp.pos hn) hp.one_lt, h⟩
  · exact ⟨n%p, lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hn, h⟩
end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem reflection_from_recurrence
    (rec : ∀ j : ℕ, (j+2)^2 * franel (j+2) =
      (7*j^2 + 21*j + 16) * franel (j+1) + 8*(j+1)^2 * franel j)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (franel (p-1) : ZMod p) * franel n =
      (-8 : ZMod p)^n * franel (p-1-n) := by
  let F := fun i : ℕ => (franel i : ZMod p)
  have R (j : ℕ) : ((j : ZMod p)+2)^2 * F (j+2) =
      (7*(j:ZMod p)^2 + 21*j + 16)*F (j+1) + 8*((j:ZMod p)+1)^2*F j := by
    dsimp [F]
    have hz := congrArg (fun t : ℕ => (t : ZMod p)) (rec j)
    push_cast at hz
    exact hz
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hp := (Fact.out : Nat.Prime p).two_le
  change F (p-1) * F n = (-8 : ZMod p)^n * F (p-1-n)
  induction n using Nat.twoStepInduction with
  | zero => simp [F, franel]
  | one =>
    have h := R (p-2)
    have hc : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p),hp0]; norm_num
    rw [hc, show p-2+2=p by omega, show p-2+1=p-1 by omega] at h
    have F1 : F 1 = 2 := by norm_num [F, franel, Finset.sum_range_succ]
    rw [F1, pow_one, show p-1-1 = p-2 by omega]
    linear_combination -h
  | more j h₀ h₁ =>
    have eq₀ := h₀ (by omega)
    have eq₁ := h₁ (by omega)
    let x : ZMod p := j
    let a : ZMod p := 7*x^2 + 21*x + 16
    have direct : (x+2)^2*F (j+2) = a*F (j+1) + 8*(x+1)^2*F j := R j
    have hc : ((p - (j+3) : ℕ) : ZMod p) = -(x+3) := by
      rw [Nat.cast_sub (by omega : j+3 ≤ p),Nat.cast_add,hp0]
      simp [x]
    have reverse := R (p - (j+3))
    rw [hc, show p-(j+3)+2=p-1-j by omega,
      show p-(j+3)+1=p-1-(j+1) by omega,
      show p-(j+3)=p-1-(j+2) by omega] at reverse
    have back : (x+1)^2 * F (p-1-j) = a*F (p-1-(j+1)) +
        8*(x+2)^2*F (p-1-(j+2)) := by
      dsimp [a]
      linear_combination reverse
    have hx : (x+2) ≠ 0 := by
      have hnat : ((j+2 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have := Nat.le_of_dvd (by omega : 0 < j+2) ((ZMod.natCast_eq_zero_iff _ p).mp hz)
        omega
      simpa [x] using hnat
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [pow_succ] at eq₁
    rw [pow_succ, pow_succ]
    linear_combination F (p-1) * direct + a * eq₁ +
      8*(x+1)^2 * eq₀ + 8*(-8 : ZMod p)^j * back

end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem prime_support {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hpn : p ≤ 2*n) :
    (p ≤ n ∧ (p ∣ franel (n%p) ∨ p ∣ franel (n/p))) ∨
      (n < p ∧ p ∣ franel (p-1-n)) := by
  rcases le_or_gt p n with h | h
  · left
    refine ⟨h, ?_⟩
    have hl := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at hl
    have hm := (hl.dvd_iff (dvd_refl p)).mp hd
    exact (hp.dvd_mul.mp hm).symm
  · right
    refine ⟨h, ?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have he := reflection_from_recurrence recurrence p n h
    have hz : (franel n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have h8 : (8 : ZMod p) ≠ 0 := by
      intro hzero
      have hd8 : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hzero
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by norm_num; exact hd8)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    rw [hz, mul_zero] at he
    have hf := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero n (neg_ne_zero.mpr h8))
    exact (ZMod.natCast_eq_zero_iff _ _).mp hf

theorem primitive_prime_gt_twice {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hprimitive : ∀ k < n, ¬ p ∣ franel k) : 2*n < p := by
  by_contra h
  rcases prime_support hn hp hd (by omega) with ⟨hpn, _⟩ | ⟨hpn, hreflection⟩
  · obtain ⟨m, hm, hdiv⟩ := smaller_divisor hp hpn hd
    exact hprimitive m hm hdiv
  · exact hprimitive (p-1-n) (by omega) hreflection

end FranelLocal

namespace FranelSize
open Finset OMA.S_oeis_a242169

/-- Finite power mean, applied to a binomial row. -/
theorem lower_bound (n : ℕ) : 8^n ≤ (n+1)^2 * franel n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.range (n+1)) (f := fun k => (n.choose k : ℝ))
    (p := 3) (by norm_num) (fun _ _ => by positivity)
  norm_num only [show (3:ℝ)-1=2 by norm_num, Real.rpow_ofNat, Finset.card_range] at h
  have hs : (∑ k ∈ range (n+1), (n.choose k : ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs, ← pow_mul] at h
  have he : (2:ℝ)^(n*3) = (8:ℝ)^n := by rw [Nat.mul_comm, pow_mul]; norm_num
  rw [he] at h
  unfold franel
  exact_mod_cast h

/-- A squared Wallis bound, with an entirely algebraic two-step induction. -/
theorem central_even (m : ℕ) : (2*m+1) * m.centralBinom^2 ≤ 16^m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hp :
        (m+1)^2 * ((2*(m+1)+1)*(m+1).centralBinom^2) ≤ (m+1)^2*16^(m+1) := by
      calc
        _ = (2*m+3)*((m+1)*(m+1).centralBinom)^2 := by ring
        _ = (2*m+3)*(2*(2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = (4*(2*m+3)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ (4*(2*m+3)*(2*m+1))*16^m := Nat.mul_le_mul_left _ ih
        _ ≤ ((m+1)^2*16)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : 4*(2*m+3)*(2*m+1) ≤ (m+1)^2*16)
        _ = _ := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hp (by positivity)

/-- Every binomial row has squared maximum at most `4^n/(n+1)`. -/
theorem central_bound (n : ℕ) : (n+1) * (n.choose (n/2))^2 ≤ 4^n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa [Nat.centralBinom, pow_mul] using central_even m
  · have hr : (m+1)*((2*m+1).choose m) = (2*m+1)*m.centralBinom := by
      have hh := Nat.choose_mul_succ_eq (2*m) m
      rw [show 2*m+1-m=m+1 by omega] at hh
      simpa only [Nat.centralBinom, mul_comm] using hh.symm
    have hp :
        (m+1)^2*((2*m+2)*((2*m+1).choose m)^2) ≤ (m+1)^2*4^(2*m+1) := by
      calc
        _ = (2*m+2)*((m+1)*((2*m+1).choose m))^2 := by ring
        _ = (2*m+2)*((2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = ((2*m+2)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ ((2*m+2)*(2*m+1))*16^m := Nat.mul_le_mul_left _ (central_even m)
        _ ≤ ((m+1)^2*4)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : (2*m+2)*(2*m+1) ≤ (m+1)^2*4)
        _ = _ := by
          have he : (4:ℕ)^(2*m+1) = 16^m*4 := by rw [pow_add, pow_mul]; norm_num
          rw [he]; ring
    have hh := Nat.le_of_mul_le_mul_left hp (by positivity)
    simpa [show (2*m+1)/2=m by omega] using hh

/-- Cubes are bounded by the binomial coefficient times the squared row maximum. -/
theorem upper_bound (n : ℕ) : (n+1)*franel n ≤ 8^n := by
  have hf : franel n ≤ (n.choose (n/2))^2 * 2^n := by
    calc
      franel n ≤ ∑ k ∈ range (n+1), (n.choose (n/2))^2 * n.choose k := by
        apply Finset.sum_le_sum
        intro k hk
        have hh := Nat.choose_le_middle k n
        calc
          (n.choose k)^3 = (n.choose k)^2 * n.choose k := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose]
  calc
    (n+1)*franel n ≤ (n+1)*((n.choose (n/2))^2*2^n) := Nat.mul_le_mul_left _ hf
    _ = 2^n*((n+1)*(n.choose (n/2))^2) := by ring
    _ ≤ 2^n*4^n := Nat.mul_le_mul_left _ (central_bound n)
    _ = 8^n := by rw [← mul_pow]; norm_num

end FranelSize

open OMA.S_oeis_a242169 Finset

/-- Every small prime divisor is detected at one of two base-p indices
or at a reflected index in the first prime interval. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ p : ℕ, p.Prime → p ≤ 2*n → p ∣ franel n →
  (p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
  (n < p ∧ p ∣ franel (p-1-n))

/-- The entire contribution from the small primes detected by those tests,
including their full multiplicities, is below a binomial threshold. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  let primes := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  (n+1)^2 * (∏ p ∈ primes, p ^ (franel n).factorization p) < 8^n

private theorem product_on_support (m : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, p ^ m.factorization p) =
    ∏ p ∈ m.primeFactors.filter (· ∈ s), p ^ m.factorization p := by
  symm
  apply Finset.prod_subset
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hps hp
    have hnot : p ∉ m.primeFactors := fun h => hp (mem_filter.mpr ⟨h,hps⟩)
    have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
    rw [hz, pow_zero]

private theorem franel_pos (n : ℕ) : 0 < franel n := by
  have h := FranelSize.lower_bound n
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
  exact (Nat.not_le_of_gt (by positivity : 0 < 8^n)) h

theorem main : H1 → H2 → OMA.R_oeis_a242169_R1.H2 := by
  intro localTest bound n hn
  by_contra! noLarge
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  have all : ∀ p ∈ (franel n).primeFactors, p ∈ s := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have divides := Nat.dvd_of_mem_primeFactors hp
    have small : p ≤ 2*n := by
      by_contra! large
      exact noLarge p prime large divides
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le,small⟩,prime,localTest n hn p prime small divides⟩
  have hsum : (∏ p ∈ s, p ^ (franel n).factorization p) = franel n := by
    rw [product_on_support, filter_eq_self.mpr all]
    exact (Nat.prod_primeFactors_pow_factorization (franel_pos n).ne').symm
  have h := bound n hn
  change (n+1)^2 * (∏ p ∈ s, p ^ (franel n).factorization p) < 8^n at h
  rw [hsum] at h
  exact (FranelSize.lower_bound n).not_gt h

/-- Conversely, a large prime factor forces precisely the proposed bound.
The binomial threshold loses no cases. -/
theorem large_prime_forces_bound : OMA.R_oeis_a242169_R1.H2 → H2 := by
  intro large n hn
  obtain ⟨q,hq,hlarge,hdiv⟩ := large n hn
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  let m := franel n
  let t := m.primeFactors.filter (· ∈ s)
  let prod := ∏ p ∈ t, p ^ m.factorization p
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hdiv,(franel_pos n).ne'⟩
  have hqnot : q ∉ t := by
    intro h
    have hs : q ∈ s := (mem_filter.mp h).2
    exact (not_le_of_gt hlarge) (mem_Icc.mp (mem_filter.mp hs).1).2
  have sub : insert q t ⊆ m.primeFactors := by
    exact insert_subset hqmem (filter_subset _ _)
  have hd : (∏ p ∈ insert q t, p ^ m.factorization p) ∣ m := by
    have hprod := Finset.prod_dvd_prod_of_subset (insert q t) m.primeFactors
      (fun p => p ^ m.factorization p) sub
    rwa [← Nat.prod_primeFactors_pow_factorization (show m≠0 from (franel_pos n).ne')] at hprod
  rw [prod_insert hqnot] at hd
  have hqpos : 0 < m.factorization q := hq.factorization_pos_of_dvd (franel_pos n).ne' hdiv
  have hpow : q ≤ q ^ m.factorization q := by
    simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ m.factorization q from hqpos)
  have hqp : q * prod ≤ m :=
    (Nat.mul_le_mul_right prod hpow).trans (Nat.le_of_dvd (franel_pos n) hd)
  have prodpos : 0 < prod := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have strict : (n+1) * prod < q * prod :=
    Nat.mul_lt_mul_of_pos_right (by omega) prodpos
  change (n+1)^2 * (∏ p ∈ s, p ^ m.factorization p) < 8^n
  rw [product_on_support]
  change (n+1)^2 * prod < 8^n
  calc
    _ = (n+1) * ((n+1) * prod) := by ring
    _ < (n+1) * m := Nat.mul_lt_mul_of_pos_left (strict.trans_le hqp) (by omega)
    _ ≤ 8^n := FranelSize.upper_bound n

theorem local_support : H1 := by
  intro n hn p hp hpn hd
  exact FranelLocal.prime_support hn hp hd hpn

theorem size_criterion : OMA.R_oeis_a242169_R1.H2 ↔ H2 :=
  ⟨large_prime_forces_bound, main local_support⟩

end OMA.R_oeis_a242169_R1_H2_R1

/-! The digit count and its natural-density consequence specialize Lucas’s theorem.
The middle-index divisibility is the forward implication of Corollary 2.5 of
Frazer Jarvis and Helena Verrill. The Lean derivations are by @follperson
and OpenAI Codex. -/


/-! Digit counts derived from the proved Franel Lucas congruence.
Sun proposed the original conjecture; @azmiozgen formalized it, @julianibarz
supplied the parent reduction, and Jarvis–Verrill supplied the reflection
argument. This counting extension uses the existing Lucas proof with credit.
-/
namespace FranelDigitCount
open Finset
open OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1

/-- Transferable digit-product counting lemma, requiring no primality. -/
theorem count_digits (P : ℕ → Prop) [DecidablePred P] (p : ℕ)
    (hzero : P 0)
    (hdigit : ∀ a r, r < p → (P (p*a+r) ↔ P a ∧ P r)) (k : ℕ) :
    ((range (p^k)).filter P).card = ((range p).filter P).card ^ k := by
  have step (m : ℕ) : ((range (p*m)).filter P).card =
      ((range m).filter P).card * ((range p).filter P).card := by
    have hi (a r : ℕ) (hr : r < p) :
        (if P (p*a+r) then (1:ℕ) else 0) =
          (if P a then 1 else 0) * (if P r then 1 else 0) := by
      simp only [hdigit a r hr]
      by_cases ha : P a <;> by_cases hb : P r <;> simp [ha,hb]
    calc
      _ = ∑ n ∈ range (p*m), if P n then (1:ℕ) else 0 := by simp
      _ = ∑ a ∈ range m, ∑ r ∈ range p,
          (if P a then 1 else 0) * (if P r then 1 else 0) := by
        rw [FranelLocal.sum_blocks]
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro r hr
        exact hi a r (mem_range.mp hr)
      _ = _ := by simp_rw [← mul_sum]; rw [← sum_mul]; simp
  induction k with
  | zero => simp [Finset.filter_singleton, hzero]
  | succ k ih => rw [pow_succ, Nat.mul_comm (p^k) p, step, ih, pow_succ]

/-- Exact count of nonzero Franel residues below a prime power. -/
theorem franel_count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((range (p^k)).filter (fun n => ¬p ∣ franel n)).card =
      ((range p).filter (fun r => ¬p ∣ franel r)).card ^ k := by
  apply count_digits
  · simpa [franel] using hp.not_dvd_one
  · intro a r hr
    have hl := FranelLocal.franel_lucas hp a r hr
    have hd : p ∣ franel (p*a+r) ↔ p ∣ franel a * franel r :=
      hl.dvd_iff (dvd_refl p)
    rw [hd, hp.dvd_mul, not_or]

end FranelDigitCount

namespace FranelDigitCount
open Finset OMA.S_oeis_a242169

theorem five_digit (r : Fin 5) : 5 ∣ franel r.val ↔ r.val = 2 := by
  fin_cases r <;> decide +kernel

theorem seven_digit (r : Fin 7) : 7 ∣ franel r.val ↔ r.val = 3 := by
  fin_cases r <;> decide +kernel

theorem five_count (k : ℕ) :
    ((range (5^k)).filter (fun n => ¬5 ∣ franel n)).card = 4^k := by
  have h : ((range 5).filter (fun n => ¬5 ∣ franel n)).card = 4 := by decide +kernel
  simpa only [h] using franel_count (p:=5) (by decide) k

theorem seven_count (k : ℕ) :
    ((range (7^k)).filter (fun n => ¬7 ∣ franel n)).card = 6^k := by
  have h : ((range 7).filter (fun n => ¬7 ∣ franel n)).card = 6 := by decide +kernel
  simpa only [h] using franel_count (p:=7) (by decide) k
end FranelDigitCount


/-! Endpoint Franel congruence from Pascal's identity and prime-row divisibility.
This extends the existing Sun/@azmiozgen/@julianibarz reduction and its proved
Lucas/reflection lemmas; the endpoint argument is independent of reflection.
-/
namespace FranelEdge
open Finset OMA.S_oeis_a242169

lemma choose_pred (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  have aux : ∀ k, k < p → ((p-1).choose k : ZMod p) = (-1)^k := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hd := hp.dvd_choose_self (by omega : k+1 ≠ 0) hk
      have hz : (p.choose (k+1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_succ (p-1) k)
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le] at he
      push_cast at he
      rw [hz, hi] at he
      rw [pow_succ]
      linear_combination -he
  exact aux k hk

/-- The last base-p digit always has Franel residue one at an odd prime. -/
theorem endpoint_cast {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (franel (p-1) : ZMod p) = 1 := by
  have hc (k : ℕ) (hk : k < p) : (((p-1).choose k : ZMod p)^3) = (-1)^k := by
    rw [choose_pred p hp k hk]
    have hs : ((-1:ZMod p)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    calc (((-1:ZMod p)^k)^3) = (((-1:ZMod p)^k)^2)*((-1)^k) := by ring
         _ = (-1)^k := by rw [hs,one_mul]
  unfold franel
  rw [Nat.sub_add_cancel hp.one_le]
  push_cast
  calc
    (∑ k ∈ range p, ((p-1).choose k : ZMod p)^3) = ∑ k ∈ range p, (-1:ZMod p)^k := by
      apply sum_congr rfl
      intro k hk
      exact hc k (mem_range.mp hk)
    _ = 1 := by
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
      simp [(Nat.not_even_iff_odd.mpr ho)]

theorem endpoint {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    Nat.ModEq p (franel (p-1)) 1 := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using endpoint_cast hp ho)

end FranelEdge


open Filter Finset
open scoped Topology
namespace FranelFrequency

/-- If a monotone count grows by a factor b<p along powers of p, it has density zero. -/
theorem geometric_count_density (C : ℕ → ℕ) (hmono : Monotone C) (p b : ℕ)
    (hp : 1<p) (hb : b<p) (hcount : ∀ k : ℕ, C (p^k)=b^k) :
    Tendsto (fun N : ℕ => (C N : ℝ)/N) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log p) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (p^k)] with N hN
    exact Nat.le_log_of_pow_le hp hN
  have hr : 0≤(b:ℝ)/p := by positivity
  have hpR : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hr1 : (b:ℝ)/p<1 := (div_lt_one hpR).mpr (by exact_mod_cast hb)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hlog
  have hu : Tendsto (fun N : ℕ => (b:ℝ)*((b:ℝ)/p)^(Nat.log p N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(b:ℝ))).mul hlim
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    let k := Nat.log p N
    have hlo : p^k ≤ N := Nat.pow_log_le_self p (by omega)
    have hhi : N<p^(k+1) := (Nat.log_lt_iff_lt_pow hp (by omega)).mp (Nat.lt_succ_self k)
    have hnum : C N≤b^(k+1) := (hmono hhi.le).trans_eq (hcount (k+1))
    calc
      (C N : ℝ)/N ≤ (b:ℝ)^(k+1)/(p:ℝ)^k :=
        div_le_div₀ (by positivity) (by exact_mod_cast hnum) (by positivity) (by exact_mod_cast hlo)
      _ = (b:ℝ)*((b:ℝ)/p)^k := by rw [div_pow,pow_succ]; ring

open OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

theorem divisor_occurs_iff_digit (p : ℕ) (hp : p.Prime) :
    (∃ n, p ∣ franel n) ↔ ∃ r<p, p ∣ franel r := by
  constructor
  · rintro ⟨n,hn⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n<p
      · exact ⟨n,h,hn⟩
      · rcases smaller_divisor hp (by omega : p≤n) hn with ⟨m,hm,hdiv⟩
        exact ih m hm hdiv
  · rintro ⟨r,_,hr⟩
    exact ⟨r,hr⟩
end FranelFrequency


open Filter Finset
open scoped Topology
namespace FranelFrequency
open OMA.S_oeis_a242169 OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

/-- Divisibility at an arbitrary index is decided by its base-p digits. -/
theorem prime_dvd_iff_bad_digit (p n : ℕ) (hp : p.Prime) :
    p ∣ franel n ↔ ∃ r ∈ Nat.digits p n, p ∣ franel r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n
      simp [franel,hp.not_dvd_one]
    have hn : 0<n := Nat.pos_of_ne_zero h0
    rw [Nat.digits_of_two_le_of_pos hp.two_le hn]
    have hl := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at hl
    rw [hl.dvd_iff (dvd_refl p),hp.dvd_mul,ih (n/p) (Nat.div_lt_self hn hp.one_lt)]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨r,hr,hd⟩ | hd)
      · exact ⟨r,Or.inr hr,hd⟩
      · exact ⟨_,Or.inl rfl,hd⟩
    · rintro ⟨r,hr,hd⟩
      rcases hr with rfl | hr
      · exact Or.inr hd
      · exact Or.inl ⟨r,hr,hd⟩

/-- For a prime that divides even one Franel number, almost every Franel number
is divisible by that prime. -/
theorem density_one_of_occurs (p : ℕ) (hp : p.Prime) (h : ∃ n, p ∣ franel n) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => p ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) := by
  let B (N : ℕ) := ((range N).filter (fun n => ¬p ∣ franel n)).card
  obtain ⟨r,hr,hdiv⟩ := (divisor_occurs_iff_digit p hp).mp h
  have hb : B p < p := by
    have hsub : (range p).filter (fun n => ¬p ∣ franel n) ⊂ range p := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,?_⟩
      intro he
      have hm : r ∈ (range p).filter (fun n => ¬p ∣ franel n) := he.symm ▸ mem_range.mpr hr
      exact (mem_filter.mp hm).2 hdiv
    simpa [B] using Finset.card_lt_card hsub
  have mono : Monotone B := fun a b hab => card_le_card (filter_subset_filter _ (range_mono hab))
  have hz := geometric_count_density B mono p (B p) hp.one_lt hb (FranelDigitCount.franel_count hp)
  have hlim : Tendsto (fun N : ℕ => 1-(B N:ℝ)/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have partition := (range N).card_filter_add_card_filter_not (fun n => p ∣ franel n)
  rw [card_range] at partition
  have hr : (((range N).filter (fun n => p ∣ franel n)).card : ℝ) + (B N : ℝ)=N := by
    exact_mod_cast partition
  field_simp
  linarith

end FranelFrequency

namespace FranelFrequency

/-- The Euler factor in the reflected recurrence at the middle digit. -/
theorem neg_eight_half (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    (-8 : ZMod p)^((p-1)/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p≠2 := by omega
  have hsym : legendreSym p (-2) = -1 := by
    rw [legendreSym.at_neg_two h2,ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have euler := legendreSym.eq_pow p (-2)
  rw [hsym] at euler
  have hneg : (-2:ZMod p)^(p/2) = -1 := by simpa using euler.symm
  have hhalf : (p-1)/2=p/2 := by omega
  rw [hhalf,show (-8:ZMod p)=(-2)^3 by norm_num,←pow_mul,Nat.mul_comm 3,pow_mul,hneg]
  norm_num
end FranelFrequency


open Filter Finset
open scoped Topology
namespace FranelFrequency
open OMA.S_oeis_a242169 OMA.R_oeis_a242169_R1_H2_R1.FranelLocal

/-- The middle digit is a zero Franel residue at every prime congruent to 5 or 7 modulo 8. -/
theorem central_divisor (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    p ∣ franel ((p-1)/2) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hs := reflection_from_recurrence recurrence p ((p-1)/2) (by omega)
  have hm : p-1-(p-1)/2=(p-1)/2 := by omega
  rw [FranelEdge.endpoint_cast hp ho,one_mul,hm,neg_eight_half p hp hc,neg_one_mul] at hs
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  apply (mul_eq_zero.mp _).resolve_left h2
  linear_combination hs

theorem density_one_five_or_seven (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => p ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) :=
  density_one_of_occurs p hp ⟨_,central_divisor p hp hc⟩
end FranelFrequency


namespace FranelPrimePowers
/-! This proof of the prime-power density implication uses gaps between groups of base-p digits. Éric Delaygue obtained a stronger valuation bound for Franel numbers in Theorem 1 and §1.6 of Arithmetic properties of Apéry-like numbers (arXiv:1310.4131). The Lean proof and the counting argument are by @follperson with OpenAI Codex. -/
open Polynomial Finset

namespace PadicPolynomial

lemma coeff_expansion_mul {R : Type*} [CommSemiring R] (p a r : ℕ)
    (hp : 0 < p) (hr : r < p) (f g : R[X]) (hg : g.natDegree ≤ 2*r) :
    (expand R p f * g).coeff (p*a+r) = f.coeff a * g.coeff r := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (p*a,r)]
  · rw [coeff_expand_mul' hp]
  · rintro ⟨i,j⟩ hij hne
    have heq : i+j = p*a+r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_expand hp]
    split_ifs with hdvd
    · by_cases hj : g.coeff j = 0
      · simp [hj]
      have hjbound : j ≤ 2*r := (le_natDegree_of_ne_zero hj).trans hg
      have hjmod : j%p = r := by
        have h := congrArg (fun n : ℕ => n%p) heq
        simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hr] using h
      have hjr : j=r := by
        by_cases hjp : j < p
        · simpa [Nat.mod_eq_of_lt hjp] using hjmod
        · have hge : p ≤ j := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : j-p<p)] at hjmod
          omega
      apply (hne ?_).elim
      exact Prod.ext (by omega) hjr
    · simp
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

theorem lift_powers {R : Type*} [CommRing R] (p : ℕ) (x y : R)
    (h : (p : R) ∣ x-y) (s : ℕ) :
    (p : R)^(s+1) ∣ x^(p^s)-y^(p^s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ p s,pow_mul,pow_mul,← geom_sum₂_mul, pow_succ]
    rw [mul_comm ((p:R) ^ (s+1)) (p:R)]
    apply mul_dvd_mul _ ih
    apply dvd_geom_sum₂_self
    exact (dvd_pow_self (p:R) (by omega : s+1≠0)).trans ih

lemma frob_two (p : ℕ) (hp : p.Prime) (F : ℤ[X][X]) :
    (p : ℤ[X][X]) ∣ F^p-(expand _ p (F.map (expand ℤ p).toRingHom)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let M := mapRingHom f
  have hf (q : ℤ[X]) : M ((expand ℤ p) q) = (M q)^p := by
    change Polynomial.map f _ = _
    rw [map_expand,ZMod.expand_card]
    rfl
  have hm : Polynomial.map M ((expand _ p (F.map (expand ℤ p).toRingHom))) = (Polynomial.map M F)^p := by
    rw [map_expand, ← map_frobenius_expand p, map_expand]
    congr 1
    ext1 i
    simp only [coeff_map, frobenius_def]
    exact hf _
  let G := F^p-(expand _ p (F.map (expand ℤ p).toRingHom))
  have zeroP : Polynomial.map M G=0 := by rw [show G=F^p-(expand _ p (F.map (expand ℤ p).toRingHom)) by rfl,Polynomial.map_sub,Polynomial.map_pow,hm,sub_self]
  change C (C (p : ℤ)) ∣ G
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [C_dvd_iff_dvd_coeff]
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hx := congrArg (fun q : (ZMod p)[X][X] => (q.coeff i).coeff j) zeroP
  simpa [M,f] using hx

end PadicPolynomial

/-! The Franel number is the central bivariate coefficient of
`((1+x)(1+y)(1+xy))^n`. Uses only the registered Franel definition. -/
namespace FranelPeriod
open Polynomial Finset OMA.S_oeis_a242169

theorem central_coefficient {R : Type*} [CommSemiring R] (n : ℕ) :
    Polynomial.coeff (Polynomial.coeff (((1 + C (X : R[X])) * (1 + X) *
      (1 + C (X : R[X]) * X) : R[X][X]) ^ n) n) n =
      (franel n : R) := by
  let A : R[X] := (1+X)^n
  let B : R[X][X] := (1+X)^n
  have hA : (1+C (X : R[X]) : R[X][X])^n = C A := by simp [A]
  have ht (i : ℕ) :
      C A * B * ((C (X : R[X]) * X)^i * 1^(n-i) * (n.choose i : R[X][X])) =
      (C (A * X^i) * B * X^i) * (n.choose i : R[X][X]) := by
    simp only [one_pow,mul_one,mul_pow,map_mul,map_pow]
    ring
  have hi (i : ℕ) (hin : i ≤ n) :
      (((C (A * X^i) * B * X^i) * (n.choose i : R[X][X])).coeff n).coeff n =
        (n.choose i : R)^3 := by
    simp only [coeff_mul_natCast,coeff_mul_X_pow',if_pos hin,coeff_C_mul,
      B,coeff_one_add_X_pow]
    simp only [A,coeff_one_add_X_pow]
    rw [Nat.choose_symm hin]
    ring
  rw [mul_pow,mul_pow,hA]
  change ((C A * B * (1+C (X : R[X])*X)^n).coeff n).coeff n = _
  rw [add_comm 1,add_pow,mul_sum]
  simp_rw [ht,finsetSum_coeff]
  unfold franel
  push_cast
  apply sum_congr rfl
  intro i hi'
  exact hi i (by simpa using mem_range.mp hi')

end FranelPeriod

namespace FranelPeriod
open Polynomial

theorem outer_degree {R : Type*} [CommSemiring R] (n : ℕ) :
    Polynomial.natDegree (((1+C (X:R[X]))*(1+X)*(1+C (X:R[X])*X):R[X][X]) ^ n) ≤ 2*n := by
  have hc : (1+C (X:R[X]) : R[X][X]).natDegree ≤ 0 := by
    have he : (1+C (X:R[X]) : R[X][X]) = C (1+X) := by simp
    rw [he]; simp
  have hb : (1+X:R[X][X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  have hd : (1+C (X:R[X])*X:R[X][X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    simpa using natDegree_mul_le_of_le (show (C (X:R[X])).natDegree ≤ 0 by simp)
      (natDegree_X_le (R:=R[X]))
  have hk := natDegree_mul_le_of_le (natDegree_mul_le_of_le hc hb) hd
  simpa [Nat.mul_comm] using natDegree_pow_le_of_le n hk

lemma swap_coeff {R : Type*} [CommSemiring R] (P : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [ha,hb]
    | monomial m r =>
      simp only [Bivariate.swap_monomial_monomial, coeff_monomial]
      by_cases hn : n = j <;> by_cases hm : m = i <;> simp [coeff_monomial,hn,hm]

/-- Every coefficient of K^n outside the square [0,2n]^2 vanishes. -/
theorem coefficient_support {R : Type*} [CommSemiring R] (n i j : ℕ)
    (h : 2*n < i ∨ 2*n < j) :
    (((((1+C (X:R[X]))*(1+X)*(1+C (X:R[X])*X):R[X][X])^n).coeff i).coeff j) = 0 := by
  let K : R[X][X] := (1+C (X:R[X]))*(1+X)*(1+C (X:R[X])*X)
  have hz (a b : ℕ) (ha : 2*n<a) : ((K^n).coeff a).coeff b = 0 := by
    rw [coeff_eq_zero_of_natDegree_lt ((outer_degree n).trans_lt ha)]
    simp
  have hs : Bivariate.swap K = K := by
    simp only [K,map_mul,map_add,map_one,Bivariate.swap_X,Bivariate.swap_Y]
    ring
  rcases h with h | h
  · exact hz i j h
  · change ((K^n).coeff i).coeff j = 0
    rw [← swap_coeff (K^n) j i, map_pow, hs]
    exact hz j i h
end FranelPeriod

namespace FranelSeparation
open Polynomial
theorem iterated (p : ℕ) (hp : p.Prime) (F : ℤ[X][X]) (a e t : ℕ) :
    (p : ℤ[X][X])^(e+1) ∣ F^(a*p^e*p^t)-(expand _ (p^t) ((F^(a*p^e)).map (expand ℤ (p^t)).toRingHom)) := by
  let D (q : ℕ) : ℤ[X][X] →+* ℤ[X][X] :=
    (expand _ q).toRingHom.comp (mapRingHom (expand ℤ q).toRingHom)
  change (p : ℤ[X][X])^(e+1) ∣ F^(a*p^e*p^t)-D (p^t) (F^(a*p^e))
  have one (Q : ℤ[X][X]) : D 1 Q=Q := by
    change expand _ 1 (Q.map (expand ℤ 1).toRingHom)=Q
    rw [expand_one]
    ext1 i
    simp [coeff_map]
  have compose (u v : ℕ) (Q : ℤ[X][X]) : D u (D v Q)=D (u*v) Q := by
    change expand _ u ((expand _ v (Q.map (expand ℤ v).toRingHom)).map (expand ℤ u).toRingHom)=_
    rw [map_expand,←expand_mul,Polynomial.map_map]
    change expand _ (u*v) (Q.map _) = expand _ (u*v) (Q.map _)
    apply congrArg (expand _ (u*v))
    apply congrArg (fun f : ℤ[X] →+* ℤ[X] => Q.map f)
    apply RingHom.ext
    intro T
    change expand ℤ u (expand ℤ v T)=expand ℤ (u*v) T
    rw [expand_mul]
  have once (p : ℕ) (hp : p.Prime) (F : ℤ[X][X]) (a e : ℕ) :
      (p : ℤ[X][X])^(e+1) ∣ F^(a*p^e*p)-D p (F^(a*p^e)) := by
    have h := PadicPolynomial.lift_powers p ((F^a)^p) (D p (F^a)) (PadicPolynomial.frob_two p hp _) e
    rw [←map_pow,←pow_mul,←pow_mul,←pow_mul] at h
    convert h using 2
    congr 1
    ring
  induction t with
  | zero => simp [one]
  | succ t ih =>
    have h := once p hp F (a*p^t) e
    rw [show a*p^t*p^e=a*p^e*p^t by ring] at h
    have hm := map_dvd (D p) ih
    rw [map_sub,compose,show D p ((p:ℤ[X][X])^(e+1))=(p:ℤ[X][X])^(e+1) by simp] at hm
    have hsum := dvd_add h hm
    rw [sub_add_sub_cancel] at hsum
    rw [pow_succ p t, ← Nat.mul_assoc, show D (p^t*p)=D (p*p^t) by rw [Nat.mul_comm]]
    exact hsum
end FranelSeparation

namespace FranelSeparation
open Polynomial OMA.S_oeis_a242169

theorem separate (p : ℕ) (hp : p.Prime) (e a b t : ℕ) (hb : b < p^t) :
    (p:ℤ)^(e+1) ∣ (franel (a*p^e*p^t+b):ℤ) -
      (franel (a*p^e):ℤ)*(franel b:ℤ) := by
  let D (q : ℕ) : ℤ[X][X] →+* ℤ[X][X] :=
    (expand _ q).toRingHom.comp (mapRingHom (expand ℤ q).toRingHom)
  let K : ℤ[X][X] := (1+C (X:ℤ[X]))*(1+X)*(1+C (X:ℤ[X])*X)
  let A := a*p^e
  let q := p^t
  have hq : 0 < q := pow_pos hp.pos _
  have hin : ((K^b).coeff b).natDegree ≤ 2*b := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact FranelPeriod.coefficient_support b b j (Or.inr hj)
  have hout : (K^b).natDegree ≤ 2*b := FranelPeriod.outer_degree b
  have hext : (((D q (K^A)*K^b).coeff (q*A+b)).coeff (q*A+b))
       = (franel A:ℤ)*(franel b:ℤ) := by
    change ((expand _ q ((K^A).map (expand ℤ q).toRingHom)*K^b).coeff _).coeff _=_
    rw [PadicPolynomial.coeff_expansion_mul q A b hq hb _ _ hout,coeff_map]
    change (expand ℤ q ((K^A).coeff A)*(K^b).coeff b).coeff (q*A+b)=_
    rw [PadicPolynomial.coeff_expansion_mul q A b hq hb _ _ hin]
    exact congrArg₂ (·*·) (FranelPeriod.central_coefficient A) (FranelPeriod.central_coefficient b)
  have hi : (p:ℤ[X][X])^(e+1) ∣ K^(A*q)-D q (K^A) := iterated p hp K a e t
  have h := dvd_mul_of_dvd_left hi (K^b)
  rw [sub_mul, ←pow_add] at h
  have h' : C (C ((p:ℤ)^(e+1))) ∣ K^(A*q+b)-D q (K^A)*K^b := by
    simpa only [map_pow,map_natCast] using h
  have hh := (C_dvd_iff_dvd_coeff _ _).mp ((C_dvd_iff_dvd_coeff _ _).mp h' (A*q+b)) (A*q+b)
  rw [coeff_sub,coeff_sub,show (((K^(A*q+b)).coeff (A*q+b)).coeff (A*q+b))
        = (franel (A*q+b):ℤ) from FranelPeriod.central_coefficient _] at hh
  rw [Nat.mul_comm q A] at hext
  rw [hext] at hh
  exact hh
end FranelSeparation

namespace PadicForcing

/-- Concatenating a p-divisible separated word forces arbitrary p-adic precision. -/
theorem forcing_word (A : ℕ → ℤ) (p E : ℕ) (hp : p.Prime)
    (sep : ∀ a b t, b < p^t →
      (p:ℤ)^(E+1) ∣ A (a*p^E*p^t+b) - A (a*p^E)*A b)
    (u : ℕ) (hu : (p:ℤ) ∣ A (u*p^E)) :
    ∃ B r : ℕ, 1 < B ∧ r < B ∧ ∀ a b j : ℕ, b < B^j →
      (p:ℤ)^(E+1) ∣ A (a*B^(j+1)+r*B^j+b) := by
  have build : ∀ i : ℕ, i ≤ E+1 →
      ∃ W : ℕ, p^E ∣ W ∧ (p:ℤ)^i ∣ A W := by
    intro i
    induction i with
    | zero => intro hi; exact ⟨0,dvd_zero _,by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨W,hW,hA⟩ := ih (by omega)
      let t := W+1
      have ht : W < p^t := by
        have h := Nat.lt_pow_self (n:=W+1) hp.one_lt
        exact lt_trans (by omega : W < W+1) h
      refine ⟨u*p^E*p^t+W, ?_, ?_⟩
      · obtain ⟨w,hw⟩ := hW
        refine ⟨u*p^t+w, ?_⟩
        rw [hw]; ring
      · have hs := (pow_dvd_pow (p:ℤ) hi).trans (sep u W t ht)
        have hm : (p:ℤ)^(i+1) ∣ A (u*p^E)*A W := by
          simpa [pow_succ,mul_comm] using mul_dvd_mul hu hA
        simpa only [sub_add_cancel] using dvd_add hs hm
  obtain ⟨W,hW,hA⟩ := build (E+1) le_rfl
  let t := W+1
  have ht : W < p^t := by
    have h := Nat.lt_pow_self (n:=W+1) hp.one_lt
    exact lt_trans (by omega : W < W+1) h
  let B := p^(t+E)
  have hB : 1 < B := one_lt_pow₀ hp.one_lt (by dsimp [t]; omega)
  have hWB : W < B := ht.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  refine ⟨B,W,hB,hWB,?_⟩
  intro a b j hb
  have hpref : (p:ℤ)^(E+1) ∣ A (a*B+W) := by
    have hs := sep a W t ht
    have hm : (p:ℤ)^(E+1) ∣ A (a*p^E)*A W := dvd_mul_of_dvd_right hA _
    have h := dvd_add hs hm
    have he : a*p^E*p^t+W = a*B+W := by dsimp only [B]; rw [pow_add]; ring
    simpa only [sub_add_cancel,he] using h
  obtain ⟨w,hw⟩ := hW
  let q := a*p^t+w
  have hq : q*p^E = a*B+W := by
    have hh : q*p^E = a*B+p^E*w := by
      dsimp only [q,B]
      rw [pow_add]
      ring
    exact hh.trans (congrArg (fun z => a*B+z) hw.symm)
  have hb' : b < p^((t+E)*j) := by simpa [B,pow_mul] using hb
  have hs := sep q b ((t+E)*j) hb'
  have hm : (p:ℤ)^(E+1) ∣ A (q*p^E)*A b := by rw [hq]; exact dvd_mul_of_dvd_left hpref _
  have h := dvd_add hs hm
  have he : q*p^E*p^((t+E)*j)+b = a*B^(j+1)+W*B^j+b := by
    have hpow : p^((t+E)*j) = B^j := by dsimp only [B]; rw [pow_mul]
    rw [hq,hpow,pow_succ]
    ring
  simpa only [sub_add_cancel,he] using h

end PadicForcing

namespace FranelPadicFinish
open OMA.S_oeis_a242169 OMA.R_oeis_a242169_R1_H2_R1.FranelLocal
/-- Appending zero base-p digits preserves a prime divisor. -/
theorem shifted_occurrence (p : ℕ) (hp : p.Prime) (u : ℕ)
    (hu : p ∣ franel u) (E : ℕ) : p ∣ franel (u*p^E) := by
  have hzero : franel 0 = 1 := by norm_num [franel]
  have step (a : ℕ) : Nat.ModEq p (franel (p*a)) (franel a) := by
    simpa only [Nat.add_zero,hzero,mul_one] using franel_lucas hp a 0 hp.pos
  induction E with
  | zero => simpa using hu
  | succ E ih =>
    have hd := ((step (u*p^E)).dvd_iff (dvd_refl p)).mpr ih
    have he : u*p^(E+1) = p*(u*p^E) := by rw [pow_succ]; ring
    rw [he]
    exact hd


end FranelPadicFinish

namespace FranelPadicCount
open Finset Filter
open scoped Topology

lemma split_base (B n : ℕ) : n=(n/B)*B+n%B := by
  simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div n B).symm

/-- A rejected string exposes a genuine occurrence of the specified block. -/
lemma bad_block_of_false (B r : ℕ) (A : ℕ → ℕ → Bool)
    (hzero : ∀ n, A 0 n=true)
    (hstep : ∀ k n, A (k+1) n=if n%B=r then false else A k (n/B)) (hB : 0< B) (k n : ℕ)
    (h : A k n=false) :
    ∃ a b j : ℕ, j< k ∧ b< B^j ∧ n=a*B^(j+1)+r*B^j+b := by
  induction k generalizing n with
  | zero => simp [hzero] at h
  | succ k ih =>
    by_cases hd : n%B=r
    · refine ⟨n/B,0,0,by omega,by simp,?_⟩
      simpa only [Nat.zero_add,pow_one,pow_zero,mul_one,add_zero,hd] using split_base B n
    · have ht : A k (n/B)=false := by simpa only [hstep,if_neg hd] using h
      obtain ⟨a,b,j,hj,hb,he⟩ := ih (n/B) ht
      refine ⟨a,b*B+n%B,j+1,by omega,?_,?_⟩
      · rw [pow_succ]
        calc b*B+n%B < b*B+B := Nat.add_lt_add_left (Nat.mod_lt n hB) _
             _ = (b+1)*B := by ring
             _ ≤ B^j*B := Nat.mul_le_mul_right B (by omega)
      · calc n=(n/B)*B+n%B := split_base B n
             _=(a*B^(j+1)+r*B^j+b)*B+n%B := by rw [he]
             _=a*B^(j+1+1)+r*B^(j+1)+(b*B+n%B) := by
               rw [pow_succ B (j+1),pow_succ B j]
               ring

/-- At most (B-1)^k strings of k blocks avoid the forbidden block. -/
theorem avoids_count_le (B r : ℕ) (A : ℕ → ℕ → Bool)
    (hzero : ∀ n, A 0 n=true)
    (hstep : ∀ k n, A (k+1) n=if n%B=r then false else A k (n/B)) (hB : 0< B) (hr : r< B) (k : ℕ) :
    ((range (B^k)).filter (fun n => A k n=true)).card ≤ (B-1)^k := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    let S := (range (B^k)).filter (fun n => A k n=true)
    let D := (range B).erase r
    have incl : (range (B^(k+1))).filter (fun n => A (k+1) n=true) ⊆
        (S.product D).image (fun q => q.1*B+q.2) := by
      intro n hn
      obtain ⟨hnN,hnA⟩ := mem_filter.mp hn
      have hnlt := mem_range.mp hnN
      have hd : n%B≠r := by intro hd; simp [hstep,hd] at hnA
      have ht : A k (n/B)=true := by simpa only [hstep,if_neg hd] using hnA
      have hq : n/B< B^k := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [pow_succ] using hnlt)
      refine mem_image.mpr ⟨(n/B,n%B),mem_product.mpr ⟨?_,?_⟩,(split_base B n).symm⟩
      · exact mem_filter.mpr ⟨mem_range.mpr hq,ht⟩
      · exact mem_erase.mpr ⟨hd,mem_range.mpr (Nat.mod_lt n hB)⟩
    have hD : D.card=B-1 := by
      have h := card_erase_add_one (mem_range.mpr hr)
      simp only [card_range] at h
      change D.card+1=B at h
      omega
    calc
      ((range (B^(k+1))).filter (fun n => A (k+1) n=true)).card ≤
          ((S.product D).image (fun q => q.1*B+q.2)).card := card_le_card incl
      _ ≤ (S.product D).card := card_image_le
      _ = S.card*D.card := card_product S D
      _ ≤ (B-1)^k*(B-1) := Nat.mul_le_mul ih hD.le
      _ = (B-1)^(k+1) := (pow_succ _ _).symm

lemma avoids_of_not_property (P : ℕ → Prop) (B r : ℕ) (A : ℕ → ℕ → Bool)
    (hzero : ∀ n, A 0 n=true)
    (hstep : ∀ k n, A (k+1) n=if n%B=r then false else A k (n/B)) (hB : 0< B)
    (hforce : ∀ a b j : ℕ, b< B^j → P (a*B^(j+1)+r*B^j+b))
    (n : ℕ) (hn : ¬P n) (k : ℕ) : A k n=true := by
  cases hval : A k n with
  | false =>
    obtain ⟨a,b,j,hj,hb,he⟩ := bad_block_of_false B r A hzero hstep hB k n hval
    exfalso
    apply hn
    rw [he]
    exact hforce a b j hb
  | true => rfl

/-- The finite bound requires only a single block which forces the property. -/
theorem complement_count_pow_le (P : ℕ → Prop) [DecidablePred P]
    (B r : ℕ) (hB : 1< B) (hr : r< B)
    (hforce : ∀ a b j : ℕ, b< B^j → P (a*B^(j+1)+r*B^j+b)) (k : ℕ) :
    ((range (B^k)).filter (fun n => ¬P n)).card ≤ (B-1)^k := by
  let T : (ℕ → Bool) → ℕ → Bool := fun f n => if n%B=r then false else f (n/B)
  let A : ℕ → ℕ → Bool := fun k => T^[k] (fun _ => true)
  have hzero : ∀ n, A 0 n=true := by intro n; rfl
  have hstep : ∀ k n, A (k+1) n=if n%B=r then false else A k (n/B) := by
    intro k n
    dsimp only [A]
    rw [Function.iterate_succ_apply']
  apply le_trans (card_le_card ?_) (avoids_count_le B r A hzero hstep (by omega) hr k)
  intro n hn
  obtain ⟨hnN,hnP⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnN,avoids_of_not_property P B r A hzero hstep (by omega) hforce n hnP k⟩

/-- Upper-bound variant of FranelFrequency.geometric_count_density. -/
theorem geometric_count_density_le (C : ℕ → ℕ) (hmono : Monotone C) (p b : ℕ)
    (hp : 1< p) (hb : b< p) (hcount : ∀ k : ℕ, C (p^k)≤ b^k) :
    Tendsto (fun N : ℕ => (C N : ℝ)/N) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log p) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (p^k)] with N hN
    exact Nat.le_log_of_pow_le hp hN
  have hr : 0≤(b:ℝ)/p := by positivity
  have hpR : 0<(p:ℝ) := by exact_mod_cast (by omega : 0< p)
  have hr1 : (b:ℝ)/p<1 := (div_lt_one hpR).mpr (by exact_mod_cast hb)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hlog
  have hu : Tendsto (fun N : ℕ => (b:ℝ)*((b:ℝ)/p)^(Nat.log p N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(b:ℝ))).mul hlim
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    let k := Nat.log p N
    have hlo : p^k≤ N := Nat.pow_log_le_self p (by omega)
    have hhi : N< p^(k+1) := (Nat.log_lt_iff_lt_pow hp (by omega)).mp (Nat.lt_succ_self k)
    have hnum : C N≤ b^(k+1) := (hmono hhi.le).trans (hcount (k+1))
    calc
      (C N : ℝ)/N ≤ (b:ℝ)^(k+1)/(p:ℝ)^k :=
        div_le_div₀ (by positivity) (by exact_mod_cast hnum) (by positivity) (by exact_mod_cast hlo)
      _ = (b:ℝ)*((b:ℝ)/p)^k := by rw [div_pow,pow_succ]; ring

/-- Conditional p-adic/block density theorem, independent of Franel arithmetic. -/
theorem complement_density_zero (P : ℕ → Prop) [DecidablePred P]
    (B r : ℕ) (hB : 1< B) (hr : r< B)
    (hforce : ∀ a b j : ℕ, b< B^j → P (a*B^(j+1)+r*B^j+b)) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ¬P n)).card : ℝ)/(N:ℝ))
      atTop (𝓝 0) := by
  let C := fun N => ((range N).filter (fun n => ¬P n)).card
  have hm : Monotone C := by
    intro N M hNM
    apply card_le_card
    intro n hn
    obtain ⟨hnN,hnP⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hnN).trans_le hNM),hnP⟩
  exact geometric_count_density_le C hm B (B-1) hB (by omega)
    (complement_count_pow_le P B r hB hr hforce)
/-- Equivalent density-one formulation for the forced property. -/
theorem density_one (P : ℕ → Prop) [DecidablePred P]
    (B r : ℕ) (hB : 1<B) (hr : r<B)
    (hforce : ∀ a b j : ℕ, b<B^j → P (a*B^(j+1)+r*B^j+b)) :
    Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ)/(N:ℝ)) atTop (𝓝 1) := by
  have hc := complement_density_zero P B r hB hr hforce
  have hl : Tendsto (fun N : ℕ => 1-(((range N).filter (fun n => ¬P n)).card : ℝ)/(N:ℝ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hc
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have he : ((range N).filter P).card+((range N).filter (fun n => ¬P n)).card=N := by
    simpa only [card_range] using (card_filter_add_card_filter_not (s:=range N) P)
  have hcast : (((range N).filter P).card : ℝ)+
      (((range N).filter (fun n => ¬P n)).card : ℝ)=(N:ℝ) := by exact_mod_cast he
  have hn : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  field_simp [hn]
  linarith
end FranelPadicCount

namespace FranelPadicFinish
open Finset Filter OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1.FranelLocal
open scoped Topology

/-- For each fixed positive exponent, almost all Franel numbers are divisible
by that power of any prime occurring in the sequence. -/
theorem density_one_of_occurs (p : ℕ) (hp : p.Prime)
    (hocc : ∃ u : ℕ, p ∣ franel u) (e : ℕ) (he : 0 < e) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => p^e ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) := by
  obtain ⟨E,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  obtain ⟨u,hu⟩ := hocc
  have hshift : (p:ℤ) ∣ (franel (u*p^E):ℤ) := by
    exact_mod_cast shifted_occurrence p hp u hu E
  obtain ⟨B,r,hB,hr,hforce⟩ := PadicForcing.forcing_word
    (fun n => (franel n:ℤ)) p E hp (FranelSeparation.separate p hp E) u hshift
  apply FranelPadicCount.density_one (fun n => p^(E+1) ∣ franel n) B r hB hr
  intro a b j hb
  exact_mod_cast hforce a b j hb

/-- In particular the result holds for every prime congruent to 5 or 7 modulo 8. -/
theorem five_or_seven_density (p : ℕ) (hp : p.Prime) (hc : p%8=5 ∨ p%8=7)
    (e : ℕ) (he : 0 < e) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => p^e ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1) :=
  density_one_of_occurs p hp ⟨_,FranelFrequency.central_divisor p hp hc⟩ e he

end FranelPadicFinish

namespace FranelPadicFinish
open Finset Filter OMA.S_oeis_a242169
open scoped Topology

/-- Finite intersections of density-one predicates still have density one. -/
theorem density_and (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ)/N) atTop (𝓝 1))
    (hq : Tendsto (fun N : ℕ => (((range N).filter Q).card : ℝ)/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => P n ∧ Q n)).card : ℝ)/N)
      atTop (𝓝 1) := by
  have hl : Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ)/N +
      (((range N).filter Q).card : ℝ)/N - 1) atTop (𝓝 1) := by
    simpa using (hp.add hq).sub (tendsto_const_nhds (x:=(1:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have he : (range N).filter (fun n => P n ∧ Q n) =
        ((range N).filter P) ∩ ((range N).filter Q) := by ext n; simp [and_assoc,and_left_comm,and_comm]
    have hu : (((range N).filter P) ∪ ((range N).filter Q)).card ≤ N := by
      simpa using card_le_card (union_subset (filter_subset P (range N)) (filter_subset Q (range N)))
    have hc := card_union_add_card_inter ((range N).filter P) ((range N).filter Q)
    rw [← he] at hc
    have hh : ((range N).filter P).card + ((range N).filter Q).card ≤
        N + ((range N).filter (fun n => P n ∧ Q n)).card := by omega
    have hh' : (((range N).filter P).card : ℝ) + ((range N).filter Q).card ≤
        N + ((range N).filter (fun n => P n ∧ Q n)).card := by exact_mod_cast hh
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    apply (le_div_iff₀ hn).mpr
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    apply (div_le_one (by exact_mod_cast hN : (0:ℝ)<N)).mpr
    exact_mod_cast (show ((range N).filter (fun n => P n ∧ Q n)).card ≤ N by simpa using card_le_card (filter_subset (fun n : ℕ => P n ∧ Q n) (range N)))

theorem density_finset (s : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ p, DecidablePred (P p)]
    (h : ∀ p ∈ s, Tendsto (fun N : ℕ => (((range N).filter (P p)).card : ℝ)/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀ p ∈ s, P p n)).card : ℝ)/N) atTop (𝓝 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_implies, implies_true, filter_true_of_mem,card_range]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [show (N:ℝ)≠0 by exact_mod_cast (by omega : N≠0)]
  | @insert p s hp ih =>
    have h1 := h p (mem_insert_self _ _)
    have h2 := ih (fun q hq => h q (mem_insert_of_mem hq))
    simpa only [mem_insert,forall_eq_or_imp] using density_and (P p) (fun n => ∀ q ∈ s, P q n) h1 h2

lemma modulus_iff_prime_powers (m v : ℕ) (hm : 0 < m) :
    m ∣ v ↔ ∀ p ∈ m.primeFactors, p^(m.factorization p) ∣ v := by
  constructor
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact ((hpr.pow_dvd_iff_le_factorization (by omega : m≠0)).mpr le_rfl).trans h
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd v m).mpr
    intro p k hp hpk
    by_cases hk : k=0
    · simp [hk]
    have hd : p ∣ m := (dvd_pow_self p hk).trans hpk
    have hmem := hp.mem_primeFactors hd (by omega : m≠0)
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (by omega : m≠0)).mp hpk)).trans (h p hmem)

/-- Prime support characterizes density-one divisibility for every positive modulus. -/
theorem modulus_density_iff (m : ℕ) (hm : 0 < m) :
    (Tendsto (fun N : ℕ => (((range N).filter (fun n => m ∣ franel n)).card : ℝ)/N)
      atTop (𝓝 1)) ↔
      ∀ p : ℕ, p.Prime → p ∣ m → ∃ n : ℕ, p ∣ franel n := by
  constructor
  · intro h p hp hpm
    by_contra hn
    have hz : ∀ N : ℕ, ((range N).filter (fun n => m ∣ franel n)).card = 0 := by
      intro N
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn'
      exact hn ⟨n,hpm.trans (mem_filter.mp hn').2⟩
    have h0 : Tendsto (fun N : ℕ => (((range N).filter (fun n => m ∣ franel n)).card : ℝ)/N) atTop (𝓝 0) := by
      simpa only [hz,Nat.cast_zero,zero_div] using tendsto_const_nhds (x:=(0:ℝ))
    have := tendsto_nhds_unique h h0
    norm_num at this
  · intro h
    have hd := density_finset m.primeFactors (fun p n => p^(m.factorization p) ∣ franel n) (by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      exact density_one_of_occurs p hpr (h p hpr hpm) (m.factorization p)
        (hpr.factorization_pos_of_dvd (by omega : m≠0) hpm))
    simpa only [← modulus_iff_prime_powers m _ hm] using hd

/-- A single occurrence of a positive modulus already forces density one. -/
theorem density_one_of_modulus_occurs (m : ℕ) (hm : 0 < m)
    (hocc : ∃ n, m ∣ franel n) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => m ∣ franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  apply (modulus_density_iff m hm).mpr
  intro p hp hpm
  obtain ⟨n,hn⟩ := hocc
  exact ⟨n,hpm.trans hn⟩

/-- Finite products preserve density-one Franel divisibility. -/
theorem product_density_one (s : Finset ℕ) (M : ℕ → ℕ)
    (hpos : ∀ i ∈ s, 0 < M i)
    (hd : ∀ i ∈ s, Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => M i ∣ franel n)).card : ℝ)/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => (∏ i ∈ s, M i) ∣ franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  apply (modulus_density_iff _ (Finset.prod_pos hpos)).mpr
  intro p hp hpm
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff M).mp hpm
  exact (modulus_density_iff (M i) (hpos i hi)).mp (hd i hi) p hp hpi

/-- Least common multiples preserve density-one divisibility. -/
theorem lcm_density_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hda : Tendsto (fun N : ℕ => (((range N).filter (fun n => a ∣ franel n)).card : ℝ)/N) atTop (𝓝 1))
    (hdb : Tendsto (fun N : ℕ => (((range N).filter (fun n => b ∣ franel n)).card : ℝ)/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => Nat.lcm a b ∣ franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  apply (modulus_density_iff _ (Nat.lcm_pos ha hb)).mpr
  intro p hp hpm
  rcases hp.dvd_lcm.mp hpm with h | h
  · exact (modulus_density_iff a ha).mp hda p hp h
  · exact (modulus_density_iff b hb).mp hdb p hp h

/-- All positive2,5,7-smooth moduli divide a density-one set of Franel numbers. -/
theorem smooth_257_density_one (m : ℕ) (hm : 0 < m)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ m → p=2 ∨ p=5 ∨ p=7) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => m ∣ franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  apply (modulus_density_iff m hm).mpr
  intro p hp hpm
  rcases hsmooth p hp hpm with rfl | rfl | rfl
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩

theorem powers_257_density_one (a b c : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun n => 2^a*5^b*7^c ∣ franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  apply smooth_257_density_one _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))

end FranelPadicFinish
end FranelPrimePowers

/-!
## Primitive divisors along unbounded subsequences

Each of the residue classes 5 and 7 modulo 8 contributes primitive divisors at
infinitely many different indices. If S is the set of such indices for either
class, then the sum over n in S of 1 / log(2n+1) diverges. For each fixed
k and B, almost every Franel number has at least k distinct prime divisors
greater than B in that class.

The first occurrence of a prime that divides a Franel number is primitive.
Jarvis and Verrill guarantee occurrence for the two classes through their
middle-index criterion. Dirichlet's theorem and Mathlib's L-series estimates
control primes in each progression. For a fixed first index n, the product of
the primes first appearing there divides Fr(n), bounding the total reciprocal
weight that the index can receive. @follperson with OpenAI Codex supplied
the following formalization and the index-sum bound. The assertion at every
positive index remains open.
-/


/-! Primitive Franel divisors on infinite subsequences, not at every index.
Sun posed the original question; @azmiozgen formalized it, @julianibarz supplied
the parent reduction. The imported reflection/Lucas framework credits
Jarvis–Verrill; Delaygue's work supplies the broader divisibility context.
The first-occurrence and frequency arguments here are additional consequences. -/
namespace FranelPrimitiveFrequency
open Finset Filter OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1.FranelLocal
open scoped Topology

lemma franel_pos (n : ℕ) : 0<franel n := by
  unfold franel
  apply Finset.sum_pos'
  · intro i hi; exact Nat.zero_le _
  · exact ⟨0,mem_range.mpr (by omega),by simp⟩

/-- Any infinite occurring prime family gives primitive divisors at arbitrarily late indices. -/
theorem primitive_unbounded (P : ℕ → Prop)
    (hinf : {p : ℕ | p.Prime ∧ P p}.Infinite)
    (hocc : ∀ p, p.Prime → P p → ∃ n, p∣franel n) (N B : ℕ) :
    ∃ n p : ℕ, N<n ∧ 1<n ∧ B<p ∧ p.Prime ∧ P p ∧ p∣franel n ∧
      (∀ m<n, ¬p∣franel m) ∧ 2*n<p := by
  classical
  let Q := ∏ i ∈ range (N+2), franel i
  have hQ : 0<Q := Finset.prod_pos (fun i hi => franel_pos i)
  obtain ⟨p,hp,hbig⟩ := Set.infinite_iff_exists_gt.mp hinf (max Q B)
  have ex := hocc p hp.1 hp.2
  let n := Nat.find ex
  have hd : p∣franel n := Nat.find_spec ex
  have hprim : ∀ m<n, ¬p∣franel m := fun m hm => Nat.find_min ex hm
  have hn : N+1<n := by
    by_contra h
    have hmem : n∈range (N+2) := mem_range.mpr (by omega)
    have hdiv : p∣Q := hd.trans (Finset.dvd_prod_of_mem (f:=franel) hmem)
    have hle := Nat.le_of_dvd hQ hdiv
    omega
  exact ⟨n,p,by omega,by omega,by omega,hp.1,hp.2,hd,hprim,
    primitive_prime_gt_twice (by omega) hp.1 hd hprim⟩

/-- Every compatible Dirichlet progression contains primitive Franel divisors arbitrarily late. -/
theorem primitive_in_progression (q a : ℕ) (hq : q≠0) (hcop : a.Coprime q)
    (h8 : 8∣q) (hgood : a%8=5 ∨ a%8=7) (N B : ℕ) :
    ∃ n p : ℕ, N<n ∧ 1<n ∧ B<p ∧ p.Prime ∧ p ≡ a [MOD q] ∧ p∣franel n ∧
      (∀ m<n, ¬p∣franel m) ∧ 2*n<p := by
  apply primitive_unbounded (fun p => p ≡ a [MOD q])
    (Nat.infinite_setOfPred_prime_and_modEq hq hcop) ?_ N B
  intro p hp hm
  have hmod : p%8=a%8 := hm.of_dvd h8
  exact ⟨_,FranelFrequency.central_divisor p hp (by omega)⟩

/-- In each of the classes5 and7 modulo8, primitive divisors occur at unbounded indices. -/
theorem primitive_in_class (c : ℕ) (hc : c=5 ∨ c=7) (N B : ℕ) :
    ∃ n p : ℕ, N<n ∧ 1<n ∧ B<p ∧ p.Prime ∧ p%8=c ∧ p∣franel n ∧
      (∀ m<n, ¬p∣franel m) ∧ 2*n<p := by
  have hcop : c.Coprime 8 := by rcases hc with rfl | rfl <;> decide
  have hg : c%8=5 ∨ c%8=7 := by omega
  obtain ⟨n,p,hn,hn1,hB,hp,hm,hd,hprim,hlarge⟩ :=
    primitive_in_progression 8 c (by decide) hcop (dvd_refl 8) hg N B
  exact ⟨n,p,hn,hn1,hB,hp,by simpa only [Nat.ModEq,show c%8=c by omega] using hm,hd,hprim,hlarge⟩

/-- Infinitely many actual indices have a primitive prime divisor in each class. -/
theorem infinite_primitive_indices (c : ℕ) (hc : c=5 ∨ c=7) :
    {n : ℕ | 1<n ∧ ∃ p : ℕ, p.Prime ∧ p%8=c ∧ p∣franel n ∧
      (∀ m<n, ¬p∣franel m) ∧ 2*n<p}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n,p,hn,hn1,hB,hp,hm,hd,hprim,hlarge⟩ := primitive_in_class c hc N 0
  exact ⟨n,⟨hn1,p,hp,hm,hd,hprim,hlarge⟩,hn⟩
end FranelPrimitiveFrequency

namespace FranelPrimitiveFrequency
open Finset Filter OMA.S_oeis_a242169
open scoped Topology

lemma density_one_mono (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ n, P n → Q n)
    (hP : Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ)/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (((range N).filter Q).card : ℝ)/N) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds
  · apply Eventually.of_forall
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (show (range N).filter P ⊆ (range N).filter Q by
      intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn,hPQ n hp⟩)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    apply (div_le_one (by exact_mod_cast hN : (0:ℝ)<N)).mpr
    exact_mod_cast (show ((range N).filter Q).card≤N by simpa using card_le_card (filter_subset Q (range N)))

lemma infinite_large_class_primes (c : ℕ) (hc : c=5 ∨ c=7) (B : ℕ) :
    {p : ℕ | p.Prime ∧ p%8=c ∧ B<p}.Infinite := by
  have hcop : c.Coprime 8 := by rcases hc with rfl | rfl <;> decide
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,hbig,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N B) (by decide : 8≠0) hcop
  have hmod : p%8=c := by simpa only [Nat.ModEq,show c%8=c by omega] using hm
  exact ⟨p,⟨hp,hmod,by omega⟩,by omega⟩

/-- Almost every Franel number has arbitrarily many large prime factors in either specified class. -/
theorem many_class_prime_factors (c : ℕ) (hc : c=5 ∨ c=7) (k B : ℕ) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n =>
      k≤((franel n).primeFactors.filter (fun p => B<p ∧ p%8=c)).card)).card : ℝ)/N)
      atTop (𝓝 1) := by
  classical
  obtain ⟨S,hS,hcard⟩ := (infinite_large_class_primes c hc B).exists_subset_card_eq k
  let m := ∏ p ∈ S,p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hS hp).1.pos)
  have hd : Tendsto (fun N : ℕ => (((range N).filter (fun n => m∣franel n)).card : ℝ)/N)
      atTop (𝓝 1) := by
    apply (FranelPrimePowers.FranelPadicFinish.modulus_density_iff m hm).mpr
    intro p hp hpm
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpm
    have heq : p=q := (Nat.prime_dvd_prime_iff_eq hp (hS hq).1).mp hpq
    have hmod : p%8=c := by simpa only [heq] using (hS hq).2.1
    exact ⟨_,FranelFrequency.central_divisor p hp (by omega)⟩
  apply density_one_mono (fun n => m∣franel n) _ ?_ hd
  intro n hn
  rw [←hcard]
  apply card_le_card
  intro p hp
  have hgood := hS hp
  have hdiv : p∣m := Finset.dvd_prod_of_mem (f:=fun p : ℕ => p) hp
  exact mem_filter.mpr ⟨hgood.1.mem_primeFactors (hdiv.trans hn) (Nat.ne_of_gt (franel_pos n)),
    hgood.2.2,hgood.2.1⟩

/-- Forgetting the class yields the requested large distinct-factor frequency. -/
theorem many_large_prime_factors (k B : ℕ) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n =>
      k≤((franel n).primeFactors.filter (fun p => B<p)).card)).card : ℝ)/N)
      atTop (𝓝 1) := by
  apply density_one_mono (fun n => k≤((franel n).primeFactors.filter
      (fun p => B<p ∧ p%8=5)).card) _ ?_ (many_class_prime_factors 5 (Or.inl rfl) k B)
  intro n hn
  apply hn.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp,hB,hmod⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hB⟩

/-- Any fixed finite initial product of Franel numbers divides almost every later value. -/
theorem previous_product_density (K : ℕ) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n =>
      (∏ i ∈ range K,franel i)∣franel n)).card : ℝ)/N) atTop (𝓝 1) := by
  have hm : 0 < ∏ i ∈ range K,franel i := Finset.prod_pos (fun i hi => franel_pos i)
  apply (FranelPrimePowers.FranelPadicFinish.modulus_density_iff _ hm).mpr
  intro p hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff franel).mp hd
  exact ⟨i,hpi⟩
end FranelPrimitiveFrequency

/-! Unweighted reciprocal divergence for primes in every invertible residue class.
This is the classical strengthened Dirichlet theorem, proved from Mathlib's
L-series residue-class lower bound and Tannery dominated convergence.
Mathlib's Dirichlet L-series development is by Michael Stoll; its Tannery
formalization is by David Loeffler. This classical unweighted corollary is
formalized here by @follperson with OpenAI Codex. -/
namespace PrimesHarmonic
open Filter ArithmeticFunction
open ArithmeticFunction.vonMangoldt
open scoped Topology

lemma normalized_log_bound {x s : ℝ} (hx : 0< x) :
    (s-1)*Real.log x / x^s ≤ 1/x := by
  have h : (s-1)*Real.log x ≤ x^(s-1) := by
    rw [Real.rpow_def_of_pos hx]
    have he := Real.add_one_le_exp (Real.log x*(s-1))
    nlinarith
  rw [show s=(s-1)+1 by ring, Real.rpow_add hx, Real.rpow_one]
  apply (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx _) hx) hx).mpr
  nlinarith

/-- The reciprocal sum over primes in an invertible arithmetic progression diverges. -/
theorem not_summable_residue {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q)=a then (1:ℝ)/n else 0) := by
  classical
  intro hsum
  let b (n : ℕ) : ℝ :=
    (if n.Prime ∧ (n:ZMod q)=a then (1:ℝ)/n else 0) +
      (if n.Prime then 0 else residueClass a n)/n
  have hb : Summable b := hsum.add (summable_residueClass_non_primes_div a)
  let f (s : ℝ) (n : ℕ) : ℝ := (s-1)*residueClass a n/(n:ℝ)^s
  have hsub : Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_id.sub_const (1:ℝ) :
      Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 (1-1)))
  have hlimit (n : ℕ) : Tendsto (fun s => f s n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    by_cases hn : n=0
    · subst n
      simpa only [f,residueClass_apply_zero,mul_zero,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 1) (𝓝 0))
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    have hp := (Real.continuousAt_const_rpow (a:=(n:ℝ)) (b:=(1:ℝ)) hnR).tendsto
    have ht : Tendsto (fun s : ℝ => (s-1)*residueClass a n/(n:ℝ)^s) (𝓝 1) (𝓝 0) := by
      convert (hsub.mul_const (residueClass a n)).div hp (by simpa using hnR) using 1 <;> first | rfl | norm_num
    exact ht.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ n, ‖f s n‖ ≤ b n := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2)] with s hs n
    have ht : 0≤ s-1 := by linarith [hs.1]
    have hres := residueClass_nonneg a n
    have hf : 0≤ f s n := by dsimp [f]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hf]
    by_cases hn : n=0
    · subst n; simp [f,b]
    have hnR : 0<(n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    by_cases hp : n.Prime
    · by_cases hr : (n:ZMod q)=a
      · simpa [f,b,residueClass,hp,hr,vonMangoldt_apply_prime hp] using
          (normalized_log_bound (s:=s) hnR)
      · simp [f,b,residueClass,hp,hr]
    · have hpow : (n:ℝ)≤(n:ℝ)^s := by
        calc (n:ℝ)=(n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
             _ ≤ (n:ℝ)^s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) hs.1.le
      have hnum : (s-1)*residueClass a n≤ residueClass a n :=
        mul_le_of_le_one_left hres (by linarith [hs.2])
      have he : f s n≤ residueClass a n/n := by
        calc f s n≤ residueClass a n/(n:ℝ)^s :=
               div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by positivity) _)
             _≤ residueClass a n/n := div_le_div_of_nonneg_left hres hnR hpow
      simpa only [b,if_neg hp,if_neg (not_and_of_not_left _ hp),zero_add] using he
  have hz : Tendsto (fun s : ℝ => ∑' n, f s n) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hb hlimit hbound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hlim : Tendsto (fun s : ℝ => (∑' n, f s n)+C*(s-1)) (𝓝[>] 1) (𝓝 0) := by
    simpa using hz.add ((hsub.mono_left nhdsWithin_le_nhds).const_mul C)
  have hle : (q.totient:ℝ)⁻¹≤0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2)] with s hs
    have h := hC hs
    have hmul := (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp h)
    have he : (∑' n, f s n)=(s-1)*∑' n, residueClass a n/(n:ℝ)^s := by
      simp only [f,mul_div_assoc,tsum_mul_left]
    rw [he]
    nlinarith only [hmul]
  have hq : 0<(q.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  exact (not_le_of_gt hq) hle
end PrimesHarmonic

namespace PrimitiveHarmonic
open Finset

/-- A product-size bound controls the reciprocal mass in one primitive-index fibre. -/
theorem fibre_bound (T : Finset ℕ) (m F : ℕ) (hm : 1 ≤ m) (hF:0  <  F)
    (hprime:∀p∈T,p.Prime) (hdiv:∀p∈T,p ∣ F) (hlow:∀p∈T,2*m  <  p)
    (hupper:F ≤ 8^m) :
    (∑ p∈T, (1:ℝ)/p)  ≤  Real.log 8 / Real.log (2*m+1) := by
  have hsub : T ⊆ F.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp,hdiv p hp,by omega⟩
  have hd : (∏p∈T,p) ∣ F :=
    (Finset.prod_dvd_prod_of_subset T F.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd F)
  have hpw : (2*m+1)^T.card ≤ 8^m := by
    calc (2*m+1)^T.card = ∏ _p∈T, (2*m+1) := by simp
         _  ≤  ∏ p∈T,p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := hlow p hp; omega)
         _  ≤  F := Nat.le_of_dvd hF hd
         _  ≤  8^m := hupper
  have hlog : (T.card:ℝ)*Real.log (2*m+1)  ≤  (m:ℝ)*Real.log 8 := by
    have hreal : ((2*m+1:ℕ):ℝ)^T.card ≤ (8:ℝ)^m := by exact_mod_cast hpw
    have h := Real.log_le_log (by positivity : (0:ℝ) < ((2*m+1:ℕ):ℝ)^T.card) hreal
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have hbase : (0:ℝ) < 2*m+1 := by positivity
  have hden : 0 < Real.log (2*m+1) := Real.log_pos (by exact_mod_cast (show 1 < 2*m+1 by omega))
  calc (∑p∈T,(1:ℝ)/p)  ≤  ∑_p∈T,(1:ℝ)/(2*m+1) := by
         apply Finset.sum_le_sum
         intro p hp
         exact one_div_le_one_div_of_le hbase (by exact_mod_cast (show 2*m+1 ≤ p by have:=hlow p hp;omega))
       _ = (T.card:ℝ)/(2*m+1) := by simp [div_eq_mul_inv]
       _  ≤  Real.log 8/Real.log (2*m+1) := by
         apply (div_le_div_iff₀ hbase hden).mpr
         have hh : (m:ℝ) ≤ 2*m+1 := by nlinarith [show (0:ℝ) ≤ m from Nat.cast_nonneg m]
         have hl8 : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
         nlinarith
end PrimitiveHarmonic

namespace PrimitiveHarmonic
open Finset
open scoped Classical

/-- Divergent reciprocal mass cannot be compressed into a summable image when
its mass in each fibre is bounded by a constant times the image weight. -/
theorem not_summable_image (P : ℕ→Prop) [DecidablePred P] (σ : ℕ→ℕ) (w : ℕ→ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw:∀n,0 ≤ w n)
    (hdiv : ¬ Summable (fun p : ℕ => if P p then (1:ℝ)/p else 0))
    (hfibre : ∀ (T : Finset ℕ) (m : ℕ),
      (∀p∈T,P p ∧ σ p=m) → (∑p∈T,(1:ℝ)/p) ≤ C*w m) :
    ¬ Summable (fun n : ℕ => if ∃p,P p ∧ σ p=n then w n else 0) := by
  classical
  intro hs
  let g (n:ℕ) : ℝ := if ∃p,P p ∧ σ p=n then w n else 0
  have hnon : ∀n,0 ≤ g n := by intro n;dsimp[g];split_ifs  <;> simp_all
  apply hdiv
  apply summable_of_sum_le (c:=C*∑'n,g n)
    (show 0 ≤ (fun p : ℕ => if P p then (1:ℝ)/p else 0) from by
      intro p; dsimp; split_ifs  <;> positivity)
  intro T
  let Q := T.filter P
  have hmaps : ∀p∈Q,σ p∈Q.image σ := fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  calc (∑p∈T,if P p then (1:ℝ)/p else 0) = ∑p∈Q,(1:ℝ)/p := (sum_filter ..).symm
       _ = ∑m∈Q.image σ,∑p∈Q.filter (fun p=>σ p=m),(1:ℝ)/p :=
         (sum_fiberwise_of_maps_to hmaps (fun p=>(1:ℝ)/p)).symm
       _  ≤  ∑m∈Q.image σ,C*w m := by
         apply sum_le_sum
         intro m hm
         apply hfibre
         intro p hp
         exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
       _ = C*∑m∈Q.image σ,g m := by
         rw [mul_sum]
         apply sum_congr rfl
         intro m hm
         obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
         have hh : ∃q,P q ∧ σ q=σ p := ⟨p,(mem_filter.mp hp).2,rfl⟩
         simp only [g,if_pos hh]
       _  ≤  C*∑'n,g n := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _=>hnon n)) hC

end PrimitiveHarmonic

namespace FranelPrimitiveHarmonic
open OMA.S_oeis_a242169
open OMA.R_oeis_a242169_R1_H2_R1
open Finset
open scoped Classical

theorem not_summable_primitive_indices (r:ℕ) (hr:r=5∨r=7) :
    ¬ Summable (fun n:ℕ => if ∃p:ℕ,p.Prime ∧ p%8=r ∧ p ∣ franel n ∧
      (∀k < n,¬p ∣ franel k) then (1:ℝ)/Real.log (2*n+1) else 0) := by
  classical
  let first (p : ℕ) : ℕ :=
    if h : ∃n,p ∣ franel n then Nat.find h else 0
  have first_spec {p:ℕ} (h:∃n,p  ∣  franel n) :
      p  ∣  franel (first p) ∧ ∀k < first p,¬p  ∣  franel k := by
    simp only [first,dif_pos h]
    exact ⟨Nat.find_spec h,fun k hk=>Nat.find_min h hk⟩

  have first_properties {p r:ℕ} (hp:p.Prime) (hr:r=5∨r=7) (hres:p%8=r) :
      1 < first p ∧ 2*first p < p ∧ p  ∣  franel (first p) := by
    have hc:p%8=5∨p%8=7 := by omega
    have hocc : ∃n,p  ∣  franel n := ⟨(p-1)/2,FranelFrequency.central_divisor p hp hc⟩
    obtain ⟨hd,hmin⟩ := first_spec hocc
    have hm:1 < first p := by
      by_contra hh
      have he:first p=0∨first p=1 := by omega
      rcases he with he|he
      · rw [he] at hd
        have hf:franel 0=1 := by norm_num [franel,Finset.sum_range_succ]
        rw [hf] at hd
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      · rw [he] at hd
        have hf:franel 1=2 := by norm_num [franel,Finset.sum_range_succ]
        rw [hf] at hd
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
    exact ⟨hm,FranelLocal.primitive_prime_gt_twice hm hp hd hmin,hd⟩

  have not_summable_first (r:ℕ) (hr:r=5∨r=7) :
      ¬ Summable (fun n:ℕ => if ∃p:ℕ,p.Prime ∧ p%8=r ∧ first p=n
        then (1:ℝ)/Real.log (2*n+1) else 0) := by
    classical
    have hclass : ¬ Summable (fun p:ℕ => if p.Prime ∧ p%8=r then (1:ℝ)/p else 0) := by
      have hunit:IsUnit (r:ZMod 8) := by rcases hr with rfl|rfl  <;> decide
      have h := PrimesHarmonic.not_summable_residue (q:=8) (r:ZMod 8) hunit
      have he (p:ℕ) : (p:ZMod 8)=(r:ZMod 8) ↔ p%8=r := by
        have hlt:r < 8 := by omega
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt hlt] using ZMod.natCast_eq_natCast_iff p r 8
      simpa only [he] using h
    have hw (n:ℕ) : 0 ≤ (1:ℝ)/Real.log (2*n+1) :=
      div_nonneg (by norm_num) (Real.log_nonneg (by
        nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]))
    have hC : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
    have h := PrimitiveHarmonic.not_summable_image
      (fun p=>p.Prime ∧ p%8=r) first (fun n=>(1:ℝ)/Real.log (2*n+1)) (Real.log 8)
      hC hw hclass
    have hbound : ∀ (T : Finset ℕ) (m : ℕ),
        (∀p∈T,(p.Prime ∧ p%8=r) ∧ first p=m) →
        (∑p∈T,(1:ℝ)/p) ≤ Real.log 8*((1:ℝ)/Real.log (2*m+1)) := by
      intro T m hT
      by_cases hem:T=∅
      · subst T
        simp only [sum_empty]
        exact mul_nonneg hC (hw m)
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hpm := hT p hp
      have hm := (first_properties hpm.1.1 hr hpm.1.2).1
      rw [hpm.2] at hm
      have hbound : franel m ≤ 8^m := by
        have hh:=FranelSize.upper_bound m
        nlinarith [Nat.zero_le (m*franel m)]
      have hh := PrimitiveHarmonic.fibre_bound T m (franel m) (by omega)
        (FranelPrimitiveFrequency.franel_pos m) (fun p hp=>(hT p hp).1.1)
        (fun p hp=>by
          have H:=first_properties (hT p hp).1.1 hr (hT p hp).1.2
          simpa only [(hT p hp).2] using H.2.2)
        (fun p hp=>by
          have H:=first_properties (hT p hp).1.1 hr (hT p hp).1.2
          simpa only [(hT p hp).2] using H.2.1) hbound
      simpa only [div_eq_mul_inv,one_mul] using hh
    intro hsum
    apply h hbound
    simpa only [and_assoc] using hsum
  have he (n:ℕ) : (∃p:ℕ,p.Prime ∧ p%8=r ∧ first p=n) ↔
      (∃p:ℕ,p.Prime ∧ p%8=r ∧ p ∣ franel n ∧ ∀k < n,¬p ∣ franel k) := by
    constructor
    · rintro ⟨p,hp,hres,rfl⟩
      have hocc : ∃n,p ∣ franel n :=
        ⟨(p-1)/2,FranelFrequency.central_divisor p hp (by omega)⟩
      obtain ⟨hd,hmin⟩ := first_spec hocc
      exact ⟨p,hp,hres,hd,hmin⟩
    · rintro ⟨p,hp,hres,hd,hmin⟩
      obtain ⟨hfirst,hfirstmin⟩ := first_spec (show ∃n,p ∣ franel n from ⟨n,hd⟩)
      have hn : first p=n := by
        apply le_antisymm
        · by_contra h
          exact hfirstmin n (by omega) hd
        · by_contra h
          exact hmin (first p) (by omega) hfirst
      exact ⟨p,hp,hres,hn⟩
  intro hs
  apply not_summable_first r hr
  simpa only [he] using hs

end FranelPrimitiveHarmonic
