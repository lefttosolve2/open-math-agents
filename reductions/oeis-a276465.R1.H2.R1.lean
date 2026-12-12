import OMAReductions.R_oeis_a276465_R1

/-!
# A276465. A leading digit sieve for all positive integers

Credit: @MacChan1203

Let b be the leading digit of n. Clearing decimal denominators and
reading the units column gives 10 ∣ ∑ (n/i), over divisors i ≤ b.
It suffices to test this at gcd(n,25200). The proof uses both coprime
cofactors, so no division by a nonunit modulo 10 is needed.

For instance a leading 1 forces divisibility by 10 and a leading 6
forces divisibility by 25. If n is coprime to 10, its leading digit
must be 9 and 63 must divide n. No bound on the number of primes,
their exponents, or the number of digits is assumed.

The four residual problems below concern multiples of 25, numbers
with exactly one factor of 5, even numbers prime to 5, and numbers
coprime to 10. The witness 16450 is checked here.
-/

namespace OMA.R_oeis_a276465_R1_H2_R1

open OMA.S_oeis_a276465

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a276465.R2.lean (via LTS Wiki)
-- The next three lemmas are from OMA.DecimalDivisors in that reduction.
lemma width_mono {d n : ℕ} (h : d ≤ n) : (Nat.digits 10 d).length ≤ (Nat.digits 10 n).length :=
  Nat.le_length_digits_le 10 d n h

lemma total_eq (n : ℕ) : ((∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) : ℚ) = S n * 10^(Nat.digits 10 n).length := by
  unfold S
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := width_mono (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
  have hpow : (10:ℚ)^(Nat.digits 10 n).length = 10^((Nat.digits 10 n).length-(Nat.digits 10 d).length)*10^(Nat.digits 10 d).length := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  simp only [frac]
  change _ = (d:ℚ)/10^(Nat.digits 10 d).length * 10^(Nat.digits 10 n).length
  rw [hpow]
  field_simp

lemma integral_iff (n : ℕ) : (∃ z : ℤ, S n = z) ↔ 10^(Nat.digits 10 n).length ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) := by
  have he := total_eq n
  constructor
  · rintro ⟨z,hz⟩
    have hnon : 0 ≤ z := by
      have hS : 0 ≤ S n := by unfold S; apply Finset.sum_nonneg; intro d hd; unfold frac; positivity
      rw [hz] at hS
      exact_mod_cast hS
    refine ⟨z.toNat,?_⟩
    rw [hz,mul_comm] at he
    have hz' : (z:ℚ) = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hnon).symm
    rw [hz'] at he
    exact_mod_cast he
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz] at he
    push_cast at he
    change S n = (z:ℚ)
    apply (mul_right_cancel₀ (show (10:ℚ)^(Nat.digits 10 n).length ≠ 0 by positivity))
    simpa only [mul_comm] using he.symm

/-- Add congruences over a finite set, keeping the modulus fixed. -/
private lemma sum_mod {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 10]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD 10] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- After clearing denominators only divisors of full decimal length
    affect the units column. Their complementary divisors are precisely
    the divisors at most the leading digit. -/
private lemma column (n : ℕ) (hn : 0 < n) (hi : ∃ z : ℤ, S n = z) :
    10 ∣ ∑ i ∈ Finset.range (n / 10 ^ Nat.log 10 n + 1),
      (if i ∣ n then n / i else 0) := by
  let L := (Nat.digits 10 n).length
  let D := 10 ^ Nat.log 10 n
  let b := n / D
  have hD : 0 < D := by unfold D; positivity
  have hL : L = Nat.log 10 n + 1 := Nat.length_digits 10 n (by decide) hn.ne'
  let w := fun d : ℕ => d * 10 ^ (L - (Nat.digits 10 d).length)
  have hw : 10 ∣ ∑ d ∈ n.divisors, w d := by
    have ht : 10 ∣ 10 ^ L := by rw [hL, pow_succ]; exact dvd_mul_left _ _
    exact ht.trans ((integral_iff n).mp hi)
  rw [← Nat.sum_div_divisors n w] at hw
  have he : (∑ i ∈ n.divisors, w (n / i)) ≡
      (∑ i ∈ n.divisors, if i ≤ b then n / i else 0) [MOD 10] := by
    apply sum_mod
    intro i hi'
    have idv := Nat.dvd_of_mem_divisors hi'
    have ip := Nat.pos_of_mem_divisors hi'
    have dp : 0 < n / i := Nat.div_pos (Nat.divisor_le hi') ip
    have eq : i ≤ b ↔ D ≤ n / i := by
      unfold b
      rw [Nat.le_div_iff_mul_le hD, Nat.le_div_iff_mul_le ip, mul_comm i]
    have len := Nat.length_digits 10 (n / i) (by decide) dp.ne'
    by_cases h : i ≤ b
    · have lower : Nat.log 10 n ≤ Nat.log 10 (n / i) :=
        Nat.le_log_of_pow_le (by decide) (eq.mp h)
      have upper : (Nat.digits 10 (n / i)).length ≤ L :=
        width_mono (Nat.div_le_self _ _)
      rw [if_pos h]
      simp only [w, show L - (Nat.digits 10 (n / i)).length = 0 by omega,
        pow_zero, mul_one]
      exact Nat.ModEq.refl _
    · rw [if_neg h, Nat.modEq_zero_iff_dvd]
      have lt : n / i < 10 ^ Nat.log 10 n := lt_of_not_ge (mt eq.mpr h)
      have hlog := Nat.log_lt_of_lt_pow dp.ne' lt
      have hdiff : 0 < L - (Nat.digits 10 (n / i)).length := by omega
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hdiff.ne') _
  have hs := (he.dvd_iff (dvd_refl 10)).mp hw
  rw [← Finset.sum_filter] at hs ⊢
  have hf : n.divisors.filter (fun i => i ≤ b) =
      (Finset.range (b + 1)).filter (fun i => i ∣ n) := by
    ext i
    simp [Nat.mem_divisors, hn.ne', and_comm]
  rw [hf] at hs
  exact hs

/-- The last-column test depends only on the gcd with 10 lcm(1,...,9).
    Multiply the reduced sum by each of two coprime cofactors. The first
    product is the column of n and each term of the second is a multiple
    of 10. Taking their gcd avoids an unjustified cancellation modulo 10. -/
private lemma compress (n b : ℕ) (hb : b < 10)
    (h : 10 ∣ ∑ i ∈ Finset.range (b+1), if i ∣ n then n / i else 0) :
    10 ∣ ∑ i ∈ Finset.range (b+1),
      if i ∣ n.gcd 25200 then n.gcd 25200 / i else 0 := by
  let g := n.gcd 25200
  let T := ∑ i ∈ Finset.range (b+1), if i ∣ g then g / i else 0
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by decide)
  have gn : g ∣ n := Nat.gcd_dvd_left _ _
  have gm : g ∣ 25200 := Nat.gcd_dvd_right _ _
  have fac : ∀ i ∈ Finset.range (b+1), i ≠ 0 → i * 10 ∣ 25200 := by
    intro i hi hi0
    rw [Finset.mem_range] at hi
    exact (show ∀ j : ℕ, j < 10 → j ≠ 0 → j * 10 ∣ 25200 by decide) i (by omega) hi0
  have hn : 10 ∣ (n / g) * T := by
    unfold T
    rw [Finset.mul_sum]
    refine h.trans (dvd_of_eq (Finset.sum_congr rfl ?_))
    intro i hi
    by_cases hi0 : i = 0
    · simp [hi0]
    by_cases hv : i ∣ n
    · have hg : i ∣ g := Nat.dvd_gcd hv ((dvd_mul_right i 10).trans (fac i hi hi0))
      rw [if_pos hv, if_pos hg, ← Nat.mul_div_assoc _ hg, Nat.div_mul_cancel gn]
    · rw [if_neg hv, if_neg (fun h' => hv (h'.trans gn)), mul_zero]
  have hm : 10 ∣ (25200 / g) * T := by
    unfold T
    rw [Finset.mul_sum]
    apply Finset.dvd_sum
    intro i hi
    split
    next hg =>
      have hi0 : i ≠ 0 := (Nat.pos_of_dvd_of_pos hg gp).ne'
      rw [← Nat.mul_div_assoc _ hg, Nat.div_mul_cancel gm]
      exact (Nat.dvd_div_iff_mul_dvd (hg.trans gm)).mpr (fac i hi hi0)
    next => simp
  have hg := Nat.dvd_gcd hn hm
  have hcop : (n / g).gcd (25200 / g) = 1 := Nat.coprime_div_gcd_div_gcd gp
  rw [Nat.gcd_mul_right, hcop, one_mul] at hg
  exact hg

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 65536 in
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 4096 in
private theorem chart :
    ∀ a : ℕ, a < 127 → ∀ c : ℕ, c < 200 →
    let r := a * 200 + c
    r ∣ 25200 → ∀ b : ℕ, b < 10 → 1 ≤ b →
      10 ∣ ∑ i ∈ Finset.range (b + 1), (if i ∣ r then r / i else 0) →
        (5 ∣ r ∧ ((b = 1 ∧ 10 ∣ r) ∨ (b = 2 ∧ 20 ∣ r) ∨
          (b = 3 ∧ (15 ∣ r ∨ 20 ∣ r)) ∨ (b = 4 ∧ (15 ∣ r ∨ 40 ∣ r)) ∨
          (5 ≤ b ∧ 25 ∣ r))) ∨
        (¬ 5 ∣ r ∧ ((4 ≤ b ∧ b ≤ 5 ∧ 24 ∣ r) ∨ (8 ≤ b ∧ 16 ∣ r) ∨
          (7 ≤ b ∧ 42 ∣ r ∧ ¬ 4 ∣ r) ∨ (b = 9 ∧ 63 ∣ r ∧ ¬ 2 ∣ r))) := by
  decide +kernel

/-- Multiples of 25 are the only family containing the proposed solution. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → 25 ∣ n →
    let b := n / 10 ^ Nat.log 10 n
    ((b = 1 ∧ 10 ∣ n) ∨ (b = 2 ∧ 20 ∣ n) ∨ (b = 3 ∧ (15 ∣ n ∨ 20 ∣ n)) ∨
      (b = 4 ∧ (15 ∣ n ∨ 40 ∣ n)) ∨ 5 ≤ b) →
    (∃ z : ℤ, S n = z) → n = 16450

/-- Exactly one factor of 5. Only four leading digits can occur. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 5 ∣ n → ¬ 25 ∣ n →
    let b := n / 10 ^ Nat.log 10 n
    ((b = 1 ∧ 10 ∣ n) ∨ (b = 2 ∧ 20 ∣ n) ∨ (b = 3 ∧ (15 ∣ n ∨ 20 ∣ n)) ∨
      (b = 4 ∧ (15 ∣ n ∨ 40 ∣ n))) →
    ¬ ∃ z : ℤ, S n = z

/-- Even integers without a factor of 5. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → ¬ 5 ∣ n →
    let b := n / 10 ^ Nat.log 10 n
    ((4 ≤ b ∧ b ≤ 5 ∧ 24 ∣ n) ∨ (8 ≤ b ∧ 16 ∣ n) ∨
      (7 ≤ b ∧ 42 ∣ n ∧ ¬ 4 ∣ n)) →
    ¬ ∃ z : ℤ, S n = z

/-- Coprime to 10. This leaves only multiples of 63 beginning with 9. -/
def H4 : Prop :=
  ∀ n : ℕ, 100 < n → ¬ 5 ∣ n → ¬ 2 ∣ n → 63 ∣ n →
    n / 10 ^ Nat.log 10 n = 9 → ¬ ∃ z : ℤ, S n = z

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a276465_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hlarge hn
  constructor
  · intro hi
    let b := n / 10 ^ Nat.log 10 n
    have hb : b < 10 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ Nat.log 10 n)).mpr
      rw [mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hp : 1 ≤ b := Nat.div_pos (Nat.pow_log_le_self _ hn.ne') (by positivity)
    let g := n.gcd 25200
    have gbound : g ≤ 25200 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    have hc := chart (g / 200) (by omega) (g % 200) (by omega)
    rw [show g / 200 * 200 + g % 200 = g by omega] at hc
    have h := hc (Nat.gcd_dvd_right _ _) b hb hp (compress n b hb (column n hn hi))
    unfold g at h
    simp only [Nat.dvd_gcd_iff, show 5 ∣ 25200 by decide, show 10 ∣ 25200 by decide,
      show 20 ∣ 25200 by decide, show 15 ∣ 25200 by decide, show 40 ∣ 25200 by decide,
      show 25 ∣ 25200 by decide, show 24 ∣ 25200 by decide, show 16 ∣ 25200 by decide,
      show 42 ∣ 25200 by decide, show 4 ∣ 25200 by decide, show 63 ∣ 25200 by decide,
      show 2 ∣ 25200 by decide, and_true] at h
    rcases h with ⟨h5, hsmall⟩ | ⟨h5, hrest⟩
    · by_cases h25 : 25 ∣ n
      · apply h₁ n hlarge h25 _ hi
        exact hsmall.imp_right fun h => h.imp_right fun h =>
          h.imp_right fun h => h.imp_right And.left
      · exfalso
        apply h₂ n hlarge h5 h25 _ hi
        exact hsmall.imp_right fun h => h.imp_right fun h =>
          h.imp_right fun h => h.resolve_right (fun x => h25 x.2)
    · exfalso
      rcases hrest with h | h | h | ⟨hb9, hd, ho⟩
      · exact h₃ n hlarge h5 (.inl h) hi
      · exact h₃ n hlarge h5 (.inr (.inl h)) hi
      · exact h₃ n hlarge h5 (.inr (.inr h)) hi
      · exact h₄ n hlarge h5 ho hd hb9 hi
  · rintro rfl
    apply (integral_iff 16450).mpr
    exact ⟨9, by decide +kernel⟩

end OMA.R_oeis_a276465_R1_H2_R1
