import OMAStatements.S_mo_429138

/-!
Two-sided comparisons of powers recover ratios of logarithms by rational
separation. For convergence, ordinary prime labels let us use the general
Euler product in Mathlib. With Möbius coefficients every local sum stops
after degree one. For the order counterexample the second parameter sends
2 to 8 and every odd prime p to p². A product indexed by n then becomes
n² times 2 raised to the exponent of 2 in n. This triples the exponent
of 2 and doubles every other exponent, preserving unique factorization.
-/

noncomputable section
open OMA.S_mo_429138

namespace Beurling

lemma value_one (r : Nat.Primes → ℝ) : value r 1 = 1 := by simp [value]

lemma value_prime (r : Nat.Primes → ℝ) (p : Nat.Primes) : value r p = r p := by
  simp [value, p.prop.ne_zero, Nat.primeFactorsList_prime p.prop, generator, p.prop]
  rfl

lemma value_mul (r : Nat.Primes → ℝ) (a b : ℕ) :
    value r (a*b) = value r a * value r b := by
  by_cases ha : a = 0
  · simp [ha, value]
  by_cases hb : b = 0
  · simp [hb, value]
  simp only [value, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [((Nat.perm_primeFactorsList_mul ha hb).map (generator r)).prod_eq,
    List.map_append, List.prod_append]

lemma value_pos {r : Nat.Primes → ℝ} (hr : ∀ p, 1 < r p) {n : ℕ} (hn : 0 < n) :
    0 < value r n := by
  rw [value, if_neg hn.ne']
  apply List.prod_pos
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  unfold generator
  split
  · exact lt_trans zero_lt_one (hr _)
  · exact zero_lt_one

/-- Separating two different slopes by a rational number gives a comparison
of powers which is reversed by the change of parameter. -/
private lemma slope_law {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (hd : 0 < d)
    (h : ∀ n m : ℕ, (n : ℝ)*a ≤ m*b → (n : ℝ)*c ≤ m*d) :
    c / d ≤ a / b := by
  by_contra! ht
  obtain ⟨n, hn⟩ := exists_nat_gt (c / d - a / b)⁻¹
  have hn0 := (inv_pos.mpr (sub_pos.mpr ht)).trans hn
  obtain ⟨z, hz, hz'⟩ := exists_div_btwn ht hn
  have hzp : 0 < (z : ℝ) := by simpa using (lt_div_iff₀ hn0).mp ((div_pos ha hb).trans hz)
  have ze : (z.toNat : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hzp.le)]
  rw [div_lt_div_iff₀ hb hn0, mul_comm a, ← ze] at hz
  rw [div_lt_div_iff₀ hn0 hd, mul_comm c, ← ze] at hz'
  exact hz'.not_ge (h n z.toNat hz.le)

theorem sameOrder (r s : Nat.Primes → ℝ) (hr : ∀ p, 1 < r p) (hs : ∀ p, 1 < s p) :
    (∀ a b : ℕ, 0 < a → 0 < b → (value r a ≤ value r b ↔ value s a ≤ value s b)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ p, Real.log (s p) = c * Real.log (r p) := by
  have power (t : Nat.Primes → ℝ) (p : Nat.Primes) (m : ℕ) :
      value t (p.val ^ m) = t p ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, value_one]
    | succ m ih => rw [pow_succ, value_mul, ih, value_prime, pow_succ]
  have pos (t : Nat.Primes → ℝ) (ht : ∀ p, 1 < t p) (n : ℕ) (hn : 0 < n) :
      0 < value t n := by
    exact value_pos ht hn
  constructor
  · intro he
    let q : Nat.Primes := ⟨2, Nat.prime_two⟩
    have hq := Real.log_pos (hr q)
    have hq' := Real.log_pos (hs q)
    refine ⟨Real.log (s q) / Real.log (r q), div_pos hq' hq, ?_⟩
    intro p
    have h (n m : ℕ) :
        (n : ℝ) * Real.log (r p) ≤ m * Real.log (r q) ↔
        (n : ℝ) * Real.log (s p) ≤ m * Real.log (s q) := by
      have hw := he (p.val^n) (q.val^m) (pow_pos p.property.pos _) (pow_pos q.property.pos _)
      rw [← Real.log_le_log_iff (pos r hr _ (pow_pos p.property.pos _))
        (pos r hr _ (pow_pos q.property.pos _)),
        ← Real.log_le_log_iff (pos s hs _ (pow_pos p.property.pos _))
        (pos s hs _ (pow_pos q.property.pos _))] at hw
      simpa only [power, Real.log_pow] using hw
    have hp := Real.log_pos (hr p)
    have hp' := Real.log_pos (hs p)
    have eq := le_antisymm (slope_law hp hq hp' hq' (fun n m => (h n m).mp))
      (slope_law hp' hq' hp hq (fun n m => (h n m).mpr))
    rw [div_eq_div_iff hq'.ne' hq.ne'] at eq
    rw [div_mul_eq_mul_div, eq_div_iff hq.ne', eq, mul_comm]
  · rintro ⟨c,hc,he⟩ a b ha hb
    have hscl (n : ℕ) (hn : 0 < n) : Real.log (value s n) = c * Real.log (value r n) := by
      induction n using induction_on_primes with
      | zero => omega
      | one => simp only [value_one,Real.log_one,mul_zero]
      | prime_mul p j hp ih =>
        have hj := Nat.pos_of_mul_pos_left hn
        rw [value_mul, value_mul, Real.log_mul (pos s hs p hp.pos).ne' (pos s hs j hj).ne',
          Real.log_mul (pos r hr p hp.pos).ne' (pos r hr j hj).ne', ih hj,
          show value s p = s ⟨p,hp⟩ from value_prime s ⟨p,hp⟩,
          show value r p = r ⟨p,hp⟩ from value_prime r ⟨p,hp⟩, he (⟨p,hp⟩ : Nat.Primes), mul_add]
    rw [← Real.log_le_log_iff (pos r hr a ha) (pos r hr b hb),
        ← Real.log_le_log_iff (pos s hs a ha) (pos s hs b hb), hscl a ha, hscl b hb,
        mul_le_mul_iff_right₀ hc]
open ArithmeticFunction

private def dirichlet (r : Nat.Primes → ℝ) (hr : ∀ p, 1 < r p) (s : ℂ) :
    ℕ →*₀ ℂ where
  toFun := term r s
  map_zero' := by simp [term]
  map_one' := by simp [term, value_one]
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [term, ha]
    by_cases hb : b = 0
    · simp [term, hb]
    simp only [term, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb), value_mul,
      Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (value_pos hr (Nat.pos_of_ne_zero ha)).le
      (value_pos hr (Nat.pos_of_ne_zero hb)).le _

private lemma signed_summable (f : ℕ →*₀ ℂ) (h : Summable (fun n ↦ ‖f n‖)) :
    Summable (fun n ↦ ‖(moebius n : ℂ) * f n‖) := by
  apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) _ h
  intro n
  rw [norm_mul, Complex.norm_intCast]
  have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
  exact mul_le_of_le_one_left (norm_nonneg _) hμ

private lemma signed_product (f : ℕ →*₀ ℂ) (h : Summable (fun n ↦ ‖f n‖)) :
    HasProd (fun p : Nat.Primes ↦ 1 - f p) (∑' n, (moebius n : ℂ) * f n) := by
  let g (n : ℕ) := (moebius n : ℂ) * f n
  have hmul : ∀ {a b : ℕ}, a.Coprime b → g (a * b) = g a * g b := by
    intro a b hab
    unfold g
    rw [isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul, map_mul]
    ring
  have he : (fun p : Nat.Primes ↦ 1 - f p) =
      (fun p : Nat.Primes ↦ ∑' k : ℕ, g ((p : ℕ) ^ k)) := by
    funext p
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [g, moebius_apply_prime p.prop, sub_eq_add_neg]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [g, moebius_apply_prime_pow p.prop hk.1, hk.2]
  rw [he]
  exact EulerProduct.eulerProduct_hasProd (f := g) (by simp [g]) hmul
    (signed_summable f h) (by simp [g])

theorem products (r : Nat.Primes → ℝ) (hr : ∀ p, 1 < r p) (s : ℂ)
    (h : Summable (fun n ↦ ‖term r s n‖)) :
    HasProd (fun p ↦ (1 - (r p : ℂ) ^ (-s))⁻¹) (∑' n, term r s n) ∧
    Summable (fun n ↦ ‖(moebius n : ℂ) * term r s n‖) ∧
    HasProd (fun p ↦ 1 - (r p : ℂ) ^ (-s)) (∑' n, (moebius n : ℂ) * term r s n) ∧
    (∑' n, term r s n) * (∑' n, (moebius n : ℂ) * term r s n) = 1 := by
  let f := dirichlet r hr s
  have hf : Summable (fun n ↦ ‖f n‖) := h
  have ha := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) hf
  have hb := signed_product f hf
  have he (p : Nat.Primes) : f p = (r p : ℂ) ^ (-s) := by
    change term r s p = _
    rw [term, if_neg p.prop.ne_zero, value_prime]
  refine ⟨?_, signed_summable f hf, ?_, ?_⟩
  · simp only [he] at ha
    exact ha
  · simp only [he] at hb
    exact hb
  · have hz (p : Nat.Primes) : 1 - f p ≠ 0 := by
      have hlt : ‖f p‖ < 1 := Summable.norm_lt_one (f := f.toMonoidHom) hf.of_norm p.prop.one_lt
      intro hn
      rw [← sub_eq_zero.mp hn, norm_one] at hlt
      exact lt_irrefl _ hlt
    have hab := ha.mul hb
    simp only [inv_mul_cancel₀ (hz _)] at hab
    exact hab.unique hasProd_one

theorem summable_of_dominates (r : Nat.Primes → ℝ) (h : ∀ n : ℕ, (n : ℝ) ≤ value r n)
    (s : ℂ) (hs : 1 < s.re) : Summable (fun n ↦ ‖term r s n‖) := by
  have hneg : -s.re < -1 := by linarith
  apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) _ (Real.summable_nat_rpow.mpr hneg)
  intro n
  by_cases hn : n = 0
  · simp [term, hn, Real.zero_rpow (by linarith : -s.re ≠ 0)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [term, if_neg hn, Complex.norm_cpow_eq_rpow_re_of_pos (hn'.trans_le (h n)), Complex.neg_re]
  exact Real.rpow_le_rpow_of_nonpos hn' (h n) (by linarith)

lemma value_ge (r : Nat.Primes → ℝ) (hr : ∀ p, (p.val : ℝ) ≤ r p) (n : ℕ) :
    (n : ℝ) ≤ value r n := by
  induction n using Nat.recOnMul with
  | zero => simp [value]
  | one => simp [value_one]
  | prime p hp =>
    rw [show value r p = r ⟨p, hp⟩ from value_prime r ⟨p, hp⟩]
    exact hr ⟨p, hp⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul, value_mul]
    exact mul_le_mul ha hb (by positivity) ((Nat.cast_nonneg _).trans ha)

private def basePrimes (p : Nat.Primes) : ℝ := p.val

private def shifted (p : Nat.Primes) : ℝ :=
  if p.val = 2 then 8 else (p.val : ℝ) ^ 2

private lemma base_value (n : ℕ) : value basePrimes n = n := by
  induction n using Nat.recOnMul with
  | zero => simp [value]
  | one => simp [value_one]
  | prime p hp => exact value_prime basePrimes ⟨p, hp⟩
  | mul a b ha hb => rw [value_mul, ha, hb, Nat.cast_mul]

private lemma shifted_value (n : ℕ) :
    value shifted n = ((n ^ 2 * 2 ^ n.factorization 2 : ℕ) : ℝ) := by
  induction n using Nat.recOnMul with
  | zero => simp [value]
  | one => simp [value_one]
  | prime p hp =>
    rw [show value shifted p = shifted ⟨p, hp⟩ from value_prime shifted ⟨p, hp⟩]
    by_cases he : p = 2
    · subst p
      norm_num [shifted, Nat.prime_two.factorization_self]
    · have hnd : ¬ 2 ∣ p := fun hd ↦ he ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd)
      simp [shifted, he, Nat.factorization_eq_zero_of_not_dvd hnd]
  | mul a b ha hb =>
    by_cases hz : a = 0 ∨ b = 0
    · rcases hz with rfl | rfl <;> simp [value]
    push Not at hz
    rw [value_mul, ha, hb, Nat.factorization_mul hz.1 hz.2,
      Finsupp.add_apply, pow_add, mul_pow]
    push_cast
    ring

private lemma shifted_injective : Function.Injective (value shifted) := by
  intro a b he
  rw [shifted_value, shifted_value] at he
  have h : a ^ 2 * 2 ^ a.factorization 2 = b ^ 2 * 2 ^ b.factorization 2 :=
    Nat.cast_injective (R := ℝ) he
  have he₂ (n : ℕ) :
      (n ^ 2 * 2 ^ n.factorization 2).factorization 2 = 3 * n.factorization 2 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.prime_two.factorization_self]
    simp only [smul_eq_mul]
    ring
  have h₂ := congrArg (fun n : ℕ ↦ n.factorization 2) h
  change (a ^ 2 * 2 ^ a.factorization 2).factorization 2 =
    (b ^ 2 * 2 ^ b.factorization 2).factorization 2 at h₂
  rw [he₂, he₂] at h₂
  rw [show a.factorization 2 = b.factorization 2 by omega] at h
  have hsq := Nat.eq_of_mul_eq_mul_right (by positivity) h
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hsq

private lemma shifted_strict : ∀ p q : Nat.Primes, p.val < q.val → shifted p < shifted q := by
  intro p q hpq
  have hm : p.val < q.val := hpq
  have h2 : 2 ≤ p.val := p.prop.two_le
  have hq : q.val ≠ 2 := by omega
  unfold shifted
  rw [if_neg hq]
  split
  · have h3 : (3 : ℝ) ≤ q.val := by exact_mod_cast (show 3 ≤ q.val by omega)
    nlinarith
  · exact pow_lt_pow_left₀ (by exact_mod_cast hm) (by positivity) (by decide)

theorem crossing :
    ∃ r t : Nat.Primes → ℝ, 
      (∀ p q, p.val < q.val → r p < r q) ∧ (∀ p q, p.val < q.val → t p < t q) ∧
      (∀ p, (p.val : ℝ) ≤ r p) ∧ (∀ p, (p.val : ℝ) ≤ t p) ∧
      Function.Injective (value r) ∧ Function.Injective (value t) ∧
      value r 4 < value r 5 ∧ value t 5 < value t 4 := by
  refine ⟨basePrimes, shifted, ?_, shifted_strict, fun p ↦ le_rfl, ?_, ?_, shifted_injective,
    ?_, ?_⟩
  · intro p q hpq
    unfold basePrimes
    exact_mod_cast (show p.val < q.val from hpq)
  · intro p
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    unfold shifted
    split
    · rename_i h
      norm_num [h]
    · nlinarith
  · intro a b he
    rw [base_value, base_value] at he
    exact_mod_cast he
  · norm_num [base_value]
  · have h2 := value_prime shifted ⟨2, Nat.prime_two⟩
    have h5 := value_prime shifted ⟨5, by decide⟩
    norm_num [shifted] at h2 h5
    rw [show (4 : ℕ) = 2 * 2 from rfl, value_mul, h2, h5]
    norm_num

end Beurling

open Beurling

theorem OMA.solution : type_of% @OMA.S_mo_429138.main := by
  exact ⟨products, fun r hr ↦ summable_of_dominates r (value_ge r hr), sameOrder, crossing⟩

end
