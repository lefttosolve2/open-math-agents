import OMAStatements.S_mo_298698
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree

namespace OMA.P_mo_298698

open OMA.S_mo_298698 Polynomial

private lemma toPoly_derivSparse (s : SparsePoly) :
    toPoly (derivSparse s) = (toPoly s).derivative := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, d⟩
    by_cases h : d = 0
    · subst h
      simp only [derivSparse, toPoly, List.map_cons, List.sum_cons, ite_true,
        C_0, zero_add, derivative_add, derivative_C, pow_zero, mul_one]
      exact ih
    · simp only [derivSparse, toPoly, List.map_cons, List.sum_cons, h, ite_false,
        derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, ← mul_assoc]
      rw [← C_mul]
      exact congrArg _ ih

private lemma dvd_zipWith_sum (n a : Int) :
    ∀ (us ps : List (Polynomial Int)), (∀ f ∈ ps, n ∣ f.eval a) →
      n ∣ ((List.zipWith (· * ·) us ps).sum).eval a
  | [], _ => fun _ => by simp
  | _, [] => fun _ => by simp
  | u :: us, p :: ps => fun h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, eval_add, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right (h p (by simp)) _)
      (dvd_zipWith_sum n a us ps fun f hf => h f (by simp [hf]))

private lemma resultant_bound_thm (ps : List (Polynomial Int)) (R : Nat)
    (hR : HasResultantBound ps R) :
    (∀ (n a : Int), IsSimultaneousRootMod ps n a → n ∣ (R : Int)) ∧
    (R = 1 → ∀ (n : Nat), 1 < n → ∀ a : Int, ¬ IsSimultaneousRootMod ps (n : Int) a) := by
  rcases hR with ⟨_, us, _, hsum⟩
  have hdvd : ∀ (n a : Int), IsSimultaneousRootMod ps n a → n ∣ (R : Int) := fun n a ha => by
    have h1 := dvd_zipWith_sum n a us ps ha
    rw [hsum, eval_C] at h1
    exact h1
  refine ⟨hdvd, fun hR1 n hn a ha => ?_⟩
  have h2 := hdvd (n : Int) a ha
  rw [hR1, Nat.cast_one] at h2
  have hle := Int.le_of_dvd zero_lt_one h2
  omega

private lemma eval_sub_dvd (g : Polynomial Int) (a b : Int) :
    (a - b) ∣ (g.eval a - g.eval b) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval_add]
    rw [show p.eval a + q.eval a - (p.eval b + q.eval b) =
      (p.eval a - p.eval b) + (q.eval a - q.eval b) by ring]
    exact dvd_add ihp ihq
  | monomial n c =>
    simp only [eval_monomial, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ c
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, show a ^ n * a - b ^ n * b = (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ih a) (dvd_mul_left _ _)

private lemma eval_unbounded (g : Polynomial Int) (hg : 1 ≤ g.natDegree) (k : Int) (hk : k ≠ 0) :
    ∀ B : Nat, ∃ m : Nat, B < (g.eval ((m : Int) * k)).natAbs := by
  intro B
  let d := g.natDegree
  have hd : 1 ≤ d := hg
  have hlc : g.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0, natDegree_zero] at hg; omega)
  let C : Nat := (Finset.range d).sum fun i => (g.coeff i).natAbs
  let M : Nat := C + B + 2
  refine ⟨M, ?_⟩
  let x : Int := (M : Int) * k
  have hx_ge : 2 ≤ x.natAbs := by
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hM2 : 2 ≤ M := by omega
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    nlinarith
  have hsplit : g.eval x = g.coeff d * x ^ d + (Finset.range d).sum fun i => g.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlow : (Finset.range d).sum (fun i => (g.coeff i * x ^ i).natAbs) ≤ C * x.natAbs ^ (d - 1) := by
    calc (Finset.range d).sum (fun i => (g.coeff i * x ^ i).natAbs)
        = (Finset.range d).sum (fun i => (g.coeff i).natAbs * x.natAbs ^ i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ (Finset.range d).sum (fun i => (g.coeff i).natAbs * x.natAbs ^ (d - 1)) := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
      _ = C * x.natAbs ^ (d - 1) := by rw [← Finset.sum_mul]
  have htri : (g.coeff d * x ^ d).natAbs ≤
      (g.eval x).natAbs + (Finset.range d).sum (fun i => (g.coeff i * x ^ i).natAbs) := by
    have heq : g.coeff d * x ^ d = g.eval x - (Finset.range d).sum fun i => g.coeff i * x ^ i := by
      rw [hsplit]; ring
    calc (g.coeff d * x ^ d).natAbs
        = (g.eval x - (Finset.range d).sum fun i => g.coeff i * x ^ i).natAbs := by rw [heq]
      _ ≤ (g.eval x).natAbs + ((Finset.range d).sum fun i => g.coeff i * x ^ i).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ (g.eval x).natAbs + (Finset.range d).sum (fun i => (g.coeff i * x ^ i).natAbs) := by
          refine Nat.add_le_add_left ?_ _
          induction (Finset.range d) using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ihs _)
  have hlead : x.natAbs ^ d ≤ (g.coeff d * x ^ d).natAbs := by
    conv_rhs => rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hlc)
  have hpow : x.natAbs ^ d = x.natAbs * x.natAbs ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hM_le : M ≤ x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hk)
  have hpow1 : 1 ≤ x.natAbs ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  have hC_le : C ≤ x.natAbs := by omega
  have hdiff : B < (x.natAbs - C) * x.natAbs ^ (d - 1) := by
    have : 2 + B ≤ x.natAbs - C := by omega
    nlinarith
  have hmul_sub : (x.natAbs - C) * x.natAbs ^ (d - 1) + C * x.natAbs ^ (d - 1) = x.natAbs ^ d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hC_le, hpow]
  by_contra hnot
  have hB_le : (g.eval x).natAbs ≤ B := Nat.not_lt.mp hnot
  have h1 : x.natAbs ^ d ≤ B + C * x.natAbs ^ (d - 1) := le_trans hlead (le_trans htri (Nat.add_le_add hB_le hlow))
  omega

private lemma schur_primes_thm (ps : List (Polynomial Int))
    (hdiv : HasNonConstCommonDivisor ps) :
    ∀ N : Nat, ∃ q : Nat, Nat.Prime q ∧ N < q ∧ ∃ a : Int, IsSimultaneousRootMod ps (q : Int) a := by
  rcases hdiv with ⟨g, hg, hgdvd⟩
  intro N
  by_cases hc0 : g.eval 0 = 0
  · obtain ⟨q, hq_ge, hq_p⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨q, hq_p, by omega, (q : Int), fun f hf => ?_⟩
    have hd1 : (q : Int) ∣ g.eval (q : Int) := by
      have := eval_sub_dvd g (q : Int) 0
      simpa [hc0] using this
    obtain ⟨u, hu⟩ := hgdvd f hf
    rw [hu, eval_mul]
    exact dvd_mul_of_dvd_left hd1 _
  · let c : Int := g.eval 0
    let M : Nat := (N + 1).factorial
    have hM_pos : 0 < M := Nat.factorial_pos _
    have hcM_ne : c * (M : Int) ≠ 0 := mul_ne_zero hc0 (Int.natCast_ne_zero.mpr hM_pos.ne')
    obtain ⟨m, hm⟩ := eval_unbounded g hg (c * (M : Int)) hcM_ne c.natAbs
    let val : Int := g.eval ((m : Int) * (c * (M : Int)))
    have hcdvd : c * (M : Int) ∣ val - c := by
      have hsub := eval_sub_dvd g ((m : Int) * (c * (M : Int))) 0
      simp only [sub_zero] at hsub
      exact dvd_trans (dvd_mul_left _ _) hsub
    rcases hcdvd with ⟨t, ht⟩
    have hval_eq : val = c * (1 + (M : Int) * t) := by linear_combination ht
    let u : Int := 1 + (M : Int) * t
    have hu_gt : 1 < u.natAbs := by
      have h1 : val.natAbs = c.natAbs * u.natAbs := by rw [hval_eq, Int.natAbs_mul]
      rw [h1] at hm
      nlinarith [Int.natAbs_pos.mpr hc0]
    let q := u.natAbs.minFac
    have hq_p : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_u : (q : Int) ∣ u := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
    have hq_gt : N < q := by
      by_contra hle
      have hq_le : q ≤ N + 1 := by omega
      have hq_dvd_M : q ∣ M := Nat.dvd_factorial hq_p.pos hq_le
      have hq_dvd_1 : (q : Int) ∣ 1 := by
        have : (1 : Int) = u - (M : Int) * t := by simp [u]
        rw [this]
        exact dvd_sub hq_dvd_u (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd_M) t)
      have := Int.le_of_dvd zero_lt_one hq_dvd_1
      have := hq_p.two_le
      omega
    refine ⟨q, hq_p, hq_gt, (m : Int) * (c * (M : Int)), fun f hf => ?_⟩
    have hq_dvd_val : (q : Int) ∣ val := by rw [hval_eq]; exact dvd_mul_of_dvd_right hq_dvd_u c
    obtain ⟨w, hw⟩ := hgdvd f hf
    rw [hw, eval_mul]
    exact dvd_mul_of_dvd_left hq_dvd_val _

private lemma hensel_terminates_thm (ps : List (Polynomial Int)) (R : Nat) (hR : HasResultantBound ps R)
    (p : Nat) (hp : 1 < p) :
    ∃ E : Nat, ∀ e : Nat, E ≤ e → ∀ a : Int, ¬ IsSimultaneousRootMod ps ((p : Int) ^ e) a := by
  refine ⟨R + 1, fun e he a ha => ?_⟩
  have h1 := (resultant_bound_thm ps R hR).1 ((p : Int) ^ e) a ha
  have hpos : 0 < (R : Int) := Int.natCast_pos.mpr hR.1
  have hle : (p : Int) ^ e ≤ (R : Int) := Int.le_of_dvd hpos h1
  have hpow_le_all : ∀ n : Nat, n ≤ p ^ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hp2 : 2 ≤ p := hp
      have h1n : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
      calc n + 1 ≤ p ^ n + 1 := Nat.add_le_add_right ih 1
        _ ≤ p ^ n * 2 := by omega
        _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hp2
        _ = p ^ (n + 1) := (pow_succ p n).symm
  have hpow_le : e ≤ p ^ e := hpow_le_all e
  have hle' : p ^ e ≤ R := by exact_mod_cast hle
  have hcontra : R + 1 ≤ R := le_trans he (le_trans hpow_le hle')
  omega

private lemma eval_taylor_sq (g : Polynomial Int) (a h : Int) :
    h ^ 2 ∣ (g.eval (a + h) - (g.eval a + h * g.derivative.eval a)) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval_add, derivative_add]
    rw [show p.eval (a + h) + q.eval (a + h) - (p.eval a + q.eval a + h * (p.derivative.eval a + q.derivative.eval a)) =
      (p.eval (a + h) - (p.eval a + h * p.derivative.eval a)) +
      (q.eval (a + h) - (q.eval a + h * q.derivative.eval a)) by ring]
    exact dvd_add ihp ihq
  | monomial n c =>
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : monomial (n + 1) c = monomial n c * X := by
        ext k; cases k <;> simp [monomial_mul_X]
      rw [hsplit, eval_mul, eval_mul, eval_X, eval_X, derivative_mul, derivative_X, mul_one,
        eval_add, eval_mul, eval_X]
      rcases ih with ⟨u, hu⟩
      have hlin : (monomial n c).eval (a + h) = (monomial n c).eval a + h * (monomial n c).derivative.eval a + h ^ 2 * u := by
        linear_combination hu
      rw [hlin]
      refine ⟨u * (a + h) + (monomial n c).derivative.eval a, ?_⟩
      ring

private lemma hensel_lifts_thm (ps : List (Polynomial Int)) (g : Polynomial Int) (hgdvd : ∀ f ∈ ps, g ∣ f)
    (p : Nat) (_hp : 0 < p) (a₀ : Int) (hroot : (p : Int) ∣ g.eval a₀)
    (hsimple : IsCoprime (g.derivative.eval a₀) (p : Int)) :
    ∀ e : Nat, 1 ≤ e → ∃ a : Int, IsSimultaneousRootMod ps ((p : Int) ^ e) a := by
  have hstep : ∀ e : Nat, 1 ≤ e → ∃ a : Int, ((p : Int) ^ e) ∣ g.eval a ∧ (p : Int) ∣ (a - a₀) := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => exact ⟨a₀, by simpa using hroot, by simp⟩
    | succ e he ih =>
      rcases ih with ⟨a, ⟨q, hq⟩, ha0⟩
      have hcop : IsCoprime (g.derivative.eval a) (p : Int) := by
        rcases eval_sub_dvd g.derivative a a₀ with ⟨w, hw⟩
        rcases ha0 with ⟨k, hk⟩
        have heq : g.derivative.eval a = g.derivative.eval a₀ + (p : Int) * (k * w) := by
          linear_combination hw + w * hk
        rcases hsimple with ⟨u, v, huv⟩
        exact ⟨u, v - u * (k * w), by linear_combination huv + u * heq⟩
      rcases hcop with ⟨u, v, huv⟩
      let t : Int := -q * u
      let a' : Int := a + t * (p : Int) ^ e
      have htay := eval_taylor_sq g a (t * (p : Int) ^ e)
      have hpow_dvd : (p : Int) ^ (e + 1) ∣ (t * (p : Int) ^ e) ^ 2 := by
        have h2e : e + 1 ≤ 2 * e := by omega
        have h1 : (p : Int) ^ (e + 1) ∣ (p : Int) ^ (2 * e) := pow_dvd_pow (p : Int) h2e
        rw [mul_pow, ← pow_mul, mul_comm e 2]
        exact dvd_mul_of_dvd_right h1 _
      have hdvd_diff : (p : Int) ^ (e + 1) ∣ (g.eval a' - (g.eval a + t * (p : Int) ^ e * g.derivative.eval a)) :=
        dvd_trans hpow_dvd htay
      have hdvd_lin : (p : Int) ^ (e + 1) ∣ (g.eval a + t * (p : Int) ^ e * g.derivative.eval a) := by
        refine ⟨q * v, ?_⟩
        rw [hq, pow_succ]
        have : q + t * g.derivative.eval a = q * v * (p : Int) := by
          dsimp [t]; linear_combination -q * huv
        calc (p : Int) ^ e * q + t * (p : Int) ^ e * g.derivative.eval a
            = (p : Int) ^ e * (q + t * g.derivative.eval a) := by ring
          _ = (p : Int) ^ e * (q * v * (p : Int)) := by rw [this]
          _ = (p : Int) ^ e * (p : Int) * (q * v) := by ring
      have hdvd_a' : (p : Int) ^ (e + 1) ∣ g.eval a' := by
        have := dvd_add hdvd_diff hdvd_lin
        simpa using this
      have ha'_0 : (p : Int) ∣ (a' - a₀) := by
        have hpe : (p : Int) ∣ (p : Int) ^ e := dvd_pow_self (p : Int) (by omega)
        rw [show a' - a₀ = (a - a₀) + t * (p : Int) ^ e by dsimp [a']; ring]
        exact dvd_add ha0 (dvd_mul_of_dvd_right hpe t)
      exact ⟨a', hdvd_a', ha'_0⟩
  intro e he
  rcases hstep e he with ⟨a, ha, _⟩
  refine ⟨a, fun f hf => ?_⟩
  obtain ⟨w, hw⟩ := hgdvd f hf
  rw [hw, eval_mul]
  exact dvd_mul_of_dvd_left ha _

private lemma concrete_witnesses :
    (HasNonConstCommonDivisor falseNegPolys ∧
      (∀ a : Int, ¬ IsSimultaneousRootMod falseNegPolys 3 a) ∧
      (∀ a : Int, ¬ IsSimultaneousRootMod falseNegPolys 4 a)) ∧
    (HasResultantBound falsePosPolys 2 ∧
      IsSimultaneousRootMod falsePosPolys 2 1 ∧
      ∀ a : Int, ¬ IsSimultaneousRootMod falsePosPolys 4 a) := by
  refine ⟨⟨⟨X ^ 2 + 1, by rw [show (X ^ 2 + 1 : Polynomial Int) = X ^ 2 + C 1 by simp, natDegree_X_pow_add_C]; decide, fun f hf => ?_⟩, fun a ha => ?_, fun a ha => ?_⟩,
    ⟨⟨by omega, [-3, 2], rfl, ?_⟩, fun f hf => ?_, fun a ha => ?_⟩⟩
  · simp only [falseNegPolys, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact dvd_rfl
    · exact dvd_mul_right _ _
  · have h := ha (X ^ 2 + 1) (by simp [falseNegPolys])
    simp only [eval_add, eval_pow, eval_X, eval_one] at h
    rcases h with ⟨k, hk⟩
    have hmod := congrArg (· % 3) hk
    rw [Int.add_emod, sq, Int.mul_emod, Int.mul_emod_right] at hmod
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with hm | hm | hm <;> simp [hm] at hmod
  · have h := ha (X ^ 2 + 1) (by simp [falseNegPolys])
    simp only [eval_add, eval_pow, eval_X, eval_one] at h
    rcases h with ⟨k, hk⟩
    have hmod := congrArg (· % 4) hk
    rw [Int.add_emod, sq, Int.mul_emod, Int.mul_emod_right] at hmod
    have hcases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hcases with hm | hm | hm | hm <;> simp [hm] at hmod
  · simp only [falsePosPolys, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show C ((2 : Nat) : Int) = 2 by simp]
    ring
  · simp only [falsePosPolys, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp
  · have h1 := ha (2 * X) (by simp [falsePosPolys])
    have h2 := ha (3 * X + 1) (by simp [falsePosPolys])
    simp at h1 h2
    omega

end OMA.P_mo_298698

open OMA.S_mo_298698 OMA.P_mo_298698 in
theorem OMA.solution : type_of% @OMA.S_mo_298698.main :=
  ⟨toPoly_derivSparse,
   resultant_bound_thm,
   schur_primes_thm,
   hensel_terminates_thm,
   hensel_lifts_thm,
   concrete_witnesses.1,
   concrete_witnesses.2⟩
