import OMAReductions.R_oeis_a364297_R1
import Mathlib

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cc9f4dede16502959ef10f90b7bdcd098aef1a9/proofs/oeis-a364297.R1.H2.lean

namespace OMA.R_oeis_a364297_R1_H1_R1

open OMA.S_oeis_a364297

private abbrev Power (e n : ℕ) : Prop := ∃ x : ℕ, n = x ^ e

private noncomputable abbrev nextPrime (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private theorem next_prime (p : ℕ) : (nextPrime p).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem next_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  have eq := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  have cnt : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  rw [← Nat.nth_count hp, ← Nat.nth_count hq, cnt]

private theorem two_lt_next (p : ℕ) : 2 < nextPrime p := by
  rw [← Nat.nth_prime_zero_eq_two]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.zero_lt_succ _)

private theorem shift_pos (n : ℕ) : 0 < shift n := by
  unfold shift
  rw [Finsupp.prod]
  exact Finset.prod_pos fun p _ => pow_pos (next_prime p).pos _

private theorem shift_odd (n : ℕ) : Odd (shift n) := by
  unfold shift
  rw [Finsupp.prod]
  have each : ∀ p : ℕ, Odd (nextPrime p ^ n.factorization p) :=
    fun p => ((next_prime p).odd_of_ne_two (two_lt_next p).ne').pow
  induction n.factorization.support using Finset.induction_on with
  | empty => exact odd_one
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (each p).mul ih

private theorem shift_exponent {n p : ℕ} (mem : p ∈ n.primeFactors) :
    (shift n).factorization (nextPrime p) = n.factorization p := by
  unfold shift
  rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · rw [(next_prime p).factorization_pow, Finsupp.single_eq_same]
    · intro q hq neq
      rw [(next_prime q).factorization_pow, Finsupp.single_eq_of_ne]
      exact fun eq => neq (next_inj (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors mem) eq.symm)
    · exact fun h => (h mem).elim
  · exact fun q _ => pow_ne_zero _ (next_prime q).ne_zero

private theorem power_iff_factorization {e n : ℕ} (hn : n ≠ 0) :
    Power e n ↔ ∀ p : ℕ, e ∣ n.factorization p := by
  constructor
  · rintro ⟨x, rfl⟩ p
    refine ⟨x.factorization p, ?_⟩
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / e), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, Nat.div_mul_cancel (h p)]

private theorem shift_power {e n : ℕ} (hn : n ≠ 0) : Power e (shift n) ↔ Power e n := by
  rw [power_iff_factorization (shift_pos n).ne', power_iff_factorization hn]
  constructor
  · intro h p
    by_cases mem : p ∈ n.primeFactors
    · rw [← shift_exponent mem]
      exact h _
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at mem
      simp [mem]
  · intro h p
    unfold shift
    rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_prod_apply]
    · apply Finset.dvd_sum
      intro q hq
      rw [(next_prime q).factorization_pow]
      by_cases hp : nextPrime q = p
      · subst p
        simpa using h q
      · rw [Finsupp.single_eq_of_ne (Ne.symm hp)]
        exact dvd_zero _
    · exact fun q _ => pow_ne_zero _ (next_prime q).ne_zero

private theorem iterate_pos (n : ℕ) (hn : 0 < n) : ∀ j : ℕ, 0 < shift^[j] n
  | 0 => hn
  | j + 1 => by rw [Function.iterate_succ_apply']; exact shift_pos _

private theorem iterate_power {e n : ℕ} (hn : 0 < n) (j : ℕ) :
    Power e (shift^[j] n) ↔ Power e n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', shift_power (iterate_pos n hn j).ne', ih]

private theorem b_power {e n : ℕ} (hn : 1 < n) : Power e (b n) ↔ Power e n := by
  have nonempty : {x : ℕ | ∃ j : ℕ, shift^[j] x = n}.Nonempty := ⟨n, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.sInf_mem nonempty
  change shift^[j] (b n) = n at hj
  have hpos : 0 < b n := by
    by_contra! hz
    have z : b n = 0 := by omega
    rw [z] at hj
    cases j with
    | zero => simp at hj; omega
    | succ i =>
      have step : shift^[i + 1] 0 = 1 := by
        rw [Function.iterate_succ_apply]
        have hzero : shift 0 = 1 := by simp [shift]
        have hone : shift 1 = 1 := by simp [shift]
        rw [hzero, Function.iterate_fixed hone]
      omega
  calc
    Power e (b n) ↔ Power e (shift^[j] (b n)) := (iterate_power hpos j).symm
    _ ↔ Power e n := by rw [hj]

private theorem g_even {n : ℕ} (hn : 0 < n) : g (2 * n) = 2 * g n := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 2 := ⟨2 * n - 2, by omega⟩
  rw [hj, g, if_pos (by omega), ← hj, show 2 * n / 2 = n by omega]

private theorem g_odd {n : ℕ} (hn : 0 < n) : g (2 * n + 1) = shift (g n) := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * n + 1 = j + 2 := ⟨2 * n - 1, by omega⟩
  rw [hj, g, if_neg (by omega), ← hj, show (2 * n + 1) / 2 = n by omega]

private theorem g_lower : ∀ n : ℕ, 0 < n → 2 ≤ g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 1
    · subst n; norm_num [g]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show n = 2 * k by omega, g_even (by omega)]
      have := ih k (by omega) (by omega)
      omega
    · rw [show n = 2 * k + 1 by omega, g_odd (by omega)]
      have hk' := ih k (by omega) (by omega)
      obtain ⟨p, mem⟩ : (g k).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (by omega)
      have exp := shift_exponent mem
      have pos : 0 < (g k).factorization p := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at mem
        omega
      have hne : shift (g k) ≠ 1 := by
        intro hone
        rw [hone] at exp
        simp at exp
        omega
      have := shift_pos (g k)
      omega

private theorem g_two_mul {n : ℕ} (hn : 0 < n) (r : ℕ) :
    g (2 ^ r * n) = 2 ^ r * g n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, g_even (mul_pos (by positivity) hn), ih, mul_assoc]

private theorem two_pow_mod {e m r : ℕ} (base : 2 ^ e ≡ 1 [MOD m]) (hr : e ∣ r) :
    2 ^ r ≡ 1 [MOD m] := by
  obtain ⟨j, rfl⟩ := hr
  simpa only [pow_mul, one_pow] using base.pow j

/-- For a perfect `e`-th power output, the binary input plus one has the
    residue of `(2^(e-1)+1)*2^j` modulo any period of `2^e`. -/
private theorem binary_power_residue {e m : ℕ} (he : 2 ≤ e)
    (base : 2 ^ e ≡ 1 [MOD m]) : ∀ n : ℕ, 0 < n → Power e (g n) →
      ∃ j : ℕ, n + 1 ≡ (2 ^ (e - 1) + 1) * 2 ^ j [MOD m] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn output
    obtain ⟨r, v, hv, decomp⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have vpos : 0 < v := by obtain ⟨j, hj⟩ := hv; omega
    have expanded : g n = 2 ^ r * g v := (congrArg g decomp).trans (g_two_mul vpos r)
    have expo := (power_iff_factorization (n := g n) (by have := g_lower n hn; omega)).mp output
    have mult : (g n).factorization = (2 ^ r).factorization + (g v).factorization := by
      rw [expanded, Nat.factorization_mul (by positivity) (by have := g_lower v vpos; omega)]
    by_cases one : v = 1
    · subst v
      have vg : g 1 = 2 := by norm_num [g]
      have div : e ∣ r + 1 := by
        have equiv : (g n).factorization 2 = r + 1 := by
          rw [mult, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, vg,
            Nat.prime_two.factorization_self]
        exact equiv ▸ expo 2
      obtain ⟨j, hj⟩ := div
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [Nat.mul_succ] at hj
        have repr : r = e * j + (e - 1) := by omega
        have period : 2 ^ (e * j) ≡ 1 [MOD m] := two_pow_mod base (dvd_mul_right e j)
        refine ⟨0, ?_⟩
        rw [decomp, mul_one, pow_zero, mul_one, repr, pow_add]
        simpa only [one_mul] using (period.mul_right (2 ^ (e - 1))).add_right 1
    · obtain ⟨k, hk⟩ := hv
      have kpos : 0 < k := by omega
      have gved : g v = shift (g k) := by rw [show v = 2 * k + 1 by omega, g_odd kpos]
      have gv2 : (g v).factorization 2 = 0 := by
        rw [gved]
        apply Nat.factorization_eq_zero_of_not_dvd
        obtain ⟨i, hi⟩ := shift_odd (g k)
        omega
      have rdvd : e ∣ r := by
        have eq : (g n).factorization 2 = r := by
          rw [mult, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, gv2, add_zero]
        exact eq ▸ expo 2
      have vpower : Power e (g v) := (power_iff_factorization (by have := g_lower v vpos; omega)).mpr (by
        intro p
        by_cases hp : p = 2
        · simp [hp, gv2]
        · have same : (g n).factorization p = (g v).factorization p := by
            rw [mult, Finsupp.add_apply, Nat.prime_two.factorization_pow,
              Finsupp.single_eq_of_ne hp, zero_add]
          exact same ▸ expo p)
      rw [gved, shift_power (by have := g_lower k kpos; omega)] at vpower
      have vle : v ≤ n := by
        have pos : 1 ≤ (2 : ℕ) ^ r := Nat.one_le_pow _ _ (by decide)
        calc v = 1 * v := (one_mul v).symm
             _ ≤ 2 ^ r * v := Nat.mul_le_mul_right _ pos
             _ = n := decomp.symm
      obtain ⟨j, hj⟩ := ih k (by omega) kpos vpower
      refine ⟨j + 1, ?_⟩
      have period := two_pow_mod base rdvd
      calc
        n + 1 ≡ v + 1 [MOD m] := by
          rw [decomp]
          simpa only [one_mul] using (period.mul_right v).add_right 1
        _ ≡ (2 ^ (e - 1) + 1) * 2 ^ (j + 1) [MOD m] := by
          rw [show v + 1 = (k + 1) * 2 by omega, pow_succ, ← mul_assoc]
          exact hj.mul_right 2

private theorem no_power_agreement {e m k : ℕ} (he : 2 ≤ e) (hm : 0 < m)
    (base : 2 ^ e ≡ 1 [MOD m])
    (residue : ∀ x : Fin m, ∀ j : Fin e,
      ¬ (x.val ^ e + 1 ≡ (2 ^ (e - 1) + 1) * 2 ^ j.val [MOD m]))
    (hk : 1 < k) (power : Power e k) : a k ≠ b k := by
  intro equal
  have bp := (b_power hk).mpr power
  rw [← equal] at bp
  change Power e (b (g k)) at bp
  have gpower := (b_power (by have := g_lower k (by omega); omega)).mp bp
  obtain ⟨j, hj⟩ := binary_power_residue he base k (by omega) gpower
  obtain ⟨x, rfl⟩ := power
  have xmod : x ≡ x % m [MOD m] := by simp [Nat.ModEq]
  have input : x ^ e + 1 ≡ (x % m) ^ e + 1 [MOD m] := (xmod.pow _).add_right 1
  have period : 2 ^ (e * (j / e)) ≡ 1 [MOD m] := two_pow_mod base (dvd_mul_right e _)
  have output : 2 ^ j ≡ 2 ^ (j % e) [MOD m] := by
    conv_lhs => rw [← Nat.mod_add_div j e, pow_add]
    simpa only [mul_one] using period.mul_left (2 ^ (j % e))
  exact residue ⟨x % m, Nat.mod_lt x hm⟩ ⟨j % e, Nat.mod_lt j (by omega)⟩
    (input.symm.trans (hj.trans (output.mul_left _)))

private theorem no_square {k : ℕ} (hk : 1 < k) (h : Power 2 k) : a k ≠ b k :=
  no_power_agreement (e := 2) (m := 3) (by decide) (by decide) (by decide) (by decide) hk h

private theorem no_cube {k : ℕ} (hk : 1 < k) (h : Power 3 k) : a k ≠ b k :=
  no_power_agreement (e := 3) (m := 7) (by decide) (by decide) (by decide) (by decide) hk h

set_option maxRecDepth 4000 in
private theorem no_seventh {k : ℕ} (hk : 1 < k) (h : Power 7 k) : a k ≠ b k :=
  no_power_agreement (e := 7) (m := 127) (by decide) (by decide) (by decide)
    (by decide +kernel) hk h

private abbrev CompositeCase (k : ℕ) : Prop := Odd k ∧ ¬ k.Prime ∧
  (¬ ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ e ∧ k = p ^ e)

/-- The remaining squarefree composites. -/
def H1 : Prop := ∀ k : ℕ, CompositeCase k → 1 < k → Squarefree k → a k ≠ b k

/-- The remaining composites with a repeated prime factor after excluding powers of exponents 2, 3 and 7. -/
def H2 : Prop := ∀ k : ℕ, CompositeCase k → 1 < k → ¬ Squarefree k →
  ¬ Power 2 k → ¬ Power 3 k → ¬ Power 7 k → a k ≠ b k

theorem main : H1 → H2 → OMA.R_oeis_a364297_R1.H1 := by
  intro squarefree repeated k odd composite notPrimePower
  by_cases one : k = 1
  · subst k
    have b1 : b 1 = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.sInf_le ⟨1, by simp [shift]⟩
    have b2 : 0 < b 2 := by
      apply Nat.pos_of_ne_zero
      intro z
      have mem := Nat.sInf_mem (s := {x : ℕ | ∃ j : ℕ, shift^[j] x = 2}) ⟨2, 0, rfl⟩
      change ∃ j : ℕ, shift^[j] (b 2) = 2 at mem
      obtain ⟨j, hj⟩ := mem
      rw [z] at hj
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [Function.iterate_succ_apply'] at hj
        have h := shift_odd (shift^[j] 0)
        rw [hj] at h
        exact (by decide : ¬ Odd 2) h
    have hg : g 1 = 2 := by norm_num [g]
    simpa only [a, hg, b1] using b2.ne'
  · have size : 1 < k := by obtain ⟨j, hj⟩ := odd; omega
    have hctx : CompositeCase k := ⟨odd, composite, notPrimePower⟩
    by_cases sq : Power 2 k
    · exact no_square size sq
    by_cases cube : Power 3 k
    · exact no_cube size cube
    by_cases seventh : Power 7 k
    · exact no_seventh size seventh
    by_cases sf : Squarefree k
    · exact squarefree k hctx size sf
    · exact repeated k hctx size sf sq cube seventh

end OMA.R_oeis_a364297_R1_H1_R1
