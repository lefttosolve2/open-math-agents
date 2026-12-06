import OMAStatements.S_mo_500169
import Mathlib

/-!
# Proof of mo-500169

Verifies `H p t = (-1) ^ ((p - 1) / 2) * H p (1 - t)` for all odd primes `p < 100` and
all `t : ZMod p`. Proves soundness of a linear-time iterative evaluator `evalH` for
`H p (t : ZMod p)` via `Nat.choose_succ_right_eq`, reduces `p < 100 ∧ p.Prime ∧ p ≠ 2`
to the 24 odd primes `< 100` by `decide`, and checks all residues `t < p` across four
fast kernel `rfl` blocks.
-/

open OMA.S_mo_500169

private def evalHGo (p t m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc % p
  | count + 1, k, binom, tpow, acc =>
      let term := (((binom % p) * (binom % p)) % p * tpow) % p
      let nextBinom := binom * (m - k) / (k + 1)
      let nextTpow := (tpow * t) % p
      evalHGo p t m count (k + 1) nextBinom nextTpow ((acc + term) % p)

private lemma evalHGo_cast (p t m : ℕ) :
    ∀ count k acc,
      (evalHGo p t m count k (m.choose k) (t ^ k % p) acc : ZMod p) =
        (acc : ZMod p) + ∑ j ∈ Finset.Ico k (k + count),
          ((m.choose j : ℕ) : ZMod p) ^ 2 * (t : ZMod p) ^ j := by
  intro count
  induction count with
  | zero =>
      intro k acc
      simp [evalHGo]
  | succ count ih =>
      intro k acc
      rw [evalHGo]
      have hbin : m.choose k * (m - k) / (k + 1) = m.choose (k + 1) := by
        rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
      have htpow : t ^ k % p * t % p = t ^ (k + 1) % p := by
        rw [pow_succ, Nat.mod_mul_mod]
      have ih' := ih (k + 1)
        ((acc + ((m.choose k % p) * (m.choose k % p) % p * (t ^ k % p)) % p) % p)
      rw [hbin, htpow, ih']
      have hsplit : Finset.Ico k (k + (count + 1)) =
          insert k (Finset.Ico (k + 1) (k + 1 + count)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hk_nmem : k ∉ Finset.Ico (k + 1) (k + 1 + count) := by
        simp [Finset.mem_Ico]
      rw [hsplit, Finset.sum_insert hk_nmem]
      push_cast [ZMod.natCast_mod]
      ring

private lemma evalH_cast (p t : ℕ) :
    (evalHGo p t ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 1 0 : ZMod p) =
      H p (t : ZMod p) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 := evalHGo_cast 0 t ((0 - 1) / 2) ((0 - 1) / 2 + 1) 0 0
    simp only [Nat.choose_zero_right, pow_zero, zero_add, Nat.cast_zero, Nat.mod_zero] at h0
    simpa [H, Finset.range_eq_Ico] using h0
  · rcases eq_or_ne p 1 with rfl | hp1
    · have : Subsingleton (ZMod 1) := inferInstance
      exact Subsingleton.elim _ _
    · have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have h0 := evalHGo_cast p t ((p - 1) / 2) ((p - 1) / 2 + 1) 0 0
      simp only [Nat.choose_zero_right, pow_zero, hmod, zero_add, Nat.cast_zero] at h0
      rw [h0]
      simp only [H, Finset.range_eq_Ico, Nat.cast_pow]

private def checkOne (p t : ℕ) : Bool :=
  let m := (p - 1) / 2
  let lhs := evalHGo p t m (m + 1) 0 1 1 0
  let s := (p + 1 - t) % p
  let rhsBase := evalHGo p s m (m + 1) 0 1 1 0
  let rhs := if m % 2 == 0 then rhsBase else (p - rhsBase % p) % p
  lhs % p == rhs % p

private def checkPrime (p : ℕ) : Bool :=
  (List.range p).all (checkOne p)

private lemma checkOne_sound (p t : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ht : t < p) (hc : checkOne p t = true) :
    H p (t : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) * H p (1 - (t : ZMod p)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2_le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hs_cast : (((p + 1 - t) % p : ℕ) : ZMod p) = 1 - (t : ZMod p) := by
    rw [ZMod.natCast_mod]
    have hle : t ≤ p + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    simp
  rw [← evalH_cast p t, ← hs_cast, ← evalH_cast p ((p + 1 - t) % p)]
  simp only [checkOne, beq_iff_eq] at hc
  have hmod_eq : (evalHGo p t ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 1 0 : ZMod p) =
      ((if (p - 1) / 2 % 2 = 0 then
          evalHGo p ((p + 1 - t) % p) ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 1 0
        else
          (p - evalHGo p ((p + 1 - t) % p) ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 1 0 % p) % p : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_mod (n := p), hc, ZMod.natCast_mod]
  rw [hmod_eq]
  set r := evalHGo p ((p + 1 - t) % p) ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 1 0
  have hm_pow : (-1 : ZMod p) ^ ((p - 1) / 2) =
      if (p - 1) / 2 % 2 = 0 then 1 else -1 := by
    rw [← Nat.div_add_mod ((p - 1) / 2) 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one ((p - 1) / 2) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hm_pow]
  rcases Nat.mod_two_eq_zero_or_one ((p - 1) / 2) with h0 | h1
  · simp [h0]
  · simp only [h1, one_ne_zero, ↓reduceIte, neg_mul, one_mul]
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt r hp_pos).le, ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub]

private lemma checkPrime_sound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hc : checkPrime p = true) :
    ∀ t : ZMod p, H p t = (-1) ^ ((p - 1) / 2) * H p (1 - t) := by
  intro t
  have hc' : ∀ k ∈ List.range p, checkOne p k = true := by
    simpa [checkPrime, List.all_eq_true] using hc
  have ht_lt : t.val < p := ZMod.val_lt t
  have h1 := checkOne_sound p t.val hp2 ht_lt (hc' t.val (List.mem_range.mpr ht_lt))
  simpa [ZMod.natCast_zmod_val] using h1

private lemma check_b1 : [3, 5, 7, 11, 13, 17, 19, 23].all checkPrime = true := by decide +kernel
private lemma check_b2 : [29, 31, 37, 41, 43, 47].all checkPrime = true := by decide +kernel
private lemma check_b3 : [53, 59, 61, 67, 71].all checkPrime = true := by decide +kernel
private lemma check_b4 : [73, 79, 83, 89, 97].all checkPrime = true := by decide +kernel

private lemma odd_primes_lt_100 (p : ℕ) (hp100 : p < 100) (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23] ++ [29, 31, 37, 41, 43, 47] ++
      [53, 59, 61, 67, 71] ++ [73, 79, 83, 89, 97]) := by
  have hmem : p ∈ (Finset.range 100).filter (fun n => n.Prime ∧ n ≠ 2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp100, hp, hp2⟩
  have heq : (Finset.range 100).filter (fun n => n.Prime ∧ n ≠ 2) =
      ([3, 5, 7, 11, 13, 17, 19, 23] ++ [29, 31, 37, 41, 43, 47] ++
        [53, 59, 61, 67, 71] ++ [73, 79, 83, 89, 97]).toFinset := by
    decide
  rw [heq, List.mem_toFinset] at hmem
  exact hmem

theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp100 hp hp2 t
  haveI : Fact p.Prime := ⟨hp⟩
  refine checkPrime_sound p hp2 ?_ t
  have hmem := odd_primes_lt_100 p hp100 hp hp2
  simp only [List.mem_append] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact (List.all_eq_true.mp check_b1) p h
  · exact (List.all_eq_true.mp check_b2) p h
  · exact (List.all_eq_true.mp check_b3) p h
  · exact (List.all_eq_true.mp check_b4) p h
