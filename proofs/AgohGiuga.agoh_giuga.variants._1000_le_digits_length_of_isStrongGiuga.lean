import FormalConjectures.Wikipedia.AgohGiuga

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/857317f8ff235edc167ac585df4013b58ff6970c/proofs/AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga.lean
/-
The elementary characterization below is adapted from the previous proof on main,
commit e865cf52eeab6a0faf5a5b7e6da1a576eec03b8d by futurum-dev (Claude Opus 5.5).
The original proof was contributed by Minimisthupper in PR #1359.
The numerical step here uses binary branching on a list of candidate prime
factors. Inclusion removes candidates forbidden by the normal-set property.
-/

namespace AgohGiugaDigits1000

open scoped Nat

/- ### Part 1: Giuga's elementary characterization of strong Giuga numbers -/

-- Remove just the zero term before applying the finite-field power sum identity.
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/Finite/Basic.lean
open Finset in
private lemma sum_pow_zmod {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) :
    ∑ x : ZMod p, x ^ k = if p - 1 ∣ k then -1 else 0 := by
  let embedUnits : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map embedUnits = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, embedUnits] using! isUnit_iff_ne_zero
  calc
    ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k := by simp [embedUnits, ← hmap, univ.sum_map embedUnits]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]

private lemma sum_Ioo_zmod_eq {a p : ℕ} (ha : 1 < a) (hp : p ∣ a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      ((a / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
  have ha1 : a - 1 ≠ 0 := by omega
  have hIoo : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
    rw [Finset.range_eq_Ico]
    have hsub : Finset.Ioo 0 a = (Finset.Ico 0 a).erase 0 := by
      ext x
      simp [Finset.mem_Ioo, Finset.mem_erase]
      omega
    rw [hsub]
    have h0 : (0 : ℕ) ∈ Finset.Ico 0 a := by simp; omega
    rw [← Finset.add_sum_erase _ _ h0, zero_pow ha1, zero_add]
  rw [hIoo, Nat.cast_sum]
  have hp0 := Nat.pos_of_dvd_of_pos hp (show 0 < a by omega)
  obtain ⟨m, hm⟩ := hp
  rw [show a / p = m by rw [hm, Nat.mul_div_cancel_left _ hp0]]
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.range (p * n), ((i : ℕ) : ZMod p) ^ (a - 1) =
        (n : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.cast_add, Nat.cast_mul]
  simpa [hm] using hsum m

private lemma sum_range_zmod_eq_univ (p k : ℕ) [NeZero p] :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    have := congr_arg ZMod.val h
    simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using this
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

private lemma strongGiuga_props {a : ℕ} (ha : AgohGiuga.IsStrongGiuga a) :
    (1 < a) ∧
    (Squarefree a) ∧
    (∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p) ∧
    (∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1)) ∧
    (a + 1 ≤ ∑ p ∈ a.primeFactors, a / p) := by
  obtain ⟨hcomp, hdvd_sum⟩ := ha
  have ha1 : 1 < a := hcomp.1
  have ha_not_prime : ¬ a.Prime := hcomp.2
  have ha0 : a ≠ 0 := by omega
  have h1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ (a / p - 1) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hzero : ((1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hdvd_sum)
    rw [Nat.cast_add, Nat.cast_one, sum_Ioo_zmod_eq ha1 hpa, sum_range_zmod_eq_univ,
      sum_pow_zmod (p := p) (k := a - 1) (by omega)] at hzero
    have hpm1 : (p - 1) ∣ (a - 1) := by
      by_contra hnot
      rw [if_neg hnot, mul_zero, add_zero] at hzero
      exact one_ne_zero hzero
    refine ⟨hpm1, ?_⟩
    rw [if_pos hpm1] at hzero
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have hcast : ((a / p - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hap_pos, Nat.cast_one]
      linear_combination -hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hpm1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) := fun p hp => (h1 p hp).1
  have hgiuga : ∀ p ∈ a.primeFactors, p ∣ (a / p - 1) := fun p hp => (h1 p hp).2
  have hsq : Squarefree a := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpa : p ∣ a := (dvd_mul_left p p).trans (by simpa [sq] using hp2)
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    have hdiv1 : p ∣ a / p - 1 := hgiuga p hmem
    have hdiv2 : p ∣ a / p := by
      obtain ⟨k, hk⟩ := hp2
      have : a / p = p * k := by
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨k, this⟩
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have : p ∣ 1 := by
      have hsub := Nat.dvd_sub hdiv2 hdiv1
      rwa [Nat.sub_sub_self hap_pos] at hsub
    exact hp.not_dvd_one this
  have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hcard2 : 2 ≤ a.primeFactors.card := by
    by_contra hlt
    have hlt' : a.primeFactors.card < 2 := Nat.lt_of_not_ge hlt
    interval_cases hc : a.primeFactors.card
    · rw [Finset.card_eq_zero] at hc
      rw [hc, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hmem : p ∈ a.primeFactors := by rw [hp]; simp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
      rw [hp, Finset.prod_singleton] at hprod
      exact ha_not_prime (hprod ▸ hprime)
  have hnorm : ∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_am1 : p ∣ a - 1 := hpq.trans (hpm1 q hq)
    have : p ∣ 1 := by
      have := Nat.dvd_sub hp_a hp_am1
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hp_prime.not_dvd_one this
  have hodd_all : ∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      rintro rfl
      obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne (show 1 < a.primeFactors.card from hcard2) 2
      have := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left hne
      exact hnorm 2 hp q hq (by omega)
    exact ⟨prime.eq_two_or_odd.resolve_left ne, by have := prime.two_le; omega⟩
  have hsum_ge : a + 1 ≤ ∑ p ∈ a.primeFactors, a / p := by
    have hge2 : 2 ≤ ∑ p ∈ a.primeFactors, a / p := by
      calc
        _ ≤ a.primeFactors.card := hcard2
        _ = ∑ _ ∈ a.primeFactors, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp =>
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
            (Nat.prime_of_mem_primeFactors hp).pos
    set M := (∑ p ∈ a.primeFactors, a / p) - 1
    have hM_pos : 0 < M := by omega
    have hM_dvd : a ∣ M := by
      rw [← hprod, Nat.prod_primeFactors_dvd_iff hM_pos.ne']
      intro q hq
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_, hM_pos.ne'⟩
      have hsplit : ∑ p ∈ a.primeFactors, a / p = a / q + ∑ p ∈ a.primeFactors.erase q, a / p :=
        (Finset.add_sum_erase _ _ hq).symm
      have haq_pos : 1 ≤ a / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
        (Nat.prime_of_mem_primeFactors hq).pos
      have hM_eq : M = (a / q - 1) + ∑ p ∈ a.primeFactors.erase q, a / p := by
        dsimp [M]; rw [hsplit]; omega
      rw [hM_eq]
      refine dvd_add (hgiuga q hq) (Finset.dvd_sum fun p hp => ?_)
      have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ a.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_ne
      have hpq : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨k, hk⟩ := hpq
      refine ⟨k, ?_⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
    have ha_le_M : a ≤ M := Nat.le_of_dvd hM_pos hM_dvd
    omega
  exact ⟨ha1, hsq, hodd_all, hnorm, hsum_ge⟩

-- A partial sieve suffices: extra composites can only enlarge the search bound.
private def isCandOdd (n : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23].all fun d => n == d || n % d != 0

private lemma isCandOdd_of_prime {p : ℕ} (hp : p.Prime) : isCandOdd p = true := by
  rw [isCandOdd, List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by simp at hd; omega
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases h : p % d = 0
  · exact Or.inl ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)).resolve_left
      (by omega)).symm
  · exact Or.inr h

-- Charge each prime its integer binary logarithm. Scaling the reciprocal by
-- the cutoff times its floor logarithm makes the residual weight vanish thereafter.
private def LAM : ℕ := 25300
private def TARGET_L : ℕ := 3340
private def BUDGET : ℕ := LAM - TARGET_L

private def weightOf (p : ℕ) : ℕ := (LAM + (p - 1)) / p - Nat.log 2 p

private lemma weightOf_eq_zero_of_ge {p : ℕ} (hp : 2300 ≤ p) : weightOf p = 0 := by
  have hlog : 11 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  have hc : (LAM + (p - 1)) / p < 12 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold LAM
    omega
  unfold weightOf
  omega

private lemma lam_le_mul_eval_add_weight {p : ℕ} (hp : 1 ≤ p) :
    LAM ≤ p * (Nat.log 2 p + weightOf p) := by
  have hmod := Nat.div_add_mod (LAM + (p - 1)) p
  have hlt := Nat.mod_lt (LAM + (p - 1)) (by omega : 0 < p)
  apply le_trans (show LAM ≤ p * ((LAM + (p - 1)) / p) by omega)
  exact Nat.mul_le_mul_left _ (by unfold weightOf; omega)

private lemma digits_of_weight_bound {a : ℕ}
    (ha : AgohGiuga.IsStrongGiuga a)
    (hw : ∑ p ∈ a.primeFactors.filter (· < 2300), weightOf p ≤ BUDGET) :
    1001 ≤ (Nat.digits 10 a).length := by
  obtain ⟨ha1, hsq, hodd, _, hsum_ge⟩ := strongGiuga_props ha
  set S := a.primeFactors
  have hprod : ∏ p ∈ S, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hw_all : ∑ p ∈ S, weightOf p ≤ BUDGET := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (· < 2300) weightOf).symm
    have hzero : ∑ p ∈ S.filter (fun x => ¬ x < 2300), weightOf p = 0 :=
      Finset.sum_eq_zero fun p hp => weightOf_eq_zero_of_ge (by
        have := (Finset.mem_filter.mp hp).2; omega)
    rw [hsplit, hzero, add_zero]
    exact hw
  have hterm : ∀ p ∈ S, LAM * (a / p) ≤ a * (Nat.log 2 p + weightOf p) := by
    intro p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (a / p) = a := Nat.mul_div_cancel' hpa
    calc
      LAM * (a / p) ≤ (p * (Nat.log 2 p + weightOf p)) * (a / p) :=
        Nat.mul_le_mul_right _ (lam_le_mul_eval_add_weight (by omega))
      _ = (p * (a / p)) * (Nat.log 2 p + weightOf p) := by ring
      _ = a * (Nat.log 2 p + weightOf p) := by rw [hmul]
  have htot : a * LAM ≤ a * (∑ p ∈ S, Nat.log 2 p + ∑ p ∈ S, weightOf p) := by
    calc
      _ = LAM * a := Nat.mul_comm _ _
      _ ≤ LAM * ∑ p ∈ S, a / p := Nat.mul_le_mul_left _ (Nat.le_of_succ_le hsum_ge)
      _ ≤ _ := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum hterm
  have hlog : TARGET_L ≤ ∑ p ∈ S, Nat.log 2 p := by
    have hbudget := Nat.le_of_mul_le_mul_left htot (by omega)
    unfold BUDGET at hw_all
    have htarget : TARGET_L ≤ LAM := by decide
    omega
  change 1000 < (Nat.digits 10 a).length
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) a).mpr
  calc
    10 ^ 1000 ≤ 2 ^ TARGET_L := by decide +kernel
    _ ≤ 2 ^ (∑ p ∈ S, Nat.log 2 p) := Nat.pow_le_pow_right (by decide) hlog
    _ = ∏ p ∈ S, 2 ^ Nat.log 2 p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp =>
      Nat.pow_log_le_self _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ = a := hprod

private def candidates : List ℕ :=
  ((List.range 1149).map (fun i => 2 * i + 3)).filter isCandOdd

private def branchBound : ℕ → List ℕ → ℕ
  | 0, ps => (ps.map weightOf).sum
  | _ + 1, [] => 0
  | d + 1, p :: ps =>
    max (branchBound d ps)
      (weightOf p + branchBound d (ps.filter (fun q => (q - 1) % p != 0)))

private lemma sum_le_list (ps : List ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ ps) :
    ∑ p ∈ S, weightOf p ≤ (ps.map weightOf).sum := by
  induction ps generalizing S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 (by simpa using hS)
    simp [this]
  | cons p ps ih =>
    by_cases hp : p ∈ S
    · rw [← Finset.add_sum_erase S weightOf hp]
      exact Nat.add_le_add_left (ih _ fun q hq =>
        (List.mem_cons.1 (hS q (Finset.mem_of_mem_erase hq))).resolve_left
          (Finset.ne_of_mem_erase hq)) _
    · have h := ih S fun q hq =>
        (List.mem_cons.1 (hS q hq)).resolve_left (fun eq => hp (eq ▸ hq))
      simpa only [List.map_cons, List.sum_cons] using h.trans (Nat.le_add_left _ _)

private lemma branch_sound (d : ℕ) (ps : List ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ ps)
    (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q - 1) :
    ∑ p ∈ S, weightOf p ≤ branchBound d ps := by
  induction d generalizing ps S with
  | zero => exact sum_le_list ps S hS
  | succ d ih =>
    cases ps with
    | nil =>
      exact sum_le_list [] S hS
    | cons p ps =>
      by_cases hp : p ∈ S
      · rw [← Finset.add_sum_erase S weightOf hp]
        refine (Nat.add_le_add_left (ih _ _ ?_ ?_) _).trans (le_max_right _ _)
        · intro q hq
          have hqS := Finset.mem_of_mem_erase hq
          refine List.mem_filter.2 ⟨?_, ?_⟩
          · exact (List.mem_cons.1 (hS q hqS)).resolve_left (Finset.ne_of_mem_erase hq)
          · simpa only [bne_iff_ne] using
              (fun h => hn p hp q hqS (Nat.dvd_of_mod_eq_zero h) : (q - 1) % p ≠ 0)
        · exact fun q hq r hr => hn q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
      · exact (ih ps S (fun q hq =>
          (List.mem_cons.1 (hS q hq)).resolve_left (fun eq => hp (eq ▸ hq))) hn).trans
          (le_max_left _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma branch_computation : branchBound 7 candidates ≤ BUDGET := by
  decide +kernel

theorem digits_ge_1000 (a : ℕ) (ha : AgohGiuga.IsStrongGiuga a) :
    1001 ≤ (Nat.digits 10 a).length := by
  obtain ⟨_, _, hodd, hnorm, _⟩ := strongGiuga_props ha
  apply digits_of_weight_bound ha
  refine (branch_sound 7 candidates _ ?_ ?_).trans branch_computation
  · intro p hp
    obtain ⟨hpa, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpodd, hp3⟩ := hodd p hpa
    refine List.mem_filter.2 ⟨?_, isCandOdd_of_prime (Nat.prime_of_mem_primeFactors hpa)⟩
    refine List.mem_map.2 ⟨(p - 3) / 2, List.mem_range.2 (by omega), by omega⟩
  · exact fun p hp q hq => hnorm p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1

end AgohGiugaDigits1000

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga :=
  fun a ha => Nat.le_trans (by decide : 1000 ≤ 1001) (AgohGiugaDigits1000.digits_ge_1000 a ha)
