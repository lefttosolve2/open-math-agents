import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1:
any unitary perfect number with sole odd squared prime 3 and v_2(n), v_3(n) >= 10
is divisible by 35.
Credit: @rterzini
-/

namespace OMA.Erdos1052Div35

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound exists_child two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3 (closure_and_uniqueness)

private def gridVal (x : ℕ × ℕ) : ℕ := 2 ^ (x.1 + 1) * 3 ^ x.2 - 1

private def boxComps : List (ℕ × ℕ × ℕ) :=
  [(0, 4, 7), (0, 5, 5), (0, 6, 31), (1, 2, 5), (1, 4, 17), (1, 6, 5), (2, 3, 5), (2, 5, 29),
   (2, 6, 7), (2, 7, 5), (3, 0, 3), (3, 2, 11), (3, 4, 5), (3, 5, 13), (3, 6, 107), (3, 7, 11),
   (4, 1, 5), (4, 2, 7), (4, 5, 5), (4, 7, 47), (5, 0, 3), (5, 2, 5), (5, 3, 11), (5, 4, 71),
   (5, 6, 5), (6, 3, 5), (6, 4, 7), (6, 5, 19), (6, 6, 23), (6, 7, 5), (7, 0, 3), (7, 1, 13),
   (7, 2, 7), (7, 4, 5), (7, 6, 431), (7, 7, 13), (8, 0, 7), (8, 1, 5), (8, 2, 17), (8, 3, 23),
   (8, 4, 113), (8, 5, 5), (8, 6, 7), (8, 7, 523), (9, 0, 3), (9, 1, 37), (9, 2, 5), (9, 4, 7),
   (9, 5, 11), (9, 6, 5), (9, 7, 23), (10, 0, 23), (10, 2, 7), (10, 3, 5), (10, 6, 17),
   (10, 7, 5), (11, 0, 3), (11, 1, 11), (11, 2, 191), (11, 3, 13), (11, 4, 5), (11, 6, 7),
   (11, 7, 1367)]

private def tblNo5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 2, 12469, 10000), (11, 4, 11229, 10000), (13, 6, 1091, 1000), (17, 3, 27, 25),
   (23, 4, 211, 200), (31, 2, 1317, 1250), (43, 4, 10293, 10000), (47, 4, 2567, 2500),
   (53, 3, 5143, 5000), (61, 5, 5103, 5000), (67, 4, 51, 50), (103, 3, 1013, 1000),
   (137, 3, 1011, 1000), (257, 2, 10059, 10000), (281, 2, 5027, 5000)]

private def tblNo7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 3, 6581, 5000), (11, 4, 701, 625), (17, 4, 21561, 20000), (19, 2, 1371, 1250),
   (23, 5, 21091, 20000), (31, 2, 10521, 10000), (37, 2, 20839, 20000), (43, 5, 10281, 10000),
   (47, 5, 20527, 20000), (53, 3, 20541, 20000), (61, 6, 637, 625), (67, 5, 20363, 20000),
   (71, 3, 20379, 20000), (73, 18, 2029, 2000), (101, 13, 4043, 4000), (107, 4, 4047, 4000),
   (127, 4, 10099, 10000), (137, 3, 5053, 5000), (191, 7, 503, 500), (211, 2, 126, 125),
   (257, 5, 10047, 10000), (281, 3, 20099, 20000), (283, 4, 4019, 4000), (383, 3, 20079, 20000),
   (401, 4, 20063, 20000), (421, 3, 627, 625), (431, 3, 2007, 2000), (487, 3, 4011, 4000),
   (547, 2, 4013, 4000), (641, 2, 20047, 20000), (761, 2, 501, 500), (1093, 2, 5007, 5000),
   (1123, 2, 20027, 20000)]

private def lookupPair (tbl : List (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) : ℕ × ℕ :=
  match tbl.find? (fun e => e.1 == q) with
  | some (_, _, num, den) => (num, den)
  | none => (q + 1, q - 1)

private def betaTbl (tbl : List (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) : ℚ :=
  let pr := lookupPair tbl q
  (pr.1 : ℚ) / (pr.2 : ℚ)

private def hasDivisor (p : ℕ) : Bool :=
  (List.range 51).any (fun d => decide (2 ≤ d ∧ d < p ∧ p % d = 0))

private def hasSmallFactor (n q : ℕ) : Bool :=
  (List.range (min q 20)).any (fun k => decide (5 ≤ k ∧ k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ n % k = 0))

private def checkEntry (forbid : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (q, M, num, den) := e
  decide (5 ≤ q ∧ 0 < M ∧ 0 < den ∧
    (q + 1) * den ≤ q * num ∧
    num * (q - 1) ≤ (q + 1) * den ∧
    (q + 1) * (2 * M * q) * den ≤ q * (2 * M * q - 2) * num) &&
  (List.range M).all (fun m =>
    if m == 0 then true
    else
      let p := 2 * m * q - 1
      hasDivisor p || decide ((p + 1) % forbid = 0) || hasSmallFactor (p + 1) q ||
      (let pr := lookupPair tbl p
       decide ((q + 1) * pr.1 * den ≤ q * pr.2 * num)))

private def checkTable (forbid : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  tbl.all (checkEntry forbid tbl)

private def isCompWit (x : ℕ × ℕ) : Bool :=
  match boxComps.find? (fun c => c.1 == x.1 && c.2.1 == x.2) with
  | some (_, _, d) => decide (1 < d ∧ d < gridVal x ∧ gridVal x % d = 0)
  | none => false

private def boxFactor (forbid : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ)) (x : ℕ × ℕ) : ℕ × ℕ :=
  let p := gridVal x
  if decide (p ≤ 3 ∨ p = forbid) || isCompWit x then (1, 1)
  else lookupPair tbl p

private def boxCoords : List (ℕ × ℕ) :=
  (List.range 12).flatMap (fun i => (List.range 8).map (fun j => (i, j)))

private def checkBoxProd (forbid : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let num := (boxCoords.map (fun x => (boxFactor forbid tbl x).1)).prod
  let den := (boxCoords.map (fun x => (boxFactor forbid tbl x).2)).prod
  decide (num * 1000 < den * 1990)

private lemma checkTable_no5 : checkTable 5 tblNo5 = true := by decide
private lemma checkTable_no7 : checkTable 7 tblNo7 = true := by decide
private lemma checkBoxProd_no5 : checkBoxProd 5 tblNo5 = true := by decide
private lemma checkBoxProd_no7 : checkBoxProd 7 tblNo7 = true := by decide

private lemma not_prime_of_hasDivisor {p : ℕ} (h : hasDivisor p = true) : ¬ p.Prime := by
  simp only [hasDivisor, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, _, hd2, hdp, hmod⟩
  intro hp
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma not_prime_of_isCompWit {x : ℕ × ℕ} (h : isCompWit x = true) : ¬ (gridVal x).Prime := by
  dsimp only [isCompWit] at h
  cases hf : boxComps.find? (fun c => c.1 == x.1 && c.2.1 == x.2) with
  | none =>
    rw [hf] at h
    simp only at h
    exact False.elim (Bool.false_ne_true h)
  | some c =>
    rw [hf] at h
    rcases c with ⟨ci, cj, d⟩
    simp only [decide_eq_true_eq] at h
    intro hp
    have hdvd : d ∣ gridVal x := Nat.dvd_of_mod_eq_zero h.2.2
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma exists_small_prime_of_hasSmallFactor {n q : ℕ} (h : hasSmallFactor n q = true) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r < q ∧ r ∣ n := by
  simp only [hasSmallFactor, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨k, hkq, hk5, hk2, hk3, hmod⟩
  have hkq' : k < q := lt_of_lt_of_le hkq (Nat.min_le_left q 20)
  have hkn : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
  let r := k.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ k := Nat.minFac_dvd k
  have hrle : r ≤ k := Nat.le_of_dvd (by omega) hrk
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrk
    exact hk2 (Nat.mod_eq_zero_of_dvd hrk)
  have hr3 : r ≠ 3 := by
    intro h
    rw [h] at hrk
    exact hk3 (Nat.mod_eq_zero_of_dvd hrk)
  exact ⟨r, hrp, hr2, hr3, lt_of_le_of_lt hrle hkq', hrk.trans hkn⟩

private lemma beta_bounds {forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true) {q : ℕ} (hq : 5 ≤ q) :
    1 + 1 / (q : ℚ) ≤ betaTbl tbl q ∧ betaTbl tbl q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  dsimp only [betaTbl, lookupPair]
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (5 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  cases hf : tbl.find? (fun e => e.1 == q) with
  | none =>
    simp only
    have h1 : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp [hq0.ne']
    have hqsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hqsub, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, le_rfl⟩
    rw [h1, div_le_div_iff₀ hq0 hq1]
    nlinarith
  | some e =>
    rcases e with ⟨eq', M, num, den⟩
    simp only
    have hmem : (eq', M, num, den) ∈ tbl := List.mem_of_find?_eq_some hf
    have heq : eq' = q := by simpa using List.find?_some hf
    subst heq
    have hent : checkEntry forbid tbl (eq', M, num, den) = true :=
      (List.all_eq_true.mp hchk) _ hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hent
    obtain ⟨⟨_, _, hden, hlo, hhi, _⟩, _⟩ := hent
    have hden0 : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
    have h1 : 1 + 1 / (eq' : ℚ) = ((eq' : ℚ) + 1) / (eq' : ℚ) := by field_simp [hq0.ne']
    constructor
    · rw [h1, div_le_div_iff₀ hq0 hden0]
      have hcast : (((eq' + 1) * den : ℕ) : ℚ) ≤ ((eq' * num : ℕ) : ℚ) := by exact_mod_cast hlo
      push_cast at hcast
      linarith
    · rw [div_le_div_iff₀ hden0 hq1]
      have hcast : ((num * (eq' - 1) : ℕ) : ℚ) ≤ (((eq' + 1) * den : ℕ) : ℚ) := by exact_mod_cast hhi
      have hsub : ((eq' - 1 : ℕ) : ℚ) = (eq' : ℚ) - 1 := Nat.cast_sub (by omega)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
      exact hcast

private lemma beta_den_pos {forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true) {q : ℕ} (hq : 4 ≤ q) :
    0 < (lookupPair tbl q).2 := by
  dsimp only [lookupPair]
  cases hf : tbl.find? (fun e => e.1 == q) with
  | none => dsimp; omega
  | some e =>
    rcases e with ⟨eq', M, num, den⟩
    have hmem : (eq', M, num, den) ∈ tbl := List.mem_of_find?_eq_some hf
    have hent : checkEntry forbid tbl (eq', M, num, den) = true :=
      (List.all_eq_true.mp hchk) _ hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hent
    exact hent.1.2.2.1

private lemma beta_step {forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true)
    {g : ℕ → ℕ}
    (hg_prop : ∀ p : ℕ, g p ∣ p + 1 ∧
      (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ ({3} : Finset ℕ)) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) → c ∣ p + 1 → g p ≤ c))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hg5 : 5 ≤ g p) (hg_prime : (g p).Prime)
    (hforb : ¬ forbid ∣ p + 1) :
    (1 + 1 / ((g p : ℕ) : ℚ)) * betaTbl tbl p ≤ betaTbl tbl (g p) := by
  set q := g p with hq_def
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : q ≠ 2 := by omega
  have hp2 : p ≠ 2 := by omega
  have h2q : 2 * q ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hg_prime).mpr (Ne.symm hq2)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 (hg_prop p).1
  obtain ⟨m, hm⟩ := h2q
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  have hp_eq : p = 2 * m * q - 1 := by
    have : 2 * m * q = p + 1 := by linarith
    omega
  have h1q : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp [hq0.ne']
  have hbp_le : betaTbl tbl p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (beta_bounds hchk hp5).2
  conv_rhs => dsimp only [betaTbl, lookupPair]
  cases hf : tbl.find? (fun e => e.1 == q) with
  | none =>
    simp only
    have hqsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hqsub, Nat.cast_add, Nat.cast_one]
    have h2le : 2 * q ≤ p + 1 := two_mul_le hg_prime hq2 hp hp2 (hg_prop p).1
    have hstep_std : (1 + 1 / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
        linarith
      have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
        have : (5 : ℚ) ≤ q := by exact_mod_cast hg5
        linarith
      have h2leQ : 2 * (q : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2le
      rw [h1q, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq0 hp1) hq1]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hbp_le (by positivity)).trans hstep_std
  | some e =>
    rcases e with ⟨eq', M, num, den⟩
    simp only
    have hmem : (eq', M, num, den) ∈ tbl := List.mem_of_find?_eq_some hf
    have heq : eq' = q := by simpa using List.find?_some hf
    rw [heq] at hmem
    have hent : checkEntry forbid tbl (q, M, num, den) = true :=
      (List.all_eq_true.mp hchk) _ hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hent
    obtain ⟨⟨_, hM, hden, _, _, htail⟩, hall⟩ := hent
    have hden0 : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
    by_cases hmM : m < M
    · have hrow := hall m hmM
      have hm0 : (m == 0) = false := by
        rw [beq_eq_false_iff_ne]
        omega
      rw [if_neg (by simp [hm0])] at hrow
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
      have hp_eq' : 2 * m * q - 1 = p := hp_eq.symm
      rw [hp_eq'] at hrow
      rcases hrow with ((hdiv | hfb) | hsf) | hineq
      · exact False.elim (not_prime_of_hasDivisor hdiv hp)
      · exact False.elim (hforb (Nat.dvd_of_mod_eq_zero hfb))
      · obtain ⟨r, hrp, hr2, hr3, hrq, hrd⟩ := exists_small_prime_of_hasSmallFactor hsf
        have hle := (hg_prop p).2.2.2 r hrp hr2 (by simp [hr3]) hrd
        omega
      · dsimp only [betaTbl]
        have hdp : 0 < (lookupPair tbl p).2 := beta_den_pos hchk (by omega)
        have hdp0 : (0 : ℚ) < ((lookupPair tbl p).2 : ℚ) := by exact_mod_cast hdp
        rw [h1q, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq0 hdp0) hden0]
        have hc : (((q + 1) * (lookupPair tbl p).1 * den : ℕ) : ℚ) ≤ ((q * (lookupPair tbl p).2 * num : ℕ) : ℚ) := by
          exact_mod_cast hineq
        push_cast at hc
        linarith
    · have hgeM : M ≤ m := Nat.le_of_not_lt hmM
      have hp_ge : 2 * M * q - 1 ≤ p := by
        have h1 : 2 * M * q ≤ 2 * m * q := by nlinarith
        omega
      have h2Mq : 10 ≤ 2 * M * q := by nlinarith
      have hmono : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((2 * M * q : ℕ) : ℚ) / ((2 * M * q - 2 : ℕ) : ℚ) := by
        have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
          have : (5 : ℚ) ≤ p := by exact_mod_cast hp5
          linarith
        have ht1 : (0 : ℚ) < ((2 * M * q - 2 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * M * q - 2 by omega)
        rw [div_le_div_iff₀ hp1 ht1]
        have hsub : ((2 * M * q - 2 : ℕ) : ℚ) = ((2 * M * q : ℕ) : ℚ) - 2 := Nat.cast_sub (by omega)
        have hgeQ : ((2 * M * q : ℕ) : ℚ) - 1 ≤ (p : ℚ) := by
          have : ((2 * M * q - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
          rw [Nat.cast_sub (by omega)] at this
          simpa using this
        rw [hsub]
        nlinarith
      have htailQ : (1 + 1 / (q : ℚ)) * (((2 * M * q : ℕ) : ℚ) / ((2 * M * q - 2 : ℕ) : ℚ)) ≤ (num : ℚ) / (den : ℚ) := by
        have ht1 : (0 : ℚ) < ((2 * M * q - 2 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * M * q - 2 by omega)
        rw [h1q, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq0 ht1) hden0]
        have hc : (((q + 1) * (2 * M * q) * den : ℕ) : ℚ) ≤ ((q * (2 * M * q - 2) * num : ℕ) : ℚ) := by
          exact_mod_cast htail
        have hl : (((q + 1) * (2 * M * q) * den : ℕ) : ℚ) = ((q : ℚ) + 1) * ((2 * M * q : ℕ) : ℚ) * (den : ℚ) := by
          push_cast; ring
        have hr : ((q * (2 * M * q - 2) * num : ℕ) : ℚ) = (num : ℚ) * ((q : ℚ) * ((2 * M * q - 2 : ℕ) : ℚ)) := by
          push_cast; ring
        linarith
      have hstep1 : (1 + 1 / (q : ℚ)) * betaTbl tbl p ≤
          (1 + 1 / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hbp_le (by positivity)
      exact hstep1.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans htailQ)

private lemma boxCoords_nodup : boxCoords.Nodup := by decide

private lemma mem_boxCoords_iff (x : ℕ × ℕ) :
    x ∈ boxCoords ↔ x ∈ Finset.range 12 ×ˢ Finset.range 8 := by
  simp only [boxCoords, List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨x.1, hi, x.2, hj, rfl⟩

private lemma box_prod_bound {forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true) (hbox : checkBoxProd forbid tbl = true)
    {S : Finset (ℕ × ℕ)} (hS_sub : S ⊆ Finset.range 12 ×ˢ Finset.range 8)
    (hS_prime : ∀ x ∈ S, (gridVal x).Prime ∧ 5 ≤ gridVal x ∧ gridVal x ≠ forbid) :
    (∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ)) < 1990 / 1000 := by
  have hfac_eq : ∀ x ∈ S, (betaTbl tbl (gridVal x) : ℚ) =
      ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := by
    intro x hx
    obtain ⟨hp, hp5, hne⟩ := hS_prime x hx
    have hcomp : isCompWit x = false := by
      cases hc : isCompWit x
      · rfl
      · exact False.elim (not_prime_of_isCompWit hc hp)
    dsimp only [boxFactor, betaTbl]
    have hcond : (decide (gridVal x ≤ 3 ∨ gridVal x = forbid) || isCompWit x) = false := by
      rw [hcomp, Bool.or_false, decide_eq_false_iff_not]
      omega
    rw [hcond]
    rfl
  have hfac_ge_one : ∀ x ∈ Finset.range 12 ×ˢ Finset.range 8,
      (1 : ℚ) ≤ ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := by
    intro x _
    dsimp only [boxFactor]
    split_ifs with hskip
    · norm_num
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
      have hgt3 : 4 ≤ gridVal x := by omega
      by_cases h4 : gridVal x = 4
      · have hlookup : lookupPair tbl 4 = (5, 3) := by
          dsimp only [lookupPair]
          cases hf : tbl.find? (fun e => e.1 == 4) with
          | none => rfl
          | some e =>
            rcases e with ⟨eq', M, num, den⟩
            have hmem : (eq', M, num, den) ∈ tbl := List.mem_of_find?_eq_some hf
            have heq : eq' = 4 := by simpa using List.find?_some hf
            have hent : checkEntry forbid tbl (eq', M, num, den) = true :=
              (List.all_eq_true.mp hchk) _ hmem
            simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hent
            omega
        rw [h4, hlookup]
        norm_num
      · have h5 : 5 ≤ gridVal x := by omega
        have hb := (beta_bounds hchk h5).1
        have hpos : (0 : ℚ) ≤ 1 / (gridVal x : ℚ) := by positivity
        dsimp only [betaTbl] at hb
        linarith
  have hprod_le : ∏ x ∈ S, betaTbl tbl (gridVal x) ≤
      ∏ x ∈ Finset.range 12 ×ˢ Finset.range 8,
        ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := by
    rw [Finset.prod_congr rfl hfac_eq, ← Finset.prod_sdiff hS_sub]
    have h1 : (1 : ℚ) ≤ ∏ x ∈ (Finset.range 12 ×ˢ Finset.range 8) \ S,
        ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := by
      have hall : ∀ (U : Finset (ℕ × ℕ)), U ⊆ Finset.range 12 ×ˢ Finset.range 8 →
          (1 : ℚ) ≤ ∏ x ∈ U, ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := by
        intro U
        induction U using Finset.cons_induction with
        | empty => intro _; simp
        | cons a s ha ih =>
          intro hsub
          rw [Finset.prod_cons]
          have ha1 := hfac_ge_one a (hsub (Finset.mem_cons_self a s))
          have hs1 := ih (fun x hx => hsub (Finset.mem_cons_of_mem hx))
          calc (1 : ℚ) = 1 * 1 := by norm_num
            _ ≤ _ * _ := mul_le_mul ha1 hs1 (by norm_num) (le_trans (by norm_num) ha1)
      exact hall _ Finset.sdiff_subset
    have h2 : (0 : ℚ) ≤ ∏ x ∈ S,
        ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) :=
      Finset.prod_nonneg (fun x hx => le_trans (by norm_num) (hfac_ge_one x (hS_sub hx)))
    calc ∏ x ∈ S, ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ)
        = 1 * ∏ x ∈ S, ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) := (one_mul _).symm
      _ ≤ (∏ x ∈ (Finset.range 12 ×ˢ Finset.range 8) \ S,
            ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ)) *
          (∏ x ∈ S, ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ)) :=
        mul_le_mul_of_nonneg_right h1 h2
  have hset_eq : boxCoords.toFinset = Finset.range 12 ×ˢ Finset.range 8 := by
    ext x
    rw [List.mem_toFinset, mem_boxCoords_iff]
  have hden_pos : 0 < (boxCoords.map (fun x => (boxFactor forbid tbl x).2)).prod := by
    apply List.prod_pos
    intro d hd
    rw [List.mem_map] at hd
    rcases hd with ⟨x, _, rfl⟩
    dsimp only [boxFactor]
    split_ifs with hskip
    · omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
      exact beta_den_pos hchk (by omega)
  have hprod_eq : ∏ x ∈ Finset.range 12 ×ˢ Finset.range 8,
      ((boxFactor forbid tbl x).1 : ℚ) / ((boxFactor forbid tbl x).2 : ℚ) =
      ((boxCoords.map (fun x => (boxFactor forbid tbl x).1)).prod : ℚ) /
      ((boxCoords.map (fun x => (boxFactor forbid tbl x).2)).prod : ℚ) := by
    rw [Finset.prod_div_distrib, ← hset_eq,
      List.prod_toFinset (f := fun x => ((boxFactor forbid tbl x).1 : ℚ)) boxCoords_nodup,
      List.prod_toFinset (f := fun x => ((boxFactor forbid tbl x).2 : ℚ)) boxCoords_nodup]
    simp only [Nat.cast_list_prod, List.map_map]
    rfl
  have hprod_lt : (∏ x ∈ S, betaTbl tbl (gridVal x)) < (1990 : ℚ) / 1000 := by
    apply lt_of_le_of_lt hprod_le
    rw [hprod_eq]
    dsimp only [checkBoxProd] at hbox
    simp only [decide_eq_true_eq] at hbox
    have hdenQ : (0 : ℚ) < ((boxCoords.map (fun x => (boxFactor forbid tbl x).2)).prod : ℚ) := by
      exact_mod_cast hden_pos
    rw [div_lt_div_iff₀ hdenQ (by norm_num : (0 : ℚ) < 1000)]
    have hboxQ : (((boxCoords.map (fun x => (boxFactor forbid tbl x).1)).prod : ℚ) * 1000) <
        ((boxCoords.map (fun x => (boxFactor forbid tbl x).2)).prod : ℚ) * 1990 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr hbox
    linarith
  have hcast : (∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ)) = ((∏ x ∈ S, betaTbl tbl (gridVal x) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hltR := (Rat.cast_lt (K := ℝ)).mpr hprod_lt
  simpa using hltR

private lemma tail_prod_bound {forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true)
    {S : Finset (ℕ × ℕ)} (hS_out : ∀ x ∈ S, 12 ≤ x.1 ∨ 8 ≤ x.2)
    (hS_ge5 : ∀ x ∈ S, 5 ≤ gridVal x) :
    (∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ)) ≤ 10000 / 9976 := by
  let tailWeight (x : ℕ × ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ x.1 * (1 / 3 : ℝ) ^ x.2
  have geom : ∀ (c : ℝ), 0 ≤ c → c < 1 → ∀ N : ℕ, ∑ i ∈ Finset.range N, c ^ i ≤ (1 - c)⁻¹ := by
    intro c hc0 hc1 N
    rw [← tsum_geometric_of_lt_one hc0 hc1]
    exact (summable_geometric_of_lt_one hc0 hc1).sum_le_tsum _ (fun _ _ => by positivity)
  have grid_sum : ∀ s : Finset (ℕ × ℕ), ∑ x ∈ s, tailWeight x ≤ 6 := by
    intro s
    let M := s.sup Prod.fst + 1
    let N := s.sup Prod.snd + 1
    have hsub : s ⊆ Finset.range M ×ˢ Finset.range N := by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hx))⟩
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [tailWeight]; positivity))
    rw [Finset.sum_product]
    simp only [tailWeight, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := geom (1 / 2) (by norm_num) (by norm_num) M
    have h2 := geom (1 / 3) (by norm_num) (by norm_num) N
    norm_num at h1 h2
    calc
      2 * (∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i) * (∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ j)
          ≤ 2 * 2 * (3 / 2 : ℝ) := by gcongr
      _ = 6 := by norm_num
  have shift_first : ∀ s : Finset (ℕ × ℕ), (∀ x ∈ s, 12 ≤ x.1) → ∑ x ∈ s, tailWeight x ≤ 6 / 2 ^ 12 := by
    intro s high
    let f (x : ℕ × ℕ) : ℕ × ℕ := (x.1 - 12, x.2)
    have hinj : Set.InjOn f s := by
      intro x hx y hy hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp [f] at h1 h2
      exact Prod.ext (by have := high x hx; have := high y hy; omega) h2
    have h := grid_sum (s.image f)
    rw [Finset.sum_image hinj] at h
    have hsame : ∀ x ∈ s, tailWeight x = (1 / 2 : ℝ) ^ 12 * tailWeight (f x) := by
      intro x hx
      have heq : x.1 = 12 + (x.1 - 12) := by have := high x hx; omega
      dsimp [tailWeight, f]
      nth_rw 1 [heq]
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl hsame, ← Finset.mul_sum]
    norm_num at h ⊢
    linarith
  have shift_second : ∀ s : Finset (ℕ × ℕ), (∀ x ∈ s, 8 ≤ x.2) → ∑ x ∈ s, tailWeight x ≤ 6 / 3 ^ 8 := by
    intro s high
    let f (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.2 - 8)
    have hinj : Set.InjOn f s := by
      intro x hx y hy hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp [f] at h1 h2
      exact Prod.ext h1 (by have := high x hx; have := high y hy; omega)
    have h := grid_sum (s.image f)
    rw [Finset.sum_image hinj] at h
    have hsame : ∀ x ∈ s, tailWeight x = (1 / 3 : ℝ) ^ 8 * tailWeight (f x) := by
      intro x hx
      have heq : x.2 = 8 + (x.2 - 8) := by have := high x hx; omega
      dsimp [tailWeight, f]
      nth_rw 1 [heq]
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl hsame, ← Finset.mul_sum]
    norm_num at h ⊢
    linarith
  have hsum_le : ∑ x ∈ S, tailWeight x ≤ 24 / 10000 := by
    classical
    let S1 := S.filter (fun x => 12 ≤ x.1)
    let S2 := S.filter (fun x => 8 ≤ x.2)
    have hcov : S ⊆ S1 ∪ S2 := by
      intro x hx
      rcases hS_out x hx with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
    have hle1 : ∑ x ∈ S, tailWeight x ≤ ∑ x ∈ S1 ∪ S2, tailWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by dsimp [tailWeight]; positivity)
    have hle2 : ∑ x ∈ S1 ∪ S2, tailWeight x ≤ (∑ x ∈ S1, tailWeight x) + (∑ x ∈ S2, tailWeight x) := by
      have hui := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := tailWeight)
      have hinter : 0 ≤ ∑ x ∈ S1 ∩ S2, tailWeight x :=
        Finset.sum_nonneg (fun _ _ => by dsimp [tailWeight]; positivity)
      linarith
    have hs1 := shift_first S1 (fun x hx => (Finset.mem_filter.mp hx).2)
    have hs2 := shift_second S2 (fun x hx => (Finset.mem_filter.mp hx).2)
    norm_num at hs1 hs2 ⊢
    linarith
  have hterm_le : ∀ x ∈ S, (betaTbl tbl (gridVal x) : ℝ) ≤ Real.exp (tailWeight x) := by
    intro x hx
    have hge5 := hS_ge5 x hx
    have hb := (beta_bounds hchk hge5).2
    have hbR : (betaTbl tbl (gridVal x) : ℝ) ≤ ((gridVal x : ℝ) + 1) / ((gridVal x : ℝ) - 1) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast at h
      exact h
    have hp1 : (0 : ℝ) < (gridVal x : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (gridVal x : ℝ) := by exact_mod_cast hge5
      linarith
    have hfrac : ((gridVal x : ℝ) + 1) / ((gridVal x : ℝ) - 1) = 1 + 2 / ((gridVal x : ℝ) - 1) := by
      field_simp [hp1.ne']
      ring
    have hpow_ge : 2 ^ x.1 * 3 ^ x.2 ≤ gridVal x - 1 := by
      dsimp only [gridVal]
      have hbig : 2 ≤ 2 ^ x.1 * 3 ^ x.2 := by
        rcases hS_out x hx with h1 | h2
        · calc
            2 ≤ 2 ^ 12 := by decide
            _ ≤ 2 ^ x.1 := Nat.pow_le_pow_right (by decide) h1
            _ ≤ 2 ^ x.1 * 3 ^ x.2 := Nat.le_mul_of_pos_right _ (by positivity)
        · calc
            2 ≤ 3 ^ 8 := by decide
            _ ≤ 3 ^ x.2 := Nat.pow_le_pow_right (by decide) h2
            _ ≤ 2 ^ x.1 * 3 ^ x.2 := Nat.le_mul_of_pos_left _ (by positivity)
      have hdouble : 2 ^ (x.1 + 1) * 3 ^ x.2 = 2 * (2 ^ x.1 * 3 ^ x.2) := by rw [pow_succ]; ring
      omega
    have hden_ge : (2 : ℝ) ^ x.1 * (3 : ℝ) ^ x.2 ≤ (gridVal x : ℝ) - 1 := by
      have hcast : ((2 ^ x.1 * 3 ^ x.2 : ℕ) : ℝ) ≤ ((gridVal x - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_ge
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hcast
      simpa using hcast
    have htw : 2 / ((gridVal x : ℝ) - 1) ≤ tailWeight x := by
      have htw_eq : tailWeight x = 2 / ((2 : ℝ) ^ x.1 * (3 : ℝ) ^ x.2) := by
        dsimp [tailWeight]
        rw [one_div_pow, one_div_pow]
        field_simp
      rw [htw_eq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    calc
      (betaTbl tbl (gridVal x) : ℝ) ≤ 1 + 2 / ((gridVal x : ℝ) - 1) := by rw [← hfrac]; exact hbR
      _ ≤ 1 + tailWeight x := by linarith
      _ ≤ Real.exp (tailWeight x) := by linarith [Real.add_one_le_exp (tailWeight x)]
  have hprod_exp : (∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ)) ≤ Real.exp (∑ x ∈ S, tailWeight x) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro x hx
      have hb := (beta_bounds hchk (hS_ge5 x hx)).1
      have hbR : 1 + 1 / (gridVal x : ℝ) ≤ (betaTbl tbl (gridVal x) : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hb
        push_cast at h
        exact h
      have hpos : (0 : ℝ) ≤ 1 / (gridVal x : ℝ) := by positivity
      linarith
    · exact hterm_le
  have hexp_bound : Real.exp (24 / 10000 : ℝ) ≤ 10000 / 9976 := by
    have hneg : 1 - (24 / 10000 : ℝ) ≤ Real.exp (-(24 / 10000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(24 / 10000 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hpos := Real.exp_pos (24 / 10000 : ℝ)
    have hmul := mul_le_mul_of_nonneg_left hneg hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  exact hprod_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp_bound)

private lemma smooth23_repr {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hpf : (q + 1).primeFactors ⊆ ({2, 3} : Finset ℕ)) :
    ∃ x : ℕ × ℕ, gridVal x = q := by
  have hq1_ne : q + 1 ≠ 0 := by omega
  have h2dvd : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hv2 : 1 ≤ (q + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hq1_ne h2dvd
  have hprod := Nat.prod_factorization_pow_eq_self hq1_ne
  rw [Finsupp.prod] at hprod
  have hsupp : (q + 1).factorization.support ⊆ ({2, 3} : Finset ℕ) := by
    rwa [Nat.support_factorization]
  have heq : (∏ p ∈ ({2, 3} : Finset ℕ), p ^ (q + 1).factorization p) = q + 1 := by
    have h1 : (∏ p ∈ (q + 1).factorization.support, p ^ (q + 1).factorization p) =
        ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (q + 1).factorization p :=
      Finset.prod_subset hsupp (fun p _ hp => by
        have hz : (q + 1).factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [hz, pow_zero])
    rw [← h1]
    exact hprod
  rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at heq
  refine ⟨((q + 1).factorization 2 - 1, (q + 1).factorization 3), ?_⟩
  dsimp only [gridVal]
  have h2eq : (q + 1).factorization 2 - 1 + 1 = (q + 1).factorization 2 := by omega
  rw [h2eq, heq]
  omega

private lemma dvd_of_table {n forbid : ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hchk : checkTable forbid tbl = true) (hbox : checkBoxProd forbid tbl = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : 10 ≤ n.factorization 3) (ha : 10 ≤ n.factorization 2)
    (hforb_prime : forbid.Prime) (hforb_gt3 : 3 < forbid) :
    forbid ∣ n := by
  classical
  by_contra hndvd
  have hn0 : n ≠ 0 := hn.2.ne'
  let P := (n.primeFactors.erase 2).filter (fun r => r ≠ 3)
  have hP_forb : forbid ∉ P := by
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))
  have ⟨hcl, hun⟩ := closure_and_uniqueness hn h3
  have h3s := ((h3 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3s, hn0⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((h3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  obtain ⟨hP_props, hbal⟩ := kernel_balance_one hn h3pf (by decide) hsimp
  have hP_eq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P := by
    ext r
    simp [P]
  rw [hP_eq] at hP_props hbal
  have hP_ge5 : ∀ p ∈ P, 5 ≤ p := by
    intro p hp
    have hp_prime := (hP_props p hp).1
    have hp2 := (hP_props p hp).2
    have hp3 := (Finset.mem_filter.mp hp).2
    have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
    have := hp_prime.two_le
    omega
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hpath := path_bound g (betaTbl tbl) P.card P rfl
    (fun p hp => by have := hP_ge5 p hp; omega)
    (fun p hp hgp => by
      have hp_p := (hP_props p hp).1
      have hp2 := (hP_props p hp).2
      have hgp_p := (hP_props (g p) hgp).1
      have hgp2 := (hP_props (g p) hgp).2
      have h2le := two_mul_le hgp_p hgp2 hp_p hp2 (hg p).1
      have hge5 := hP_ge5 (g p) hgp
      omega)
    (fun p hp p' hp' hgp heq =>
      hun (g p) hgp p hp p' hp' (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (beta_bounds hchk (hP_ge5 p hp)).1)
    (fun p hp hgp => by
      have hnotf : ¬ forbid ∣ p + 1 := fun hf =>
        hP_forb (hcl forbid hforb_prime (by omega) (by omega) p hp hf)
      exact beta_step hchk hg (hP_props p hp).1 (hP_ge5 p hp) (hP_ge5 (g p) hgp) (hP_props (g p) hgp).1 hnotf)
  let T := P.filter (fun q => g q ∉ P)
  have hT_smooth : ∀ q ∈ T, (q + 1).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hqT
    obtain ⟨hqP, hgnot⟩ := Finset.mem_filter.mp hqT
    have hg1 : g q = 1 := by
      by_contra hne
      obtain ⟨hgp, hgp2, hgp3⟩ := (hg q).2.2.1 hne
      have hgp3' : g q ≠ 3 := by simpa using hgp3
      exact hgnot (hcl (g q) hgp hgp2 hgp3' q hqP (hg q).1)
    intro r hrpf
    have hrp := Nat.prime_of_mem_primeFactors hrpf
    have hrd := Nat.dvd_of_mem_primeFactors hrpf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · exact Or.inr (by simpa using (hg q).2.1 hg1 r hrp hr2 hrd)
  have hT_repr : ∀ q ∈ T, ∃ x : ℕ × ℕ, gridVal x = q := fun q hqT =>
    smooth23_repr (hP_props q (Finset.mem_filter.mp hqT).1).1 (hP_props q (Finset.mem_filter.mp hqT).1).2 (hT_smooth q hqT)
  let emb (q : ℕ) : ℕ × ℕ := if hq : q ∈ T then (hT_repr q hq).choose else (0, 0)
  have hemb_spec : ∀ q ∈ T, gridVal (emb q) = q := by
    intro q hq
    simp only [emb, dif_pos hq]
    exact (hT_repr q hq).choose_spec
  have hemb_inj : Set.InjOn emb (T : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [← hemb_spec q1 hq1, ← hemb_spec q2 hq2, heq]
  let S := T.image emb
  have hprod_S : (∏ q ∈ T, (betaTbl tbl q : ℝ)) = ∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ) := by
    rw [Finset.prod_image hemb_inj]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    rw [hemb_spec q hq]
  let box := Finset.range 12 ×ˢ Finset.range 8
  let S_box := S ∩ box
  let S_tail := S \ box
  have hS_split : (∏ x ∈ S, (betaTbl tbl (gridVal x) : ℝ)) =
      (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) * (∏ x ∈ S_tail, (betaTbl tbl (gridVal x) : ℝ)) := by
    have hunion : S_box ∪ S_tail = S := by
      ext x
      simp only [S_box, S_tail, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h1
        · exact h1
      · intro hx
        by_cases hb : x ∈ box
        · exact Or.inl ⟨hx, hb⟩
        · exact Or.inr ⟨hx, hb⟩
    have hdisj : Disjoint S_box S_tail := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [← hunion, Finset.prod_union hdisj]
  have hS_props : ∀ x ∈ S, (gridVal x).Prime ∧ 5 ≤ gridVal x ∧ gridVal x ≠ forbid := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hqT, rfl⟩
    rw [hemb_spec q hqT]
    have hqP := (Finset.mem_filter.mp hqT).1
    exact ⟨(hP_props q hqP).1, hP_ge5 q hqP, fun heq => hP_forb (heq ▸ hqP)⟩
  have hbox_lt : (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) < 1990 / 1000 :=
    box_prod_bound hchk hbox Finset.inter_subset_right
      (fun x hx => hS_props x (Finset.mem_inter.mp hx).1)
  have htail_le : (∏ x ∈ S_tail, (betaTbl tbl (gridVal x) : ℝ)) ≤ 10000 / 9976 :=
    tail_prod_bound hchk
      (fun x hx => by
        have hnot : x ∉ box := (Finset.mem_sdiff.mp hx).2
        simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
        exact hnot)
      (fun x hx => (hS_props x (Finset.mem_sdiff.mp hx).1).2.1)
  have hbox_nn : 0 ≤ ∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ) := by
    apply Finset.prod_nonneg
    intro x hx
    have hge5 := (hS_props x (Finset.mem_inter.mp hx).1).2.1
    have hb := (beta_bounds hchk hge5).1
    have hbR : 1 + 1 / (gridVal x : ℝ) ≤ (betaTbl tbl (gridVal x) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast at h
      exact h
    have : (0 : ℝ) ≤ 1 / (gridVal x : ℝ) := by positivity
    linarith
  have hP_prod_lt : (∏ p ∈ P, (1 + 1 / (p : ℝ))) < (1990 / 1000 : ℝ) * (10000 / 9976) := by
    have hpathR : (∏ p ∈ P, (1 + 1 / (p : ℝ))) ≤ ∏ q ∈ T, (betaTbl tbl q : ℝ) := by
      have hL : (∏ p ∈ P, (1 + 1 / (p : ℝ))) = ((∏ p ∈ P, (1 + 1 / (p : ℚ)) : ℚ) : ℝ) := by
        push_cast; rfl
      have hR : (∏ q ∈ T, (betaTbl tbl q : ℝ)) = ((∏ q ∈ T, betaTbl tbl q : ℚ) : ℝ) := by
        push_cast; rfl
      rw [hL, hR]
      exact (Rat.cast_le (K := ℝ)).mpr hpath
    rw [hprod_S, hS_split] at hpathR
    have hmul : (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) * (∏ x ∈ S_tail, (betaTbl tbl (gridVal x) : ℝ)) <
        (1990 / 1000 : ℝ) * (10000 / 9976) := by
      have h1 : (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) * (∏ x ∈ S_tail, (betaTbl tbl (gridVal x) : ℝ)) ≤
          (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) * (10000 / 9976) :=
        mul_le_mul_of_nonneg_left htail_le hbox_nn
      have h2 : (∏ x ∈ S_box, (betaTbl tbl (gridVal x) : ℝ)) * (10000 / 9976) <
          (1990 / 1000 : ℝ) * (10000 / 9976) :=
        mul_lt_mul_of_pos_right hbox_lt (by norm_num)
      exact lt_of_le_of_lt h1 h2
    exact lt_of_le_of_lt hpathR hmul
  have hbalR : (1 + 1 / (2 : ℝ) ^ n.factorization 2) * (1 + 1 / (3 : ℝ) ^ n.factorization 3) *
      (∏ p ∈ P, (1 + 1 / (p : ℝ))) = 2 := by
    have hbalC := congrArg (Nat.cast (R := ℝ)) hbal
    push_cast at hbalC
    have hPpos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (show 0 < p by have := hP_ge5 p hp; omega))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n.factorization 2 := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ n.factorization 3 := by positivity
    have hprod_div : ∏ p ∈ P, (1 + 1 / (p : ℝ)) = (∏ p ∈ P, ((p : ℝ) + 1)) / (∏ p ∈ P, (p : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := hP_ge5 p hp; omega)
      field_simp [hp0]
    rw [hprod_div]
    rw [pow_succ] at hbalC
    field_simp [h2pos.ne', h3pos.ne', hPpos.ne']
    linarith
  have h2le : 1 + 1 / (2 : ℝ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hpow : (1024 : ℝ) ≤ (2 : ℝ) ^ n.factorization 2 := by
      have : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ n.factorization 2 :=
        pow_le_pow_right₀ (by norm_num) ha
      norm_num at this
      exact this
    have hinv : 1 / (2 : ℝ) ^ n.factorization 2 ≤ 1 / 1024 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have h3le : 1 + 1 / (3 : ℝ) ^ n.factorization 3 ≤ 59050 / 59049 := by
    have hpow : (59049 : ℝ) ≤ (3 : ℝ) ^ n.factorization 3 := by
      have : (3 : ℝ) ^ 10 ≤ (3 : ℝ) ^ n.factorization 3 :=
        pow_le_pow_right₀ (by norm_num) he
      norm_num at this
      exact this
    have hinv : 1 / (3 : ℝ) ^ n.factorization 3 ≤ 1 / 59049 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hprod_pos : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hcore_le : (1 + 1 / (2 : ℝ) ^ n.factorization 2) * (1 + 1 / (3 : ℝ) ^ n.factorization 3) ≤
      (1025 / 1024 : ℝ) * (59050 / 59049) :=
    mul_le_mul h2le h3le (by positivity) (by positivity)
  have hlt2 : (1 + 1 / (2 : ℝ) ^ n.factorization 2) * (1 + 1 / (3 : ℝ) ^ n.factorization 3) *
      (∏ p ∈ P, (1 + 1 / (p : ℝ))) < 2 := by
    calc
      (1 + 1 / (2 : ℝ) ^ n.factorization 2) * (1 + 1 / (3 : ℝ) ^ n.factorization 3) *
          (∏ p ∈ P, (1 + 1 / (p : ℝ)))
          ≤ ((1025 / 1024 : ℝ) * (59050 / 59049)) * (∏ p ∈ P, (1 + 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_right hcore_le hprod_pos
      _ < ((1025 / 1024 : ℝ) * (59050 / 59049)) * ((1990 / 1000 : ℝ) * (10000 / 9976)) :=
        mul_lt_mul_of_pos_left hP_prod_lt (by norm_num)
      _ < 2 := by norm_num
  linarith

end OMA.Erdos1052Div35

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := by
  intro n hn h3 he ha
  have h5 : 5 ∣ n :=
    OMA.Erdos1052Div35.dvd_of_table OMA.Erdos1052Div35.checkTable_no5 OMA.Erdos1052Div35.checkBoxProd_no5
      hn h3 he ha (by norm_num) (by decide)
  have h7 : 7 ∣ n :=
    OMA.Erdos1052Div35.dvd_of_table OMA.Erdos1052Div35.checkTable_no7 OMA.Erdos1052Div35.checkBoxProd_no7
      hn h3 he ha (by norm_num) (by decide)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
