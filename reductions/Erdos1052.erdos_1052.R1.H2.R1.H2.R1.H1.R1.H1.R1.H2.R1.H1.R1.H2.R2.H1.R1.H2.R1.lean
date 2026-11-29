import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1

/-!
# Mixed successors in the 19423 branch

Every simple prime `q > 19423` whose successor is divisible by some simple prime
`r > 19423` with cofactor at least four falls into one of four classes:

1. Branching nodes: `q + 1` has at least two distinct prime divisors in `Q`.
   Since each prime in `Q` can divide `q + 1` for at most one `q ∈ Q`, double
   counting edges in the divisibility graph bounds the branching count by
   `terminals.card ≤ B`.
2. Small-prime-assisted nodes: `q + 1` is divisible by one of the four unused
   core primes `{223, 3967, 8191, 19423}`. By uniqueness, there are at most 4.
3. Odd power-of-two jumps: `q + 1 = 2^k * r` with `r ∈ Q`, `k ≥ 3`, and `Odd k`
   (mod 3 excludes even `k`, and squarefreeness excludes `r^2 ∣ q + 1`).
4. Repeated-prime-assisted nodes: `q + 1` has a repeated prime divisor `z ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open scoped Classical

/-- Double counting in a finite divisibility graph where every vertex has in-degree at most one:
the number of branching vertices (out-degree ≥ 2) is at most the number of terminals (out-degree 0). -/
theorem branch_le_terminals (Q : Finset ℕ)
    (uniq : ∀ r ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, r ∣ q₁ + 1 → r ∣ q₂ + 1 → q₁ = q₂) :
    (Q.filter (fun q => 2 ≤ (Q.filter (fun r => r ∣ q + 1)).card)).card ≤
      (Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q + 1)).card := by
  let deg (q : ℕ) := (Q.filter (fun r => r ∣ q + 1)).card
  have hpoint : ∀ q ∈ Q,
      1 + (if 2 ≤ deg q then 1 else 0) ≤
        deg q + (if ∀ r ∈ Q, ¬ r ∣ q + 1 then 1 else 0) := by
    intro q _
    by_cases h0 : ∀ r ∈ Q, ¬ r ∣ q + 1
    · have hd0 : deg q = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h0)
      simp [hd0]; rw [if_pos h0]
    · push_neg at h0
      obtain ⟨r, hrQ, hrd⟩ := h0
      have hd1 : 1 ≤ deg q := Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrQ, hrd⟩⟩
      have hnot : ¬ ∀ r ∈ Q, ¬ r ∣ q + 1 := fun h => h r hrQ hrd
      by_cases h2 : 2 ≤ deg q <;> simp [hnot, h2] <;> omega
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id] at hsum
  have hedges : ∑ q ∈ Q, deg q ≤ Q.card := by
    have hswap : ∑ q ∈ Q, deg q =
        ∑ r ∈ Q, (Q.filter (fun q => r ∣ q + 1)).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc
      ∑ r ∈ Q, (Q.filter (fun q => r ∣ q + 1)).card ≤ ∑ _r ∈ Q, 1 := by
        refine Finset.sum_le_sum fun r hr => Finset.card_le_one.mpr ?_
        intro q₁ hq₁ q₂ hq₂
        exact uniq r hr q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1
          (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
      _ = Q.card := by simp
  dsimp only [deg] at hsum hedges
  omega

private theorem odd_of_two_pow_mod_three {k : ℕ} (h : 2 ^ k % 3 = 2) : Odd k := by
  by_contra hnot
  obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp hnot
  have h4 : ∀ m : ℕ, 2 ^ (m + m) % 3 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (m + 1 + (m + 1)) = 4 * 2 ^ (m + m) := by
        rw [show m + 1 + (m + 1) = (m + m) + 2 by omega, pow_add]; ring
      rw [this, Nat.mul_mod, ih]
  have := h4 j
  omega

/-- Bound the additional simple primes `q` with `q + 1 = 2^k * r` for some `r ∈ Q` and odd `k ≥ 3`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    (Q.filter (fun q => ∃ r ∈ Q, ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ q + 1 = 2 ^ k * r)).card ≤ C

/-- Bound the mixed additional simple primes whose successor has a repeated prime divisor in `S`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    (Q.filter (fun q => (∃ r ∈ Q, r ∣ q + 1 ∧ 4 * r ≤ q + 1) ∧ (∃ z ∈ S, z ∣ q + 1))).card ≤ C

private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_3967 : Nat.Prime 3967 := by norm_num
private lemma prime_8191 : Nat.Prime 8191 := by norm_num
private lemma prime_19423 : Nat.Prime 19423 := by norm_num

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro hPow hRep B
  obtain ⟨C1, hC1⟩ := hPow B
  obtain ⟨C2, hC2⟩ := hRep B
  refine ⟨B + C1 + C2 + 4, ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall extra hfloor P Q terminals hterm
  have h1 := hC1 n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor hterm
  have h2 := hC2 n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor hterm
  let mixed := Q.filter (fun q => ∃ r ∈ Q, r ∣ q + 1 ∧ 4 * r ≤ q + 1)
  let branch := Q.filter (fun q => 2 ≤ (Q.filter (fun r => r ∣ q + 1)).card)
  let M_pow := Q.filter (fun q => ∃ r ∈ Q, ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧ q + 1 = 2 ^ k * r)
  let M_rep := Q.filter (fun q => (∃ r ∈ Q, r ∣ q + 1 ∧ 4 * r ≤ q + 1) ∧ (∃ z ∈ S, z ∣ q + 1))
  let core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}
  let unused : Finset ℕ := {223, 3967, 8191, 19423}
  let M_unused := Q.filter (fun q => ∃ u ∈ unused, u ∣ q + 1)
  change mixed.card ≤ B + C1 + C2 + 4
  change M_pow.card ≤ C1 at h1
  change M_rep.card ≤ C2 at h2
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K, K', P₀, hP₀, hK, _, _, E, mem⟩ := setup7 hn hS hm2
  obtain ⟨closure, _, unique, _, _, sq, _, _⟩ := facts hP₀ hK E
  have cdata : ∀ r ∈ core, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have coreSub : core ⊆ P₀ := by
    intro r hr
    obtain ⟨rp, r2, rl⟩ := cdata r hr
    refine (mem r).mpr ⟨rp, r2, ?_, fun hs => (not_le.mpr rl) (hmin r hs)⟩
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have coreMax : ∀ r ∈ core, r ≤ 19423 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inP₀ {q : ℕ} (hq : q ∈ Q) : q ∈ P₀ := by
    obtain ⟨herr, hsqr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    obtain ⟨h2q, hpf⟩ := Finset.mem_erase.mp herr
    exact (mem q).mpr ⟨Nat.prime_of_mem_primeFactors hpf, h2q, Nat.dvd_of_mem_primeFactors hpf,
      fun hs => hsqr ((hS q).mp hs).2.2⟩
  have qProps {q : ℕ} (hq : q ∈ Q) : q.Prime ∧ q ≠ 2 ∧ q ∉ S ∧ 19423 < q := by
    have hgt := (Finset.mem_filter.mp hq).2
    obtain ⟨hp, hne, _, hnS⟩ := (mem q).mp (inP₀ hq)
    exact ⟨hp, hne, hnS, hgt⟩
  have hBranch : branch.card ≤ B := by
    refine le_trans (branch_le_terminals Q ?_) hterm
    intro r hr q₁ hq₁ q₂ hq₂ hd₁ hd₂
    obtain ⟨hrp, hr2, hrS, _⟩ := qProps hr
    exact unique r hrp hr2 hrS q₁ (inP₀ hq₁) q₂ (inP₀ hq₂) hd₁ hd₂
  have unusedData : ∀ r ∈ unused, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [unused, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨prime_223, by decide, by decide⟩
    · exact ⟨prime_3967, by decide, by decide⟩
    · exact ⟨prime_8191, by decide, by decide⟩
    · exact ⟨prime_19423, by decide, by decide⟩
  have hUnused : M_unused.card ≤ 4 := by
    let pick (q : ℕ) := if hq : q ∈ M_unused then (Finset.mem_filter.mp hq).2.choose else 0
    have pickSpec {q : ℕ} (hq : q ∈ M_unused) : pick q ∈ unused ∧ pick q ∣ q + 1 := by
      simpa only [pick, dif_pos hq] using (Finset.mem_filter.mp hq).2.choose_spec
    have cardUnused : unused.card = 4 := by decide
    rw [← cardUnused]
    refine Finset.card_le_card_of_injOn pick (fun _ hq => (pickSpec hq).1) ?_
    intro q hq t ht eq
    have qQ := (Finset.mem_filter.mp hq).1
    have tQ := (Finset.mem_filter.mp ht).1
    obtain ⟨rp, r2, rl⟩ := unusedData (pick q) (pickSpec hq).1
    have td : pick q ∣ t + 1 := by
      rw [eq]
      exact (pickSpec ht).2
    exact unique (pick q) rp r2 (fun hs => (not_le.mpr rl) (hmin _ hs))
      q (inP₀ qQ) t (inP₀ tQ) (pickSpec hq).2 td
  have mod3_one {q : ℕ} (hq : q ∈ Q) : q % 3 = 1 := by
    obtain ⟨hqp, _, _, hqgt⟩ := qProps hq
    have h3nS : 3 ∉ S := fun hs => (not_le.mpr (by decide : 3 < 25000)) (hmin 3 hs)
    have hndvd : ¬ 3 ∣ q + 1 := by
      intro hd
      have eq := unique 3 (by decide) (by decide) h3nS q (inP₀ hq) 5
        (coreSub (by decide)) hd (by decide)
      exact absurd (eq ▸ hqgt) (by decide)
    have hndvdq : ¬ 3 ∣ q := by
      intro hd
      rcases (Nat.dvd_prime hqp).mp hd with h | h
      · exact absurd h (by decide)
      · exact absurd (h ▸ hqgt) (by decide)
    have hlt3 : q % 3 < 3 := Nat.mod_lt q (by decide)
    have hne0 : q % 3 ≠ 0 := fun h0 => hndvdq (Nat.dvd_of_mod_eq_zero h0)
    have hne2 : q % 3 ≠ 2 := fun h2 => hndvd (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2]))
    clear * - hlt3 hne0 hne2
    omega
  have hCover : mixed ⊆ branch ∪ (M_pow ∪ (M_rep ∪ M_unused)) := by
    intro q hqm
    obtain ⟨hqQ, r, hrQ, hrd, h4r⟩ := Finset.mem_filter.mp hqm
    by_cases hbr : q ∈ branch
    · exact Finset.mem_union_left _ hbr
    by_cases hrep : q ∈ M_rep
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hrep))
    by_cases hunu : q ∈ M_unused
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hunu))
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, ?_⟩))
    obtain ⟨m, hm⟩ := hrd
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨k, u, huOdd, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    have hu1 : u = 1 := by
      by_contra huNe
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd huNe
      have hp2 : p ≠ 2 := by
        intro h2eq
        subst h2eq
        exact (Nat.not_even_iff_odd.mpr huOdd) (even_iff_two_dvd.mpr hpu)
      have hpd : p ∣ q + 1 := by
        rw [hm, hmu]
        exact hpu.trans (dvd_mul_of_dvd_right (dvd_mul_left u (2 ^ k)) r)
      have hp_ne_r : p ≠ r := by
        intro hpr
        subst hpr
        obtain ⟨hrp, hr2, hrS, _⟩ := qProps hrQ
        have hrr : p * p ∣ q + 1 := by
          rw [hm, hmu]
          obtain ⟨v, hv⟩ := hpu
          exact ⟨2 ^ k * v, by rw [hv]; ring⟩
        exact sq p hrp hr2 hrS q (inP₀ hqQ) hrr
      have hpS : p ∉ S := fun hs =>
        hrep (Finset.mem_filter.mpr ⟨hqQ, ⟨r, hrQ, ⟨m, hm⟩, h4r⟩, ⟨p, hs, hpd⟩⟩)
      have hpP₀ := closure p hp hp2 hpS q (inP₀ hqQ) hpd
      have hpn := ((mem p).mp hpP₀).2.2.1
      have hpSq : ¬ p ^ 2 ∣ n := fun hs => hpS ((hS p).mpr ⟨hp, hp2, hs⟩)
      by_cases hpBig : 19423 < p
      · have hpQ : p ∈ Q := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp.mem_primeFactors hpn hn.2.ne'⟩, hpSq⟩,
            hpBig⟩
        have hsub : ({r, p} : Finset ℕ) ⊆ Q.filter (fun x => x ∣ q + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hrQ, ⟨m, hm⟩⟩
          · exact Finset.mem_filter.mpr ⟨hpQ, hpd⟩
        have hcard : 2 ≤ (Q.filter (fun x => x ∣ q + 1)).card := by
          calc 2 = ({r, p} : Finset ℕ).card := by rw [Finset.card_pair hp_ne_r.symm]
               _ ≤ _ := Finset.card_le_card hsub
        exact hbr (Finset.mem_filter.mpr ⟨hqQ, hcard⟩)
      · have hpBelow : p < 41348 := lt_of_le_of_lt (Nat.le_of_not_lt hpBig) (by decide)
        have pCore : p ∈ core := by
          have eq := (hsmall p hp hpn hpSq hpBelow).resolve_left hp2
          simpa only [core, Finset.mem_insert, Finset.mem_singleton] using eq
        have hqLarge := (qProps hqQ).2.2.2
        have exhausted (t : ℕ) (ht : t ∈ core) (hd : p ∣ t + 1) : False := by
          have eq := unique p hp hp2 hpS q (inP₀ hqQ) t (coreSub ht) hpd hd
          exact (ne_of_gt (lt_of_le_of_lt (coreMax t ht) hqLarge)) eq
        have pUnused : p ∈ unused := by
          simp only [core, Finset.mem_insert, Finset.mem_singleton] at pCore
          rcases pCore with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact (exhausted 5 (by decide) (by decide)).elim
          · exact (exhausted 19 (by decide) (by decide)).elim
          · exact (exhausted 223 (by decide) (by decide)).elim
          · exact (exhausted 607 (by decide) (by decide)).elim
          · exact (exhausted 3967 (by decide) (by decide)).elim
          · decide
          · exact (exhausted 19423 (by decide) (by decide)).elim
          · decide
          · decide
          · decide
        exact hunu (Finset.mem_filter.mpr ⟨hqQ, p, pUnused, hpd⟩)
    have hqk : q + 1 = 2 ^ k * r := by rw [hm, hmu, hu1, mul_one, mul_comm]
    have hrpos : 0 < r := (qProps hrQ).1.pos
    have h2k4 : 4 ≤ 2 ^ k := by
      have : 4 * r ≤ 2 ^ k * r := hqk ▸ h4r
      exact Nat.le_of_mul_le_mul_right this hrpos
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => exact absurd h2k4 (by decide)
      | succ k' =>
        cases k' with
        | zero => exact absurd h2k4 (by decide)
        | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    have hqmod := mod3_one hqQ
    have hrmod := mod3_one hrQ
    have hpowmod : 2 ^ k % 3 = 2 := by
      have h1 : (q + 1) % 3 = 2 := by rw [Nat.add_mod, hqmod]
      rw [hqk, Nat.mul_mod, hrmod, mul_one, Nat.mod_mod] at h1
      exact h1
    have hkOdd : Odd k := odd_of_two_pow_mod_three hpowmod
    have hk3 : 3 ≤ k := by
      obtain ⟨j, rfl⟩ := hkOdd
      clear * - hk2
      omega
    exact ⟨r, hrQ, k, hk3, hkOdd, hqk⟩
  calc
    mixed.card ≤ (branch ∪ (M_pow ∪ (M_rep ∪ M_unused))).card := Finset.card_le_card hCover
    _ ≤ branch.card + (M_pow ∪ (M_rep ∪ M_unused)).card := Finset.card_union_le _ _
    _ ≤ branch.card + (M_pow.card + (M_rep ∪ M_unused).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ branch.card + (M_pow.card + (M_rep.card + M_unused.card)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    _ ≤ B + C1 + C2 + 4 := by clear * - hBranch h1 h2 hUnused; omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1
