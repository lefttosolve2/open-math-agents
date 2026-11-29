import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

/-!
# Explicit Primorial Modulus, Square-Free Truncation, and Medium-Prime Cofactor Carries

Reduce `Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2` (accounting for smooth-window
triage notes `#332929` and `#336592`):
1. Construct the radical-exact modulus `A = ∏ p ∈ (range (B + 1)).filter Nat.Prime, p ^ (k + 1)`
   explicitly (`primorial_pow_props`), discharging `k + 2 ≤ A`, `∀ p, p.Prime → (p ∣ A ↔ p ≤ B)`,
   and `∀ p ≤ k + 1, p ^ (k + 1) ∣ A` unconditionally.
2. Fix `B = 4 * (k + 1) * C` (`C ≥ 2`), `s = 0`, and `U = max B (Nat.sqrt (A * T))` on scales
   `T ≥ max (4 * A * B ^ 2) (2 * B)` (`sqrt_add_one_le_div`), discharging `A * T < (U + 1) ^ (s + 2)`,
   collapsing `e ∈ Icc 1 (s + 1)` to `e = 1`, and reducing `(k + 1) * (T / B ^ s / B + (U - B)) < G.card`
   to the linear density `T < 2 * C * G.card`.
3. Bound parameters `u ∈ range T` hit by any large prime `A * T < B * p` via explicit `biUnion`
   counting over cofactors `q ∈ Icc 1 B` (`bad_large_prime_card_le`), giving at most
   `B * (k + 1) * π(A * T)` exceptions.
4. Bridge cofactor base-`p` carries `p ^ j ≤ 2 * (((n - i) / p) % p ^ j)` (`j ≥ 1`) to the
   logarithmic Kummer-carry filter at `j + 1` (`cofactor_carry_to_log_filter`), eliminating
   `Nat.«log» p (2 * n)` and `Ico` cardinality from the open core.
5. Split into medium-prime cofactor-carry density (`H1`) and the unconditional sublinear
   prime-counting bound `m * π(X) ≤ X` for large `X` (`H2`).
-/

-- Credit: @LiJiaHua1024
-- Uses: #332929, #336592

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R3

open Finset
open scoped Classical

private lemma lt_two_pow_self_aux (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private lemma prod_pow_pos {s : Finset ℕ} {m : ℕ} (hs : ∀ p ∈ s, 0 < p) :
    0 < ∏ p ∈ s, p ^ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact Nat.mul_pos (pow_pos (hs a (mem_insert_self a s)) m)
      (ih (fun p hp => hs p (mem_insert_of_mem hp)))

private lemma pow_dvd_prod_pow {s : Finset ℕ} {p m : ℕ} (hp : p ∈ s) :
    p ^ m ∣ ∏ q ∈ s, q ^ m := by
  induction s using Finset.induction_on with
  | empty => simp at hp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    rcases mem_insert.«mp» hp with rfl | hps
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hps) _

private lemma prime_dvd_prod_pow {s : Finset ℕ} {p m : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ s, q ^ m) : ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    have hle := Nat.«le_of_dvd» (by omega) hd
    have hp2 := hp.two_le
    omega
  | @insert a s ha ih =>
    rw [prod_insert ha] at hd
    rcases hp.dvd_mul.«mp» hd with hpa | hps
    · exact ⟨a, mem_insert_self a s, hp.dvd_of_dvd_pow hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, mem_insert_of_mem hqs, hpq⟩

private lemma primorial_pow_props {k B : ℕ} (hk : 8 ≤ k) (hB : k + 1 ≤ B) :
    let A := ∏ p ∈ (range (B + 1)).filter Nat.Prime, p ^ (k + 1)
    k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ A) := by
  intro A
  have hA_pos : 0 < A := prod_pow_pos (fun p hp => (mem_filter.«mp» hp).2.pos)
  have h2_mem : 2 ∈ (range (B + 1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.«prime_two»⟩
  have h2_dvd : 2 ^ (k + 1) ∣ A := pow_dvd_prod_pow h2_mem
  have h2_le : 2 ^ (k + 1) ≤ A := Nat.«le_of_dvd» hA_pos h2_dvd
  have hk2 : k + 1 < 2 ^ (k + 1) := lt_two_pow_self_aux (k + 1)
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp
    constructor
    · intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_prod_pow hp hdvd
      have hq_lt : q < B + 1 := mem_range.«mp» (mem_filter.«mp» hq_mem).1
      have hq_pr : q.Prime := (mem_filter.«mp» hq_mem).2
      have heq : p = q := (Nat.«prime_dvd_prime_iff_eq» hp hq_pr).«mp» hpq
      omega
    · intro hpB
      have hp_mem : p ∈ (range (B + 1)).filter Nat.Prime :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      exact (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (pow_dvd_prod_pow hp_mem)
  · intro p hp hpk
    have hp_mem : p ∈ (range (B + 1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    exact pow_dvd_prod_pow hp_mem

private lemma sqrt_add_one_le_div {A B T : ℕ} (hB : 1 ≤ B) (hT1 : 4 * A * B ^ 2 ≤ T)
    (hT2 : 2 * B ≤ T) : Nat.sqrt (A * T) + 1 ≤ T / B := by
  have h2B_pos : 0 < 2 * B := by omega
  have h1 : 1 ≤ T / (2 * B) := Nat.div_pos hT2 h2B_pos
  have hsq : Nat.sqrt (A * T) ≤ T / (2 * B) := by
    apply Nat.«le_of_lt_succ»
    rw [Nat.sqrt_lt']
    have hmod : T < 2 * B * (T / (2 * B) + 1) := by
      have := Nat.div_add_mod T (2 * B)
      have := Nat.«mod_lt» T h2B_pos
      nlinarith
    have hmul : 4 * B ^ 2 * (A * T) ≤ T * T := by nlinarith
    have hsq2 : T * T < (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) :=
      Nat.mul_lt_mul'' hmod hmod
    have hrew : (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) =
        4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) := by ring
    rw [hrew] at hsq2
    have hlt : 4 * B ^ 2 * (A * T) < 4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) :=
      lt_of_le_of_lt hmul hsq2
    exact (Nat.mul_lt_mul_left (by positivity)).«mp» hlt
  have h2 : 2 * (T / (2 * B)) ≤ T / B := by
    rw [Nat.«le_div_iff_mul_le» (by omega)]
    have hdiv := Nat.div_mul_le_self T (2 * B)
    linarith
  omega

private lemma bad_large_prime_card_le {k A B T : ℕ} (hA : k + 2 ≤ A) :
    ((range T).filter (fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ A * T < B * p ∧ p ∣ A * (u + 1) - 1 - i)).card ≤
    B * (k + 1) * ((range (A * T)).filter Nat.Prime).card := by
  let Bad := (range T).filter (fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ A * T < B * p ∧ p ∣ A * (u + 1) - 1 - i)
  let Pr := (range (A * T)).filter Nat.Prime
  have hsub : Bad ⊆ Pr.«biUnion» (fun p => (Icc 1 B).«biUnion»
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / A - 1))) := by
    intro u hu
    simp only [Bad, mem_filter, mem_range] at hu
    rcases hu with ⟨huT, i, hik, p, hp, hBp, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hApos : 0 < A := by omega
    have hAT_ge : A * (u + 1) ≤ A * T := Nat.mul_le_mul_left A (by omega)
    have hAu1 : k + 2 ≤ A * (u + 1) := le_trans hA (Nat.«le_mul_of_pos_right» A (by omega))
    have hpos : 0 < A * (u + 1) - 1 - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hqB : q ≤ B := by
      have hlt : p * q < B * p := by omega
      have : p * q < p * B := by rwa [Nat.mul_comm B p] at hlt
      have := (Nat.mul_lt_mul_left hp.pos).«mp» this
      omega
    have hpAT : p < A * T := by
      have : p ≤ p * q := Nat.«le_mul_of_pos_right» p (by omega)
      omega
    have heq_u : (p * q + 1 + i) / A - 1 = u := by
      have heq : p * q + 1 + i = A * (u + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left (u + 1) hApos]
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hpAT, hp⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq1, hqB⟩, ?_⟩
    rw [mem_image]
    exact ⟨i, mem_range.mpr (by omega), heq_u⟩
  calc Bad.card
      ≤ (Pr.«biUnion» (fun p => (Icc 1 B).«biUnion»
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / A - 1)))).card :=
        card_le_card hsub
    _ ≤ ∑ p ∈ Pr, ((Icc 1 B).«biUnion»
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / A - 1))).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ Pr, B * (k + 1) := by
        apply sum_le_sum
        intro p _
        calc ((Icc 1 B).«biUnion»
              (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / A - 1))).card
            ≤ ∑ q ∈ Icc 1 B, ((range (k + 1)).image (fun i => (p * q + 1 + i) / A - 1)).card :=
              card_biUnion_le
          _ ≤ ∑ _q ∈ Icc 1 B, (k + 1) := by
              apply sum_le_sum
              intro q _
              exact le_trans card_image_le (by simp)
          _ = B * (k + 1) := by simp [Nat.card_Icc]
    _ = B * (k + 1) * Pr.card := by simp [Nat.mul_comm]

private lemma cofactor_carry_to_log_filter {n p i j : ℕ} (hp : p.Prime)
    (hip : i < p) (hni : i ≤ n) (hdvd : p ∣ n - i) (hj : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    1 ≤ ((Ico 1 (Nat.«log» p (2 * n) + 1)).filter
      fun m => p ^ m ≤ 2 * (n % p ^ m)).card := by
  let q := (n - i) / p
  have hnq : n = p * q + i := by
    have hmul : p * q = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hq_mod_lt : q % p ^ j < p ^ j := Nat.«mod_lt» q hpj_pos
  have hq_div : p ^ j * (q / p ^ j) + q % p ^ j = q := Nat.div_add_mod q (p ^ j)
  have hn_decomp : n = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    calc n = p * q + i := hnq
      _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [hq_div]
      _ = (p * (q % p ^ j) + i) + (p * p ^ j) * (q / p ^ j) := by ring
      _ = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by rw [pow_succ']
  have hrem_lt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    have hle : q % p ^ j + 1 ≤ p ^ j := by omega
    calc p * (q % p ^ j) + i
        < p * (q % p ^ j) + p := by omega
      _ = p * (q % p ^ j + 1) := by ring
      _ ≤ p * p ^ j := Nat.mul_le_mul_left p hle
      _ = p ^ (j + 1) := (pow_succ' p j).symm
  have hn_mod : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
    rw [hn_decomp, Nat.add_mul_mod_self_left, Nat.«mod_eq_of_lt» hrem_lt]
  have hcarry_next : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    rw [hn_mod, pow_succ']
    have hmul : p * p ^ j ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry
    linarith
  have h2n_ge : p ^ (j + 1) ≤ 2 * n := by
    have hmod_le : n % p ^ (j + 1) ≤ n := Nat.«mod_le» n (p ^ (j + 1))
    omega
  have h2n_ne : 2 * n ≠ 0 := by
    have hpj1_pos : 0 < p ^ (j + 1) := pow_pos hp.pos (j + 1)
    omega
  have hlog : j + 1 ≤ Nat.«log» p (2 * n) :=
    (Nat.«le_log_iff_pow_le» hp.«one_lt» h2n_ne).mpr h2n_ge
  apply Finset.card_pos.mpr
  exact ⟨j + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry_next⟩⟩

/-- Positive-density medium-prime cofactor carries along radical-exact progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ A : ℕ, k + 2 ≤ A →
      (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ 4 * (k + 1) * C)) →
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ, S ⊆ range T ∧ T < C * S.card ∧
        ∀ u ∈ S, ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p →
          4 * (k + 1) * C * p ≤ A * T → ∀ i ≤ k,
          p ∣ A * (u + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((A * (u + 1) - 1 - i) / p) % p ^ j)

/-- Sublinear prime-counting bound `π(X) = o(X)` (unconditional by Chebyshev/sieve). -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X₀ : ℕ, ∀ X ≥ X₀, m * ((range X).filter Nat.Prime).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk8
  obtain ⟨C, hC2, hM⟩ := h1 k hk8
  let B := 4 * (k + 1) * C
  have hkB : k + 1 ≤ B := by simp only [B]; nlinarith
  have hB1 : 1 ≤ B := by omega
  let A := ∏ p ∈ (range (B + 1)).filter Nat.Prime, p ^ (k + 1)
  obtain ⟨hA_ge, hA_rad, hA_pow⟩ := primorial_pow_props hk8 hkB
  have hm_pos : 1 ≤ 2 * C * B * (k + 1) * A :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)) (by omega)
  obtain ⟨X₀, hX₀⟩ := h2 (2 * C * B * (k + 1) * A) hm_pos
  let T₀ := max (max (4 * A * B ^ 2) (2 * B)) (X₀ + 1)
  obtain ⟨T, hTge, S, hST, hScard, hSprop⟩ := hM A hA_ge hA_rad T₀
  let U := max B (Nat.sqrt (A * T))
  let Bad := (range T).filter (fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ A * T < B * p ∧ p ∣ A * (u + 1) - 1 - i)
  let G := S \ Bad
  have hT_sqrt : 4 * A * B ^ 2 ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTge
  have hT_2B : 2 * B ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTge
  have hAT_X0 : X₀ ≤ A * T := by
    have hT_X0 : X₀ + 1 ≤ T := le_trans (le_max_right _ _) hTge
    have hA1 : 1 ≤ A := by omega
    nlinarith
  have hU_bound : A * T < (U + 1) ^ (0 + 2) := by
    have hlt_sq : A * T < (Nat.sqrt (A * T) + 1) ^ 2 :=
      Nat.sqrt_lt'.mp (Nat.«lt_succ_self» (Nat.sqrt (A * T)))
    have hle_U : Nat.sqrt (A * T) + 1 ≤ U + 1 :=
      Nat.add_le_add_right (le_max_right B (Nat.sqrt (A * T))) 1
    exact lt_of_lt_of_le hlt_sq (Nat.pow_le_pow_left hle_U 2)
  have hBad_bound : 2 * C * Bad.card ≤ T := by
    have hb1 := bad_large_prime_card_le (B := B) (T := T) hA_ge
    have hb2 := hX₀ (A * T) hAT_X0
    have hmul : A * (2 * C * Bad.card) ≤ A * T := by
      calc A * (2 * C * Bad.card)
          ≤ A * (2 * C * (B * (k + 1) * ((range (A * T)).filter Nat.Prime).card)) :=
            Nat.mul_le_mul_left A (Nat.mul_le_mul_left (2 * C) hb1)
        _ = 2 * C * B * (k + 1) * A * ((range (A * T)).filter Nat.Prime).card := by ring
        _ ≤ A * T := hb2
    exact Nat.«le_of_mul_le_mul_left» hmul (by omega : 0 < A)
  have hS_split : S.card ≤ G.card + Bad.card := by
    have hu : S ⊆ G ∪ Bad := by
      intro x hx
      by_cases hxb : x ∈ Bad
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hG_lin : T < 2 * C * G.card := by
    have hmul : 2 * C * S.card ≤ 2 * C * G.card + 2 * C * Bad.card := by
      calc 2 * C * S.card ≤ 2 * C * (G.card + Bad.card) := Nat.mul_le_mul_left (2 * C) hS_split
        _ = 2 * C * G.card + 2 * C * Bad.card := Nat.mul_add (2 * C) G.card Bad.card
    have h2Scard : 2 * T < 2 * C * S.card := by nlinarith
    omega
  have hG_card : (k + 1) * (T / B ^ 0 / B + (U - B)) < G.card := by
    have hsq : Nat.sqrt (A * T) + 1 ≤ T / B := sqrt_add_one_le_div hB1 hT_sqrt hT_2B
    have hUB : U - B ≤ Nat.sqrt (A * T) := by
      simp only [U]
      omega
    have hdiv0 : T / B ^ 0 / B = T / B := by simp
    rw [hdiv0]
    have hstep1 : (k + 1) * (T / B + (U - B)) ≤ 2 * (k + 1) * (T / B) := by
      have hsum : T / B + (U - B) ≤ 2 * (T / B) := by omega
      calc (k + 1) * (T / B + (U - B))
          ≤ (k + 1) * (2 * (T / B)) := Nat.mul_le_mul_left (k + 1) hsum
        _ = 2 * (k + 1) * (T / B) := by ring
    have hstep2 : B * (2 * (k + 1) * (T / B)) < B * G.card := by
      have hdiv : B * (T / B) ≤ T := Nat.mul_div_le T B
      have hB_eq : B * G.card = 2 * (k + 1) * (2 * C * G.card) := by
        simp only [B]
        ring
      have hlhs : B * (2 * (k + 1) * (T / B)) ≤ 2 * (k + 1) * T := by
        calc B * (2 * (k + 1) * (T / B))
            = 2 * (k + 1) * (B * (T / B)) := by ring
          _ ≤ 2 * (k + 1) * T := Nat.mul_le_mul_left (2 * (k + 1)) hdiv
      have hrhs : 2 * (k + 1) * T < 2 * (k + 1) * (2 * C * G.card) :=
        Nat.mul_lt_mul_of_pos_left hG_lin (by omega)
      omega
    have hlt := (Nat.mul_lt_mul_left (by omega : 0 < B)).«mp» hstep2
    omega
  refine ⟨B, A, 0, T, U, hkB, hA_ge, hA_rad, hA_pow, hU_bound,
    G, Subset.trans sdiff_subset hST, hG_card, ?_⟩
  intro u huG
  dsimp only
  intro p hp hpB hpn e he hmod
  have he1 : e = 1 := by
    have he_bounds := mem_Icc.«mp» he
    omega
  subst he1
  rw [pow_one] at hmod
  rw [mem_sdiff] at huG
  rcases huG with ⟨huS, huBad⟩
  let n := A * (u + 1) - 1
  let i := n % p
  have hik : i ≤ k := hmod
  have hAu1 : k + 2 ≤ A * (u + 1) := le_trans hA_ge (Nat.«le_mul_of_pos_right» A (by omega))
  have hni : i ≤ n := by dsimp [n]; omega
  have hip : i < p := by omega
  have hpdvd : p ∣ n - i := by
    refine ⟨n / p, ?_⟩
    have hdiv := Nat.div_add_mod n p
    dsimp [i] at *
    omega
  have hBp_le : B * p ≤ A * T := by
    by_contra hgt
    apply huBad
    simp only [Bad, mem_filter]
    exact ⟨hST huS, i, hik, p, hp, by omega, hpdvd⟩
  obtain ⟨j, hj1, hcarry⟩ := hSprop u huS p hp hpB hBp_le i hik hpdvd
  exact cofactor_carry_to_log_filter hp hip hni hpdvd hj1 hcarry

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R3
