import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R1
import Mathlib

/-!
Proof of `OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1.H1`
(Fürer–Goldreich–Mansour–Sipser–Zachos 1989): every `AM` protocol admits an equivalent
polynomial-time `AM` protocol with perfect completeness and soundness `1/3`.

The proof has three self-contained parts:
1. Parallel repetition (`t = 2 * s`, `s = 6 * (m + 4)`) amplifies both completeness and
   soundness errors to `(8 / 9) ^ s` via a multiplicative Chernoff weight sum over `ℕ`.
2. Lautemann XOR-shifting with `k = 12 * (m + 1)` shifts achieves perfect completeness
   (`k * 8 ^ s < 9 ^ s`) while preserving soundness `≤ 1 / 3` (`3 * 2 ^ N * 8 ^ (s * k) ≤ 9 ^ (s * k)`).
3. A small verified bit-stack command language (`PureCmd`) compiles into a polynomial-time
   oracle-calling `Turing.FinTM2` implementing binary arithmetic (`add`, `sub`/`lt`, `mul`,
   `sqrt`, `pair`, `unpair`, `xor`, polynomial evaluation, and bit-slicing) to witness `InP V₁`.
-/

namespace OMA.Proof_opg_unconditional_derandomization_of_mathcal_am_R1_H1

open Computability Turing
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

/- ### Part 1: Parallel Repetition + Lautemann XOR-Shift Combinatorics -/

private def amS (m : ℕ) : ℕ := 6 * (m + 4)
private def amT (m : ℕ) : ℕ := 2 * amS m
private def amN (m : ℕ) : ℕ := amT m * m
private def amK (m : ℕ) : ℕ := 12 * (m + 1)
private def amM (m : ℕ) : ℕ := (amK m + 1) * amN m

private noncomputable def amPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 12 * (p + Polynomial.C 1) + Polynomial.C 1) *
    (Polynomial.C 12 * (p + Polynomial.C 4)) * p

private lemma amPoly_eval (p : Polynomial ℕ) (L : ℕ) :
    (amPoly p).eval L = amM (p.eval L) := by
  simp only [amPoly, amM, amK, amN, amT, amS, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C]
  ring

private def chunk (w i m : ℕ) : ℕ := (w / 2 ^ (i * m)) % 2 ^ m

private def amVerifier (p : Polynomial ℕ) (V : ℕ → Bool) (z : ℕ) : Bool :=
  let x := z.unpair.1
  let R := z.unpair.2.unpair.1
  let Y := z.unpair.2.unpair.2
  let m := p.eval (encodeNat x).length
  let s := amS m
  let t := amT m
  let N := amN m
  let k := amK m
  let a := Y % 2 ^ N
  decide (∀ j ∈ Finset.range k,
    s ≤ ((Finset.range t).filter fun i =>
      let u_ji := (R / 2 ^ (j * N + i * m)) % 2 ^ m
      let a_i := (a / 2 ^ (i * m)) % 2 ^ m
      let y_ji := (Y / 2 ^ ((j + 1) * N + i * m)) % 2 ^ m
      V (Nat.pair x (Nat.pair (Nat.xor a_i u_ji) y_ji)) = true).card)

private lemma filter_card_add_neg {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun a => ¬ P a)).card = s.card := by
  have hdisj : Disjoint (s.filter P) (s.filter (fun a => ¬ P a)) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]

private def hasWit (V : ℕ → Bool) (x m r : ℕ) : Bool :=
  decide (((Finset.range (2 ^ m)).filter fun y => V (Nat.pair x (Nat.pair r y)) = true).Nonempty)

private lemma hasWit_eq_true_iff (V : ℕ → Bool) (x m r : ℕ) :
    hasWit V x m r = true ↔
      ∃ y ∈ Finset.range (2 ^ m), V (Nat.pair x (Nat.pair r y)) = true := by
  simp only [hasWit, decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter]

private lemma goodCoins_eq_hasWit (V : ℕ → Bool) (x m : ℕ) :
    goodCoins V x m = ((Finset.range (2 ^ m)).filter fun r => hasWit V x m r = true).card := by
  unfold goodCoins
  congr 1
  ext r
  simp only [Finset.mem_filter, hasWit_eq_true_iff]

private lemma chunk_xor (a u i m : ℕ) :
    chunk (Nat.xor a u) i m = Nat.xor (chunk a i m) (chunk u i m) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [chunk, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < m
  · simp [hb, Nat.testBit_xor, Nat.testBit_div_two_pow]
  · simp [hb]

private lemma chunk_shift (W j N i m : ℕ) :
    ((W / 2 ^ (j * N)) / 2 ^ (i * m)) % 2 ^ m = (W / 2 ^ (j * N + i * m)) % 2 ^ m := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

private lemma chunk_mod_eq {W i t m : ℕ} (hi : i < t) :
    ((W % 2 ^ (t * m)) / 2 ^ (i * m)) % 2 ^ m = (W / 2 ^ (i * m)) % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < m
  · have hlt : i * m + b < t * m := by
      have h1 : (i + 1) * m ≤ t * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    have hlt' : b + i * m < t * m := by omega
    simp [hb, hlt']
  · simp [hb]

private def packDigits (m : ℕ) : ∀ t : ℕ, (Fin t → ℕ) → ℕ
  | 0, _ => 0
  | t + 1, f => f 0 + 2 ^ m * packDigits m t (fun i => f i.succ)

private lemma packDigits_lt (m : ℕ) : ∀ (t : ℕ) (f : Fin t → ℕ),
    (∀ i, f i < 2 ^ m) → packDigits m t f < 2 ^ (t * m)
  | 0, _, _ => by simp [packDigits]
  | t + 1, f, hf => by
    simp only [packDigits]
    have h0 : f 0 < 2 ^ m := hf 0
    have hrec : packDigits m t (fun i => f i.succ) < 2 ^ (t * m) :=
      packDigits_lt m t (fun i => f i.succ) (fun i => hf i.succ)
    have hmul : 2 ^ ((t + 1) * m) = 2 ^ m * 2 ^ (t * m) := by
      rw [← pow_add]; congr 1; ring
    rw [hmul]
    nlinarith

private lemma chunk_packDigits (m : ℕ) : ∀ (t : ℕ) (f : Fin t → ℕ),
    (∀ i, f i < 2 ^ m) → ∀ i : Fin t, chunk (packDigits m t f) i.1 m = f i
  | 0, _, _, i => Fin.elim0 i
  | t + 1, f, hf, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [chunk, Fin.val_zero, zero_mul, pow_zero, Nat.div_one, packDigits]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      simp only [chunk, Fin.val_succ, packDigits]
      have hpow : 2 ^ ((j.1 + 1) * m) = 2 ^ m * 2 ^ (j.1 * m) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact chunk_packDigits m t (fun k => f k.succ) (fun k => hf k.succ) j

private lemma parallel_chernoff (m s : ℕ) (A : Finset ℕ) (hAsub : A ⊆ Finset.range (2 ^ m))
    (hAcard : 3 * A.card ≤ 2 ^ m) :
    9 ^ s * ((Finset.range (2 ^ (2 * s * m))).filter fun r =>
      s ≤ ((Finset.range (2 * s)).filter fun i => chunk r i m ∈ A).card).card ≤
      8 ^ s * 2 ^ (2 * s * m) := by
  set t := 2 * s
  let Good : Finset ℕ := (Finset.range (2 ^ (t * m))).filter fun r =>
    s ≤ ((Finset.range t).filter fun i => chunk r i m ∈ A).card
  let wt : ℕ → ℕ := fun u => if u ∈ A then 2 else 1
  let W : ℕ → ℕ := fun r => ∏ i ∈ Finset.range t, wt (chunk r i m)
  have hW_pow : ∀ r, W r = 2 ^ ((Finset.range t).filter fun i => chunk r i m ∈ A).card := by
    intro r
    dsimp only [W, wt]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsum_ge : 2 ^ s * Good.card ≤ ∑ r ∈ Finset.range (2 ^ (t * m)), W r := by
    calc 2 ^ s * Good.card
        = ∑ _r ∈ Good, 2 ^ s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ Good, W r := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [hW_pow]
          exact Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ Finset.range (2 ^ (t * m)), W r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_eq : ∀ q : ℕ,
      ∑ r ∈ Finset.range (2 ^ (q * m)), (∏ i ∈ Finset.range q, wt (chunk r i m)) =
        (∑ u ∈ Finset.range (2 ^ m), wt u) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hbij :
          ∑ r ∈ Finset.range (2 ^ ((q + 1) * m)), (∏ i ∈ Finset.range (q + 1), wt (chunk r i m)) =
          ∑ p ∈ Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ (q * m)),
            wt p.1 * ∏ i ∈ Finset.range q, wt (chunk p.2 i m) := by
        refine Finset.sum_bij (fun r _ => (r % 2 ^ m, r / 2 ^ m)) ?_ ?_ ?_ ?_
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
            Finset.mem_range.mpr ?_⟩
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          have : q * m + m = (q + 1) * m := by ring
          rwa [this]
        · intro r₁ _ r₂ _ heq
          have ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [← Nat.mod_add_div r₁ (2 ^ m), ← Nat.mod_add_div r₂ (2 ^ m), h1, h2]
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have h1 := Finset.mem_range.mp hp1
          have h2 := Finset.mem_range.mp hp2
          refine ⟨p.1 + 2 ^ m * p.2, Finset.mem_range.mpr ?_, ?_⟩
          · have hmul : 2 ^ ((q + 1) * m) = 2 ^ m * 2 ^ (q * m) := by
              rw [← pow_add]; congr 1; ring
            rw [hmul]; nlinarith
          · exact Prod.ext
              (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1])
              (by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add])
        · intro r _
          rw [Finset.prod_range_succ']
          have h0 : chunk r 0 m = r % 2 ^ m := by simp [chunk]
          rw [h0, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpow : 2 ^ ((i + 1) * m) = 2 ^ m * 2 ^ (i * m) := by
            rw [← pow_add]; congr 1; ring
          simp only [chunk, hpow, ← Nat.div_div_eq_div_mul]
      rw [hbij, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, ih, pow_succ']
  have hwt_sum : ∑ u ∈ Finset.range (2 ^ m), wt u = 2 ^ m + A.card := by
    dsimp only [wt]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hfilt : (Finset.range (2 ^ m)).filter (fun u => u ∈ A) = A := by
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hu => ⟨hAsub hu, hu⟩⟩
    have hcompl : ((Finset.range (2 ^ m)).filter (fun u => u ∉ A)).card + A.card = 2 ^ m := by
      have h := filter_card_add_neg (Finset.range (2 ^ m)) (fun u => u ∈ A)
      rw [hfilt, Finset.card_range] at h
      omega
    rw [hfilt]
    omega
  have hbase : 3 * (2 ^ m + A.card) ≤ 4 * 2 ^ m := by omega
  have hpow_bd : 3 ^ t * (2 ^ m + A.card) ^ t ≤ 4 ^ t * (2 ^ m) ^ t := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hbase t
  have hsum_bd : 3 ^ t * (2 ^ s * Good.card) ≤ 4 ^ t * (2 ^ m) ^ t := by
    calc 3 ^ t * (2 ^ s * Good.card)
        ≤ 3 ^ t * ∑ r ∈ Finset.range (2 ^ (t * m)), W r := Nat.mul_le_mul_left _ hsum_ge
      _ = 3 ^ t * (2 ^ m + A.card) ^ t := by rw [hsum_eq t, hwt_sum]
      _ ≤ 4 ^ t * (2 ^ m) ^ t := hpow_bd
  have h3t : 3 ^ t = 9 ^ s := by
    dsimp only [t]; rw [pow_mul]; norm_num
  have h4t : 4 ^ t = 2 ^ s * 8 ^ s := by
    dsimp only [t]; rw [pow_mul, show 4 ^ 2 = 2 * 8 by decide, mul_pow]
  have h2m : (2 ^ m) ^ t = 2 ^ (t * m) := by rw [← pow_mul, mul_comm]
  rw [h3t, h4t, h2m] at hsum_bd
  have hre : 2 ^ s * (9 ^ s * Good.card) ≤ 2 ^ s * (8 ^ s * 2 ^ (t * m)) := by linarith
  exact Nat.le_of_mul_le_mul_left hre (by positivity)

private lemma nine_pow_six : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide

private lemma shift_completeness_arith (m : ℕ) :
    amK m * 8 ^ amS m < 9 ^ amS m := by
  have hlin : ∀ n : ℕ, 12 * (n + 1) < 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
      omega
  have hpow : 2 ^ (m + 4) * 8 ^ amS m ≤ 9 ^ amS m := by
    dsimp only [amS]
    calc 2 ^ (m + 4) * 8 ^ (6 * (m + 4))
        = (2 * 8 ^ 6) ^ (m + 4) := by rw [mul_pow, ← pow_mul]
      _ ≤ (9 ^ 6) ^ (m + 4) := Nat.pow_le_pow_left nine_pow_six _
      _ = 9 ^ (6 * (m + 4)) := by rw [← pow_mul]
  have hlt : amK m * 8 ^ amS m < 2 ^ (m + 4) * 8 ^ amS m :=
    Nat.mul_lt_mul_of_pos_right (hlin m) (by positivity)
  exact lt_of_lt_of_le hlt hpow

private lemma shift_soundness_arith (m : ℕ) :
    3 * 2 ^ amN m * 8 ^ (amS m * amK m) ≤ 9 ^ (amS m * amK m) := by
  set s := amS m
  have hs1 : 1 ≤ s := by dsimp only [s, amS]; omega
  have hexp : s * amK m = 6 * (s * (2 * m + 2)) := by
    dsimp only [amK]; ring
  have hpow : 2 ^ (s * (2 * m + 2)) * 8 ^ (s * amK m) ≤ 9 ^ (s * amK m) := by
    rw [hexp]
    calc 2 ^ (s * (2 * m + 2)) * 8 ^ (6 * (s * (2 * m + 2)))
        = (2 * 8 ^ 6) ^ (s * (2 * m + 2)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (9 ^ 6) ^ (s * (2 * m + 2)) := Nat.pow_le_pow_left nine_pow_six _
      _ = 9 ^ (6 * (s * (2 * m + 2))) := by rw [← pow_mul]
  have h2s : 3 ≤ 2 ^ (2 * s) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsplit : 2 ^ (s * (2 * m + 2)) = 2 ^ (2 * s) * 2 ^ amN m := by
    dsimp only [amN, amT]
    rw [← pow_add]
    congr 1; ring
  have h3 : 3 * 2 ^ amN m ≤ 2 ^ (s * (2 * m + 2)) := by
    rw [hsplit]
    exact Nat.mul_le_mul_right _ h2s
  exact (Nat.mul_le_mul_right _ h3).trans hpow

private lemma amVerifier_completeness (p : Polynomial ℕ) (V : ℕ → Bool) (x : ℕ)
    (hc : 2 * 2 ^ p.eval (encodeNat x).length ≤ 3 * goodCoins V x (p.eval (encodeNat x).length)) :
    goodCoins (amVerifier p V) x (amM (p.eval (encodeNat x).length)) =
      2 ^ amM (p.eval (encodeNat x).length) := by
  set m := p.eval (encodeNat x).length
  set s := amS m
  set t := amT m
  set N := amN m
  set k := amK m
  set M := amM m
  let G : Finset ℕ := (Finset.range (2 ^ m)).filter fun r => hasWit V x m r = true
  let B : Finset ℕ := (Finset.range (2 ^ m)).filter fun r => ¬ hasWit V x m r = true
  have hGB : G.card + B.card = 2 ^ m := by
    have h := filter_card_add_neg (Finset.range (2 ^ m)) (fun r => hasWit V x m r = true)
    rw [Finset.card_range] at h
    exact h
  have hG_eq : goodCoins V x m = G.card := goodCoins_eq_hasWit V x m
  have hB_bd : 3 * B.card ≤ 2 ^ m := by omega
  let B' : Finset ℕ := (Finset.range (2 ^ N)).filter fun r =>
    s ≤ ((Finset.range t).filter fun i => chunk r i m ∈ B).card
  have hB'_bd : 9 ^ s * B'.card ≤ 8 ^ s * 2 ^ N :=
    parallel_chernoff m s B (Finset.filter_subset _ _) hB_bd
  have hkB' : k * B'.card < 2 ^ N := by
    have hmul : 9 ^ s * (k * B'.card) ≤ k * (8 ^ s * 2 ^ N) := by
      calc 9 ^ s * (k * B'.card) = k * (9 ^ s * B'.card) := by ring
        _ ≤ k * (8 ^ s * 2 ^ N) := Nat.mul_le_mul_left k hB'_bd
    have hlt : k * (8 ^ s * 2 ^ N) < 9 ^ s * 2 ^ N := by
      calc k * (8 ^ s * 2 ^ N) = (k * 8 ^ s) * 2 ^ N := by ring
        _ < 9 ^ s * 2 ^ N := Nat.mul_lt_mul_of_pos_right (shift_completeness_arith m) (by positivity)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hlt)
  rw [goodCoins_eq_hasWit, Finset.filter_eq_self.mpr, Finset.card_range]
  intro R hR
  rw [hasWit_eq_true_iff]
  let u : Fin k → ℕ := fun j => chunk R j.1 N
  have hu_lt : ∀ j : Fin k, u j < 2 ^ N := fun j => Nat.mod_lt _ (by positivity)
  let BadA : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun j =>
    (Finset.range (2 ^ N)).filter fun a => Nat.xor a (u j) ∈ B'
  have hBadA_card : BadA.card < 2 ^ N := by
    have hle : BadA.card ≤ ∑ j : Fin k,
        ((Finset.range (2 ^ N)).filter fun a => Nat.xor a (u j) ∈ B').card :=
      Finset.card_biUnion_le
    have hfiber : ∀ j : Fin k,
        ((Finset.range (2 ^ N)).filter fun a => Nat.xor a (u j) ∈ B').card = B'.card := by
      intro j
      refine Finset.card_bij (fun a _ => Nat.xor a (u j)) ?_ ?_ ?_
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ heq
        have := congrArg (fun v => Nat.xor v (u j)) heq
        simpa [Nat.xor_assoc] using this
      · intro b hb
        have hb_lt : b < 2 ^ N := Finset.mem_range.mp (Finset.filter_subset _ _ hb)
        refine ⟨Nat.xor b (u j), Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.xor_lt_two_pow hb_lt (hu_lt j)), ?_⟩, ?_⟩
        · simpa [Nat.xor_assoc] using hb
        · simp
    have hsum : ∑ j : Fin k, ((Finset.range (2 ^ N)).filter fun a => Nat.xor a (u j) ∈ B').card =
        k * B'.card := by
      rw [Finset.sum_congr rfl fun j _ => hfiber j, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    omega
  have hex_a : ∃ a ∈ Finset.range (2 ^ N), a ∉ BadA := by
    have hlt : BadA.card < (Finset.range (2 ^ N)).card := by rwa [Finset.card_range]
    obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, ha, hnot⟩
  obtain ⟨a, ha_mem, ha_good⟩ := hex_a
  have ha_lt : a < 2 ^ N := Finset.mem_range.mp ha_mem
  have ha_shift : ∀ j : Fin k, Nat.xor a (u j) ∉ B' := by
    intro j hj
    apply ha_good
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ha_mem, hj⟩⟩
  let w : Fin k → Fin t → ℕ := fun j i =>
    let S := (Finset.range (2 ^ m)).filter fun y =>
      V (Nat.pair x (Nat.pair (chunk (Nat.xor a (u j)) i.1 m) y)) = true
    if h : S.Nonempty then S.min' h else 0
  have hw_lt : ∀ j i, w j i < 2 ^ m := by
    intro j i
    dsimp only [w]
    split_ifs with h
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    · positivity
  let yBlock : Fin k → ℕ := fun j => packDigits m t (w j)
  have hyBlock_lt : ∀ j, yBlock j < 2 ^ N := fun j => packDigits_lt m t (w j) (hw_lt j)
  let Yblocks : Fin (k + 1) → ℕ := Fin.cons a yBlock
  have hYblocks_lt : ∀ idx, Yblocks idx < 2 ^ N := by
    intro idx
    refine Fin.cases ha_lt hyBlock_lt idx
  let Y : ℕ := packDigits N (k + 1) Yblocks
  refine ⟨Y, Finset.mem_range.mpr (packDigits_lt N (k + 1) Yblocks hYblocks_lt), ?_⟩
  dsimp only [amVerifier]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  dsimp only
  rw [decide_eq_true_eq]
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  let jf : Fin k := ⟨j, hjk⟩
  have hnotB' : Nat.xor a (u jf) ∉ B' := ha_shift jf
  have hlt_s : ((Finset.range t).filter fun i => chunk (Nat.xor a (u jf)) i m ∈ B).card < s := by
    by_contra hge
    apply hnotB'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.xor_lt_two_pow ha_lt (hu_lt jf)), by omega⟩
  have hsum_gb : ((Finset.range t).filter fun i => chunk (Nat.xor a (u jf)) i m ∈ G).card +
      ((Finset.range t).filter fun i => chunk (Nat.xor a (u jf)) i m ∈ B).card = t := by
    have h1 := filter_card_add_neg (Finset.range t)
      (fun i => chunk (Nat.xor a (u jf)) i m ∈ G)
    rw [Finset.card_range] at h1
    have h2 : (Finset.range t).filter (fun i => ¬ chunk (Nat.xor a (u jf)) i m ∈ G) =
        (Finset.range t).filter (fun i => chunk (Nat.xor a (u jf)) i m ∈ B) := by
      ext i
      simp only [Finset.mem_filter, G, B]
      have hlt : chunk (Nat.xor a (u jf)) i m ∈ Finset.range (2 ^ m) :=
        Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hlt, fun h3 => h2 ⟨hlt, h3⟩⟩,
        fun ⟨h1, _, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => h2 h3⟩⟩
    rw [h2] at h1
    exact h1
  have hge_s : s ≤ ((Finset.range t).filter fun i => chunk (Nat.xor a (u jf)) i m ∈ G).card := by
    have ht2 : t = 2 * s := rfl
    omega
  have hY0 : Y % 2 ^ N = a := by
    have := chunk_packDigits N (k + 1) Yblocks hYblocks_lt 0
    simpa [chunk, Y, Yblocks] using this
  have hYj : chunk Y (j + 1) N = yBlock jf := by
    have := chunk_packDigits N (k + 1) Yblocks hYblocks_lt jf.succ
    simpa [Y, Yblocks] using this
  refine hge_s.trans (Finset.card_le_card fun i hi => ?_)
  rcases Finset.mem_filter.mp hi with ⟨hit, hiG⟩
  have hit' : i < t := Finset.mem_range.mp hit
  refine Finset.mem_filter.mpr ⟨hit, ?_⟩
  have hne_S : ((Finset.range (2 ^ m)).filter fun y =>
      V (Nat.pair x (Nat.pair (chunk (Nat.xor a (u jf)) i m) y)) = true).Nonempty := by
    have hhw : hasWit V x m (chunk (Nat.xor a (u jf)) i m) = true := (Finset.mem_filter.mp hiG).2
    simpa [hasWit] using hhw
  have hw_ok : V (Nat.pair x (Nat.pair (chunk (Nat.xor a (u jf)) i m) (w jf ⟨i, hit'⟩))) = true := by
    dsimp only [w]
    rw [dif_pos hne_S]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne_S)).2
  have hxor_eq : Nat.xor ((Y % 2 ^ N / 2 ^ (i * m)) % 2 ^ m)
      ((R / 2 ^ (j * N + i * m)) % 2 ^ m) = chunk (Nat.xor a (u jf)) i m := by
    have hRchunk : (R / 2 ^ (j * N + i * m)) % 2 ^ m = chunk (u jf) i m := by
      dsimp only [u, jf, chunk]
      have hN : N = t * m := rfl
      rw [hN, chunk_mod_eq hit', ← hN, chunk_shift]
    rw [hY0, hRchunk, chunk_xor]
    rfl
  have hy_eq : (Y / 2 ^ ((j + 1) * N + i * m)) % 2 ^ m = w jf ⟨i, hit'⟩ := by
    have h1 : chunk (yBlock jf) i m = w jf ⟨i, hit'⟩ := chunk_packDigits m t (w jf) (hw_lt jf) ⟨i, hit'⟩
    have hN : N = t * m := rfl
    have h2 : (Y / 2 ^ ((j + 1) * N + i * m)) % 2 ^ m = chunk (chunk Y (j + 1) N) i m := by
      dsimp only [chunk]
      rw [hN, chunk_mod_eq hit', ← hN, chunk_shift]
    rw [h2, hYj]
    exact h1
  rw [hxor_eq, hy_eq]
  exact hw_ok

private lemma amVerifier_soundness (p : Polynomial ℕ) (V : ℕ → Bool) (x : ℕ)
    (hs : 3 * goodCoins V x (p.eval (encodeNat x).length) ≤ 2 ^ p.eval (encodeNat x).length) :
    3 * goodCoins (amVerifier p V) x (amM (p.eval (encodeNat x).length)) ≤
      2 ^ amM (p.eval (encodeNat x).length) := by
  set m := p.eval (encodeNat x).length
  set s := amS m
  set t := amT m
  set N := amN m
  set k := amK m
  set M := amM m
  let G : Finset ℕ := (Finset.range (2 ^ m)).filter fun r => hasWit V x m r = true
  have hG_eq : goodCoins V x m = G.card := goodCoins_eq_hasWit V x m
  have hG_bd : 3 * G.card ≤ 2 ^ m := by omega
  let G' : Finset ℕ := (Finset.range (2 ^ N)).filter fun r =>
    s ≤ ((Finset.range t).filter fun i => chunk r i m ∈ G).card
  have hG'_bd : 9 ^ s * G'.card ≤ 8 ^ s * 2 ^ N :=
    parallel_chernoff m s G (Finset.filter_subset _ _) hG_bd
  let GoodR : Finset ℕ := (Finset.range (2 ^ M)).filter fun R => hasWit (amVerifier p V) x M R = true
  have hGoodR_eq : goodCoins (amVerifier p V) x M = GoodR.card :=
    goodCoins_eq_hasWit (amVerifier p V) x M
  rw [hGoodR_eq]
  let GoodU : Finset ℕ := (Finset.range (2 ^ (k * N))).filter fun U =>
    ((Finset.range (2 ^ N)).filter fun a =>
      ∀ j < k, Nat.xor a (chunk U j N) ∈ G').Nonempty
  have hsub_R : GoodR ⊆ (Finset.range (2 ^ M)).filter fun R => R % 2 ^ (k * N) ∈ GoodU := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hR_rng, hRw⟩
    rcases (hasWit_eq_true_iff (amVerifier p V) x M R).mp hRw with ⟨Y, _, hV1⟩
    refine Finset.mem_filter.mpr ⟨hR_rng, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩⟩
    dsimp only [amVerifier] at hV1
    rw [Nat.unpair_pair, Nat.unpair_pair] at hV1
    dsimp only at hV1
    rw [decide_eq_true_eq] at hV1
    refine ⟨Y % 2 ^ N, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), fun j hjk => ?_⟩⟩
    have hj : j ∈ Finset.range k := Finset.mem_range.mpr hjk
    have hchunk_U : chunk (R % 2 ^ (k * N)) j N = chunk R j N := chunk_mod_eq hjk
    rw [hchunk_U]
    have ha_lt : Y % 2 ^ N < 2 ^ N := Nat.mod_lt _ (by positivity)
    have hu_lt : chunk R j N < 2 ^ N := Nat.mod_lt _ (by positivity)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.xor_lt_two_pow ha_lt hu_lt), ?_⟩
    have hcnt := hV1 j hj
    refine hcnt.trans (Finset.card_le_card fun i hi => ?_)
    rcases Finset.mem_filter.mp hi with ⟨hit, hV_ok⟩
    have hit' : i < t := Finset.mem_range.mp hit
    refine Finset.mem_filter.mpr ⟨hit, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩⟩
    rw [hasWit_eq_true_iff]
    refine ⟨(Y / 2 ^ ((j + 1) * N + i * m)) % 2 ^ m,
      Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    have hxor_eq : chunk (Nat.xor (Y % 2 ^ N) (chunk R j N)) i m =
        Nat.xor ((Y % 2 ^ N / 2 ^ (i * m)) % 2 ^ m) ((R / 2 ^ (j * N + i * m)) % 2 ^ m) := by
      rw [chunk_xor]
      congr 1
      dsimp only [chunk]
      have hN : N = t * m := rfl
      rw [hN, chunk_mod_eq hit', ← hN, chunk_shift]
    rw [hxor_eq]
    exact hV_ok
  have hGoodR_le : GoodR.card ≤ 2 ^ N * GoodU.card := by
    calc GoodR.card
        ≤ ((Finset.range (2 ^ M)).filter fun R => R % 2 ^ (k * N) ∈ GoodU).card :=
          Finset.card_le_card hsub_R
      _ = (GoodU ×ˢ Finset.range (2 ^ N)).card := by
          refine Finset.card_bij (fun R _ => (R % 2 ^ (k * N), R / 2 ^ (k * N))) ?_ ?_ ?_
          · intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hR_rng, hmod⟩
            have hR_lt := Finset.mem_range.mp hR_rng
            refine Finset.mem_product.mpr ⟨hmod, Finset.mem_range.mpr ?_⟩
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
            have hM : N + k * N = M := by dsimp only [M, amM]; ring
            rwa [hM]
          · intro R₁ _ R₂ _ heq
            have ⟨h1, h2⟩ := Prod.mk.inj heq
            rw [← Nat.mod_add_div R₁ (2 ^ (k * N)), ← Nat.mod_add_div R₂ (2 ^ (k * N)), h1, h2]
          · intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            have h1 : p.1 < 2 ^ (k * N) := Finset.mem_range.mp (Finset.filter_subset _ _ hp1)
            have h2 : p.2 < 2 ^ N := Finset.mem_range.mp hp2
            have hM : 2 ^ M = 2 ^ (k * N) * 2 ^ N := by
              rw [← pow_add]; congr 1; dsimp only [M, amM]; ring
            refine ⟨p.1 + 2 ^ (k * N) * p.2, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [hM]; nlinarith), ?_⟩, ?_⟩
            · rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
            · exact Prod.ext
                (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1])
                (by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add])
      _ = 2 ^ N * GoodU.card := by rw [Finset.card_product, Finset.card_range, mul_comm]
  have hGoodU_le : GoodU.card ≤ 2 ^ N * G'.card ^ k := by
    have hsub : GoodU ⊆ (Finset.range (2 ^ N)).biUnion fun a =>
        (Finset.range (2 ^ (k * N))).filter fun U => ∀ j < k, Nat.xor a (chunk U j N) ∈ G' := by
      intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUr, a, ha⟩
      rcases Finset.mem_filter.mp ha with ⟨ha_rng, hall⟩
      exact Finset.mem_biUnion.mpr ⟨a, ha_rng, Finset.mem_filter.mpr ⟨hUr, hall⟩⟩
    have hfiber : ∀ a < 2 ^ N, ∀ q : ℕ,
        ((Finset.range (2 ^ (q * N))).filter fun U =>
          ∀ j < q, Nat.xor a (chunk U j N) ∈ G').card = G'.card ^ q := by
      intro a ha q
      induction q with
      | zero => simp
      | succ q ih =>
        let S1 := (Finset.range (2 ^ N)).filter fun u => Nat.xor a u ∈ G'
        let S2 := (Finset.range (2 ^ (q * N))).filter fun U =>
          ∀ j < q, Nat.xor a (chunk U j N) ∈ G'
        have hS1 : S1.card = G'.card := by
          refine Finset.card_bij (fun u _ => Nat.xor a u) ?_ ?_ ?_
          · intro u hu; exact (Finset.mem_filter.mp hu).2
          · intro u₁ _ u₂ _ heq
            have := congrArg (fun v => Nat.xor a v) heq
            simpa [← Nat.xor_assoc] using this
          · intro g hg
            have hg_lt : g < 2 ^ N := Finset.mem_range.mp (Finset.filter_subset _ _ hg)
            refine ⟨Nat.xor a g, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.xor_lt_two_pow ha hg_lt), ?_⟩, ?_⟩
            · simpa [← Nat.xor_assoc] using hg
            · simp
        have hbij : ((Finset.range (2 ^ ((q + 1) * N))).filter fun U =>
            ∀ j < q + 1, Nat.xor a (chunk U j N) ∈ G').card = (S1 ×ˢ S2).card := by
          refine Finset.card_bij (fun U _ => (U % 2 ^ N, U / 2 ^ N)) ?_ ?_ ?_
          · intro U hU
            rcases Finset.mem_filter.mp hU with ⟨hUr, hall⟩
            have hUlt := Finset.mem_range.mp hUr
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
            · simpa [chunk] using hall 0 (Nat.zero_lt_succ q)
            · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
              have : q * N + N = (q + 1) * N := by ring
              rwa [this]
            · intro j hj
              have h := hall (j + 1) (by omega)
              have hpow : 2 ^ ((j + 1) * N) = 2 ^ N * 2 ^ (j * N) := by
                rw [← pow_add]; congr 1; ring
              simpa only [chunk, hpow, ← Nat.div_div_eq_div_mul] using h
          · intro U₁ _ U₂ _ heq
            have ⟨h1, h2⟩ := Prod.mk.inj heq
            rw [← Nat.mod_add_div U₁ (2 ^ N), ← Nat.mod_add_div U₂ (2 ^ N), h1, h2]
          · intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rcases Finset.mem_filter.mp hp1 with ⟨h1r, h1g⟩
            rcases Finset.mem_filter.mp hp2 with ⟨h2r, h2g⟩
            have h1 := Finset.mem_range.mp h1r
            have h2 := Finset.mem_range.mp h2r
            have h2N : 0 < 2 ^ N := by positivity
            have hmul : 2 ^ ((q + 1) * N) = 2 ^ N * 2 ^ (q * N) := by
              rw [← pow_add]; congr 1; ring
            refine ⟨p.1 + 2 ^ N * p.2, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [hmul]; nlinarith), ?_⟩, ?_⟩
            · intro j hj
              cases j with
              | zero =>
                simpa [chunk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1] using h1g
              | succ j =>
                have hj' : j < q := by omega
                have hpow : 2 ^ ((j + 1) * N) = 2 ^ N * 2 ^ (j * N) := by
                  rw [← pow_add]; congr 1; ring
                have hdiv : (p.1 + 2 ^ N * p.2) / 2 ^ N = p.2 := by
                  rw [Nat.add_mul_div_left _ _ h2N, Nat.div_eq_of_lt h1, zero_add]
                have hch : chunk (p.1 + 2 ^ N * p.2) (j + 1) N = chunk p.2 j N := by
                  simp only [chunk, hpow, ← Nat.div_div_eq_div_mul, hdiv]
                rw [hch]
                exact h2g j hj'
            · exact Prod.ext
                (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1])
                (by rw [Nat.add_mul_div_left _ _ h2N, Nat.div_eq_of_lt h1, zero_add])
        rw [hbij, Finset.card_product, hS1]
        dsimp only [S2]
        rw [ih, pow_succ']
    calc GoodU.card
        ≤ ((Finset.range (2 ^ N)).biUnion fun a =>
            (Finset.range (2 ^ (k * N))).filter fun U =>
              ∀ j < k, Nat.xor a (chunk U j N) ∈ G').card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Finset.range (2 ^ N),
            ((Finset.range (2 ^ (k * N))).filter fun U =>
              ∀ j < k, Nat.xor a (chunk U j N) ∈ G').card :=
          Finset.card_biUnion_le
      _ = ∑ _a ∈ Finset.range (2 ^ N), G'.card ^ k :=
          Finset.sum_congr rfl fun a ha => hfiber a (Finset.mem_range.mp ha) k
      _ = 2 ^ N * G'.card ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hGk : 9 ^ (s * k) * G'.card ^ k ≤ 8 ^ (s * k) * 2 ^ (k * N) := by
    have h := Nat.pow_le_pow_left hG'_bd k
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N k] at h
    exact h
  have harith := shift_soundness_arith m
  have hfinal : 9 ^ (s * k) * (3 * GoodR.card) ≤ 9 ^ (s * k) * 2 ^ M := by
    have hM : 2 ^ M = 2 ^ N * 2 ^ (k * N) := by
      rw [← pow_add]; congr 1; dsimp only [M, amM]; ring
    calc 9 ^ (s * k) * (3 * GoodR.card)
        ≤ 9 ^ (s * k) * (3 * (2 ^ N * (2 ^ N * G'.card ^ k))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (hGoodR_le.trans (Nat.mul_le_mul_left _ hGoodU_le)))
      _ = 3 * 2 ^ N * 2 ^ N * (9 ^ (s * k) * G'.card ^ k) := by ring
      _ ≤ 3 * 2 ^ N * 2 ^ N * (8 ^ (s * k) * 2 ^ (k * N)) := Nat.mul_le_mul_left _ hGk
      _ = (3 * 2 ^ N * 8 ^ (s * k)) * (2 ^ N * 2 ^ (k * N)) := by ring
      _ ≤ 9 ^ (s * k) * (2 ^ N * 2 ^ (k * N)) := Nat.mul_le_mul_right _ harith
      _ = 9 ^ (s * k) * 2 ^ M := by rw [hM]
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

/- ### Part 2: PureCmd Bit-Stack Language, Compiler, and Oracle Machine Wrapper -/

private inductive PureCmd (S : Type) where
  | nop
  | push (k : S) (b : Bool)
  | pop (k : S)
  | seq (c₁ c₂ : PureCmd S)
  | ifEmpty (k : S) (t f : PureCmd S)
  | ifTop (k : S) (t f : PureCmd S)
  | whileNonEmpty (k : S) (body : PureCmd S)

private inductive Exec {S : Type} [DecidableEq S] :
    PureCmd S → (S → List Bool) → (S → List Bool) → ℕ → Prop
  | nop (st) : Exec .nop st st 0
  | push (k b st) : Exec (.push k b) st (Function.update st k (b :: st k)) 1
  | pop (k st) : Exec (.pop k) st (Function.update st k (st k).tail) 1
  | seq {c₁ c₂ st st₁ st₂ t₁ t₂} :
      Exec c₁ st st₁ t₁ → Exec c₂ st₁ st₂ t₂ → Exec (.seq c₁ c₂) st st₂ (t₁ + t₂)
  | ifEmpty_true {k t f st st' n} : st k = [] → Exec t st st' n →
      Exec (.ifEmpty k t f) st st' (1 + n)
  | ifEmpty_false {k t f st st' n} : st k ≠ [] → Exec f st st' n →
      Exec (.ifEmpty k t f) st st' (1 + n)
  | ifTop_true {k t f st st' n} : (st k).head? = some true → Exec t st st' n →
      Exec (.ifTop k t f) st st' (1 + n)
  | ifTop_false {k t f st st' n} : (st k).head? ≠ some true → Exec f st st' n →
      Exec (.ifTop k t f) st st' (1 + n)
  | while_stop {k body st} : st k = [] → Exec (.whileNonEmpty k body) st st 1
  | while_step {k body st st₁ st₂ t₁ t₂} : st k ≠ [] →
      Exec body st st₁ t₁ → Exec (.whileNonEmpty k body) st₁ st₂ t₂ →
      Exec (.whileNonEmpty k body) st st₂ (1 + t₁ + t₂)

private def PureCmd.Lab {S : Type} : PureCmd S → Type
  | .nop => Empty
  | .push _ _ => Unit
  | .pop _ => Unit
  | .seq c₁ c₂ => c₁.Lab ⊕ c₂.Lab
  | .ifEmpty _ t f => Unit ⊕ (t.Lab ⊕ f.Lab)
  | .ifTop _ t f => Unit ⊕ (t.Lab ⊕ f.Lab)
  | .whileNonEmpty _ body => Unit ⊕ body.Lab

private def PureCmd.labDecEq {S : Type} : (c : PureCmd S) → DecidableEq c.Lab
  | .nop => inferInstanceAs (DecidableEq Empty)
  | .push _ _ => inferInstanceAs (DecidableEq Unit)
  | .pop _ => inferInstanceAs (DecidableEq Unit)
  | .seq c₁ c₂ =>
      letI := c₁.labDecEq; letI := c₂.labDecEq
      inferInstanceAs (DecidableEq (c₁.Lab ⊕ c₂.Lab))
  | .ifEmpty _ t f =>
      letI := t.labDecEq; letI := f.labDecEq
      inferInstanceAs (DecidableEq (Unit ⊕ (t.Lab ⊕ f.Lab)))
  | .ifTop _ t f =>
      letI := t.labDecEq; letI := f.labDecEq
      inferInstanceAs (DecidableEq (Unit ⊕ (t.Lab ⊕ f.Lab)))
  | .whileNonEmpty _ body =>
      letI := body.labDecEq
      inferInstanceAs (DecidableEq (Unit ⊕ body.Lab))

private instance PureCmd.labFintype {S : Type} : (c : PureCmd S) → Fintype c.Lab
  | .nop => inferInstanceAs (Fintype Empty)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ => inferInstanceAs (Fintype Unit)
  | .seq c₁ c₂ =>
      letI := c₁.labFintype; letI := c₂.labFintype
      inferInstanceAs (Fintype (c₁.Lab ⊕ c₂.Lab))
  | .ifEmpty _ t f =>
      letI := t.labFintype; letI := f.labFintype
      inferInstanceAs (Fintype (Unit ⊕ (t.Lab ⊕ f.Lab)))
  | .ifTop _ t f =>
      letI := t.labFintype; letI := f.labFintype
      inferInstanceAs (Fintype (Unit ⊕ (t.Lab ⊕ f.Lab)))
  | .whileNonEmpty _ body =>
      letI := body.labFintype
      inferInstanceAs (Fintype (Unit ⊕ body.Lab))

private def PureCmd.entry {S Λ : Type} : (c : PureCmd S) → (c.Lab → Λ) → Λ → Λ
  | .nop, _, exit => exit
  | .push _ _, emb, _ => emb ()
  | .pop _, emb, _ => emb ()
  | .seq c₁ c₂, emb, exit => c₁.entry (emb ∘ Sum.inl) (c₂.entry (emb ∘ Sum.inr) exit)
  | .ifEmpty _ _ _, emb, _ => emb (Sum.inl ())
  | .ifTop _ _ _, emb, _ => emb (Sum.inl ())
  | .whileNonEmpty _ _, emb, _ => emb (Sum.inl ())

private def PureCmd.prog {S K Λ σ : Type} {Γ : K → Type}
    (stEmb : S → K) (sym : ∀ s, Bool ≃ Γ (stEmb s))
    (rd : σ → Option Bool) (wr : σ → Option Bool → σ) :
    (c : PureCmd S) → (c.Lab → Λ) → Λ → c.Lab → TM2.Stmt Γ Λ σ
  | .nop, _, _, l => Empty.elim l
  | .push k b, _, exit, () =>
      TM2.Stmt.push (stEmb k) (fun _ => sym k b) (TM2.Stmt.goto fun _ => exit)
  | .pop k, _, exit, () =>
      TM2.Stmt.pop (stEmb k) (fun v _ => v) (TM2.Stmt.goto fun _ => exit)
  | .seq c₁ c₂, emb, exit, l =>
      Sum.elim
        (c₁.prog stEmb sym rd wr (emb ∘ Sum.inl) (c₂.entry (emb ∘ Sum.inr) exit))
        (c₂.prog stEmb sym rd wr (emb ∘ Sum.inr) exit) l
  | .ifEmpty k t f, emb, exit, l =>
      match l with
      | .inl () =>
          TM2.Stmt.peek (stEmb k) (fun v o => wr v (o.map (sym k).symm))
            (TM2.Stmt.branch (fun v => (rd v).isNone)
              (TM2.Stmt.load (fun v => wr v none)
                (TM2.Stmt.goto fun _ => t.entry (emb ∘ Sum.inr ∘ Sum.inl) exit))
              (TM2.Stmt.load (fun v => wr v none)
                (TM2.Stmt.goto fun _ => f.entry (emb ∘ Sum.inr ∘ Sum.inr) exit)))
      | .inr (.inl l') => t.prog stEmb sym rd wr (emb ∘ Sum.inr ∘ Sum.inl) exit l'
      | .inr (.inr l') => f.prog stEmb sym rd wr (emb ∘ Sum.inr ∘ Sum.inr) exit l'
  | .ifTop k t f, emb, exit, l =>
      match l with
      | .inl () =>
          TM2.Stmt.peek (stEmb k) (fun v o => wr v (o.map (sym k).symm))
            (TM2.Stmt.branch (fun v => rd v == some true)
              (TM2.Stmt.load (fun v => wr v none)
                (TM2.Stmt.goto fun _ => t.entry (emb ∘ Sum.inr ∘ Sum.inl) exit))
              (TM2.Stmt.load (fun v => wr v none)
                (TM2.Stmt.goto fun _ => f.entry (emb ∘ Sum.inr ∘ Sum.inr) exit)))
      | .inr (.inl l') => t.prog stEmb sym rd wr (emb ∘ Sum.inr ∘ Sum.inl) exit l'
      | .inr (.inr l') => f.prog stEmb sym rd wr (emb ∘ Sum.inr ∘ Sum.inr) exit l'
  | .whileNonEmpty k body, emb, exit, l =>
      match l with
      | .inl () =>
          TM2.Stmt.peek (stEmb k) (fun v o => wr v (o.map (sym k).symm))
            (TM2.Stmt.branch (fun v => (rd v).isNone)
              (TM2.Stmt.load (fun v => wr v none) (TM2.Stmt.goto fun _ => exit))
              (TM2.Stmt.load (fun v => wr v none)
                (TM2.Stmt.goto fun _ => body.entry (emb ∘ Sum.inr) (emb (Sum.inl ())))))
      | .inr l' => body.prog stEmb sym rd wr (emb ∘ Sum.inr) (emb (Sum.inl ())) l'

private lemma step_iter_add {α : Type*} (step : α → Option α) (a b c : α) (m n : ℕ)
    (h1 : (flip bind step)^[m] (some a) = some b)
    (h2 : (flip bind step)^[n] (some b) = some c) :
    (flip bind step)^[m + n] (some a) = some c := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma step_iter_one {α : Type*} (step : α → Option α) (a b : α)
    (h : step a = some b) : (flip bind step)^[1] (some a) = some b := by
  simpa [Function.iterate_one, flip] using h

private structure HostMatch {S K : Type} {Γ : K → Type}
    (stEmb : S ↪ K) (sym : ∀ s, Bool ≃ Γ (stEmb s))
    (frozen : ∀ j, List (Γ j)) (st : S → List Bool) (T : ∀ j, List (Γ j)) : Prop where
  inside : ∀ s, T (stEmb s) = (st s).map (sym s)
  outside : ∀ j, (∀ s, stEmb s ≠ j) → T j = frozen j

private lemma HostMatch.update {S K : Type} [DecidableEq S] [DecidableEq K] {Γ : K → Type}
    {stEmb : S ↪ K} {sym : ∀ s, Bool ≃ Γ (stEmb s)}
    {frozen : ∀ j, List (Γ j)} {st : S → List Bool} {T : ∀ j, List (Γ j)}
    (h : HostMatch stEmb sym frozen st T) (s : S) (xs : List Bool) :
    HostMatch stEmb sym frozen (Function.update st s xs)
      (Function.update T (stEmb s) (xs.map (sym s))) := by
  constructor
  · intro s'
    by_cases hs : s' = s
    · subst hs; simp
    · have hne : stEmb s' ≠ stEmb s := fun e => hs (stEmb.injective e)
      simpa [Function.update_of_ne hs, Function.update_of_ne hne] using h.inside s'
  · intro j hj
    have hne : j ≠ stEmb s := (hj s).symm
    simpa [Function.update_of_ne hne] using h.outside j hj

private lemma exec_compile {S K Λ σ : Type} [DecidableEq S] [DecidableEq K] {Γ : K → Type}
    (stEmb : S ↪ K) (sym : ∀ s, Bool ≃ Γ (stEmb s))
    (rd : σ → Option Bool) (wr : σ → Option Bool → σ)
    (hrw : ∀ v o, rd (wr v o) = o) (hww : ∀ v o₁ o₂, wr (wr v o₁) o₂ = wr v o₂)
    (P : Λ → TM2.Stmt Γ Λ σ) (base : σ) (hbase : wr base none = base)
    (frozen : ∀ j, List (Γ j)) :
    ∀ {c : PureCmd S} {emb : c.Lab → Λ} {exit : Λ},
      (∀ l, P (emb l) = c.prog stEmb sym rd wr emb exit l) →
      ∀ {st st' : S → List Bool} {n : ℕ}, Exec c st st' n →
      ∀ T : ∀ j, List (Γ j), HostMatch stEmb sym frozen st T →
        ∃ T', HostMatch stEmb sym frozen st' T' ∧
          (flip bind (TM2.step P))^[n] (some ⟨some (c.entry emb exit), base, T⟩) =
            some ⟨some exit, base, T'⟩ := by
  intro c emb exit hP st st' n hex
  have hrd_none : rd base = none := by
    have := hrw base none
    rwa [hbase] at this
  induction hex generalizing exit with
  | nop st =>
    intro T hT
    exact ⟨T, hT, rfl⟩
  | push k b st =>
    intro T hT
    refine ⟨Function.update T (stEmb k) ((b :: st k).map (sym k)), hT.update k _, ?_⟩
    apply step_iter_one
    simp only [TM2.step, PureCmd.entry, hP (), PureCmd.prog, TM2.stepAux, hT.inside k, List.map_cons]
  | pop k st =>
    intro T hT
    refine ⟨Function.update T (stEmb k) ((st k).tail.map (sym k)), hT.update k _, ?_⟩
    apply step_iter_one
    simp only [TM2.step, PureCmd.entry, hP (), PureCmd.prog, TM2.stepAux, hT.inside k, List.map_tail]
  | seq h1 h2 ih1 ih2 =>
    intro T hT
    obtain ⟨T₁, hT₁, hr1⟩ := ih1 (emb := emb ∘ Sum.inl)
      (exit := PureCmd.entry _ (emb ∘ Sum.inr) exit)
      (fun l => hP (.inl l)) T hT
    obtain ⟨T₂, hT₂, hr2⟩ := ih2 (emb := emb ∘ Sum.inr) (exit := exit)
      (fun l => hP (.inr l)) T₁ hT₁
    exact ⟨T₂, hT₂, step_iter_add _ _ _ _ _ _ hr1 hr2⟩
  | ifEmpty_true hk ht ih =>
    intro T hT
    have hstep : TM2.step P ⟨some (PureCmd.entry (.ifEmpty _ _ _) emb exit), base, T⟩ =
        some ⟨some (PureCmd.entry _ (emb ∘ Sum.inr ∘ Sum.inl) exit), base, T⟩ := by
      simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
        hT.inside _, hk, List.map_nil, List.head?_nil, Option.map_none, Option.isNone_none,
        cond_true, hbase, hrd_none]
    obtain ⟨T', hT', hr⟩ := ih (emb := emb ∘ Sum.inr ∘ Sum.inl)
      (fun l => hP (.inr (.inl l))) T hT
    exact ⟨T', hT', step_iter_add _ _ _ _ 1 _ (step_iter_one _ _ _ hstep) hr⟩
  | @ifEmpty_false k t f st st' n hk hf ih =>
    intro T hT
    have hnone : ((st k).map (sym k)).head?.map (sym k).symm ≠ none := by
      cases hst : st k with
      | nil => exact absurd hst hk
      | cons b bs => simp
    have hisn : (((st k).map (sym k)).head?.map (sym k).symm).isNone = false :=
      Option.isNone_iff_eq_none.not.mpr hnone |> Bool.eq_false_iff.mpr
    have hstep : TM2.step P ⟨some (PureCmd.entry (.ifEmpty k t f) emb exit), base, T⟩ =
        some ⟨some (PureCmd.entry f (emb ∘ Sum.inr ∘ Sum.inr) exit), base, T⟩ := by
      simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
        hT.inside k, hrw, hisn, cond_false, hww, hbase]
    obtain ⟨T', hT', hr⟩ := ih (emb := emb ∘ Sum.inr ∘ Sum.inr)
      (fun l => hP (.inr (.inr l))) T hT
    exact ⟨T', hT', step_iter_add _ _ _ _ 1 _ (step_iter_one _ _ _ hstep) hr⟩
  | @ifTop_true k t f st st' n hk ht ih =>
    intro T hT
    have hhead : ((st k).map (sym k)).head?.map (sym k).symm = some true := by
      cases hst : st k with
      | nil => simp [hst] at hk
      | cons b bs =>
        simp [hst] at hk
        subst hk
        simp
    have hstep : TM2.step P ⟨some (PureCmd.entry (.ifTop k t f) emb exit), base, T⟩ =
        some ⟨some (PureCmd.entry t (emb ∘ Sum.inr ∘ Sum.inl) exit), base, T⟩ := by
      simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
        hT.inside k, hhead, hrw, beq_self_eq_true, cond_true, hww, hbase]
    obtain ⟨T', hT', hr⟩ := ih (emb := emb ∘ Sum.inr ∘ Sum.inl)
      (fun l => hP (.inr (.inl l))) T hT
    exact ⟨T', hT', step_iter_add _ _ _ _ 1 _ (step_iter_one _ _ _ hstep) hr⟩
  | @ifTop_false k t f st st' n hk hf ih =>
    intro T hT
    have hhead : (((st k).map (sym k)).head?.map (sym k).symm == some true) = false := by
      cases hst : st k with
      | nil => simp
      | cons b bs =>
        cases b
        · simp
        · simp [hst] at hk
    have hstep : TM2.step P ⟨some (PureCmd.entry (.ifTop k t f) emb exit), base, T⟩ =
        some ⟨some (PureCmd.entry f (emb ∘ Sum.inr ∘ Sum.inr) exit), base, T⟩ := by
      simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
        hT.inside k, hrw, hhead, cond_false, hww, hbase]
    obtain ⟨T', hT', hr⟩ := ih (emb := emb ∘ Sum.inr ∘ Sum.inr)
      (fun l => hP (.inr (.inr l))) T hT
    exact ⟨T', hT', step_iter_add _ _ _ _ 1 _ (step_iter_one _ _ _ hstep) hr⟩
  | @while_stop k body st hk =>
    intro T hT
    refine ⟨T, hT, step_iter_one _ _ _ ?_⟩
    simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
      hT.inside k, hk, List.map_nil, List.head?_nil, Option.map_none, Option.isNone_none,
      cond_true, hbase, hrd_none]
  | @while_step k body st st₁ st₂ t₁ t₂ hk hbody hrest ih_body ih_rest =>
    intro T hT
    have hnone : ((st k).map (sym k)).head?.map (sym k).symm ≠ none := by
      cases hst : st k with
      | nil => exact absurd hst hk
      | cons b bs => simp
    have hisn : (((st k).map (sym k)).head?.map (sym k).symm).isNone = false :=
      Option.isNone_iff_eq_none.not.mpr hnone |> Bool.eq_false_iff.mpr
    have hstep : TM2.step P ⟨some (PureCmd.entry (.whileNonEmpty k body) emb exit), base, T⟩ =
        some ⟨some (PureCmd.entry body (emb ∘ Sum.inr) (emb (.inl ()))), base, T⟩ := by
      simp only [TM2.step, PureCmd.entry, hP (.inl ()), PureCmd.prog, TM2.stepAux,
        hT.inside k, hrw, hisn, cond_false, hww, hbase]
    obtain ⟨T₁, hT₁, hr1⟩ := ih_body (emb := emb ∘ Sum.inr) (exit := emb (.inl ()))
      (fun l => hP (.inr l)) T hT
    obtain ⟨T₂, hT₂, hr2⟩ := ih_rest hP T₁ hT₁
    exact ⟨T₂, hT₂, step_iter_add _ _ _ _ (1 + _) _
      (step_iter_add _ _ _ _ 1 _ (step_iter_one _ _ _ hstep) hr1) hr2⟩

/- #### Oracle Machine Wrapper: Init → (Call Q → Step)* → Halt -/

private inductive OPhase
  | checkDone | reverse | transfer | finish
  deriving DecidableEq

private instance : Fintype OPhase :=
  ⟨{.checkDone, .reverse, .transfer, .finish}, by intro x; cases x <;> simp⟩

private def liftQStmt {K K' Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (embK : K ↪ K') (sym : ∀ k, Γ k ≃ Γ' (embK k))
    (embL : Λ → Λ') (exitL : Λ')
    (rd : σ' → σ) (wr : σ' → σ → σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (embK k) (fun w => sym k (f (rd w))) (liftQStmt embK sym embL exitL rd wr q)
  | .peek k f q => .peek (embK k) (fun w o => wr w (f (rd w) (o.map (sym k).symm)))
      (liftQStmt embK sym embL exitL rd wr q)
  | .pop k f q => .pop (embK k) (fun w o => wr w (f (rd w) (o.map (sym k).symm)))
      (liftQStmt embK sym embL exitL rd wr q)
  | .load f q => .load (fun w => wr w (f (rd w))) (liftQStmt embK sym embL exitL rd wr q)
  | .branch f q₁ q₂ => .branch (fun w => f (rd w))
      (liftQStmt embK sym embL exitL rd wr q₁) (liftQStmt embK sym embL exitL rd wr q₂)
  | .goto f => .goto (fun w => embL (f (rd w)))
  | .halt => .goto (fun _ => exitL)

private lemma liftQ_stepAux {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type}
    (embK : K ↪ K') (sym : ∀ k, Γ k ≃ Γ' (embK k))
    (embL : Λ → Λ') (exitL : Λ')
    (rd : σ' → σ) (wr : σ' → σ → σ')
    (hrw : ∀ w v, rd (wr w v) = v) (hww : ∀ w v u, wr (wr w v) u = wr w u)
    (base : σ') (frozen : ∀ j, List (Γ' j)) :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) (T : ∀ j, List (Γ' j)),
      (∀ k, T (embK k) = (s k).map (sym k)) →
      (∀ j, (∀ k, embK k ≠ j) → T j = frozen j) →
      let c := TM2.stepAux q v s
      let C := TM2.stepAux (liftQStmt embK sym embL exitL rd wr q) (wr base v) T
      C.l = (match c.l with | none => some exitL | some l => some (embL l)) ∧
      C.var = wr base c.var ∧
      (∀ k, C.stk (embK k) = (c.stk k).map (sym k)) ∧
      (∀ j, (∀ k, embK k ≠ j) → C.stk j = frozen j) := by
  intro q
  induction q with
  | push k f q ih =>
    intro v s T hin hout
    simp only [liftQStmt, TM2.stepAux, hrw, hin k]
    refine ih v (Function.update s k (f v :: s k))
      (Function.update T (embK k) (sym k (f v) :: (s k).map (sym k))) ?_ ?_
    · intro k'
      by_cases hk : k' = k
      · subst hk; simp
      · have hne : embK k' ≠ embK k := fun e => hk (embK.injective e)
        simpa [Function.update_of_ne hk, Function.update_of_ne hne] using hin k'
    · intro j hj
      have hne : j ≠ embK k := (hj k).symm
      simpa [Function.update_of_ne hne] using hout j hj
  | peek k f q ih =>
    intro v s T hin hout
    have hhead : ((s k).map (sym k)).head?.map (sym k).symm = (s k).head? := by
      cases s k <;> simp
    simp only [liftQStmt, TM2.stepAux, hrw, hww, hin k, hhead]
    exact ih _ s T hin hout
  | pop k f q ih =>
    intro v s T hin hout
    have hhead : ((s k).map (sym k)).head?.map (sym k).symm = (s k).head? := by
      cases s k <;> simp
    simp only [liftQStmt, TM2.stepAux, hrw, hww, hin k, hhead]
    refine ih _ (Function.update s k (s k).tail)
      (Function.update T (embK k) ((s k).map (sym k)).tail) ?_ ?_
    · intro k'
      by_cases hk : k' = k
      · subst hk; simp
      · have hne : embK k' ≠ embK k := fun e => hk (embK.injective e)
        simpa [Function.update_of_ne hk, Function.update_of_ne hne] using hin k'
    · intro j hj
      have hne : j ≠ embK k := (hj k).symm
      simpa [Function.update_of_ne hne] using hout j hj
  | load f q ih =>
    intro v s T hin hout
    simp only [liftQStmt, TM2.stepAux, hrw, hww]
    exact ih _ s T hin hout
  | branch f q₁ q₂ ih1 ih2 =>
    intro v s T hin hout
    simp only [liftQStmt, TM2.stepAux, hrw]
    cases f v
    · exact ih2 v s T hin hout
    · exact ih1 v s T hin hout
  | goto f =>
    intro v s T hin hout
    simp only [liftQStmt, TM2.stepAux, hrw]
    exact ⟨trivial, trivial, hin, hout⟩
  | halt =>
    intro v s T hin hout
    simp only [liftQStmt, TM2.stepAux]
    exact ⟨trivial, trivial, hin, hout⟩

private lemma iter_bind_none {α : Type*} (f : α → Option α) :
    ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_bind_none f t

private lemma liftQ_iter {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type}
    (embK : K ↪ K') (sym : ∀ k, Γ k ≃ Γ' (embK k))
    (embL : Λ → Λ') (exitL : Λ')
    (rd : σ' → σ) (wr : σ' → σ → σ')
    (hrw : ∀ w v, rd (wr w v) = v) (hww : ∀ w v u, wr (wr w v) u = wr w u)
    (p : Λ → TM2.Stmt Γ Λ σ) (P : Λ' → TM2.Stmt Γ' Λ' σ')
    (hP : ∀ l, P (embL l) = liftQStmt embK sym embL exitL rd wr (p l))
    (base : σ') (frozen : ∀ j, List (Γ' j)) :
    ∀ (t : ℕ) (c d : TM2.Cfg Γ Λ σ) (T : ∀ j, List (Γ' j)),
      (∀ k, T (embK k) = (c.stk k).map (sym k)) →
      (∀ j, (∀ k, embK k ≠ j) → T j = frozen j) →
      (flip bind (TM2.step p))^[t] (some c) = some d →
      ∃ T', (∀ k, T' (embK k) = (d.stk k).map (sym k)) ∧
        (∀ j, (∀ k, embK k ≠ j) → T' j = frozen j) ∧
        (flip bind (TM2.step P))^[t]
          (some ⟨match c.l with | none => some exitL | some l => some (embL l), wr base c.var, T⟩) =
          some ⟨match d.l with | none => some exitL | some l => some (embL l), wr base d.var, T'⟩ := by
  intro t
  induction t with
  | zero =>
    intro c d T hin hout h
    have hcd : c = d := Option.some.inj h
    subst hcd
    exact ⟨T, hin, hout, rfl⟩
  | succ t ih =>
    intro c d T hin hout h
    rw [Function.iterate_succ_apply] at h
    cases hc : c.l with
    | none =>
      have hnone : TM2.step p c = none := by
        cases c; simp only [TM2.step] at hc ⊢; rw [hc]
      rw [show flip bind (TM2.step p) (some c) = TM2.step p c from rfl, hnone,
        iter_bind_none] at h
      exact absurd h (by simp)
    | some l =>
      have h1 : TM2.step p c = some (TM2.stepAux (p l) c.var c.stk) := by
        cases c; simp only [TM2.step] at hc ⊢; rw [hc]
      rw [show flip bind (TM2.step p) (some c) = TM2.step p c from rfl, h1] at h
      have hstep := liftQ_stepAux embK sym embL exitL rd wr hrw hww base frozen (p l) c.var c.stk T hin hout
      obtain ⟨hl', hv', hin', hout'⟩ := hstep
      obtain ⟨T', hin'', hout'', hrun⟩ := ih _ d _ hin' hout' h
      refine ⟨T', hin'', hout'', ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only
      have hP1 : flip bind (TM2.step P)
          (some ⟨some (embL l), wr base c.var, T⟩) =
          some (TM2.stepAux (liftQStmt embK sym embL exitL rd wr (p l)) (wr base c.var) T) := by
        simp [flip, TM2.step, hP l]
      rw [hP1]
      have hcfg : TM2.stepAux (liftQStmt embK sym embL exitL rd wr (p l)) (wr base c.var) T =
          ⟨match (TM2.stepAux (p l) c.var c.stk).l with | none => some exitL | some l => some (embL l),
            wr base (TM2.stepAux (p l) c.var c.stk).var,
            (TM2.stepAux (liftQStmt embK sym embL exitL rd wr (p l)) (wr base c.var) T).stk⟩ := by
        rcases hC : TM2.stepAux (liftQStmt embK sym embL exitL rd wr (p l)) (wr base c.var) T with ⟨lC, vC, sC⟩
        rw [hC] at hl' hv'
        dsimp only at hl' hv'
        rw [hl', hv']
      rw [hcfg]
      exact hrun

private structure OracleMachineSpec (S : Type) [DecidableEq S] [Fintype S] where
  k₀ : S
  k₁ : S
  arg : S
  done : S
  harg_ne_done : arg ≠ done
  initCmd : PureCmd S
  stepCmd : PureCmd S

private def OracleMachineSpec.build {S : Type} [DecidableEq S] [Fintype S]
    (M : OracleMachineSpec S) (Q : FinTM2) (ei : Q.Γ Q.k₀ ≃ Bool) (eo : Q.Γ Q.k₁ ≃ Bool) : FinTM2 :=
  letI := Q.kFin
  letI := Q.ΛFin
  letI := Q.σFin
  letI := M.initCmd.labDecEq
  letI := M.initCmd.labFintype
  letI := M.stepCmd.labDecEq
  letI := M.stepCmd.labFintype
  let embQ : Q.K ↪ S ⊕ (Q.K ⊕ Unit) := ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let initEntry : (M.initCmd.Lab ⊕ M.stepCmd.Lab) ⊕ (OPhase ⊕ Q.Λ) :=
    M.initCmd.entry (fun l => .inl (.inl l)) (.inr (.inl .reverse))
  let stepEntry : (M.initCmd.Lab ⊕ M.stepCmd.Lab) ⊕ (OPhase ⊕ Q.Λ) :=
    M.stepCmd.entry (fun l => .inl (.inr l)) (.inr (.inl .checkDone))
  { K := S ⊕ (Q.K ⊕ Unit)
    k₀ := .inl M.k₀
    k₁ := .inl M.k₁
    Γ := Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool))
    Λ := (M.initCmd.Lab ⊕ M.stepCmd.Lab) ⊕ (OPhase ⊕ Q.Λ)
    main := initEntry
    σ := Option Bool × Q.σ
    initialState := (none, Q.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun l =>
      match l with
      | .inl (.inl l₁) =>
          M.initCmd.prog Sum.inl (fun _ => Equiv.refl Bool) Prod.fst (fun w o => (o, w.2))
            (fun l => .inl (.inl l)) (.inr (.inl .reverse)) l₁
      | .inl (.inr l₂) =>
          M.stepCmd.prog Sum.inl (fun _ => Equiv.refl Bool) Prod.fst (fun w o => (o, w.2))
            (fun l => .inl (.inr l)) (.inr (.inl .checkDone)) l₂
      | .inr (.inl .checkDone) =>
          .pop (.inl M.done) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.load (fun w => (none, w.2)) .halt)
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse))))
      | .inr (.inl .reverse) =>
          .pop (.inl M.arg) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.push (.inr (.inr ())) (fun w => w.1.getD false)
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse))))
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer))))
      | .inr (.inl .transfer) =>
          .pop (.inr (.inr ())) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.1.getD false))
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer))))
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inr Q.main))))
      | .inr (.inl .finish) =>
          .pop (.inr (.inl Q.k₁)) (fun w o => (o.map eo, w.2))
            (.push (.inl M.arg) (fun w => w.1.getD false)
              (.load (fun w => (none, w.2)) (.goto fun _ => stepEntry)))
      | .inr (.inr lq) =>
          liftQStmt embQ (fun _ => Equiv.refl _) (fun l => .inr (.inr l)) (.inr (.inl .finish))
            Prod.snd (fun w v => (w.1, v)) (Q.m lq) }

private inductive OracleTrace {S : Type} [DecidableEq S] [Fintype S]
    (M : OracleMachineSpec S) (V : ℕ → Bool) (cost : ℕ → ℕ) :
    (S → List Bool) → (S → List Bool) → ℕ → Prop
  | halt {st st₁ t_step} (q : ℕ) :
      st M.arg = encodeNat q →
      Exec M.stepCmd (Function.update st M.arg [V q]) st₁ t_step →
      st₁ M.done = [true] →
      OracleTrace M V cost st (Function.update st₁ M.done [])
        (cost (encodeNat q).length + 2 * (encodeNat q).length + 4 + t_step)
  | loop {st st₁ st₂ t_step t_rest} (q : ℕ) :
      st M.arg = encodeNat q →
      Exec M.stepCmd (Function.update st M.arg [V q]) st₁ t_step →
      st₁ M.done = [] →
      OracleTrace M V cost st₁ st₂ t_rest →
      OracleTrace M V cost st st₂
        (cost (encodeNat q).length + 2 * (encodeNat q).length + 4 + t_step + t_rest)

private def OracleMachineSpec.mkStk {S : Type} [DecidableEq S] [Fintype S]
    (Q : FinTM2) (st : S → List Bool) :
    ∀ j : S ⊕ (Q.K ⊕ Unit), List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j)
  | .inl s => st s
  | .inr (.inl _) => []
  | .inr (.inr ()) => []

private lemma OracleMachineSpec.run_trace {S : Type} [DecidableEq S] [Fintype S]
    (M : OracleMachineSpec S) (Q : FinTM2) (ei : Q.Γ Q.k₀ ≃ Bool) (eo : Q.Γ Q.k₁ ≃ Bool)
    (V : ℕ → Bool) (cost : ℕ → ℕ)
    (hQ : ∀ q : ℕ, TM2OutputsInTime Q ((encodeNat q).map ei.symm) (some [eo.symm (V q)])
      (cost (encodeNat q).length))
    {st st' : S → List Bool} {n : ℕ}
    (htr : OracleTrace M V cost st st' n) :
    ∃ steps ≤ n,
      (flip bind (M.build Q ei eo).step)^[steps]
        (some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), OracleMachineSpec.mkStk Q st⟩) =
        some ⟨none, (none, Q.initialState), OracleMachineSpec.mkStk Q st'⟩ := by
  classical
  let m : ((M.initCmd.Lab ⊕ M.stepCmd.Lab) ⊕ (OPhase ⊕ Q.Λ)) →
      TM2.Stmt (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)))
        ((M.initCmd.Lab ⊕ M.stepCmd.Lab) ⊕ (OPhase ⊕ Q.Λ)) (Option Bool × Q.σ) :=
    (M.build Q ei eo).m
  change ∃ steps ≤ n,
    (flip bind (TM2.step m))^[steps]
      (some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), OracleMachineSpec.mkStk Q st⟩) =
      some ⟨none, (none, Q.initialState), OracleMachineSpec.mkStk Q st'⟩
  let stEmb : S ↪ S ⊕ (Q.K ⊕ Unit) := ⟨Sum.inl, Sum.inl_injective⟩
  let symS : ∀ s : S, Bool ≃ Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) (stEmb s) :=
    fun _ => Equiv.refl Bool
  let embQ : Q.K ↪ S ⊕ (Q.K ⊕ Unit) :=
    ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let symQ : ∀ k : Q.K, Q.Γ k ≃ Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) (embQ k) :=
    fun _ => Equiv.refl _
  let emptyAux : ∀ j : S ⊕ (Q.K ⊕ Unit),
      List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j) := fun _ => []
  have hmk_match : ∀ st₀, HostMatch stEmb symS emptyAux st₀ (OracleMachineSpec.mkStk Q st₀) := by
    intro st₀
    constructor
    · intro s
      change st₀ s = (st₀ s).map (Equiv.refl Bool)
      simp
    · intro j hj
      cases j with
      | inl s => exact False.elim (hj s rfl)
      | inr j' => cases j' with | inl k => rfl | inr u => cases u; rfl
  have hmk_eq : ∀ st₀ T, HostMatch stEmb symS emptyAux st₀ T → T = OracleMachineSpec.mkStk Q st₀ := by
    intro st₀ T hT
    funext j
    cases j with
    | inl s =>
      have h := hT.inside s
      change T (.inl s) = (st₀ s).map (Equiv.refl Bool) at h
      simpa [OracleMachineSpec.mkStk] using h
    | inr j' =>
      have hout := hT.outside (.inr j') (fun s h => Sum.inl_ne_inr h)
      cases j' with | inl k => exact hout | inr u => cases u; exact hout
  let revStk : (S → List Bool) → List Bool → List Bool →
      ∀ j : S ⊕ (Q.K ⊕ Unit), List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j) :=
    fun st₀ w acc j => match j with
      | .inl s => if s = M.arg then w else st₀ s
      | .inr (.inl _) => []
      | .inr (.inr ()) => acc
  let transStk : (S → List Bool) → List (Q.Γ Q.k₀) → List Bool →
      ∀ j : S ⊕ (Q.K ⊕ Unit), List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j) :=
    fun st₀ acc w j => match j with
      | .inl s => if s = M.arg then [] else st₀ s
      | .inr (.inl k) => if hk : k = Q.k₀ then hk ▸ acc else []
      | .inr (.inr ()) => w
  have hrev : ∀ (st₀ : S → List Bool) (w acc : List Bool),
      (flip bind (TM2.step m))^[w.length + 1]
        (some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), revStk st₀ w acc⟩) =
        some ⟨some (.inr (.inl .transfer)), (none, Q.initialState), revStk st₀ [] (w.reverse ++ acc)⟩ := by
    intro st₀ w
    induction w with
    | nil =>
      intro acc
      apply step_iter_one
      have hm : m (.inr (.inl .reverse)) =
          .pop (.inl M.arg) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.push (.inr (.inr ())) (fun w => w.1.getD false)
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse))))
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer)))) := rfl
      have harg0 : revStk st₀ [] acc (.inl M.arg) = [] := by simp [revStk]
      change some (TM2.stepAux (m (.inr (.inl .reverse))) (none, Q.initialState) (revStk st₀ [] acc)) = _
      rw [hm]
      simp only [TM2.stepAux, harg0]
      change some (TM2.Cfg.mk (some (Sum.inr (Sum.inl OPhase.transfer))) (none, Q.initialState)
        (Function.update (revStk st₀ [] acc) (Sum.inl M.arg) [])) = _
      apply congrArg some
      congr 1
      funext j
      dsimp only [Function.update]
      cases j with
      | inl s =>
        by_cases hs : s = M.arg
        · subst hs; simp [revStk]
        · simp [revStk, hs]
      | inr j' => cases j' with | inl k => simp [revStk] | inr u => cases u; simp [revStk]
    | cons b bs ih =>
      intro acc
      have h1 : TM2.step m ⟨some (.inr (.inl .reverse)), (none, Q.initialState), revStk st₀ (b :: bs) acc⟩ =
          some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), revStk st₀ bs (b :: acc)⟩ := by
        have hm : m (.inr (.inl .reverse)) =
            .pop (.inl M.arg) (fun w o => (o, w.2))
              (.branch (fun w => w.1.isSome)
                (.push (.inr (.inr ())) (fun w => w.1.getD false)
                  (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse))))
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer)))) := rfl
        have harg0 : revStk st₀ (b :: bs) acc (.inl M.arg) = b :: bs := by simp [revStk]
        change some (TM2.stepAux (m (.inr (.inl .reverse))) (none, Q.initialState) (revStk st₀ (b :: bs) acc)) = _
        rw [hm]
        simp only [TM2.stepAux, harg0]
        change some (TM2.Cfg.mk (some (Sum.inr (Sum.inl OPhase.reverse))) (none, Q.initialState)
          (Function.update (Function.update (revStk st₀ (b :: bs) acc) (Sum.inl M.arg) bs)
            (Sum.inr (Sum.inr ())) (b :: Function.update (revStk st₀ (b :: bs) acc) (Sum.inl M.arg) bs (Sum.inr (Sum.inr ()))))) = _
        apply congrArg some
        congr 1
        funext j
        dsimp only [Function.update]
        cases j with
        | inl s =>
        by_cases hs : s = M.arg
        · subst hs; simp [revStk]
        · simp [revStk, hs]
        | inr j' => cases j' with | inl k => simp [revStk] | inr u => cases u; simp [revStk]
      rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
      refine step_iter_add _ _ _ _ 1 (bs.length + 1) (step_iter_one _ _ _ h1) ?_
      have hih := ih (b :: acc)
      simpa [List.reverse_cons, List.append_assoc, List.singleton_append] using hih
  have htrans : ∀ (st₀ : S → List Bool) (w : List Bool) (acc : List (Q.Γ Q.k₀)),
      (flip bind (TM2.step m))^[w.length + 1]
        (some ⟨some (.inr (.inl .transfer)), (none, Q.initialState), transStk st₀ acc w⟩) =
        some ⟨some (.inr (.inr Q.main)), (none, Q.initialState),
          transStk st₀ (w.reverse.map ei.symm ++ acc) []⟩ := by
    intro st₀ w
    induction w with
    | nil =>
      intro acc
      apply step_iter_one
      have hm : m (.inr (.inl .transfer)) =
          .pop (.inr (.inr ())) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.1.getD false))
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer))))
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inr Q.main)))) := rfl
      have hu0 : transStk st₀ acc [] (.inr (.inr ())) = [] := rfl
      change some (TM2.stepAux (m (.inr (.inl .transfer))) (none, Q.initialState) (transStk st₀ acc [])) = _
      rw [hm]
      simp only [TM2.stepAux, hu0]
      change some (TM2.Cfg.mk (some (Sum.inr (Sum.inr Q.main))) (none, Q.initialState)
        (Function.update (transStk st₀ acc []) (Sum.inr (Sum.inr ())) [])) = _
      apply congrArg some
      congr 1
      funext j
      dsimp only [Function.update]
      cases j with
      | inl s => simp [transStk]
      | inr j' => cases j' with | inl k => simp [transStk] | inr u => cases u; simp [transStk]
    | cons b bs ih =>
      intro acc
      have h1 : TM2.step m ⟨some (.inr (.inl .transfer)), (none, Q.initialState), transStk st₀ acc (b :: bs)⟩ =
          some ⟨some (.inr (.inl .transfer)), (none, Q.initialState),
            transStk st₀ (ei.symm b :: acc) bs⟩ := by
        have hm : m (.inr (.inl .transfer)) =
            .pop (.inr (.inr ())) (fun w o => (o, w.2))
              (.branch (fun w => w.1.isSome)
                (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.1.getD false))
                  (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .transfer))))
                (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inr Q.main)))) := rfl
        have hu0 : transStk st₀ acc (b :: bs) (.inr (.inr ())) = b :: bs := rfl
        change some (TM2.stepAux (m (.inr (.inl .transfer))) (none, Q.initialState) (transStk st₀ acc (b :: bs))) = _
        rw [hm]
        simp only [TM2.stepAux, hu0]
        change some (TM2.Cfg.mk (some (Sum.inr (Sum.inl OPhase.transfer))) (none, Q.initialState)
          (Function.update (Function.update (transStk st₀ acc (b :: bs)) (Sum.inr (Sum.inr ())) bs)
            (Sum.inr (Sum.inl Q.k₀)) (ei.symm b :: Function.update (transStk st₀ acc (b :: bs)) (Sum.inr (Sum.inr ())) bs (Sum.inr (Sum.inl Q.k₀))))) = _
        apply congrArg some
        congr 1
        funext j
        dsimp only [Function.update]
        cases j with
        | inl s => simp [transStk]
        | inr j' =>
          cases j' with
          | inl k =>
            by_cases hk : k = Q.k₀
            · subst hk; simp [transStk]
            · simp [transStk, hk]
          | inr u => cases u; simp [transStk]
      rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
      refine step_iter_add _ _ _ _ 1 (bs.length + 1) (step_iter_one _ _ _ h1) ?_
      have hih := ih (ei.symm b :: acc)
      simpa [List.reverse_cons, List.map_append, List.append_assoc, List.singleton_append] using hih
  have hone_call : ∀ (st₀ : S → List Bool) (q : ℕ),
      st₀ M.arg = encodeNat q →
      ∃ steps_q ≤ cost (encodeNat q).length + 2 * (encodeNat q).length + 3,
        (flip bind (TM2.step m))^[steps_q]
          (some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), OracleMachineSpec.mkStk Q st₀⟩) =
          some ⟨some (M.stepCmd.entry (fun l => .inl (.inr l)) (.inr (.inl .checkDone))),
            (none, Q.initialState), OracleMachineSpec.mkStk Q (Function.update st₀ M.arg [V q])⟩ := by
    intro st₀ q harg
    have hT0_eq : OracleMachineSpec.mkStk Q st₀ = revStk st₀ (encodeNat q) [] := by
      funext j
      cases j with
      | inl s => by_cases hs : s = M.arg <;> simp [OracleMachineSpec.mkStk, revStk, hs, harg]
      | inr j' => cases j' with | inl k => rfl | inr u => cases u; rfl
    have h1 := hrev st₀ (encodeNat q) []
    rw [← hT0_eq, List.append_nil] at h1
    have h2 := htrans st₀ (encodeNat q).reverse []
    have hrev_T_eq : revStk st₀ [] (encodeNat q).reverse = transStk st₀ [] (encodeNat q).reverse := by
      funext j
      cases j with
      | inl s => rfl
      | inr j' =>
        cases j' with
        | inl k =>
          by_cases hk : k = Q.k₀
          · subst hk; simp [revStk, transStk]
          · simp [revStk, transStk, hk]
        | inr u => cases u; rfl
    rw [hrev_T_eq] at h1
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
    obtain ⟨⟨tQ, htQ_eval⟩, htQ_le⟩ := hQ q
    dsimp only at htQ_le
    let frozenQ : ∀ j : S ⊕ (Q.K ⊕ Unit),
        List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j) := revStk st₀ [] []
    have hQ_in : ∀ k : Q.K,
        transStk st₀ ((encodeNat q).map ei.symm) [] (embQ k) =
        ((initList Q ((encodeNat q).map ei.symm)).stk k).map (symQ k) := by
      intro k
      change (if hk : k = Q.k₀ then hk ▸ ((encodeNat q).map ei.symm) else []) =
        ((initList Q ((encodeNat q).map ei.symm)).stk k).map (Equiv.refl (Q.Γ k))
      simp only [Equiv.coe_refl, List.map_id]
      by_cases hk : k = Q.k₀
      · subst hk; simp [initList]
      · simp [initList, hk]
    have hQ_out : ∀ j : S ⊕ (Q.K ⊕ Unit), (∀ k : Q.K, embQ k ≠ j) →
        transStk st₀ ((encodeNat q).map ei.symm) [] j = frozenQ j := by
      intro j hj
      cases j with
      | inl s => rfl
      | inr j' =>
        cases j' with
        | inl k => exact False.elim (hj k rfl)
        | inr u => cases u; rfl
    have htQ_eval' : (flip bind (TM2.step Q.m))^[tQ]
        (some (initList Q ((encodeNat q).map ei.symm))) =
        some (haltList Q [eo.symm (V q)]) := by
      rw [Option.map_some] at htQ_eval
      exact htQ_eval
    have hQ_run := liftQ_iter embQ symQ (fun l => .inr (.inr l)) (.inr (.inl .finish))
      Prod.snd (fun w v => (w.1, v)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      Q.m m (fun l => rfl) (none, Q.initialState) frozenQ tQ
      (initList Q ((encodeNat q).map ei.symm)) (haltList Q [eo.symm (V q)]) _
      hQ_in hQ_out htQ_eval'
    obtain ⟨TQ, hTQ_in, hTQ_out, h3⟩ := hQ_run
    have h4 : TM2.step m ⟨some (.inr (.inl .finish)), (none, Q.initialState), TQ⟩ =
        some ⟨some (M.stepCmd.entry (fun l => .inl (.inr l)) (.inr (.inl .checkDone))),
          (none, Q.initialState), OracleMachineSpec.mkStk Q (Function.update st₀ M.arg [V q])⟩ := by
      have hTQ_k1 : TQ (.inr (.inl Q.k₁)) = [eo.symm (V q)] := by
        have h := hTQ_in Q.k₁
        change TQ (.inr (.inl Q.k₁)) = ((haltList Q [eo.symm (V q)]).stk Q.k₁).map (Equiv.refl (Q.Γ Q.k₁)) at h
        simp only [Equiv.coe_refl, List.map_id] at h
        simpa [haltList] using h
      have hTQ_arg : TQ (.inl M.arg) = [] := by
        have h := hTQ_out (.inl M.arg) (fun _ h => Sum.inr_ne_inl h)
        simpa [frozenQ, revStk] using h
      have hm : m (.inr (.inl .finish)) =
          .pop (.inr (.inl Q.k₁)) (fun w o => (o.map eo, w.2))
            (.push (.inl M.arg) (fun w => w.1.getD false)
              (.load (fun w => (none, w.2)) (.goto fun _ =>
                M.stepCmd.entry (fun l => .inl (.inr l)) (.inr (.inl .checkDone))))) := rfl
      change some (TM2.stepAux (m (.inr (.inl .finish))) (none, Q.initialState) TQ) = _
      rw [hm]
      simp only [TM2.stepAux, hTQ_k1]
      change some (TM2.Cfg.mk
        (some (M.stepCmd.entry (fun l => Sum.inl (Sum.inr l)) (Sum.inr (Sum.inl OPhase.checkDone))))
        (none, Q.initialState)
        (Function.update (Function.update TQ (Sum.inr (Sum.inl Q.k₁)) []) (Sum.inl M.arg)
          (eo (eo.symm (V q)) :: Function.update TQ (Sum.inr (Sum.inl Q.k₁)) [] (Sum.inl M.arg)))) = _
      rw [Equiv.apply_symm_apply]
      apply congrArg some
      congr 1
      funext j
      dsimp only [Function.update]
      cases j with
      | inl s =>
        by_cases hs : s = M.arg
        · subst hs
          simp [OracleMachineSpec.mkStk, hTQ_arg]
        · have hs_out := hTQ_out (.inl s) (fun _ h => Sum.inr_ne_inl h)
          simp only [frozenQ, revStk, hs, ↓reduceIte] at hs_out
          simp [OracleMachineSpec.mkStk, hs, hs_out]
      | inr j' =>
        cases j' with
        | inl k =>
          by_cases hk : k = Q.k₁
          · subst hk
            simp [OracleMachineSpec.mkStk]
          · have hk_in := hTQ_in k
            change TQ (.inr (.inl k)) = ((haltList Q [eo.symm (V q)]).stk k).map (Equiv.refl (Q.Γ k)) at hk_in
            simp only [Equiv.coe_refl, List.map_id, haltList, dif_neg hk] at hk_in
            simp [OracleMachineSpec.mkStk, hk, hk_in]
        | inr u =>
          cases u
          have hu_out := hTQ_out (.inr (.inr ())) (fun k h => Sum.inl_ne_inr (Sum.inr.inj h))
          simp [OracleMachineSpec.mkStk, frozenQ, revStk] at hu_out ⊢
          exact hu_out
    refine ⟨((encodeNat q).length + 1) + ((encodeNat q).length + 1) + tQ + 1, by omega, ?_⟩
    exact step_iter_add _ _ _ _ _ 1
      (step_iter_add _ _ _ _ _ tQ
        (step_iter_add _ _ _ _ _ _ h1 h2)
        (by simpa [initList, haltList] using h3))
      (step_iter_one _ _ _ h4)
  induction htr with
  | @halt st st₁ t_step q harg hstep hdone =>
    obtain ⟨sq, hsq_le, hq_run⟩ := hone_call st q harg
    obtain ⟨T₁, hT₁, hstep_run⟩ := exec_compile stEmb symS Prod.fst (fun w o => (o, w.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) m (none, Q.initialState) rfl emptyAux
      (emb := fun l => .inl (.inr l)) (exit := .inr (.inl .checkDone))
      (fun l => rfl) hstep (OracleMachineSpec.mkStk Q (Function.update st M.arg [V q])) (hmk_match _)
    rw [hmk_eq st₁ T₁ hT₁] at hstep_run
    have hchk : TM2.step m ⟨some (.inr (.inl .checkDone)), (none, Q.initialState),
        OracleMachineSpec.mkStk Q st₁⟩ =
        some ⟨none, (none, Q.initialState), OracleMachineSpec.mkStk Q (Function.update st₁ M.done [])⟩ := by
      have hm : m (.inr (.inl .checkDone)) =
          .pop (.inl M.done) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.load (fun w => (none, w.2)) .halt)
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse)))) := rfl
      have hdone_stk : OracleMachineSpec.mkStk Q st₁ (.inl M.done) = [true] := hdone
      change some (TM2.stepAux (m (.inr (.inl .checkDone))) (none, Q.initialState)
        (OracleMachineSpec.mkStk Q st₁)) = _
      rw [hm]
      simp only [TM2.stepAux, hdone_stk]
      change some (TM2.Cfg.mk none (none, Q.initialState)
        (Function.update (OracleMachineSpec.mkStk Q st₁) (Sum.inl M.done) [])) = _
      apply congrArg some
      congr 1
      funext j
      dsimp only [Function.update]
      cases j with
      | inl s =>
        by_cases hs : s = M.done
        · subst hs; simp [OracleMachineSpec.mkStk]
        · simp [OracleMachineSpec.mkStk, hs]
      | inr j' => cases j' with | inl k => simp [OracleMachineSpec.mkStk] | inr u => cases u; simp [OracleMachineSpec.mkStk]
    refine ⟨sq + t_step + 1, by omega, ?_⟩
    exact step_iter_add _ _ _ _ (sq + t_step) 1
      (step_iter_add _ _ _ _ sq t_step hq_run hstep_run)
      (step_iter_one _ _ _ hchk)
  | @loop st st₁ st₂ t_step t_rest q harg hstep hdone hrest ih =>
    obtain ⟨sq, hsq_le, hq_run⟩ := hone_call st q harg
    obtain ⟨T₁, hT₁, hstep_run⟩ := exec_compile stEmb symS Prod.fst (fun w o => (o, w.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) m (none, Q.initialState) rfl emptyAux
      (emb := fun l => .inl (.inr l)) (exit := .inr (.inl .checkDone))
      (fun l => rfl) hstep (OracleMachineSpec.mkStk Q (Function.update st M.arg [V q])) (hmk_match _)
    rw [hmk_eq st₁ T₁ hT₁] at hstep_run
    have hchk : TM2.step m ⟨some (.inr (.inl .checkDone)), (none, Q.initialState),
        OracleMachineSpec.mkStk Q st₁⟩ =
        some ⟨some (.inr (.inl .reverse)), (none, Q.initialState), OracleMachineSpec.mkStk Q st₁⟩ := by
      have hm : m (.inr (.inl .checkDone)) =
          .pop (.inl M.done) (fun w o => (o, w.2))
            (.branch (fun w => w.1.isSome)
              (.load (fun w => (none, w.2)) .halt)
              (.load (fun w => (none, w.2)) (.goto fun _ => .inr (.inl .reverse)))) := rfl
      have hdone_stk : OracleMachineSpec.mkStk Q st₁ (.inl M.done) = [] := hdone
      change some (TM2.stepAux (m (.inr (.inl .checkDone))) (none, Q.initialState)
        (OracleMachineSpec.mkStk Q st₁)) = _
      rw [hm]
      simp only [TM2.stepAux, hdone_stk]
      change some (TM2.Cfg.mk (some (Sum.inr (Sum.inl OPhase.reverse))) (none, Q.initialState)
        (Function.update (OracleMachineSpec.mkStk Q st₁) (Sum.inl M.done) [])) = _
      apply congrArg some
      congr 1
      funext j
      dsimp only [Function.update]
      cases j with
      | inl s =>
        by_cases hs : s = M.done
        · subst hs; simp [OracleMachineSpec.mkStk, hdone]
        · simp [OracleMachineSpec.mkStk, hs]
      | inr j' => cases j' with | inl k => simp [OracleMachineSpec.mkStk] | inr u => cases u; simp [OracleMachineSpec.mkStk]
    obtain ⟨sr, hsr_le, hrest_run⟩ := ih
    refine ⟨sq + t_step + 1 + sr, by omega, ?_⟩
    exact step_iter_add _ _ _ _ (sq + t_step + 1) sr
      (step_iter_add _ _ _ _ (sq + t_step) 1
        (step_iter_add _ _ _ _ sq t_step hq_run hstep_run)
        (step_iter_one _ _ _ hchk))
      hrest_run

private lemma OracleMachineSpec.computableInPolyTime {S : Type} [DecidableEq S] [Fintype S]
    (M : OracleMachineSpec S) (V : ℕ → Bool) (hV : InP V)
    (F : ℕ → Bool) (timePoly : Polynomial ℕ)
    (hspec : ∀ z : ℕ,
      ∃ st₁ st₂ t_init t_tr,
        Exec M.initCmd (Function.update (fun _ => []) M.k₀ (encodeNat z)) st₁ t_init ∧
        OracleTrace M V (fun n => (Classical.choice hV).time.eval n) st₁ st₂ t_tr ∧
        st₂ = Function.update (fun _ => []) M.k₁ [F z] ∧
        t_init + t_tr ≤ timePoly.eval (encodeNat z).length) :
    InP F := by
  let hP := Classical.choice hV
  let Q := hP.tm
  let ei : Q.Γ Q.k₀ ≃ Bool := hP.inputAlphabet
  let eo : Q.Γ Q.k₁ ≃ Bool := hP.outputAlphabet
  have hQ : ∀ q : ℕ, TM2OutputsInTime Q ((encodeNat q).map ei.symm) (some [eo.symm (V q)])
      (hP.time.eval (encodeNat q).length) := by
    intro q
    simpa [ei, eo, Q, encodingNatBool, encodingBoolBool, encodeBool] using hP.outputsFun q
  refine ⟨{
    tm := M.build Q ei eo
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun z => ?_ }⟩
  have hEx : ∃ steps ≤ timePoly.eval (encodeNat z).length,
      (flip bind (M.build Q ei eo).step)^[steps]
        (some (initList (M.build Q ei eo) (encodeNat z))) =
      Option.map (haltList (M.build Q ei eo)) (some [F z]) := by
    classical
    obtain ⟨st₁, st₂, t_init, t_tr, hinit, htr, hst₂, hbd⟩ := hspec z
    let stEmb : S ↪ S ⊕ (Q.K ⊕ Unit) := ⟨Sum.inl, Sum.inl_injective⟩
    let symS : ∀ s : S, Bool ≃ Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) (stEmb s) :=
      fun _ => Equiv.refl Bool
    let emptyAux : ∀ j : S ⊕ (Q.K ⊕ Unit),
        List (Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool)) j) := fun _ => []
    have hmk_init : (initList (M.build Q ei eo) (encodeNat z)).stk =
        OracleMachineSpec.mkStk Q (Function.update (fun _ => []) M.k₀ (encodeNat z)) := by
      funext j
      unfold initList
      dsimp only [OracleMachineSpec.build]
      cases j with
      | inl s =>
        by_cases hs : s = M.k₀
        · subst hs; simp [OracleMachineSpec.mkStk]; rfl
        · have hne : (Sum.inl s : S ⊕ (Q.K ⊕ Unit)) ≠ Sum.inl M.k₀ := fun h => hs (Sum.inl.inj h)
          simp [hne, OracleMachineSpec.mkStk, hs]
      | inr j' =>
        have hne : (Sum.inr j' : S ⊕ (Q.K ⊕ Unit)) ≠ Sum.inl M.k₀ := Sum.inr_ne_inl
        simp [hne, OracleMachineSpec.mkStk]
        cases j' with | inl k => rfl | inr u => cases u; rfl
    have hmk_halt : (haltList (M.build Q ei eo) [F z]).stk = OracleMachineSpec.mkStk Q st₂ := by
      rw [hst₂]
      funext j
      unfold haltList
      dsimp only [OracleMachineSpec.build]
      cases j with
      | inl s =>
        by_cases hs : s = M.k₁
        · subst hs; simp [OracleMachineSpec.mkStk]; rfl
        · have hne : (Sum.inl s : S ⊕ (Q.K ⊕ Unit)) ≠ Sum.inl M.k₁ := fun h => hs (Sum.inl.inj h)
          simp [hne, OracleMachineSpec.mkStk, hs]
      | inr j' =>
        have hne : (Sum.inr j' : S ⊕ (Q.K ⊕ Unit)) ≠ Sum.inl M.k₁ := Sum.inr_ne_inl
        simp [hne, OracleMachineSpec.mkStk]
        cases j' with | inl k => rfl | inr u => cases u; rfl
    have hmk_match : ∀ st₀, HostMatch stEmb symS emptyAux st₀ (OracleMachineSpec.mkStk Q st₀) := by
      intro st₀
      constructor
      · intro s
        change st₀ s = (st₀ s).map (Equiv.refl Bool)
        simp
      · intro j hj
        cases j with
        | inl s => exact False.elim (hj s rfl)
        | inr j' => cases j' with | inl k => rfl | inr u => cases u; rfl
    have hmk_eq : ∀ st₀ T, HostMatch stEmb symS emptyAux st₀ T → T = OracleMachineSpec.mkStk Q st₀ := by
      intro st₀ T hT
      funext j
      cases j with
      | inl s =>
        have h := hT.inside s
        change T (.inl s) = (st₀ s).map (Equiv.refl Bool) at h
        simpa [OracleMachineSpec.mkStk] using h
      | inr j' =>
        have hout := hT.outside (.inr j') (fun s h => Sum.inl_ne_inr h)
        cases j' with | inl k => exact hout | inr u => cases u; exact hout
    obtain ⟨T₁, hT₁, hinit_run⟩ := exec_compile stEmb symS Prod.fst (fun w o => (o, w.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (M.build Q ei eo).m (none, Q.initialState) rfl emptyAux
      (emb := fun l => .inl (.inl l)) (exit := .inr (.inl .reverse))
      (fun l => rfl) hinit (OracleMachineSpec.mkStk Q (Function.update (fun _ => []) M.k₀ (encodeNat z)))
      (hmk_match _)
    rw [hmk_eq st₁ T₁ hT₁] at hinit_run
    obtain ⟨s_tr, hs_tr_le, htr_run⟩ := M.run_trace Q ei eo V (fun n => hP.time.eval n) hQ htr
    refine ⟨t_init + s_tr, by omega, ?_⟩
    rw [Option.map_some]
    have hinit_cfg : initList (M.build Q ei eo) (encodeNat z) =
        ⟨some (M.build Q ei eo).main, (none, Q.initialState),
          OracleMachineSpec.mkStk Q (Function.update (fun _ => []) M.k₀ (encodeNat z))⟩ := by
      unfold initList
      exact congrArg (TM2.Cfg.mk (some (M.build Q ei eo).main) (none, Q.initialState)) hmk_init
    have hhalt_cfg : haltList (M.build Q ei eo) [F z] =
        ⟨none, (none, Q.initialState), OracleMachineSpec.mkStk Q st₂⟩ := by
      unfold haltList
      exact congrArg (TM2.Cfg.mk none (none, Q.initialState)) hmk_halt
    rw [hinit_cfg, hhalt_cfg]
    exact step_iter_add _ _ _ _ t_init s_tr hinit_run htr_run
  have hmap_in : (List.map (Equiv.refl Bool).invFun (encodingNatBool.encode z) :
      List ((M.build Q ei eo).Γ (M.build Q ei eo).k₀)) = encodeNat z :=
    List.map_id (encodeNat z)
  have hmap_out : (List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode (F z)) :
      List ((M.build Q ei eo).Γ (M.build Q ei eo).k₁)) = [F z] := rfl
  refine ⟨⟨Classical.choose hEx, ?_⟩, (Classical.choose_spec hEx).1⟩
  change (flip bind (M.build Q ei eo).step)^[Classical.choose hEx]
      (some (initList (M.build Q ei eo) (List.map (Equiv.refl Bool).invFun (encodingNatBool.encode z)))) =
    Option.map (haltList (M.build Q ei eo))
      (some (List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode (F z))))
  rw [hmap_in, hmap_out]
  exact (Classical.choose_spec hEx).2

/- ### Part 3A: Canonical Binary Representation Bridge -/

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

private def trimRev : List Bool → List Bool
  | [] => []
  | false :: bs => trimRev bs
  | true :: bs => true :: bs

private def trimBits (w : List Bool) : List Bool := (trimRev w.reverse).reverse

private lemma bitsVal_lt_two_pow (w : List Bool) : bitsVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma bitsVal_append (u v : List Bool) :
    bitsVal (u ++ v) = bitsVal u + 2 ^ u.length * bitsVal v := by
  induction u with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]
    ring

private lemma bitsVal_encodePosNum (n : PosNum) : bitsVal (encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    simp only [encodePosNum, bitsVal, ih, PosNum.cast_bit0, Bool.false_eq_true, ↓reduceIte]
    omega
  | bit1 n ih =>
    simp only [encodePosNum, bitsVal, ih, PosNum.cast_bit1, ↓reduceIte]
    omega

private lemma bitsVal_encodeNat (n : ℕ) : bitsVal (encodeNat n) = n := by
  change bitsVal (encodeNum (n : Num)) = n
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have h' : ((n : Num) : ℕ) = 0 := by rw [h]; rfl
      simpa using h'
    subst hn
    rfl
  | pos p =>
    have hn : (p : ℕ) = n := by
      have h' : ((n : Num) : ℕ) = (p : ℕ) := by rw [h]; rfl
      simpa using h'.symm
    simp only [encodeNum, bitsVal_encodePosNum, hn]

private lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_pos_last (p : PosNum) :
    ∃ init, encodePosNum p = init ++ [true] := by
  induction p with
  | one => exact ⟨[], rfl⟩
  | bit0 p ih =>
    rcases ih with ⟨init, h⟩
    exact ⟨false :: init, by simp [encodePosNum, h]⟩
  | bit1 p ih =>
    rcases ih with ⟨init, h⟩
    exact ⟨true :: init, by simp [encodePosNum, h]⟩

private lemma trimRev_append_false (w : List Bool) :
    trimRev (false :: w) = trimRev w := rfl

private lemma trimRev_true (w : List Bool) :
    trimRev (true :: w) = true :: w := rfl

private lemma bitsVal_trimRev_reverse (w : List Bool) :
    bitsVal (trimRev w).reverse = bitsVal w.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [trimRev, List.reverse_cons, bitsVal_append, bitsVal, Bool.false_eq_true, ↓reduceIte,
        mul_zero, add_zero]
      exact ih
    · rfl

private lemma bitsVal_trimBits (w : List Bool) : bitsVal (trimBits w) = bitsVal w := by
  unfold trimBits
  rw [bitsVal_trimRev_reverse, List.reverse_reverse]

private lemma trimRev_canonical (w : List Bool) :
    trimRev w = [] ∨ ∃ t, trimRev w = true :: t := by
  induction w with
  | nil => left; rfl
  | cons b bs ih =>
    cases b
    · exact ih
    · right; exact ⟨bs, rfl⟩

private lemma encodeNat_eq_of_canonical :
    ∀ (u v : List Bool),
      (u = [] ∨ ∃ u', u = u' ++ [true]) →
      (v = [] ∨ ∃ v', v = v' ++ [true]) →
      bitsVal u = bitsVal v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v _ hv hval
    rcases hv with rfl | ⟨v', rfl⟩
    · rfl
    · simp only [bitsVal, bitsVal_append, ↓reduceIte, mul_zero, add_zero, mul_one] at hval
      have : 0 < 2 ^ v'.length := Nat.pos_of_ne_zero (by positivity)
      omega
  | cons a as ih =>
    intro v hu hv hval
    cases v with
    | nil =>
      rcases hu with h0 | ⟨u', hu'⟩
      · exact absurd h0 (List.cons_ne_nil _ _)
      · rw [hu'] at hval
        simp only [bitsVal, bitsVal_append, ↓reduceIte, mul_zero, add_zero, mul_one] at hval
        have : 0 < 2 ^ u'.length := Nat.pos_of_ne_zero (by positivity)
        omega
    | cons b bs =>
      have hab : a = b := by
        simp only [bitsVal] at hval
        cases a <;> cases b <;> simp at hval ⊢ <;> omega
      subst hab
      have hval' : bitsVal as = bitsVal bs := by
        simp only [bitsVal] at hval
        cases a <;> simp at hval <;> omega
      have has : as = [] ∨ ∃ u', as = u' ++ [true] := by
        rcases hu with h0 | ⟨u', hu'⟩
        · exact absurd h0 (List.cons_ne_nil _ _)
        · cases u' with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hu'
            left; exact hu'.2
          | cons c cs =>
            simp only [List.cons_append, List.cons.injEq] at hu'
            right; exact ⟨cs, hu'.2⟩
      have hbs : bs = [] ∨ ∃ v', bs = v' ++ [true] := by
        rcases hv with h0 | ⟨v', hv'⟩
        · exact absurd h0 (List.cons_ne_nil _ _)
        · cases v' with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hv'
            left; exact hv'.2
          | cons c cs =>
            simp only [List.cons_append, List.cons.injEq] at hv'
            right; exact ⟨cs, hv'.2⟩
      exact congrArg (a :: ·) (ih bs has hbs hval')

private lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ ∃ init, encodeNat n = init ++ [true] := by
  change encodeNum (n : Num) = [] ∨ ∃ init, encodeNum (n : Num) = init ++ [true]
  cases h : (n : Num) with
  | zero => left; rfl
  | pos p => right; exact encodeNat_pos_last p

private lemma trimBits_eq_encodeNat (w : List Bool) :
    trimBits w = encodeNat (bitsVal w) := by
  apply encodeNat_eq_of_canonical
  · unfold trimBits
    rcases trimRev_canonical w.reverse with h | ⟨t, h⟩
    · left; simp [h]
    · right; exact ⟨t.reverse, by simp [h]⟩
  · exact encodeNat_canonical (bitsVal w)
  · rw [bitsVal_trimBits, bitsVal_encodeNat]

private lemma trimBits_encodeNat (n : ℕ) : trimBits (encodeNat n) = encodeNat n := by
  rw [trimBits_eq_encodeNat, bitsVal_encodeNat]

private lemma encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := bitsVal_encodeNat n
    rw [h] at this
    exact this.symm
  · rintro rfl; rfl

private lemma encodeNat_bit (b : Bool) (n : ℕ) (h : b = true ∨ n ≠ 0) :
    encodeNat ((if b then 1 else 0) + 2 * n) = b :: encodeNat n := by
  symm
  apply encodeNat_eq_of_canonical
  · rcases encodeNat_canonical n with h0 | ⟨init, h1⟩
    · have hn : n = 0 := (encodeNat_eq_nil_iff n).mp h0
      have hb : b = true := by rcases h with hb | hne; exact hb; exact absurd hn hne
      subst hb; rw [h0]; right; exact ⟨[], rfl⟩
    · right; exact ⟨b :: init, by simp [h1]⟩
  · exact encodeNat_canonical _
  · simp [bitsVal, bitsVal_encodeNat]

private lemma encodeNat_length_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encodeNat a).length ≤ (encodeNat b).length := by
  by_contra hlt
  push Not at hlt
  rcases encodeNat_canonical a with ha0 | ⟨init, ha1⟩
  · rw [ha0] at hlt; simp at hlt
  · have ha_ge : 2 ^ init.length ≤ a := by
      have hv := bitsVal_encodeNat a
      rw [ha1, bitsVal_append, bitsVal, bitsVal] at hv
      simp only [↓reduceIte, mul_zero, add_zero, mul_one] at hv
      omega
    have hb_lt : b < 2 ^ (encodeNat b).length := by
      have := bitsVal_lt_two_pow (encodeNat b)
      rwa [bitsVal_encodeNat] at this
    have hlen : (encodeNat b).length ≤ init.length := by
      rw [ha1, List.length_append] at hlt
      simp only [List.length_singleton] at hlt
      omega
    have hpow : 2 ^ (encodeNat b).length ≤ 2 ^ init.length := Nat.pow_le_pow_right (by omega) hlen
    omega

private lemma encodeNat_length_lt_pow (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  have := bitsVal_lt_two_pow (encodeNat n)
  rwa [bitsVal_encodeNat] at this

private lemma encodeNat_length_le_self (n : ℕ) : (encodeNat n).length ≤ n := by
  rcases encodeNat_canonical n with h0 | ⟨init, h1⟩
  · rw [h0]; simp
  · have hge : 2 ^ init.length ≤ n := by
      have hv := bitsVal_encodeNat n
      rw [h1, bitsVal_append, bitsVal, bitsVal] at hv
      simp only [↓reduceIte, mul_zero, add_zero, mul_one] at hv
      omega
    have hpow : init.length + 1 ≤ 2 ^ init.length := Nat.lt_two_pow_self
    rw [h1, List.length_append, List.length_singleton]
    omega

private lemma encodeNat_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  rcases encodeNat_canonical n with h0 | ⟨init, h1⟩
  · rw [h0]; simp
  · have hge : 2 ^ init.length ≤ n := by
      have hv := bitsVal_encodeNat n
      rw [h1, bitsVal_append, bitsVal, bitsVal] at hv
      simp only [↓reduceIte, mul_zero, add_zero, mul_one] at hv
      omega
    have hlt : 2 ^ init.length < 2 ^ k := lt_of_le_of_lt hge h
    have hlt' : init.length < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    rw [h1, List.length_append, List.length_singleton]
    omega

private lemma bitsVal_testBit (w : List Bool) (k : ℕ) :
    (bitsVal w).testBit k = w.getD k false := by
  induction w generalizing k with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [bitsVal, List.getD_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      simp only [bitsVal, List.getD_cons_succ, ← ih k]
      rw [Nat.testBit_succ]
      cases b <;> simp [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma bitsVal_drop (w : List Bool) (m : ℕ) :
    bitsVal (w.drop m) = bitsVal w / 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bitsVal_testBit, Nat.testBit_div_two_pow, bitsVal_testBit]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [add_comm]

private lemma bitsVal_take (w : List Bool) (m : ℕ) :
    bitsVal (w.take m) = bitsVal w % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bitsVal_testBit, Nat.testBit_mod_two_pow, bitsVal_testBit]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hk : k < m
  · simp [hk]
  · simp [hk]

private lemma encodeNat_drop (W m : ℕ) :
    (encodeNat W).drop m = encodeNat (W / 2 ^ m) := by
  apply encodeNat_eq_of_canonical
  · rcases encodeNat_canonical W with h0 | ⟨init, h1⟩
    · left; simp [h0]
    · by_cases hm : m ≤ init.length
      · right
        exact ⟨init.drop m, by rw [h1, List.drop_append_of_le_length hm]⟩
      · left
        rw [h1, List.drop_eq_nil_iff, List.length_append, List.length_singleton]
        omega
  · exact encodeNat_canonical _
  · rw [bitsVal_drop, bitsVal_encodeNat, bitsVal_encodeNat]

private lemma trimBits_take_encodeNat (W m : ℕ) :
    trimBits ((encodeNat W).take m) = encodeNat (W % 2 ^ m) := by
  rw [trimBits_eq_encodeNat, bitsVal_take, bitsVal_encodeNat]

private lemma encodeNat_length_add_le (a b : ℕ) :
    (encodeNat (a + b)).length ≤ (encodeNat a).length + (encodeNat b).length + 1 := by
  apply encodeNat_length_le_of_lt_pow
  have ha := encodeNat_length_lt_pow a
  have hb := encodeNat_length_lt_pow b
  have h1 : 2 ^ (encodeNat a).length ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have h2 : 2 ^ (encodeNat b).length ≤ 2 ^ ((encodeNat a).length + (encodeNat b).length) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  rw [pow_succ]
  omega

private lemma encodeNat_length_mul_le (a b : ℕ) :
    (encodeNat (a * b)).length ≤ (encodeNat a).length + (encodeNat b).length := by
  apply encodeNat_length_le_of_lt_pow
  have ha := encodeNat_length_lt_pow a
  have hb := encodeNat_length_lt_pow b
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb

private lemma encodeNat_length_xor_le (a b : ℕ) :
    (encodeNat (Nat.xor a b)).length ≤ max (encodeNat a).length (encodeNat b).length := by
  apply encodeNat_length_le_of_lt_pow
  have ha := encodeNat_length_lt_pow a
  have hb := encodeNat_length_lt_pow b
  have ha' : a < 2 ^ max (encodeNat a).length (encodeNat b).length :=
    lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb' : b < 2 ^ max (encodeNat a).length (encodeNat b).length :=
    lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  exact Nat.xor_lt_two_pow ha' hb'

private lemma encodeNat_length_pair_le (a b : ℕ) :
    (encodeNat (Nat.pair a b)).length ≤ 2 * max (encodeNat a).length (encodeNat b).length + 2 := by
  apply encodeNat_length_le_of_lt_pow
  set M := max (encodeNat a).length (encodeNat b).length
  have ha : a < 2 ^ M :=
    lt_of_lt_of_le (encodeNat_length_lt_pow a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ M :=
    lt_of_lt_of_le (encodeNat_length_lt_pow b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hpow : 2 ^ (2 * M + 2) = 4 * (2 ^ M * 2 ^ M) := by
    rw [pow_add, two_mul, pow_add]; ring
  rw [hpow, Nat.pair]
  split_ifs
  · nlinarith
  · nlinarith

/- ### Part 3B: Generic PureCmd Primitives -/

private lemma Exec.congr_eq {S : Type} [DecidableEq S] {c : PureCmd S}
    {st st₁ st₂ : S → List Bool} {n : ℕ}
    (h : Exec c st st₁ n) (heq : st₁ = st₂) : Exec c st st₂ n := heq ▸ h

private def drainCmd {S : Type} (k : S) : PureCmd S :=
  .whileNonEmpty k (.pop k)

private lemma exec_drain {S : Type} [DecidableEq S] (k : S) (st : S → List Bool) :
    Exec (drainCmd k) st (Function.update st k []) (2 * (st k).length + 1) := by
  generalize hw : st k = w
  induction w generalizing st with
  | nil =>
    have heq : Function.update st k [] = st := by
      funext s; by_cases hs : s = k <;> simp [hs, hw]
    rw [heq]
    exact Exec.while_stop hw
  | cons b bs ih =>
    have hne : st k ≠ [] := by rw [hw]; exact List.cons_ne_nil _ _
    have hpop : Exec (.pop k) st (Function.update st k bs) 1 := by
      have h := Exec.pop k st
      rwa [hw, List.tail_cons] at h
    have hrest := ih (Function.update st k bs) (by simp)
    have hupd : Function.update (Function.update st k bs) k [] = Function.update st k [] := by
      funext s; by_cases hs : s = k <;> simp [hs]
    rw [hupd] at hrest
    have hstep := Exec.while_step hne hpop hrest
    simpa [drainCmd, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

private def revToCmd {S : Type} (src dst : S) : PureCmd S :=
  .whileNonEmpty src
    (.ifTop src (.seq (.pop src) (.push dst true)) (.seq (.pop src) (.push dst false)))

private lemma exec_revTo {S : Type} [DecidableEq S] {src dst : S} (hne : src ≠ dst)
    (st : S → List Bool) :
    Exec (revToCmd src dst) st
      (Function.update (Function.update st src []) dst ((st src).reverse ++ st dst))
      (4 * (st src).length + 1) := by
  generalize hw : st src = w
  induction w generalizing st with
  | nil =>
    have heq : Function.update (Function.update st src []) dst ([].reverse ++ st dst) = st := by
      funext s
      by_cases h1 : s = dst
      · subst h1; simp
      · by_cases h2 : s = src
        · subst h2; simp [h1, hw]
        · simp [h1, h2]
    rw [heq]
    exact Exec.while_stop hw
  | cons b bs ih =>
    have hne0 : st src ≠ [] := by rw [hw]; exact List.cons_ne_nil _ _
    let st₁ := Function.update (Function.update st src bs) dst (b :: st dst)
    have hbody : Exec (.ifTop src (.seq (.pop src) (.push dst true)) (.seq (.pop src) (.push dst false)))
        st st₁ (1 + (1 + 1)) := by
      cases b
      · apply Exec.ifTop_false (by simp [hw])
        have h1 : Exec (.pop src) st (Function.update st src bs) 1 := by
          have h := Exec.pop src st; rwa [hw, List.tail_cons] at h
        have h2 : Exec (.push dst false) (Function.update st src bs) st₁ 1 := by
          have h := Exec.push dst false (Function.update st src bs)
          rwa [Function.update_of_ne hne.symm] at h
        exact Exec.seq h1 h2
      · apply Exec.ifTop_true (by simp [hw])
        have h1 : Exec (.pop src) st (Function.update st src bs) 1 := by
          have h := Exec.pop src st; rwa [hw, List.tail_cons] at h
        have h2 : Exec (.push dst true) (Function.update st src bs) st₁ 1 := by
          have h := Exec.push dst true (Function.update st src bs)
          rwa [Function.update_of_ne hne.symm] at h
        exact Exec.seq h1 h2
    have hsrc1 : st₁ src = bs := by simp [st₁, hne]
    have hrest := ih st₁ hsrc1
    have hupd : Function.update (Function.update st₁ src []) dst (bs.reverse ++ st₁ dst) =
        Function.update (Function.update st src []) dst ((b :: bs).reverse ++ st dst) := by
      funext s
      by_cases h1 : s = dst
      · subst h1; simp [st₁, List.reverse_cons, List.append_assoc]
      · by_cases h2 : s = src
        · subst h2; simp [st₁, h1]
        · simp [st₁, h1, h2]
    rw [hupd] at hrest
    have hstep := Exec.while_step hne0 hbody hrest
    have ht : 1 + (1 + (1 + 1)) + (4 * bs.length + 1) = 4 * (b :: bs).length + 1 := by simp; omega
    rwa [ht] at hstep

private def revDupCmd {S : Type} (src d₁ d₂ : S) : PureCmd S :=
  .whileNonEmpty src
    (.ifTop src
      (.seq (.pop src) (.seq (.push d₁ true) (.push d₂ true)))
      (.seq (.pop src) (.seq (.push d₁ false) (.push d₂ false))))

private lemma exec_revDup {S : Type} [DecidableEq S] {src d₁ d₂ : S}
    (h1 : src ≠ d₁) (h2 : src ≠ d₂) (h3 : d₁ ≠ d₂)
    (st : S → List Bool) :
    Exec (revDupCmd src d₁ d₂) st
      (Function.update (Function.update (Function.update st src []) d₁ ((st src).reverse ++ st d₁))
        d₂ ((st src).reverse ++ st d₂))
      (5 * (st src).length + 1) := by
  generalize hw : st src = w
  induction w generalizing st with
  | nil =>
    have heq : Function.update (Function.update (Function.update st src []) d₁ ([].reverse ++ st d₁))
        d₂ ([].reverse ++ st d₂) = st := by
      funext s
      by_cases hd2 : s = d₂
      · subst hd2; simp
      · by_cases hd1 : s = d₁
        · subst hd1; simp [hd2]
        · by_cases hs : s = src
          · subst hs; simp [hd2, hd1, hw]
          · simp [hd2, hd1, hs]
    rw [heq]
    exact Exec.while_stop hw
  | cons b bs ih =>
    have hne0 : st src ≠ [] := by rw [hw]; exact List.cons_ne_nil _ _
    let st₁ := Function.update (Function.update (Function.update st src bs) d₁ (b :: st d₁)) d₂ (b :: st d₂)
    have hbody : Exec (.ifTop src
        (.seq (.pop src) (.seq (.push d₁ true) (.push d₂ true)))
        (.seq (.pop src) (.seq (.push d₁ false) (.push d₂ false)))) st st₁ (1 + (1 + (1 + 1))) := by
      have hpop : Exec (.pop src) st (Function.update st src bs) 1 := by
        have h := Exec.pop src st; rwa [hw, List.tail_cons] at h
      cases b
      · apply Exec.ifTop_false (by simp [hw])
        have hp1 : Exec (.push d₁ false) (Function.update st src bs)
            (Function.update (Function.update st src bs) d₁ (false :: st d₁)) 1 := by
          have h := Exec.push d₁ false (Function.update st src bs)
          rwa [Function.update_of_ne h1.symm] at h
        have hp2 : Exec (.push d₂ false)
            (Function.update (Function.update st src bs) d₁ (false :: st d₁)) st₁ 1 := by
          have h := Exec.push d₂ false (Function.update (Function.update st src bs) d₁ (false :: st d₁))
          rwa [Function.update_of_ne h3.symm, Function.update_of_ne h2.symm] at h
        exact Exec.seq hpop (Exec.seq hp1 hp2)
      · apply Exec.ifTop_true (by simp [hw])
        have hp1 : Exec (.push d₁ true) (Function.update st src bs)
            (Function.update (Function.update st src bs) d₁ (true :: st d₁)) 1 := by
          have h := Exec.push d₁ true (Function.update st src bs)
          rwa [Function.update_of_ne h1.symm] at h
        have hp2 : Exec (.push d₂ true)
            (Function.update (Function.update st src bs) d₁ (true :: st d₁)) st₁ 1 := by
          have h := Exec.push d₂ true (Function.update (Function.update st src bs) d₁ (true :: st d₁))
          rwa [Function.update_of_ne h3.symm, Function.update_of_ne h2.symm] at h
        exact Exec.seq hpop (Exec.seq hp1 hp2)
    have hsrc1 : st₁ src = bs := by simp [st₁, h1, h2]
    have hrest := ih st₁ hsrc1
    have hupd : Function.update (Function.update (Function.update st₁ src []) d₁ (bs.reverse ++ st₁ d₁))
        d₂ (bs.reverse ++ st₁ d₂) =
        Function.update (Function.update (Function.update st src []) d₁ ((b :: bs).reverse ++ st d₁))
          d₂ ((b :: bs).reverse ++ st d₂) := by
      funext s
      by_cases hd2 : s = d₂
      · subst hd2; simp [st₁, List.reverse_cons, List.append_assoc]
      · by_cases hd1 : s = d₁
        · subst hd1; simp [st₁, hd2, List.reverse_cons, List.append_assoc]
        · by_cases hs : s = src
          · subst hs; simp [st₁, hd2, hd1]
          · simp [st₁, hd2, hd1, hs]
    rw [hupd] at hrest
    have hstep := Exec.while_step hne0 hbody hrest
    have ht : 1 + (1 + (1 + (1 + 1))) + (5 * bs.length + 1) = 5 * (b :: bs).length + 1 := by simp; omega
    rwa [ht] at hstep

private def copyToCmd {S : Type} (src dst tmp : S) : PureCmd S :=
  .seq (revToCmd src tmp) (revDupCmd tmp src dst)

private lemma exec_copyTo {S : Type} [DecidableEq S] (src dst tmp : S)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (st : S → List Bool) (hdst : st dst = []) (htmp : st tmp = []) :
    ∃ st' t, Exec (copyToCmd src dst tmp) st st' t ∧
      st' src = st src ∧ st' dst = st src ∧ st' tmp = [] ∧
      (∀ s, s ≠ dst → s ≠ tmp → st' s = st s) ∧
      t ≤ 11 * (st src).length + 2 := by
  have hA := exec_revTo h2 st
  have hB := exec_revDup h2.symm h3.symm h1
    (Function.update (Function.update st src []) tmp ((st src).reverse ++ st tmp))
  refine ⟨_, _, Exec.seq hA hB, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1, h2, h3, h1.symm, htmp]
  · simp [h2, h3, h1.symm, hdst, htmp]
  · simp [h2.symm, h3.symm]
  · intro s hs1 hs2
    by_cases hs0 : s = src
    · subst hs0; simp [h1, h2, h3, h1.symm, htmp]
    · simp [hs0, hs1, hs2]
  · simp [htmp]; omega

private def moveToCmd {S : Type} (src dst tmp : S) : PureCmd S :=
  .seq (revToCmd src tmp) (revToCmd tmp dst)

private lemma exec_moveTo {S : Type} [DecidableEq S] (src dst tmp : S)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (st : S → List Bool) (hdst : st dst = []) (htmp : st tmp = []) :
    ∃ st' t, Exec (moveToCmd src dst tmp) st st' t ∧
      st' src = [] ∧ st' dst = st src ∧ st' tmp = [] ∧
      (∀ s, s ≠ src → s ≠ dst → s ≠ tmp → st' s = st s) ∧
      t ≤ 10 * (st src).length + 2 := by
  have hA := exec_revTo h2 st
  have hB := exec_revTo h3.symm
    (Function.update (Function.update st src []) tmp ((st src).reverse ++ st tmp))
  refine ⟨_, _, Exec.seq hA hB, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1, h2, h3, h1.symm]
  · simp [h3, h1.symm, hdst, htmp]
  · simp [h3.symm]
  · intro s hs1 hs2 hs3; simp [hs1, hs2, hs3]
  · simp [htmp]; omega

private def pushBitsCmd {S : Type} (k : S) : List Bool → PureCmd S
  | [] => .nop
  | b :: bs => .seq (pushBitsCmd k bs) (.push k b)

private lemma exec_pushBits {S : Type} [DecidableEq S] (k : S) (w : List Bool) (st : S → List Bool) :
    Exec (pushBitsCmd k w) st (Function.update st k (w ++ st k)) w.length := by
  induction w with
  | nil =>
    have heq : Function.update st k ([] ++ st k) = st := by
      funext s; by_cases hs : s = k <;> simp [hs]
    rw [heq]
    exact Exec.nop st
  | cons b bs ih =>
    have h2 := Exec.push k b (Function.update st k (bs ++ st k))
    have hupd : Function.update (Function.update st k (bs ++ st k)) k
        (b :: Function.update st k (bs ++ st k) k) =
        Function.update st k ((b :: bs) ++ st k) := by
      funext s; by_cases hs : s = k <;> simp [hs]
    rw [hupd] at h2
    exact Exec.seq ih h2

private def trimCmd {S : Type} (dst tmp flg : S) : PureCmd S :=
  .seq (revToCmd dst tmp)
    (.seq (.push flg true)
      (.seq (.whileNonEmpty flg (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))))
        (revToCmd tmp dst)))

private lemma exec_trimLoop {S : Type} [DecidableEq S] {tmp flg : S} (hne : tmp ≠ flg) :
    ∀ (w : List Bool) (st : S → List Bool), st tmp = w → st flg = [true] →
      ∃ st' t, Exec (.whileNonEmpty flg (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp)))) st st' t ∧
        st' tmp = trimRev w ∧ st' flg = [] ∧ (∀ s, s ≠ tmp → s ≠ flg → st' s = st s) ∧
        t ≤ 4 * w.length + 5 := by
  intro w
  induction w with
  | nil =>
    intro st htmp hflg
    have hne_f : st flg ≠ [] := by rw [hflg]; exact List.cons_ne_nil _ _
    have hbody : Exec (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))) st
        (Function.update st flg []) (1 + 1) := by
      apply Exec.ifEmpty_true htmp
      have h := Exec.pop flg st; rwa [hflg, List.tail_cons] at h
    have hstop : Exec (.whileNonEmpty flg (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))))
        (Function.update st flg []) (Function.update st flg []) 1 :=
      Exec.while_stop (by simp)
    refine ⟨_, _, Exec.while_step hne_f hbody hstop, ?_, ?_, ?_, by omega⟩
    · simp [hne, htmp, trimRev]
    · simp
    · intro s _ hs2; simp [hs2]
  | cons b bs ih =>
    intro st htmp hflg
    have hne_f : st flg ≠ [] := by rw [hflg]; exact List.cons_ne_nil _ _
    have hne_t : st tmp ≠ [] := by rw [htmp]; exact List.cons_ne_nil _ _
    cases b
    · have hbody : Exec (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))) st
          (Function.update st tmp bs) (1 + (1 + 1)) := by
        apply Exec.ifEmpty_false hne_t
        apply Exec.ifTop_false (by simp [htmp])
        have h := Exec.pop tmp st; rwa [htmp, List.tail_cons] at h
      obtain ⟨st', t, hrest, ht', hf', hfr', hle⟩ := ih (Function.update st tmp bs) (by simp) (by simp [hne.symm, hflg])
      refine ⟨st', _, Exec.while_step hne_f hbody hrest, ht', hf', ?_, by simp; omega⟩
      intro s hs1 hs2; rw [hfr' s hs1 hs2]; simp [hs1]
    · have hbody : Exec (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))) st
          (Function.update st flg []) (1 + (1 + 1)) := by
        apply Exec.ifEmpty_false hne_t
        apply Exec.ifTop_true (by simp [htmp])
        have h := Exec.pop flg st; rwa [hflg, List.tail_cons] at h
      have hstop : Exec (.whileNonEmpty flg (.ifEmpty tmp (.pop flg) (.ifTop tmp (.pop flg) (.pop tmp))))
          (Function.update st flg []) (Function.update st flg []) 1 :=
        Exec.while_stop (by simp)
      refine ⟨_, _, Exec.while_step hne_f hbody hstop, ?_, ?_, ?_, by omega⟩
      · simp [hne, htmp, trimRev]
      · simp
      · intro s _ hs2; simp [hs2]

private lemma trimRev_length_le (w : List Bool) : (trimRev w).length ≤ w.length := by
  induction w with
  | nil => simp [trimRev]
  | cons b bs ih =>
    cases b
    · simp only [trimRev, List.length_cons]; omega
    · simp [trimRev]

private lemma exec_trim {S : Type} [DecidableEq S] {dst tmp flg : S}
    (h1 : dst ≠ tmp) (h2 : dst ≠ flg) (h3 : tmp ≠ flg)
    (st : S → List Bool) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (trimCmd dst tmp flg) st st' t ∧
      st' dst = trimBits (st dst) ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ≠ dst → s ≠ tmp → s ≠ flg → st' s = st s) ∧
      t ≤ 14 * (st dst).length + 8 := by
  have hA := exec_revTo h1 st
  set st₁ := Function.update (Function.update st dst []) tmp ((st dst).reverse ++ st tmp)
  have hB := Exec.push flg true st₁
  set st₂ := Function.update st₁ flg (true :: st₁ flg)
  have htmp2 : st₂ tmp = (st dst).reverse := by simp [st₂, st₁, h3, htmp]
  have hflg2 : st₂ flg = [true] := by simp [st₂, st₁, h2.symm, h3.symm, hflg]
  obtain ⟨st₃, t₃, hC, htmp3, hflg3, hfr3, ht₃⟩ := exec_trimLoop h3 (st dst).reverse st₂ htmp2 hflg2
  have hD := exec_revTo h1.symm st₃
  set st₄ := Function.update (Function.update st₃ tmp []) dst ((st₃ tmp).reverse ++ st₃ dst)
  have hdst3 : st₃ dst = [] := by rw [hfr3 dst h1 h2]; simp [st₂, st₁, h1, h2]
  have htr_le : (trimRev (st dst).reverse).length ≤ (st dst).length := by
    simpa using trimRev_length_le (st dst).reverse
  refine ⟨st₄, _, Exec.seq hA (Exec.seq hB (Exec.seq hC hD)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [st₄, htmp3, hdst3, trimBits]
  · simp [st₄, h1.symm]
  · simp [st₄, h2.symm, h3.symm, hflg3]
  · intro s hs1 hs2 hs3
    simp only [st₄, Function.update_of_ne hs1, Function.update_of_ne hs2]
    rw [hfr3 s hs2 hs3]
    simp [st₂, st₁, hs1, hs2, hs3]
  · rw [htmp3]
    simp only [List.length_reverse] at ht₃
    omega

private def incCmd {S : Type} (x tmp flg : S) : PureCmd S :=
  .seq (.push flg true)
    (.seq (.whileNonEmpty flg
      (.ifEmpty x (.seq (.push tmp true) (.pop flg))
        (.ifTop x (.seq (.pop x) (.push tmp false))
          (.seq (.pop x) (.seq (.push tmp true) (.pop flg))))))
      (revToCmd tmp x))

private lemma exec_incLoop {S : Type} [DecidableEq S] {x tmp flg : S}
    (h1 : x ≠ tmp) (h2 : x ≠ flg) (h3 : tmp ≠ flg) :
    ∀ (w : List Bool) (acc : List Bool) (st : S → List Bool),
      st x = w → st tmp = acc → st flg = [true] →
      ∃ st' t, Exec (.whileNonEmpty flg
        (.ifEmpty x (.seq (.push tmp true) (.pop flg))
          (.ifTop x (.seq (.pop x) (.push tmp false))
            (.seq (.pop x) (.seq (.push tmp true) (.pop flg)))))) st st' t ∧
        bitsVal ((st' tmp).reverse ++ st' x) = bitsVal (acc.reverse ++ w) + 2 ^ acc.length ∧
        (st' tmp).length + (st' x).length ≤ acc.length + w.length + 1 ∧
        (st' tmp = (st' tmp).take (st' tmp).length) ∧
        st' flg = [] ∧
        (∀ s, s ≠ x → s ≠ tmp → s ≠ flg → st' s = st s) ∧
        t ≤ 5 * w.length + 6 := by
  intro w
  induction w with
  | nil =>
    intro acc st hx htmp hflg
    have hne_f : st flg ≠ [] := by rw [hflg]; exact List.cons_ne_nil _ _
    let st₁ := Function.update (Function.update st tmp (true :: acc)) flg []
    have hbody : Exec (.ifEmpty x (.seq (.push tmp true) (.pop flg))
        (.ifTop x (.seq (.pop x) (.push tmp false))
          (.seq (.pop x) (.seq (.push tmp true) (.pop flg))))) st st₁ (1 + (1 + 1)) := by
      apply Exec.ifEmpty_true hx
      have hp1 : Exec (.push tmp true) st (Function.update st tmp (true :: acc)) 1 := by
        have h := Exec.push tmp true st; rwa [htmp] at h
      have hp2 : Exec (.pop flg) (Function.update st tmp (true :: acc)) st₁ 1 := by
        have h := Exec.pop flg (Function.update st tmp (true :: acc))
        rwa [Function.update_of_ne h3.symm, hflg, List.tail_cons] at h
      exact Exec.seq hp1 hp2
    refine ⟨st₁, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp [st₁])), ?_, ?_, by simp, ?_, ?_, by omega⟩
    · simp only [st₁, Function.update_of_ne h2, Function.update_of_ne h1,
        Function.update_of_ne h3, Function.update_self, hx, List.append_nil,
        List.reverse_cons, bitsVal_append, bitsVal, List.length_reverse, ↓reduceIte]
      ring
    · simp [st₁, h1, h2, h3, hx]
    · simp [st₁]
    · intro s _ hs2 hs3; simp [st₁, hs2, hs3]
  | cons b bs ih =>
    intro acc st hx htmp hflg
    have hne_f : st flg ≠ [] := by rw [hflg]; exact List.cons_ne_nil _ _
    have hne_x : st x ≠ [] := by rw [hx]; exact List.cons_ne_nil _ _
    cases b
    · let st₁ := Function.update (Function.update (Function.update st x bs) tmp (true :: acc)) flg []
      have hbody : Exec (.ifEmpty x (.seq (.push tmp true) (.pop flg))
          (.ifTop x (.seq (.pop x) (.push tmp false))
            (.seq (.pop x) (.seq (.push tmp true) (.pop flg))))) st st₁ (1 + (1 + (1 + (1 + 1)))) := by
        apply Exec.ifEmpty_false hne_x
        apply Exec.ifTop_false (by simp [hx])
        have hpop : Exec (.pop x) st (Function.update st x bs) 1 := by
          have h := Exec.pop x st; rwa [hx, List.tail_cons] at h
        have hp1 : Exec (.push tmp true) (Function.update st x bs)
            (Function.update (Function.update st x bs) tmp (true :: acc)) 1 := by
          have h := Exec.push tmp true (Function.update st x bs)
          rwa [Function.update_of_ne h1.symm, htmp] at h
        have hp2 : Exec (.pop flg) (Function.update (Function.update st x bs) tmp (true :: acc)) st₁ 1 := by
          have h := Exec.pop flg (Function.update (Function.update st x bs) tmp (true :: acc))
          rwa [Function.update_of_ne h3.symm, Function.update_of_ne h2.symm, hflg, List.tail_cons] at h
        exact Exec.seq hpop (Exec.seq hp1 hp2)
      refine ⟨st₁, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp [st₁])), ?_, ?_, by simp, ?_, ?_, by simp; omega⟩
      · simp only [st₁, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h3, Function.update_self, List.reverse_cons, List.append_assoc,
          List.singleton_append, bitsVal_append, bitsVal, List.length_reverse,
          Bool.false_eq_true, ↓reduceIte]
        ring
      · simp [st₁, h1, h2, h3]; omega
      · simp [st₁]
      · intro s hs1 hs2 hs3; simp [st₁, hs1, hs2, hs3]
    · let st₁ := Function.update (Function.update st x bs) tmp (false :: acc)
      have hbody : Exec (.ifEmpty x (.seq (.push tmp true) (.pop flg))
          (.ifTop x (.seq (.pop x) (.push tmp false))
            (.seq (.pop x) (.seq (.push tmp true) (.pop flg))))) st st₁ (1 + (1 + (1 + 1))) := by
        apply Exec.ifEmpty_false hne_x
        apply Exec.ifTop_true (by simp [hx])
        have hpop : Exec (.pop x) st (Function.update st x bs) 1 := by
          have h := Exec.pop x st; rwa [hx, List.tail_cons] at h
        have hp1 : Exec (.push tmp false) (Function.update st x bs) st₁ 1 := by
          have h := Exec.push tmp false (Function.update st x bs)
          rwa [Function.update_of_ne h1.symm, htmp] at h
        exact Exec.seq hpop hp1
      obtain ⟨st', t, hrest, hval', hlen', _, hflg', hfr', hle⟩ :=
        ih (false :: acc) st₁ (by simp [st₁, h1]) (by simp [st₁]) (by simp [st₁, h2.symm, h3.symm, hflg])
      refine ⟨st', _, Exec.while_step hne_f hbody hrest, ?_, ?_, by simp, hflg', ?_, by simp; omega⟩
      · rw [hval']
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
          bitsVal_append, bitsVal, List.length_cons, List.length_reverse, pow_succ,
          Bool.false_eq_true, ↓reduceIte]
        ring
      · simp only [List.length_cons] at hlen' ⊢; omega
      · intro s hs1 hs2 hs3; rw [hfr' s hs1 hs2 hs3]; simp [st₁, hs1, hs2]

private lemma exec_inc {S : Type} [DecidableEq S] {x tmp flg : S}
    (h1 : x ≠ tmp) (h2 : x ≠ flg) (h3 : tmp ≠ flg)
    (st : S → List Bool) (n : ℕ) (hx : st x = encodeNat n) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (.seq (incCmd x tmp flg) (trimCmd x tmp flg)) st st' t ∧
      st' x = encodeNat (n + 1) ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ≠ x → s ≠ tmp → s ≠ flg → st' s = st s) ∧
      t ≤ 24 * (encodeNat n).length + 40 := by
  have hP := Exec.push flg true st
  set st₁ := Function.update st flg (true :: st flg)
  obtain ⟨st₂, t₂, hL, hval2, hlen2, _, hflg2, hfr2, ht₂⟩ :=
    exec_incLoop h1 h2 h3 (encodeNat n) [] st₁ (by simp [st₁, h2, hx]) (by simp [st₁, h3, htmp]) (by simp [st₁, hflg])
  have hR := exec_revTo h1.symm st₂
  set st₃ := Function.update (Function.update st₂ tmp []) x ((st₂ tmp).reverse ++ st₂ x)
  have hx3_val : bitsVal (st₃ x) = n + 1 := by
    simp only [st₃, Function.update_self]
    rw [hval2]
    simp [bitsVal_encodeNat]
  have hx3_len : (st₃ x).length ≤ (encodeNat n).length + 1 := by
    simp only [st₃, Function.update_self, List.length_append, List.length_reverse]
    simpa using hlen2
  obtain ⟨st₄, t₄, hT, hx4, htmp4, hflg4, hfr4, ht₄⟩ :=
    exec_trim h1 h2 h3 st₃ (by simp [st₃, h1.symm]) (by simp [st₃, h2.symm, h3.symm, hflg2])
  refine ⟨st₄, _, Exec.seq (Exec.seq hP (Exec.seq hL hR)) hT, ?_, htmp4, hflg4, ?_, ?_⟩
  · rw [hx4, trimBits_eq_encodeNat, hx3_val]
  · intro s hs1 hs2 hs3
    rw [hfr4 s hs1 hs2 hs3]
    simp only [st₃, Function.update_of_ne hs1, Function.update_of_ne hs2]
    rw [hfr2 s hs1 hs2 hs3]
    simp [st₁, hs3]
  · have htmp2_len : (st₂ tmp).length ≤ (encodeNat n).length + 1 := by
      simp only [List.length_nil, zero_add] at hlen2; omega
    omega

private def decCmd {S : Type} (x tmp flg : S) : PureCmd S :=
  .seq (.push flg true)
    (.seq (.whileNonEmpty flg
      (.ifEmpty x (.pop flg)
        (.ifTop x (.seq (.pop x) (.seq (.push tmp false) (.pop flg)))
          (.seq (.pop x) (.push tmp true)))))
      (.seq (revToCmd tmp x) (trimCmd x tmp flg)))

private lemma exec_decLoop {S : Type} [DecidableEq S] {x tmp flg : S}
    (h1 : x ≠ tmp) (h2 : x ≠ flg) (h3 : tmp ≠ flg) :
    ∀ (w : List Bool) (acc : List Bool) (st : S → List Bool),
      st x = w → 0 < bitsVal w → st tmp = acc → st flg = [true] →
      ∃ st' t, Exec (.whileNonEmpty flg
        (.ifEmpty x (.pop flg)
          (.ifTop x (.seq (.pop x) (.seq (.push tmp false) (.pop flg)))
            (.seq (.pop x) (.push tmp true))))) st st' t ∧
        bitsVal ((st' tmp).reverse ++ st' x) + 2 ^ acc.length = bitsVal (acc.reverse ++ w) ∧
        (st' tmp).length + (st' x).length = acc.length + w.length ∧
        st' flg = [] ∧
        (∀ s, s ≠ x → s ≠ tmp → s ≠ flg → st' s = st s) ∧
        t ≤ 5 * w.length + 6 := by
  intro w
  induction w with
  | nil =>
    intro acc st _ hpos; simp [bitsVal] at hpos
  | cons b bs ih =>
    intro acc st hx hpos htmp hflg
    have hne_f : st flg ≠ [] := by rw [hflg]; exact List.cons_ne_nil _ _
    have hne_x : st x ≠ [] := by rw [hx]; exact List.cons_ne_nil _ _
    cases b
    · have hpos' : 0 < bitsVal bs := by simp [bitsVal] at hpos; omega
      let st₁ := Function.update (Function.update st x bs) tmp (true :: acc)
      have hbody : Exec (.ifEmpty x (.pop flg)
          (.ifTop x (.seq (.pop x) (.seq (.push tmp false) (.pop flg)))
            (.seq (.pop x) (.push tmp true)))) st st₁ (1 + (1 + (1 + 1))) := by
        apply Exec.ifEmpty_false hne_x
        apply Exec.ifTop_false (by simp [hx])
        have hpop : Exec (.pop x) st (Function.update st x bs) 1 := by
          have h := Exec.pop x st; rwa [hx, List.tail_cons] at h
        have hp1 : Exec (.push tmp true) (Function.update st x bs) st₁ 1 := by
          have h := Exec.push tmp true (Function.update st x bs)
          rwa [Function.update_of_ne h1.symm, htmp] at h
        exact Exec.seq hpop hp1
      obtain ⟨st', t, hrest, hval', hlen', hflg', hfr', hle⟩ :=
        ih (true :: acc) st₁ (by simp [st₁, h1]) hpos' (by simp [st₁]) (by simp [st₁, h2.symm, h3.symm, hflg])
      refine ⟨st', _, Exec.while_step hne_f hbody hrest, ?_, ?_, hflg', ?_, by simp; omega⟩
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
          bitsVal_append, bitsVal, List.length_cons, List.length_reverse, pow_succ,
          Bool.false_eq_true, ↓reduceIte] at hval' ⊢
        linarith
      · simp only [List.length_cons] at hlen' ⊢; omega
      · intro s hs1 hs2 hs3; rw [hfr' s hs1 hs2 hs3]; simp [st₁, hs1, hs2]
    · let st₁ := Function.update (Function.update (Function.update st x bs) tmp (false :: acc)) flg []
      have hbody : Exec (.ifEmpty x (.pop flg)
          (.ifTop x (.seq (.pop x) (.seq (.push tmp false) (.pop flg)))
            (.seq (.pop x) (.push tmp true)))) st st₁ (1 + (1 + (1 + (1 + 1)))) := by
        apply Exec.ifEmpty_false hne_x
        apply Exec.ifTop_true (by simp [hx])
        have hpop : Exec (.pop x) st (Function.update st x bs) 1 := by
          have h := Exec.pop x st; rwa [hx, List.tail_cons] at h
        have hp1 : Exec (.push tmp false) (Function.update st x bs)
            (Function.update (Function.update st x bs) tmp (false :: acc)) 1 := by
          have h := Exec.push tmp false (Function.update st x bs)
          rwa [Function.update_of_ne h1.symm, htmp] at h
        have hp2 : Exec (.pop flg) (Function.update (Function.update st x bs) tmp (false :: acc)) st₁ 1 := by
          have h := Exec.pop flg (Function.update (Function.update st x bs) tmp (false :: acc))
          rwa [Function.update_of_ne h3.symm, Function.update_of_ne h2.symm, hflg, List.tail_cons] at h
        exact Exec.seq hpop (Exec.seq hp1 hp2)
      refine ⟨st₁, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp [st₁])), ?_, ?_, ?_, ?_, by simp; omega⟩
      · simp only [st₁, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h3, Function.update_self, List.reverse_cons, List.append_assoc,
          List.singleton_append, bitsVal_append, bitsVal, List.length_reverse,
          Bool.false_eq_true, ↓reduceIte]
        ring
      · simp [st₁, h1, h2, h3]; omega
      · simp [st₁]
      · intro s hs1 hs2 hs3; simp [st₁, hs1, hs2, hs3]

private lemma exec_dec {S : Type} [DecidableEq S] {x tmp flg : S}
    (h1 : x ≠ tmp) (h2 : x ≠ flg) (h3 : tmp ≠ flg)
    (st : S → List Bool) (n : ℕ) (hx : st x = encodeNat (n + 1)) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (decCmd x tmp flg) st st' t ∧
      st' x = encodeNat n ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ≠ x → s ≠ tmp → s ≠ flg → st' s = st s) ∧
      t ≤ 24 * (encodeNat (n + 1)).length + 18 := by
  have hP := Exec.push flg true st
  set st₁ := Function.update st flg (true :: st flg)
  have hpos : 0 < bitsVal (encodeNat (n + 1)) := by rw [bitsVal_encodeNat]; omega
  obtain ⟨st₂, t₂, hL, hval2, hlen2, hflg2, hfr2, ht₂⟩ :=
    exec_decLoop h1 h2 h3 (encodeNat (n + 1)) [] st₁
      (by simp [st₁, h2, hx]) hpos (by simp [st₁, h3, htmp]) (by simp [st₁, hflg])
  have hR := exec_revTo h1.symm st₂
  set st₃ := Function.update (Function.update st₂ tmp []) x ((st₂ tmp).reverse ++ st₂ x)
  have hx3_val : bitsVal (st₃ x) = n := by
    simp only [st₃, Function.update_self]
    simp only [List.reverse_nil, List.nil_append, List.length_nil, pow_zero, bitsVal_encodeNat] at hval2
    omega
  have hx3_len : (st₃ x).length = (encodeNat (n + 1)).length := by
    simp only [st₃, Function.update_self, List.length_append, List.length_reverse]
    simpa using hlen2
  obtain ⟨st₄, t₄, hT, hx4, htmp4, hflg4, hfr4, ht₄⟩ :=
    exec_trim h1 h2 h3 st₃ (by simp [st₃, h1.symm]) (by simp [st₃, h2.symm, h3.symm, hflg2])
  refine ⟨st₄, _, Exec.seq hP (Exec.seq hL (Exec.seq hR hT)), ?_, htmp4, hflg4, ?_, ?_⟩
  · rw [hx4, trimBits_eq_encodeNat, hx3_val]
  · intro s hs1 hs2 hs3
    rw [hfr4 s hs1 hs2 hs3]
    simp only [st₃, Function.update_of_ne hs1, Function.update_of_ne hs2]
    rw [hfr2 s hs1 hs2 hs3]
    simp [st₁, hs3]
  · have htmp2_len : (st₂ tmp).length ≤ (encodeNat (n + 1)).length := by
      simp only [List.length_nil, zero_add] at hlen2; omega
    omega

private def addStepCmd {S : Type} (a b tmp carry : S) : PureCmd S :=
  .ifTop a
    (.seq (.pop a) (.ifTop b
      (.seq (.pop b) (.ifTop carry
        (.seq (.pop carry) (.seq (.push tmp true) (.push carry true)))
        (.seq (.pop carry) (.seq (.push tmp false) (.push carry true)))))
      (.seq (.pop b) (.ifTop carry
        (.seq (.pop carry) (.seq (.push tmp false) (.push carry true)))
        (.seq (.pop carry) (.push tmp true))))))
    (.seq (.pop a) (.ifTop b
      (.seq (.pop b) (.ifTop carry
        (.seq (.pop carry) (.seq (.push tmp false) (.push carry true)))
        (.seq (.pop carry) (.push tmp true))))
      (.seq (.pop b) (.ifTop carry
        (.seq (.pop carry) (.push tmp true))
        (.seq (.pop carry) (.push tmp false))))))

private lemma exec_addStep {S : Type} [DecidableEq S] {a b tmp carry : S}
    (hnd : [a, b, tmp, carry].Nodup) (st : S → List Bool)
    (hc : st carry = [] ∨ st carry = [true]) :
    let da := (st a).head?.getD false
    let db := (st b).head?.getD false
    let dc := (st carry).head?.getD false
    let sv : ℕ := (if da then 1 else 0) + (if db then 1 else 0) + (if dc then 1 else 0)
    let st' := Function.update (Function.update (Function.update (Function.update st a (st a).tail)
        b (st b).tail) tmp ((sv % 2 == 1) :: st tmp)) carry (if 2 ≤ sv then [true] else [])
    ∃ t ≤ 8, Exec (addStepCmd a b tmp carry) st st' t := by
  have hab : a ≠ b := by simp_all
  have hat : a ≠ tmp := by simp_all
  have hac : a ≠ carry := by simp_all
  have hbt : b ≠ tmp := by simp_all
  have hbc : b ≠ carry := by simp_all
  have htc : tmp ≠ carry := by simp_all
  have pop_head_true : ∀ w : List Bool, w.head? = some true → w.head?.getD false = true := by
    intro w h; rw [h]; rfl
  have pop_head_false : ∀ w : List Bool, w.head? ≠ some true → w.head?.getD false = false := by
    intro w h; cases w with | nil => rfl | cons x xs => cases x; rfl; exact absurd rfl h
  have hctail : (st carry).tail = [] := by rcases hc with h | h <;> simp [h]
  dsimp only
  by_cases ha : (st a).head? = some true
  · by_cases hb : (st b).head? = some true
    · by_cases hcr : (st carry).head? = some true
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.seq (Exec.push tmp true _) (Exec.push carry true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_true _ ha, pop_head_true _ hb, pop_head_true _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_true _ hb, pop_head_true _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.seq (Exec.push tmp false _) (Exec.push carry true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_true _ ha, pop_head_true _ hb, pop_head_false _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_true _ hb, pop_head_false _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
    · by_cases hcr : (st carry).head? = some true
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.seq (Exec.push tmp false _) (Exec.push carry true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_true _ ha, pop_head_false _ hb, pop_head_true _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_false _ hb, pop_head_true _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.push tmp true _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_true _ ha, pop_head_false _ hb, pop_head_false _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_false _ hb, pop_head_false _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
  · by_cases hb : (st b).head? = some true
    · by_cases hcr : (st carry).head? = some true
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.seq (Exec.push tmp false _) (Exec.push carry true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_false _ ha, pop_head_true _ hb, pop_head_true _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_true _ hb, pop_head_true _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.push tmp true _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_false _ ha, pop_head_true _ hb, pop_head_false _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_true _ hb, pop_head_false _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
    · by_cases hcr : (st carry).head? = some true
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.push tmp true _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_false _ ha, pop_head_false _ hb, pop_head_true _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_false _ hb, pop_head_true _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (addStepCmd a b tmp carry) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hcr])
              (Exec.seq (Exec.pop carry _) (Exec.push tmp false _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = carry
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hctail, pop_head_false _ ha, pop_head_false _ hb, pop_head_false _ hcr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_false _ hb, pop_head_false _ hcr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]

private def addCmd {S : Type} (a b out tmp carry flg : S) : PureCmd S :=
  .seq (.push flg true)
    (.seq (.whileNonEmpty flg
      (.ifEmpty a (.ifEmpty b (.ifEmpty carry (.pop flg) (addStepCmd a b tmp carry))
        (addStepCmd a b tmp carry)) (addStepCmd a b tmp carry)))
      (.seq (revToCmd tmp out) (trimCmd out tmp flg)))

private lemma bitsVal_tail_eq (w : List Bool) :
    bitsVal w = (if w.head?.getD false then 1 else 0) + 2 * bitsVal w.tail := by
  cases w with
  | nil => simp [bitsVal]
  | cons b bs => cases b <;> simp [bitsVal]

private lemma exec_add {S : Type} [DecidableEq S] (a b out tmp carry flg : S)
    (hnd : [a, b, out, tmp, carry, flg].Nodup)
    (st : S → List Bool) (hout : st out = []) (htmp : st tmp = [])
    (hcarry : st carry = []) (hflg : st flg = []) :
    ∃ st' t, Exec (addCmd a b out tmp carry flg) st st' t ∧
      st' out = encodeNat (bitsVal (st a) + bitsVal (st b)) ∧
      st' a = [] ∧ st' b = [] ∧ st' tmp = [] ∧ st' carry = [] ∧ st' flg = [] ∧
      (∀ s, s ∉ [a, b, out, tmp, carry, flg] → st' s = st s) ∧
      t ≤ 40 * ((st a).length + (st b).length) + 40 := by
  have hnd4 : [a, b, tmp, carry].Nodup := by simp_all
  have ha_ne_f : a ≠ flg := by simp_all
  have hb_ne_f : b ≠ flg := by simp_all
  have ho_ne_t : out ≠ tmp := by simp_all
  have ho_ne_f : out ≠ flg := by simp_all
  have ht_ne_f : tmp ≠ flg := by simp_all
  have hc_ne_f : carry ≠ flg := by simp_all
  have ha_ne_o : a ≠ out := by simp_all
  have hb_ne_o : b ≠ out := by simp_all
  have hc_ne_o : carry ≠ out := by simp_all [ne_comm]
  have ha_ne_t : a ≠ tmp := by simp_all
  have hb_ne_t : b ≠ tmp := by simp_all
  have ht_ne_c : tmp ≠ carry := by simp_all
  have ha_ne_c : a ≠ carry := by simp_all
  have hb_ne_c : b ≠ carry := by simp_all
  have hloop : ∀ m (st0 : S → List Bool),
      2 * ((st0 a).length + (st0 b).length) + (st0 carry).length ≤ m →
      (st0 carry = [] ∨ st0 carry = [true]) →
      st0 flg = [true] →
      ∃ st1 t1, Exec (.whileNonEmpty flg
        (.ifEmpty a (.ifEmpty b (.ifEmpty carry (.pop flg) (addStepCmd a b tmp carry))
          (addStepCmd a b tmp carry)) (addStepCmd a b tmp carry))) st0 st1 t1 ∧
        bitsVal (st1 tmp).reverse =
          bitsVal (st0 tmp).reverse +
            2 ^ (st0 tmp).length * (bitsVal (st0 a) + bitsVal (st0 b) + (if (st0 carry).head?.getD false then 1 else 0)) ∧
        (st1 tmp).length ≤ (st0 tmp).length + (st0 a).length + (st0 b).length + (st0 carry).length ∧
        st1 a = [] ∧ st1 b = [] ∧ st1 carry = [] ∧ st1 flg = [] ∧
        (∀ s, s ∉ [a, b, tmp, carry, flg] → st1 s = st0 s) ∧
        t1 ≤ 12 * ((st0 a).length + (st0 b).length + (st0 carry).length) + 6 := by
    intro m
    induction m with
    | zero =>
      intro st0 hm hc0 hf0
      have ha0 : st0 a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : st0 b = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hc0' : st0 carry = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      have hbody : Exec (.ifEmpty a (.ifEmpty b (.ifEmpty carry (.pop flg) (addStepCmd a b tmp carry))
          (addStepCmd a b tmp carry)) (addStepCmd a b tmp carry)) st0 (Function.update st0 flg []) (1 + (1 + (1 + 1))) := by
        apply Exec.ifEmpty_true ha0
        apply Exec.ifEmpty_true hb0
        apply Exec.ifEmpty_true hc0'
        have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
      refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · simp [ht_ne_f, ha0, hb0, hc0', bitsVal]
      · simp [ht_ne_f]; omega
      · simp [ha_ne_f, ha0]
      · simp [hb_ne_f, hb0]
      · simp [hc_ne_f, hc0']
      · simp
      · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2.2]
    | succ m ih =>
      intro st0 hm hc0 hf0
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      by_cases hall : st0 a = [] ∧ st0 b = [] ∧ st0 carry = []
      · rcases hall with ⟨ha0, hb0, hc0'⟩
        have hbody : Exec (.ifEmpty a (.ifEmpty b (.ifEmpty carry (.pop flg) (addStepCmd a b tmp carry))
            (addStepCmd a b tmp carry)) (addStepCmd a b tmp carry)) st0 (Function.update st0 flg []) (1 + (1 + (1 + 1))) := by
          apply Exec.ifEmpty_true ha0
          apply Exec.ifEmpty_true hb0
          apply Exec.ifEmpty_true hc0'
          have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
        refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
        · simp [ht_ne_f, ha0, hb0, hc0', bitsVal]
        · simp [ht_ne_f]; omega
        · simp [ha_ne_f, ha0]
        · simp [hb_ne_f, hb0]
        · simp [hc_ne_f, hc0']
        · simp
        · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2.2]
      · obtain ⟨tstep, htstep, hstep⟩ := exec_addStep hnd4 st0 hc0
        set da := (st0 a).head?.getD false
        set db := (st0 b).head?.getD false
        set dc := (st0 carry).head?.getD false
        set sv : ℕ := (if da then 1 else 0) + (if db then 1 else 0) + (if dc then 1 else 0)
        set st1 := Function.update (Function.update (Function.update (Function.update st0 a (st0 a).tail)
            b (st0 b).tail) tmp ((sv % 2 == 1) :: st0 tmp)) carry (if 2 ≤ sv then [true] else [])
        have hbody : ∃ tb ≤ 11, Exec (.ifEmpty a (.ifEmpty b (.ifEmpty carry (.pop flg) (addStepCmd a b tmp carry))
            (addStepCmd a b tmp carry)) (addStepCmd a b tmp carry)) st0 st1 tb := by
          by_cases ha0 : st0 a = []
          · by_cases hb0 : st0 b = []
            · have hcne : st0 carry ≠ [] := fun h => hall ⟨ha0, hb0, h⟩
              exact ⟨1 + (1 + (1 + tstep)), by omega,
                Exec.ifEmpty_true ha0 (Exec.ifEmpty_true hb0 (Exec.ifEmpty_false hcne hstep))⟩
            · exact ⟨1 + (1 + tstep), by omega, Exec.ifEmpty_true ha0 (Exec.ifEmpty_false hb0 hstep)⟩
          · exact ⟨1 + tstep, by omega, Exec.ifEmpty_false ha0 hstep⟩
        obtain ⟨tb, htb, hbody⟩ := hbody
        have hab : a ≠ b := by simp_all
        have hst1_a : st1 a = (st0 a).tail := by simp [st1, ha_ne_c, ha_ne_t, hab]
        have hst1_b : st1 b = (st0 b).tail := by simp [st1, hb_ne_c, hb_ne_t]
        have hst1_t : st1 tmp = (sv % 2 == 1) :: st0 tmp := by simp [st1, ht_ne_c]
        have hst1_c : st1 carry = if 2 ≤ sv then [true] else [] := by simp [st1]
        have hst1_f : st1 flg = [true] := by simp [st1, hc_ne_f.symm, ht_ne_f.symm, hb_ne_f.symm, ha_ne_f.symm, hf0]
        have hst1_c_wf : st1 carry = [] ∨ st1 carry = [true] := by
          rw [hst1_c]; split_ifs <;> simp
        have hlen_dec : 2 * ((st1 a).length + (st1 b).length) + (st1 carry).length ≤ m := by
          rw [hst1_a, hst1_b, hst1_c]
          by_cases hab0 : st0 a = [] ∧ st0 b = []
          · have hc1 : st0 carry = [true] := by
              rcases hc0 with h | h
              · exact absurd ⟨hab0.1, hab0.2, h⟩ hall
              · exact h
            have hsv1 : sv = 1 := by simp [sv, da, db, dc, hab0.1, hab0.2, hc1]
            simp [hab0.1, hab0.2, hsv1]
          · have hlt : (st0 a).tail.length + (st0 b).tail.length + 1 ≤ (st0 a).length + (st0 b).length := by
              cases ha' : st0 a <;> cases hb' : st0 b
              · exact absurd ⟨ha', hb'⟩ hab0
              · simp
              · simp
              · simp; omega
            have hc1_le : (if 2 ≤ sv then [true] else ([] : List Bool)).length ≤ 1 := by
              split_ifs <;> simp
            omega
        have hsum_drop : (st1 a).length + (st1 b).length + (st1 carry).length + 1 ≤
            (st0 a).length + (st0 b).length + (st0 carry).length := by
          rw [hst1_a, hst1_b, hst1_c]
          cases ha' : st0 a <;> cases hb' : st0 b <;> rcases hc0 with hc_nil | hc_one
          · exact absurd ⟨ha', hb', hc_nil⟩ hall
          · simp [sv, da, db, dc, ha', hb', hc_one]
          · rename_i xb xbs; cases xb <;> simp [sv, da, db, dc, ha', hb', hc_nil]
          · rename_i xb xbs; cases xb <;> simp [sv, da, db, dc, ha', hb', hc_one]
          · rename_i xa xas; cases xa <;> simp [sv, da, db, dc, ha', hb', hc_nil]
          · rename_i xa xas; cases xa <;> simp [sv, da, db, dc, ha', hb', hc_one]
          · rename_i xa xas xb xbs; cases xa <;> cases xb <;> simp [sv, da, db, dc, ha', hb', hc_nil] <;> omega
          · rename_i xa xas xb xbs; cases xa <;> cases xb <;> simp [sv, da, db, dc, ha', hb', hc_one] <;> omega
        obtain ⟨st2, t2, hrest, hval2, hlen2, ha2, hb2, hc2, hf2, hfr2, ht2⟩ :=
          ih st1 hlen_dec hst1_c_wf hst1_f
        refine ⟨st2, 1 + tb + t2, Exec.while_step hne_f hbody hrest, ?_, ?_, ha2, hb2, hc2, hf2, ?_, ?_⟩
        · rw [hval2, hst1_t, hst1_a, hst1_b, hst1_c]
          simp only [List.reverse_cons, bitsVal_append, bitsVal, List.length_cons, List.length_reverse, pow_succ]
          have hta := bitsVal_tail_eq (st0 a)
          have htb' := bitsVal_tail_eq (st0 b)
          have hbit : (if (sv % 2 == 1) = true then 1 else 0) + 2 * (if (if 2 ≤ sv then [true] else []).head?.getD false then 1 else 0) = sv := by
            cases hda' : da <;> cases hdb' : db <;> cases hdc' : dc <;> simp [sv, hda', hdb', hdc']
          have hstep_alg :
              (if (sv % 2 == 1) = true then 1 else 0) +
                2 * (bitsVal (st0 a).tail + bitsVal (st0 b).tail +
                  (if (if 2 ≤ sv then [true] else []).head?.getD false then 1 else 0)) =
              bitsVal (st0 a) + bitsVal (st0 b) + (if dc then 1 else 0) := by
            dsimp only [sv, da, db, dc] at hbit ⊢
            omega
          calc bitsVal (st0 tmp).reverse +
                2 ^ (st0 tmp).length * ((if (sv % 2 == 1) = true then 1 else 0) + 2 * 0) +
                2 ^ (st0 tmp).length * 2 *
                  (bitsVal (st0 a).tail + bitsVal (st0 b).tail +
                    (if (if 2 ≤ sv then [true] else []).head?.getD false then 1 else 0))
              = bitsVal (st0 tmp).reverse +
                  2 ^ (st0 tmp).length *
                    ((if (sv % 2 == 1) = true then 1 else 0) +
                      2 * (bitsVal (st0 a).tail + bitsVal (st0 b).tail +
                        (if (if 2 ≤ sv then [true] else []).head?.getD false then 1 else 0))) := by ring
            _ = bitsVal (st0 tmp).reverse +
                  2 ^ (st0 tmp).length * (bitsVal (st0 a) + bitsVal (st0 b) + (if dc then 1 else 0)) := by
                rw [hstep_alg]
        · rw [hst1_t] at hlen2
          simp only [List.length_cons] at hlen2
          omega
        · intro s hs
          rw [hfr2 s hs]
          simp only [List.mem_cons, not_or] at hs
          simp [st1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
        · omega
  have hP := Exec.push flg true st
  set st0 := Function.update st flg (true :: st flg)
  obtain ⟨st1, t1, hL, hval1, hlen1, ha1, hb1, hc1, hf1, hfr1, ht1⟩ :=
    hloop (2 * ((st0 a).length + (st0 b).length) + (st0 carry).length) st0 le_rfl
      (Or.inl (by simp [st0, hc_ne_f, hcarry])) (by simp [st0, hflg])
  have hR := exec_revTo ho_ne_t.symm st1
  set st2 := Function.update (Function.update st1 tmp []) out ((st1 tmp).reverse ++ st1 out)
  have hout1 : st1 out = [] := by
    rw [hfr1 out (by simp [ha_ne_o.symm, hb_ne_o.symm, ho_ne_t, hc_ne_o.symm, ho_ne_f])]
    simp [st0, ho_ne_f, hout]
  have hout2_val : bitsVal (st2 out) = bitsVal (st a) + bitsVal (st b) := by
    simp only [st2, Function.update_self, hout1, List.append_nil]
    rw [hval1]
    simp [st0, ha_ne_f, hb_ne_f, ht_ne_f, hc_ne_f, htmp, hcarry, bitsVal]
  have hout2_len : (st2 out).length ≤ (st a).length + (st b).length := by
    simp only [st2, Function.update_self, hout1, List.append_nil, List.length_reverse]
    simp only [st0, Function.update_of_ne ha_ne_f, Function.update_of_ne hb_ne_f,
      Function.update_of_ne ht_ne_f, Function.update_of_ne hc_ne_f, htmp, hcarry, List.length_nil] at hlen1
    omega
  obtain ⟨st3, t3, hT, ho3, ht3, hf3, hfr3, ht3_le⟩ :=
    exec_trim ho_ne_t ho_ne_f ht_ne_f st2 (by simp [st2, ho_ne_t.symm]) (by simp [st2, ho_ne_f.symm, ht_ne_f.symm, hf1])
  refine ⟨st3, _, Exec.seq hP (Exec.seq hL (Exec.seq hR hT)), ?_, ?_, ?_, ht3, ?_, hf3, ?_, ?_⟩
  · rw [ho3, trimBits_eq_encodeNat, hout2_val]
  · rw [hfr3 a ha_ne_o ha_ne_t ha_ne_f]; simp [st2, ha_ne_o, ha_ne_t, ha1]
  · rw [hfr3 b hb_ne_o hb_ne_t hb_ne_f]; simp [st2, hb_ne_o, hb_ne_t, hb1]
  · rw [hfr3 carry hc_ne_o ht_ne_c.symm hc_ne_f]; simp [st2, hc_ne_o, ht_ne_c.symm, hc1]
  · intro s hs
    simp only [List.mem_cons, not_or] at hs
    rw [hfr3 s hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2.1]
    simp only [st2, Function.update_of_ne hs.2.2.1, Function.update_of_ne hs.2.2.2.1]
    rw [hfr1 s (by simp [hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1])]
    simp [st0, hs.2.2.2.2.2.1]
  · simp only [st0, Function.update_of_ne ha_ne_f, Function.update_of_ne hb_ne_f,
      Function.update_of_ne ht_ne_f, Function.update_of_ne hc_ne_f, htmp, hcarry, List.length_nil] at ht1 hlen1
    omega

private def subStepCmd {S : Type} (a b tmp borrow : S) : PureCmd S :=
  .ifTop a
    (.seq (.pop a) (.ifTop b
      (.seq (.pop b) (.ifTop borrow
        (.seq (.pop borrow) (.seq (.push tmp true) (.push borrow true)))
        (.seq (.pop borrow) (.push tmp false))))
      (.seq (.pop b) (.ifTop borrow
        (.seq (.pop borrow) (.push tmp false))
        (.seq (.pop borrow) (.push tmp true))))))
    (.seq (.pop a) (.ifTop b
      (.seq (.pop b) (.ifTop borrow
        (.seq (.pop borrow) (.seq (.push tmp false) (.push borrow true)))
        (.seq (.pop borrow) (.seq (.push tmp true) (.push borrow true)))))
      (.seq (.pop b) (.ifTop borrow
        (.seq (.pop borrow) (.seq (.push tmp true) (.push borrow true)))
        (.seq (.pop borrow) (.push tmp false))))))

private lemma exec_subStep {S : Type} [DecidableEq S] {a b tmp borrow : S}
    (hnd : [a, b, tmp, borrow].Nodup) (st : S → List Bool)
    (hb0 : st borrow = [] ∨ st borrow = [true]) :
    let da : ℕ := if (st a).head?.getD false then 1 else 0
    let db : ℕ := if (st b).head?.getD false then 1 else 0
    let br : ℕ := if (st borrow).head?.getD false then 1 else 0
    let diffBit : Bool := ((da + 2 - db - br) % 2 == 1)
    let newBr : Bool := decide (da < db + br)
    let st' := Function.update (Function.update (Function.update (Function.update st a (st a).tail)
        b (st b).tail) tmp (diffBit :: st tmp)) borrow (if newBr then [true] else [])
    ∃ t ≤ 8, Exec (subStepCmd a b tmp borrow) st st' t := by
  have hab : a ≠ b := by simp_all
  have hat : a ≠ tmp := by simp_all
  have hac : a ≠ borrow := by simp_all
  have hbt : b ≠ tmp := by simp_all
  have hbc : b ≠ borrow := by simp_all
  have htc : tmp ≠ borrow := by simp_all
  have pop_head_true : ∀ w : List Bool, w.head? = some true → w.head?.getD false = true := by
    intro w h; rw [h]; rfl
  have pop_head_false : ∀ w : List Bool, w.head? ≠ some true → w.head?.getD false = false := by
    intro w h; cases w with | nil => rfl | cons x xs => cases x; rfl; exact absurd rfl h
  have hbtail : (st borrow).tail = [] := by rcases hb0 with h | h <;> simp [h]
  dsimp only
  by_cases ha : (st a).head? = some true
  · by_cases hb : (st b).head? = some true
    · by_cases hbr : (st borrow).head? = some true
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.seq (Exec.push tmp true _) (Exec.push borrow true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_true _ ha, pop_head_true _ hb, pop_head_true _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_true _ hb, pop_head_true _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.push tmp false _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_true _ ha, pop_head_true _ hb, pop_head_false _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_true _ hb, pop_head_false _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
    · by_cases hbr : (st borrow).head? = some true
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.push tmp false _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_true _ ha, pop_head_false _ hb, pop_head_true _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_false _ hb, pop_head_true _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.push tmp true _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_true _ ha, pop_head_false _ hb, pop_head_false _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_true _ ha, pop_head_false _ hb, pop_head_false _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
  · by_cases hb : (st b).head? = some true
    · by_cases hbr : (st borrow).head? = some true
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.seq (Exec.push tmp false _) (Exec.push borrow true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_false _ ha, pop_head_true _ hb, pop_head_true _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_true _ hb, pop_head_true _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.seq (Exec.push tmp true _) (Exec.push borrow true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_false _ ha, pop_head_true _ hb, pop_head_false _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_true _ hb, pop_head_false _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
    · by_cases hbr : (st borrow).head? = some true
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_true (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.seq (Exec.push tmp true _) (Exec.push borrow true _)))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_false _ ha, pop_head_false _ hb, pop_head_true _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_false _ hb, pop_head_true _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      · have he : Exec (subStepCmd a b tmp borrow) st _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _)
            (Exec.ifTop_false (by simp [hac.symm, hbc.symm, hbr])
              (Exec.seq (Exec.pop borrow _) (Exec.push tmp false _))))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = borrow
        · subst h1; simp [hac.symm, hbc.symm, htc.symm, hbtail, pop_head_false _ ha, pop_head_false _ hb, pop_head_false _ hbr]
        · by_cases h2 : s = tmp
          · subst h2; simp [h1, hat.symm, hbt.symm, pop_head_false _ ha, pop_head_false _ hb, pop_head_false _ hbr]
          · by_cases h3 : s = b
            · subst h3; simp [h1, h2, hab.symm]
            · by_cases h4 : s = a
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]

private def subLtCmd {S : Type} (a b out tmp borrow flg : S) : PureCmd S :=
  .seq (.push flg true)
    (.seq (.whileNonEmpty flg
      (.ifEmpty a (.ifEmpty b (.pop flg) (subStepCmd a b tmp borrow)) (subStepCmd a b tmp borrow)))
      (.ifEmpty borrow (.seq (revToCmd tmp out) (trimCmd out tmp flg)) (drainCmd tmp)))

private lemma exec_subLt {S : Type} [DecidableEq S] (a b out tmp borrow flg : S)
    (hnd : [a, b, out, tmp, borrow, flg].Nodup)
    (st : S → List Bool) (hout : st out = []) (htmp : st tmp = [])
    (hbr : st borrow = []) (hflg : st flg = []) :
    ∃ st' t, Exec (subLtCmd a b out tmp borrow flg) st st' t ∧
      (st' borrow = if bitsVal (st a) < bitsVal (st b) then [true] else []) ∧
      (st' out = if bitsVal (st a) < bitsVal (st b) then [] else encodeNat (bitsVal (st a) - bitsVal (st b))) ∧
      st' a = [] ∧ st' b = [] ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ∉ [a, b, out, tmp, borrow, flg] → st' s = st s) ∧
      t ≤ 40 * ((st a).length + (st b).length) + 40 := by
  have hnd4 : [a, b, tmp, borrow].Nodup := by simp_all
  have hab : a ≠ b := by simp_all
  have ha_ne_o : a ≠ out := by simp_all
  have ha_ne_t : a ≠ tmp := by simp_all
  have ha_ne_c : a ≠ borrow := by simp_all
  have ha_ne_f : a ≠ flg := by simp_all
  have hb_ne_o : b ≠ out := by simp_all
  have hb_ne_t : b ≠ tmp := by simp_all
  have hb_ne_c : b ≠ borrow := by simp_all
  have hb_ne_f : b ≠ flg := by simp_all
  have ho_ne_t : out ≠ tmp := by simp_all
  have ho_ne_c : out ≠ borrow := by simp_all
  have ho_ne_f : out ≠ flg := by simp_all
  have ht_ne_c : tmp ≠ borrow := by simp_all
  have ht_ne_f : tmp ≠ flg := by simp_all
  have hc_ne_f : borrow ≠ flg := by simp_all
  have hloop : ∀ m (st0 : S → List Bool),
      (st0 a).length + (st0 b).length ≤ m →
      (st0 borrow = [] ∨ st0 borrow = [true]) →
      st0 flg = [true] →
      ∃ st1 t1, Exec (.whileNonEmpty flg
        (.ifEmpty a (.ifEmpty b (.pop flg) (subStepCmd a b tmp borrow)) (subStepCmd a b tmp borrow))) st0 st1 t1 ∧
        (st1 borrow = [] ∨ st1 borrow = [true]) ∧
        bitsVal (st0 tmp).reverse + 2 ^ (st0 tmp).length * bitsVal (st0 a) +
          2 ^ (st1 tmp).length * (if (st1 borrow).head?.getD false then 1 else 0) =
          bitsVal (st1 tmp).reverse +
            2 ^ (st0 tmp).length * (bitsVal (st0 b) + (if (st0 borrow).head?.getD false then 1 else 0)) ∧
        (st1 tmp).length ≤ (st0 tmp).length + (st0 a).length + (st0 b).length ∧
        st1 a = [] ∧ st1 b = [] ∧ st1 flg = [] ∧
        (∀ s, s ∉ [a, b, tmp, borrow, flg] → st1 s = st0 s) ∧
        t1 ≤ 11 * ((st0 a).length + (st0 b).length) + 5 := by
    intro m
    induction m with
    | zero =>
      intro st0 hm hbr0 hf0
      have ha0 : st0 a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : st0 b = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      have hbody : Exec (.ifEmpty a (.ifEmpty b (.pop flg) (subStepCmd a b tmp borrow)) (subStepCmd a b tmp borrow))
          st0 (Function.update st0 flg []) (1 + (1 + 1)) := by
        apply Exec.ifEmpty_true ha0
        apply Exec.ifEmpty_true hb0
        have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
      refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · simpa [hc_ne_f] using hbr0
      · simp [ht_ne_f, hc_ne_f, ha0, hb0, bitsVal]
      · simp [ht_ne_f]; omega
      · simp [ha_ne_f, ha0]
      · simp [hb_ne_f, hb0]
      · simp
      · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2.2]
    | succ m ih =>
      intro st0 hm hbr0 hf0
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      by_cases hab0 : st0 a = [] ∧ st0 b = []
      · have hbody : Exec (.ifEmpty a (.ifEmpty b (.pop flg) (subStepCmd a b tmp borrow)) (subStepCmd a b tmp borrow))
            st0 (Function.update st0 flg []) (1 + (1 + 1)) := by
          apply Exec.ifEmpty_true hab0.1
          apply Exec.ifEmpty_true hab0.2
          have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
        refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
        · simpa [hc_ne_f] using hbr0
        · simp [ht_ne_f, hc_ne_f, hab0.1, hab0.2, bitsVal]
        · simp [ht_ne_f]; omega
        · simp [ha_ne_f, hab0.1]
        · simp [hb_ne_f, hab0.2]
        · simp
        · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2.2]
      · obtain ⟨tstep, htstep, hstep⟩ := exec_subStep hnd4 st0 hbr0
        set da : ℕ := if (st0 a).head?.getD false then 1 else 0
        set db : ℕ := if (st0 b).head?.getD false then 1 else 0
        set br : ℕ := if (st0 borrow).head?.getD false then 1 else 0
        set diffBit : Bool := ((da + 2 - db - br) % 2 == 1)
        set newBr : Bool := decide (da < db + br)
        set st1 := Function.update (Function.update (Function.update (Function.update st0 a (st0 a).tail)
            b (st0 b).tail) tmp (diffBit :: st0 tmp)) borrow (if newBr then [true] else [])
        have hbody : ∃ tb ≤ 10, Exec (.ifEmpty a (.ifEmpty b (.pop flg) (subStepCmd a b tmp borrow))
            (subStepCmd a b tmp borrow)) st0 st1 tb := by
          by_cases ha0 : st0 a = []
          · have hbne : st0 b ≠ [] := fun h => hab0 ⟨ha0, h⟩
            exact ⟨1 + (1 + tstep), by omega, Exec.ifEmpty_true ha0 (Exec.ifEmpty_false hbne hstep)⟩
          · exact ⟨1 + tstep, by omega, Exec.ifEmpty_false ha0 hstep⟩
        obtain ⟨tb, htb, hbody⟩ := hbody
        have hst1_a : st1 a = (st0 a).tail := by simp [st1, ha_ne_c, ha_ne_t, hab]
        have hst1_b : st1 b = (st0 b).tail := by simp [st1, hb_ne_c, hb_ne_t]
        have hst1_t : st1 tmp = diffBit :: st0 tmp := by simp [st1, ht_ne_c]
        have hst1_c : st1 borrow = if newBr then [true] else [] := by simp [st1]
        have hst1_f : st1 flg = [true] := by simp [st1, hc_ne_f.symm, ht_ne_f.symm, hb_ne_f.symm, ha_ne_f.symm, hf0]
        have hst1_c_wf : st1 borrow = [] ∨ st1 borrow = [true] := by rw [hst1_c]; split_ifs <;> simp
        have hlt : (st1 a).length + (st1 b).length + 1 ≤ (st0 a).length + (st0 b).length := by
          rw [hst1_a, hst1_b]
          cases ha' : st0 a <;> cases hb' : st0 b
          · exact absurd ⟨ha', hb'⟩ hab0
          · simp
          · simp
          · simp; omega
        obtain ⟨st2, t2, hrest, hbr2, hval2, hlen2, ha2, hb2, hf2, hfr2, ht2⟩ :=
          ih st1 (by omega) hst1_c_wf hst1_f
        refine ⟨st2, 1 + tb + t2, Exec.while_step hne_f hbody hrest, hbr2, ?_, ?_, ha2, hb2, hf2, ?_, ?_⟩
        · rw [hst1_t, hst1_a, hst1_b, hst1_c] at hval2
          simp only [List.reverse_cons, bitsVal_append, bitsVal, List.length_cons, List.length_reverse,
            pow_succ, mul_zero, add_zero] at hval2
          have hta := bitsVal_tail_eq (st0 a)
          have htb' := bitsVal_tail_eq (st0 b)
          have hbit : da + 2 * (if (if newBr then [true] else []).head?.getD false then 1 else 0) =
              (if diffBit then 1 else 0) + db + br := by
            cases hda' : (st0 a).head?.getD false <;>
            cases hdb' : (st0 b).head?.getD false <;>
            cases hbr' : (st0 borrow).head?.getD false <;>
            simp [da, db, br, diffBit, newBr, hda', hdb', hbr']
          have h1 : 2 ^ (st0 tmp).length * bitsVal (st0 a) =
              2 ^ (st0 tmp).length * da + 2 ^ (st0 tmp).length * 2 * bitsVal (st0 a).tail := by
            dsimp only [da]; rw [hta]; ring
          have h2 : 2 ^ (st0 tmp).length * (bitsVal (st0 b) + br) =
              2 ^ (st0 tmp).length * (db + br) + 2 ^ (st0 tmp).length * 2 * bitsVal (st0 b).tail := by
            dsimp only [db]; rw [htb']; ring
          have h3 : 2 ^ (st0 tmp).length * da +
              2 ^ (st0 tmp).length * 2 * (if (if newBr then [true] else []).head?.getD false then 1 else 0) =
              2 ^ (st0 tmp).length * (if diffBit then 1 else 0) + 2 ^ (st0 tmp).length * (db + br) := by
            calc _ = 2 ^ (st0 tmp).length *
                    (da + 2 * (if (if newBr then [true] else []).head?.getD false then 1 else 0)) := by ring
              _ = 2 ^ (st0 tmp).length * ((if diffBit then 1 else 0) + db + br) := by rw [hbit]
              _ = _ := by ring
          have h4 : 2 ^ (st0 tmp).length * 2 *
              (bitsVal (st0 b).tail + (if (if newBr then [true] else []).head?.getD false then 1 else 0)) =
              2 ^ (st0 tmp).length * 2 * bitsVal (st0 b).tail +
              2 ^ (st0 tmp).length * 2 * (if (if newBr then [true] else []).head?.getD false then 1 else 0) := by
            ring
          rw [h4] at hval2
          dsimp only [br] at h2 h3
          rw [h1, h2]
          linarith
        · rw [hst1_t] at hlen2; simp only [List.length_cons] at hlen2; omega
        · intro s hs
          rw [hfr2 s hs]
          simp only [List.mem_cons, not_or] at hs
          simp [st1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
        · omega
  have hP := Exec.push flg true st
  set st0 := Function.update st flg (true :: st flg)
  obtain ⟨st1, t1, hL, hbr1, hval1, hlen1, ha1, hb1, hf1, hfr1, ht1⟩ :=
    hloop ((st0 a).length + (st0 b).length) st0 le_rfl
      (Or.inl (by simp [st0, hc_ne_f, hbr])) (by simp [st0, hflg])
  have hout1 : st1 out = [] := by
    rw [hfr1 out (by simp [ha_ne_o.symm, hb_ne_o.symm, ho_ne_t, ho_ne_c, ho_ne_f])]
    simp [st0, ho_ne_f, hout]
  simp only [st0, Function.update_of_ne ha_ne_f, Function.update_of_ne hb_ne_f,
    Function.update_of_ne ht_ne_f, Function.update_of_ne hc_ne_f, htmp, hbr,
    List.reverse_nil, List.length_nil, pow_zero, one_mul, zero_add, bitsVal,
    List.head?_nil, Option.getD_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hval1 hlen1 ht1
  have hlt_pow : bitsVal (st1 tmp).reverse < 2 ^ (st1 tmp).length := by
    simpa [List.length_reverse] using bitsVal_lt_two_pow (st1 tmp).reverse
  rcases hbr1 with hbr_nil | hbr_one
  · have hge : bitsVal (st b) ≤ bitsVal (st a) := by
      simp [hbr_nil] at hval1; omega
    have hdiff : bitsVal (st1 tmp).reverse = bitsVal (st a) - bitsVal (st b) := by
      simp [hbr_nil] at hval1; omega
    have hR := exec_revTo ho_ne_t.symm st1
    set st2 := Function.update (Function.update st1 tmp []) out ((st1 tmp).reverse ++ st1 out)
    obtain ⟨st3, t3, hT, ho3, ht3, hf3, hfr3, ht3_le⟩ :=
      exec_trim ho_ne_t ho_ne_f ht_ne_f st2 (by simp [st2, ho_ne_t.symm]) (by simp [st2, ho_ne_f.symm, ht_ne_f.symm, hf1])
    have hbr3 : st3 borrow = [] := by
      rw [hfr3 borrow ho_ne_c.symm ht_ne_c.symm hc_ne_f]; simp [st2, ho_ne_c.symm, ht_ne_c.symm, hbr_nil]
    have hnotlt : ¬ bitsVal (st a) < bitsVal (st b) := by omega
    have hst2_len : (st2 out).length = (st1 tmp).length := by simp [st2, hout1]
    refine ⟨st3, _, Exec.seq hP (Exec.seq hL (Exec.ifEmpty_true hbr_nil (Exec.seq hR hT))), ?_, ?_, ?_, ?_, ht3, hf3, ?_, ?_⟩
    · simp [hnotlt, hbr3]
    · simp only [hnotlt, ↓reduceIte, ho3, trimBits_eq_encodeNat]
      simp [st2, hout1, hdiff]
    · rw [hfr3 a ha_ne_o ha_ne_t ha_ne_f]; simp [st2, ha_ne_o, ha_ne_t, ha1]
    · rw [hfr3 b hb_ne_o hb_ne_t hb_ne_f]; simp [st2, hb_ne_o, hb_ne_t, hb1]
    · intro s hs
      simp only [List.mem_cons, not_or] at hs
      rw [hfr3 s hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2.1]
      simp only [st2, Function.update_of_ne hs.2.2.1, Function.update_of_ne hs.2.2.2.1]
      rw [hfr1 s (by simp [hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1])]
      simp [st0, hs.2.2.2.2.2.1]
    · omega
  · have hlt_ab : bitsVal (st a) < bitsVal (st b) := by
      simp [hbr_one] at hval1; omega
    have hne_br : st1 borrow ≠ [] := by rw [hbr_one]; exact List.cons_ne_nil _ _
    have hD := exec_drain tmp st1
    set st2 := Function.update st1 tmp []
    refine ⟨st2, _, Exec.seq hP (Exec.seq hL (Exec.ifEmpty_false hne_br hD)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlt_ab, st2, ht_ne_c.symm, hbr_one]
    · simp [hlt_ab, st2, ho_ne_t, hout1]
    · simp [st2, ha_ne_t, ha1]
    · simp [st2, hb_ne_t, hb1]
    · simp [st2]
    · simp [st2, ht_ne_f.symm, hf1]
    · intro s hs
      simp only [List.mem_cons, not_or] at hs
      simp only [st2, Function.update_of_ne hs.2.2.2.1]
      rw [hfr1 s (by simp [hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1])]
      simp [st0, hs.2.2.2.2.2.1]
    · omega

private def xorStepCmd {S : Type} (a b tmp : S) : PureCmd S :=
  .ifTop a
    (.seq (.pop a) (.ifTop b (.seq (.pop b) (.push tmp false)) (.seq (.pop b) (.push tmp true))))
    (.seq (.pop a) (.ifTop b (.seq (.pop b) (.push tmp true)) (.seq (.pop b) (.push tmp false))))

private def xorCmd {S : Type} (a b out tmp flg : S) : PureCmd S :=
  .seq (.push flg true)
    (.seq (.whileNonEmpty flg
      (.ifEmpty a (.ifEmpty b (.pop flg) (xorStepCmd a b tmp)) (xorStepCmd a b tmp)))
      (.seq (revToCmd tmp out) (trimCmd out tmp flg)))

private lemma exec_xor {S : Type} [DecidableEq S] (a b out tmp flg : S)
    (hnd : [a, b, out, tmp, flg].Nodup)
    (st : S → List Bool) (hout : st out = []) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (xorCmd a b out tmp flg) st st' t ∧
      st' out = encodeNat (Nat.xor (bitsVal (st a)) (bitsVal (st b))) ∧
      st' a = [] ∧ st' b = [] ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ∉ [a, b, out, tmp, flg] → st' s = st s) ∧
      t ≤ 35 * ((st a).length + (st b).length) + 35 := by
  have hab : a ≠ b := by simp_all
  have ha_ne_o : a ≠ out := by simp_all
  have ha_ne_t : a ≠ tmp := by simp_all
  have ha_ne_f : a ≠ flg := by simp_all
  have hb_ne_o : b ≠ out := by simp_all
  have hb_ne_t : b ≠ tmp := by simp_all
  have hb_ne_f : b ≠ flg := by simp_all
  have ho_ne_t : out ≠ tmp := by simp_all
  have ho_ne_f : out ≠ flg := by simp_all
  have ht_ne_f : tmp ≠ flg := by simp_all
  have hstep_xor : ∀ (st0 : S → List Bool),
      ∃ t ≤ 5, Exec (xorStepCmd a b tmp) st0
        (Function.update (Function.update (Function.update st0 a (st0 a).tail) b (st0 b).tail)
          tmp ((xor ((st0 a).head?.getD false) ((st0 b).head?.getD false)) :: st0 tmp)) t := by
    intro st0
    have pop_t : ∀ w : List Bool, w.head? = some true → w.head?.getD false = true := by
      intro w h; rw [h]; rfl
    have pop_f : ∀ w : List Bool, w.head? ≠ some true → w.head?.getD false = false := by
      intro w h; cases w with | nil => rfl | cons x xs => cases x; rfl; exact absurd rfl h
    by_cases ha : (st0 a).head? = some true
    · by_cases hb : (st0 b).head? = some true
      · have he : Exec (xorStepCmd a b tmp) st0 _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st0)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _) (Exec.push tmp false _))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = tmp
        · subst h1; simp [ha_ne_t.symm, hb_ne_t.symm, pop_t _ ha, pop_t _ hb]
        · by_cases h2 : s = b
          · subst h2; simp [h1, hab.symm]
          · by_cases h3 : s = a
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      · have he : Exec (xorStepCmd a b tmp) st0 _ _ := Exec.ifTop_true ha (Exec.seq (Exec.pop a st0)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _) (Exec.push tmp true _))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = tmp
        · subst h1; simp [ha_ne_t.symm, hb_ne_t.symm, pop_t _ ha, pop_f _ hb]
        · by_cases h2 : s = b
          · subst h2; simp [h1, hab.symm]
          · by_cases h3 : s = a
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
    · by_cases hb : (st0 b).head? = some true
      · have he : Exec (xorStepCmd a b tmp) st0 _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st0)
          (Exec.ifTop_true (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _) (Exec.push tmp true _))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = tmp
        · subst h1; simp [ha_ne_t.symm, hb_ne_t.symm, pop_f _ ha, pop_t _ hb]
        · by_cases h2 : s = b
          · subst h2; simp [h1, hab.symm]
          · by_cases h3 : s = a
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      · have he : Exec (xorStepCmd a b tmp) st0 _ _ := Exec.ifTop_false ha (Exec.seq (Exec.pop a st0)
          (Exec.ifTop_false (by simp [hab.symm, hb]) (Exec.seq (Exec.pop b _) (Exec.push tmp false _))))
        refine ⟨_, by omega, he.congr_eq ?_⟩
        funext s
        by_cases h1 : s = tmp
        · subst h1; simp [ha_ne_t.symm, hb_ne_t.symm, pop_f _ ha, pop_f _ hb]
        · by_cases h2 : s = b
          · subst h2; simp [h1, hab.symm]
          · by_cases h3 : s = a
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
  have hloop : ∀ m (st0 : S → List Bool),
      (st0 a).length + (st0 b).length ≤ m → st0 flg = [true] →
      ∃ st1 t1, Exec (.whileNonEmpty flg
        (.ifEmpty a (.ifEmpty b (.pop flg) (xorStepCmd a b tmp)) (xorStepCmd a b tmp))) st0 st1 t1 ∧
        bitsVal (st1 tmp).reverse =
          bitsVal (st0 tmp).reverse + 2 ^ (st0 tmp).length * Nat.xor (bitsVal (st0 a)) (bitsVal (st0 b)) ∧
        (st1 tmp).length ≤ (st0 tmp).length + (st0 a).length + (st0 b).length ∧
        st1 a = [] ∧ st1 b = [] ∧ st1 flg = [] ∧
        (∀ s, s ∉ [a, b, tmp, flg] → st1 s = st0 s) ∧
        t1 ≤ 9 * ((st0 a).length + (st0 b).length) + 5 := by
    intro m
    induction m with
    | zero =>
      intro st0 hm hf0
      have ha0 : st0 a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : st0 b = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      have hbody : Exec (.ifEmpty a (.ifEmpty b (.pop flg) (xorStepCmd a b tmp)) (xorStepCmd a b tmp))
          st0 (Function.update st0 flg []) (1 + (1 + 1)) := by
        apply Exec.ifEmpty_true ha0; apply Exec.ifEmpty_true hb0
        have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
      refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · simp [ht_ne_f, ha0, hb0, bitsVal]
      · simp [ht_ne_f]; omega
      · simp [ha_ne_f, ha0]
      · simp [hb_ne_f, hb0]
      · simp
      · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2]
    | succ m ih =>
      intro st0 hm hf0
      have hne_f : st0 flg ≠ [] := by rw [hf0]; exact List.cons_ne_nil _ _
      by_cases hab0 : st0 a = [] ∧ st0 b = []
      · have hbody : Exec (.ifEmpty a (.ifEmpty b (.pop flg) (xorStepCmd a b tmp)) (xorStepCmd a b tmp))
            st0 (Function.update st0 flg []) (1 + (1 + 1)) := by
          apply Exec.ifEmpty_true hab0.1; apply Exec.ifEmpty_true hab0.2
          have h := Exec.pop flg st0; rwa [hf0, List.tail_cons] at h
        refine ⟨_, _, Exec.while_step hne_f hbody (Exec.while_stop (by simp)), ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
        · simp [ht_ne_f, hab0.1, hab0.2, bitsVal]
        · simp [ht_ne_f]; omega
        · simp [ha_ne_f, hab0.1]
        · simp [hb_ne_f, hab0.2]
        · simp
        · intro s hs; simp [List.mem_cons] at hs; simp [hs.2.2.2]
      · obtain ⟨tx, htx, hstepx⟩ := hstep_xor st0
        set st1 := Function.update (Function.update (Function.update st0 a (st0 a).tail) b (st0 b).tail)
            tmp ((xor ((st0 a).head?.getD false) ((st0 b).head?.getD false)) :: st0 tmp)
        have hbody : ∃ tb ≤ 7, Exec (.ifEmpty a (.ifEmpty b (.pop flg) (xorStepCmd a b tmp))
            (xorStepCmd a b tmp)) st0 st1 tb := by
          by_cases ha0 : st0 a = []
          · have hbne : st0 b ≠ [] := fun h => hab0 ⟨ha0, h⟩
            exact ⟨_, by omega, Exec.ifEmpty_true ha0 (Exec.ifEmpty_false hbne hstepx)⟩
          · exact ⟨_, by omega, Exec.ifEmpty_false ha0 hstepx⟩
        obtain ⟨tb, htb, hbody⟩ := hbody
        have hst1_a : st1 a = (st0 a).tail := by simp [st1, ha_ne_t, hab]
        have hst1_b : st1 b = (st0 b).tail := by simp [st1, hb_ne_t]
        have hst1_t : st1 tmp = (xor ((st0 a).head?.getD false) ((st0 b).head?.getD false)) :: st0 tmp := by simp [st1]
        have hst1_f : st1 flg = [true] := by simp [st1, ht_ne_f.symm, hb_ne_f.symm, ha_ne_f.symm, hf0]
        have hlt : (st1 a).length + (st1 b).length + 1 ≤ (st0 a).length + (st0 b).length := by
          rw [hst1_a, hst1_b]
          cases ha' : st0 a <;> cases hb' : st0 b
          · exact absurd ⟨ha', hb'⟩ hab0
          · simp
          · simp
          · simp; omega
        obtain ⟨st2, t2, hrest, hval2, hlen2, ha2, hb2, hf2, hfr2, ht2⟩ := ih st1 (by omega) hst1_f
        refine ⟨st2, 1 + tb + t2, Exec.while_step hne_f hbody hrest, ?_, ?_, ha2, hb2, hf2, ?_, ?_⟩
        · rw [hval2, hst1_t, hst1_a, hst1_b]
          simp only [List.reverse_cons, bitsVal_append, bitsVal, List.length_cons, List.length_reverse, pow_succ]
          have hxor_step :
              (if xor ((st0 a).head?.getD false) ((st0 b).head?.getD false) then 1 else 0) +
                2 * Nat.xor (bitsVal (st0 a).tail) (bitsVal (st0 b).tail) =
              Nat.xor (bitsVal (st0 a)) (bitsVal (st0 b)) := by
            apply Nat.eq_of_testBit_eq
            intro k
            cases k with
            | zero =>
              have hda : (bitsVal (st0 a)).testBit 0 = (st0 a).head?.getD false := by
                rw [bitsVal_testBit]; cases st0 a <;> rfl
              have hdb : (bitsVal (st0 b)).testBit 0 = (st0 b).head?.getD false := by
                rw [bitsVal_testBit]; cases st0 b <;> rfl
              change _ = ((bitsVal (st0 a)) ^^^ (bitsVal (st0 b))).testBit 0
              rw [Nat.testBit_xor, hda, hdb]
              cases (st0 a).head?.getD false <;> cases (st0 b).head?.getD false <;> simp [Nat.testBit_zero]
            | succ k =>
              have hda : (bitsVal (st0 a)).testBit (k + 1) = (bitsVal (st0 a).tail).testBit k := by
                rw [bitsVal_testBit, bitsVal_testBit]; cases st0 a <;> simp
              have hdb : (bitsVal (st0 b)).testBit (k + 1) = (bitsVal (st0 b).tail).testBit k := by
                rw [bitsVal_testBit, bitsVal_testBit]; cases st0 b <;> simp
              change _ = ((bitsVal (st0 a)) ^^^ (bitsVal (st0 b))).testBit (k + 1)
              rw [Nat.testBit_xor, hda, hdb, ← Nat.testBit_xor, Nat.testBit_succ]
              cases xor ((st0 a).head?.getD false) ((st0 b).head?.getD false) <;>
                simp [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
          calc bitsVal (st0 tmp).reverse +
                2 ^ (st0 tmp).length *
                  ((if xor ((st0 a).head?.getD false) ((st0 b).head?.getD false) then 1 else 0) + 2 * 0) +
                2 ^ (st0 tmp).length * 2 * Nat.xor (bitsVal (st0 a).tail) (bitsVal (st0 b).tail)
              = bitsVal (st0 tmp).reverse +
                  2 ^ (st0 tmp).length *
                    ((if xor ((st0 a).head?.getD false) ((st0 b).head?.getD false) then 1 else 0) +
                      2 * Nat.xor (bitsVal (st0 a).tail) (bitsVal (st0 b).tail)) := by ring
            _ = _ := by rw [hxor_step]
        · rw [hst1_t] at hlen2; simp only [List.length_cons] at hlen2; omega
        · intro s hs; rw [hfr2 s hs]; simp only [List.mem_cons, not_or] at hs; simp [st1, hs.1, hs.2.1, hs.2.2.1]
        · omega
  have hP := Exec.push flg true st
  set st0 := Function.update st flg (true :: st flg)
  obtain ⟨st1, t1, hL, hval1, hlen1, ha1, hb1, hf1, hfr1, ht1⟩ :=
    hloop ((st0 a).length + (st0 b).length) st0 le_rfl (by simp [st0, hflg])
  have hR := exec_revTo ho_ne_t.symm st1
  set st2 := Function.update (Function.update st1 tmp []) out ((st1 tmp).reverse ++ st1 out)
  have hout1 : st1 out = [] := by
    rw [hfr1 out (by simp [ha_ne_o.symm, hb_ne_o.symm, ho_ne_t, ho_ne_f])]
    simp [st0, ho_ne_f, hout]
  have hout2_val : bitsVal (st2 out) = Nat.xor (bitsVal (st a)) (bitsVal (st b)) := by
    simp only [st2, Function.update_self, hout1, List.append_nil]
    rw [hval1]
    simp [st0, ha_ne_f, hb_ne_f, ht_ne_f, htmp, bitsVal]
  have hout2_len : (st2 out).length ≤ (st a).length + (st b).length := by
    simp only [st2, Function.update_self, hout1, List.append_nil, List.length_reverse]
    simp only [st0, Function.update_of_ne ha_ne_f, Function.update_of_ne hb_ne_f,
      Function.update_of_ne ht_ne_f, htmp, List.length_nil] at hlen1
    omega
  obtain ⟨st3, t3, hT, ho3, ht3, hf3, hfr3, ht3_le⟩ :=
    exec_trim ho_ne_t ho_ne_f ht_ne_f st2 (by simp [st2, ho_ne_t.symm]) (by simp [st2, ho_ne_f.symm, ht_ne_f.symm, hf1])
  refine ⟨st3, _, Exec.seq hP (Exec.seq hL (Exec.seq hR hT)), ?_, ?_, ?_, ht3, hf3, ?_, ?_⟩
  · rw [ho3, trimBits_eq_encodeNat, hout2_val]
  · rw [hfr3 a ha_ne_o ha_ne_t ha_ne_f]; simp [st2, ha_ne_o, ha_ne_t, ha1]
  · rw [hfr3 b hb_ne_o hb_ne_t hb_ne_f]; simp [st2, hb_ne_o, hb_ne_t, hb1]
  · intro s hs
    simp only [List.mem_cons, not_or] at hs
    rw [hfr3 s hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1]
    simp only [st2, Function.update_of_ne hs.2.2.1, Function.update_of_ne hs.2.2.2.1]
    rw [hfr1 s (by simp [hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1])]
    simp [st0, hs.2.2.2.2.1]
  · simp only [st0, Function.update_of_ne ha_ne_f, Function.update_of_ne hb_ne_f,
      Function.update_of_ne ht_ne_f, htmp, List.length_nil] at ht1 hlen1
    omega

private def sliceCmd {S : Type} (src cnt out acc tmp flg : S) : PureCmd S :=
  .seq (.whileNonEmpty cnt
    (.seq (decCmd cnt tmp flg)
      (.ifEmpty src .nop
        (.ifTop src (.seq (.pop src) (.push acc true)) (.seq (.pop src) (.push acc false))))))
    (.seq (revToCmd acc out) (trimCmd out tmp flg))

private lemma exec_slice {S : Type} [DecidableEq S] (src cnt out acc tmp flg : S)
    (hnd : [src, cnt, out, acc, tmp, flg].Nodup)
    (st : S → List Bool) (W c : ℕ)
    (hsrc : st src = encodeNat W) (hcnt : st cnt = encodeNat c)
    (hout : st out = []) (hacc : st acc = []) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (sliceCmd src cnt out acc tmp flg) st st' t ∧
      st' src = encodeNat (W / 2 ^ c) ∧
      st' out = encodeNat (W % 2 ^ c) ∧
      st' cnt = [] ∧ st' acc = [] ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ∉ [src, cnt, out, acc, tmp, flg] → st' s = st s) ∧
      t ≤ (24 * c + 30) * c + 20 * (encodeNat W).length + 20 := by
  have hs_ne_c : src ≠ cnt := by simp_all
  have hs_ne_o : src ≠ out := by simp_all
  have hs_ne_a : src ≠ acc := by simp_all
  have hs_ne_t : src ≠ tmp := by simp_all
  have hs_ne_f : src ≠ flg := by simp_all
  have hc_ne_o : cnt ≠ out := by simp_all
  have hc_ne_a : cnt ≠ acc := by simp_all
  have hc_ne_t : cnt ≠ tmp := by simp_all
  have hc_ne_f : cnt ≠ flg := by simp_all
  have ho_ne_a : out ≠ acc := by simp_all
  have ho_ne_t : out ≠ tmp := by simp_all
  have ho_ne_f : out ≠ flg := by simp_all
  have ha_ne_t : acc ≠ tmp := by simp_all
  have ha_ne_f : acc ≠ flg := by simp_all
  have ht_ne_f : tmp ≠ flg := by simp_all
  have hloop : ∀ k (st0 : S → List Bool),
      st0 cnt = encodeNat k → st0 tmp = [] → st0 flg = [] →
      ∃ st1 t1, Exec (.whileNonEmpty cnt
        (.seq (decCmd cnt tmp flg)
          (.ifEmpty src .nop
            (.ifTop src (.seq (.pop src) (.push acc true)) (.seq (.pop src) (.push acc false)))))) st0 st1 t1 ∧
        st1 src = (st0 src).drop k ∧
        st1 acc = ((st0 src).take k).reverse ++ st0 acc ∧
        st1 cnt = [] ∧ st1 tmp = [] ∧ st1 flg = [] ∧
        (∀ s, s ∉ [src, cnt, acc, tmp, flg] → st1 s = st0 s) ∧
        t1 ≤ (24 * k + 25) * k + 1 := by
    intro k
    induction k with
    | zero =>
      intro st0 hc0 ht0 hf0
      refine ⟨st0, 1, Exec.while_stop hc0, by simp, by simp, hc0, ht0, hf0, fun _ _ => rfl, by omega⟩
    | succ k ih =>
      intro st0 hc0 ht0 hf0
      have hne_c : st0 cnt ≠ [] := by rw [hc0]; exact fun h => absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      obtain ⟨st1, t1, hdec, hc1, ht1, hf1, hfr1, hle1⟩ := exec_dec hc_ne_t hc_ne_f ht_ne_f st0 k hc0 ht0 hf0
      have hs1 : st1 src = st0 src := hfr1 src hs_ne_c hs_ne_t hs_ne_f
      have ha1 : st1 acc = st0 acc := hfr1 acc hc_ne_a.symm ha_ne_t ha_ne_f
      have hpop1 : ∃ st2 t2, Exec (.ifEmpty src .nop
          (.ifTop src (.seq (.pop src) (.push acc true)) (.seq (.pop src) (.push acc false)))) st1 st2 t2 ∧
          st2 src = (st0 src).tail ∧
          st2 acc = ((st0 src).take 1).reverse ++ st0 acc ∧
          st2 cnt = encodeNat k ∧ st2 tmp = [] ∧ st2 flg = [] ∧
          (∀ s, s ≠ src → s ≠ acc → st2 s = st1 s) ∧ t2 ≤ 4 := by
        cases hsw : st0 src with
        | nil =>
          refine ⟨st1, 1, Exec.ifEmpty_true (by rw [hs1, hsw]) (Exec.nop st1),
            by simp [hs1, hsw], by simp [ha1], hc1, ht1, hf1, fun _ _ _ => rfl, by omega⟩
        | cons b bs =>
          have hne_s : st1 src ≠ [] := by rw [hs1, hsw]; exact List.cons_ne_nil _ _
          let st2 := Function.update (Function.update st1 src bs) acc (b :: st0 acc)
          have hbe : Exec (.ifEmpty src .nop
              (.ifTop src (.seq (.pop src) (.push acc true)) (.seq (.pop src) (.push acc false)))) st1 st2 (1 + (1 + (1 + 1))) := by
            apply Exec.ifEmpty_false hne_s
            cases b
            · apply Exec.ifTop_false (by simp [hs1, hsw])
              have hp1 : Exec (.pop src) st1 (Function.update st1 src bs) 1 := by
                have h := Exec.pop src st1; rwa [hs1, hsw, List.tail_cons] at h
              have hp2 : Exec (.push acc false) (Function.update st1 src bs) st2 1 := by
                have h := Exec.push acc false (Function.update st1 src bs)
                rwa [Function.update_of_ne hs_ne_a.symm, ha1] at h
              exact Exec.seq hp1 hp2
            · apply Exec.ifTop_true (by simp [hs1, hsw])
              have hp1 : Exec (.pop src) st1 (Function.update st1 src bs) 1 := by
                have h := Exec.pop src st1; rwa [hs1, hsw, List.tail_cons] at h
              have hp2 : Exec (.push acc true) (Function.update st1 src bs) st2 1 := by
                have h := Exec.push acc true (Function.update st1 src bs)
                rwa [Function.update_of_ne hs_ne_a.symm, ha1] at h
              exact Exec.seq hp1 hp2
          refine ⟨st2, _, hbe, by simp [st2, hs_ne_a], by simp [st2],
            by simp [st2, hc_ne_a, hs_ne_c.symm, hc1],
            by simp [st2, ha_ne_t.symm, hs_ne_t.symm, ht1],
            by simp [st2, ha_ne_f.symm, hs_ne_f.symm, hf1],
            fun s h1 h2 => by simp [st2, h1, h2], by omega⟩
      obtain ⟨st2, t2, hpop_e, hs2, ha2, hc2, ht2, hf2, hfr2, hle2⟩ := hpop1
      obtain ⟨st3, t3, hrest, hs3, ha3, hc3, ht3, hf3, hfr3, hle3⟩ := ih st2 hc2 ht2 hf2
      have hlen_k : (encodeNat (k + 1)).length ≤ k + 1 := encodeNat_length_le_self (k + 1)
      refine ⟨st3, 1 + (t1 + t2) + t3, Exec.while_step hne_c (Exec.seq hdec hpop_e) hrest, ?_, ?_, hc3, ht3, hf3, ?_, ?_⟩
      · rw [hs3, hs2]
        cases st0 src <;> simp
      · rw [ha3, hs2, ha2]
        cases st0 src with
        | nil => simp
        | cons b bs => simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
      · intro s hs
        simp only [List.mem_cons, not_or] at hs
        rw [hfr3 s (by simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1])]
        rw [hfr2 s hs.1 hs.2.2.1]
        exact hfr1 s hs.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      · nlinarith
  obtain ⟨st1, t1, hL, hs1, ha1, hc1, ht1, hf1, hfr1, hle1⟩ := hloop c st hcnt htmp hflg
  have hR := exec_revTo ho_ne_a.symm st1
  set st2 := Function.update (Function.update st1 acc []) out ((st1 acc).reverse ++ st1 out)
  have ho1 : st1 out = [] := by
    rw [hfr1 out (by simp [hs_ne_o.symm, hc_ne_o.symm, ho_ne_a, ho_ne_t, ho_ne_f])]; exact hout
  have ho2 : st2 out = (encodeNat W).take c := by
    simp [st2, ha1, hsrc, hacc, ho1]
  obtain ⟨st3, t3, hT, ho3, ht3, hf3, hfr3, hle3⟩ :=
    exec_trim ho_ne_t ho_ne_f ht_ne_f st2 (by simp [st2, ho_ne_t.symm, ha_ne_t.symm, ht1])
      (by simp [st2, ho_ne_f.symm, ha_ne_f.symm, hf1])
  have htake_le : ((encodeNat W).take c).length ≤ (encodeNat W).length := by
    simp only [List.length_take]; exact Nat.min_le_right _ _
  refine ⟨st3, _, Exec.seq hL (Exec.seq hR hT), ?_, ?_, ?_, ?_, ht3, hf3, ?_, ?_⟩
  · rw [hfr3 src hs_ne_o hs_ne_t hs_ne_f]; simp [st2, hs_ne_o, hs_ne_a, hs1, hsrc, encodeNat_drop]
  · rw [ho3, ho2, trimBits_take_encodeNat]
  · rw [hfr3 cnt hc_ne_o hc_ne_t hc_ne_f]; simp [st2, hc_ne_o, hc_ne_a, hc1]
  · rw [hfr3 acc ho_ne_a.symm ha_ne_t ha_ne_f]; simp [st2, ho_ne_a.symm]
  · intro s hs
    simp only [List.mem_cons, not_or] at hs
    rw [hfr3 s hs.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1]
    simp only [st2, Function.update_of_ne hs.2.2.1, Function.update_of_ne hs.2.2.2.1]
    exact hfr1 s (by simp [hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1])
  · rw [ha1, hsrc, hacc, List.append_nil, List.length_reverse] at hR ⊢
    rw [ho2] at hle3
    nlinarith

private def lenCmd {S : Type} (src out tmp flg : S) : PureCmd S :=
  .whileNonEmpty src (.seq (.pop src) (.seq (incCmd out tmp flg) (trimCmd out tmp flg)))

private lemma exec_len {S : Type} [DecidableEq S] (src out tmp flg : S)
    (hnd : [src, out, tmp, flg].Nodup)
    (st : S → List Bool) (hout : st out = []) (htmp : st tmp = []) (hflg : st flg = []) :
    ∃ st' t, Exec (lenCmd src out tmp flg) st st' t ∧
      st' src = [] ∧ st' out = encodeNat (st src).length ∧ st' tmp = [] ∧ st' flg = [] ∧
      (∀ s, s ∉ [src, out, tmp, flg] → st' s = st s) ∧
      t ≤ (24 * (st src).length + 40) * (st src).length + 1 := by
  have hs_ne_o : src ≠ out := by simp_all
  have hs_ne_t : src ≠ tmp := by simp_all
  have hs_ne_f : src ≠ flg := by simp_all
  have ho_ne_t : out ≠ tmp := by simp_all
  have ho_ne_f : out ≠ flg := by simp_all
  have ht_ne_f : tmp ≠ flg := by simp_all
  have hloop : ∀ (w : List Bool) (n : ℕ) (st0 : S → List Bool),
      st0 src = w → st0 out = encodeNat n → st0 tmp = [] → st0 flg = [] →
      ∃ st1 t1, Exec (lenCmd src out tmp flg) st0 st1 t1 ∧
        st1 src = [] ∧ st1 out = encodeNat (n + w.length) ∧ st1 tmp = [] ∧ st1 flg = [] ∧
        (∀ s, s ∉ [src, out, tmp, flg] → st1 s = st0 s) ∧
        t1 ≤ (24 * (n + w.length) + 40) * w.length + 1 := by
    intro w
    induction w with
    | nil =>
      intro n st0 hs0 ho0 ht0 hf0
      refine ⟨st0, 1, Exec.while_stop hs0, hs0, by simpa using ho0, ht0, hf0, fun _ _ => rfl, by omega⟩
    | cons b bs ih =>
      intro n st0 hs0 ho0 ht0 hf0
      have hne_s : st0 src ≠ [] := by rw [hs0]; exact List.cons_ne_nil _ _
      have hpop : Exec (.pop src) st0 (Function.update st0 src bs) 1 := by
        have h := Exec.pop src st0; rwa [hs0, List.tail_cons] at h
      obtain ⟨st1, t1, hinc, ho1, ht1, hf1, hfr1, hle1⟩ :=
        exec_inc ho_ne_t ho_ne_f ht_ne_f (Function.update st0 src bs) n
          (by simp [hs_ne_o.symm, ho0]) (by simp [hs_ne_t.symm, ht0]) (by simp [hs_ne_f.symm, hf0])
      have hs1 : st1 src = bs := by rw [hfr1 src hs_ne_o hs_ne_t hs_ne_f]; simp
      obtain ⟨st2, t2, hrest, hs2, ho2, ht2, hf2, hfr2, hle2⟩ := ih (n + 1) st1 hs1 ho1 ht1 hf1
      have hlen_n : (encodeNat n).length ≤ n := encodeNat_length_le_self n
      refine ⟨st2, 1 + (1 + t1) + t2, Exec.while_step hne_s (Exec.seq hpop hinc) hrest,
        hs2, ?_, ht2, hf2, ?_, ?_⟩
      · rw [ho2]; congr 1; simp; omega
      · intro s hs
        simp only [List.mem_cons, not_or] at hs
        rw [hfr2 s (by simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1])]
        rw [hfr1 s hs.2.1 hs.2.2.1 hs.2.2.2.1]
        simp [hs.1]
      · simp only [List.length_cons]
        have h1 : n + 1 + bs.length = n + (bs.length + 1) := by omega
        rw [h1] at hle2
        nlinarith
  simpa using hloop (st src) 0 st rfl hout htmp hflg

/- ### Part 3C: AMStack and High-Level Arithmetic (`mulW`, `sqrtW`, `unpairW`, `pairW`, `hornerW`) -/

private inductive AMStack where
  | k₀ | k₁ | arg | done
  | x_reg | R_cur | Y_cur | a_orig | a_cur
  | m_reg | s_reg | t_reg | j_rem | i_rem | cnt_ok | all_ok
  | w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7 | w8 | w9 | w10 | w11
  deriving DecidableEq

private def AMStack.allList : List AMStack :=
  [.k₀, .k₁, .arg, .done, .x_reg, .R_cur, .Y_cur, .a_orig, .a_cur, .m_reg, .s_reg, .t_reg,
   .j_rem, .i_rem, .cnt_ok, .all_ok, .w0, .w1, .w2, .w3, .w4, .w5, .w6, .w7, .w8, .w9, .w10, .w11]

private instance : Fintype AMStack where
  elems := ⟨Multiset.ofList AMStack.allList, by decide⟩
  complete x := by cases x <;> decide

private def AMStack.isW07 : AMStack → Bool
  | .w0 | .w1 | .w2 | .w3 | .w4 | .w5 | .w6 | .w7 => true
  | _ => false

private def AMStack.isW011 : AMStack → Bool
  | .w0 | .w1 | .w2 | .w3 | .w4 | .w5 | .w6 | .w7 | .w8 | .w9 | .w10 | .w11 => true
  | _ => false

private lemma AMStack.ne_of_isW07_false {s t : AMStack}
    (hs : s.isW07 = false) (ht : t.isW07 = true) : s ≠ t :=
  fun h => by subst h; simp [hs] at ht

private lemma AMStack.ne_of_isW011_false {s t : AMStack}
    (hs : s.isW011 = false) (ht : t.isW011 = true) : s ≠ t :=
  fun h => by subst h; simp [hs] at ht

private lemma AMStack.not_mem_of_isW07_false {s : AMStack} (hs : s.isW07 = false)
    {l : List AMStack} (hl : ∀ t ∈ l, t.isW07 = true) : s ∉ l :=
  fun hm => by have := hl s hm; simp [hs] at this

private lemma AMStack.not_mem_of_isW011_false {s : AMStack} (hs : s.isW011 = false)
    {l : List AMStack} (hl : ∀ t ∈ l, t.isW011 = true) : s ∉ l :=
  fun hm => by have := hl s hm; simp [hs] at this

private lemma AMStack.isW07_false_of_isW011_false {s : AMStack} (hs : s.isW011 = false) :
    s.isW07 = false := by cases s <;> simp_all [isW07, isW011]

private def mulW : PureCmd AMStack :=
  .seq
    (.whileNonEmpty .w0
      (.seq
        (.ifTop .w0
          (.seq (copyToCmd .w1 .w3 .w4)
            (.seq (addCmd .w2 .w3 .w5 .w4 .w6 .w7)
              (moveToCmd .w5 .w2 .w4)))
          .nop)
        (.seq (.pop .w0) (.push .w1 false))))
    (.seq (drainCmd .w1) (trimCmd .w2 .w4 .w7))

private lemma exec_mulW (st : AMStack → List Bool)
    (hw2 : st .w2 = []) (hw3 : st .w3 = []) (hw4 : st .w4 = [])
    (hw5 : st .w5 = []) (hw6 : st .w6 = []) (hw7 : st .w7 = []) :
    ∃ st' t, Exec mulW st st' t ∧
      st' .w2 = encodeNat (bitsVal (st .w0) * bitsVal (st .w1)) ∧
      st' .w0 = [] ∧ st' .w1 = [] ∧ st' .w3 = [] ∧ st' .w4 = [] ∧
      st' .w5 = [] ∧ st' .w6 = [] ∧ st' .w7 = [] ∧
      (∀ s, s.isW07 = false → st' s = st s) ∧
      t ≤ 150 * ((st .w0).length + (st .w1).length + 1) ^ 2 + 150 := by
  have hloop : ∀ (wa : List Bool) (st0 : AMStack → List Bool),
      st0 .w0 = wa →
      st0 .w3 = [] → st0 .w4 = [] → st0 .w5 = [] → st0 .w6 = [] → st0 .w7 = [] →
      (st0 .w2).length ≤ (st0 .w1).length →
      ∃ st1 t1, Exec (.whileNonEmpty .w0
        (.seq
          (.ifTop .w0
            (.seq (copyToCmd .w1 .w3 .w4)
              (.seq (addCmd .w2 .w3 .w5 .w4 .w6 .w7)
                (moveToCmd .w5 .w2 .w4)))
            .nop)
          (.seq (.pop .w0) (.push .w1 false)))) st0 st1 t1 ∧
        bitsVal (st1 .w2) = bitsVal (st0 .w2) + bitsVal wa * bitsVal (st0 .w1) ∧
        (st1 .w2).length ≤ (st0 .w1).length + wa.length ∧
        (st1 .w1).length = (st0 .w1).length + wa.length ∧
        st1 .w0 = [] ∧ st1 .w3 = [] ∧ st1 .w4 = [] ∧ st1 .w5 = [] ∧ st1 .w6 = [] ∧ st1 .w7 = [] ∧
        (∀ s, s.isW07 = false → st1 s = st0 s) ∧
        t1 ≤ (130 * ((st0 .w1).length + wa.length) + 120) * wa.length + 1 := by
    intro wa
    induction wa with
    | nil =>
      intro st0 hw0 h3 h4 h5 h6 h7 hlen2
      refine ⟨st0, 1, Exec.while_stop hw0, by simp [bitsVal], by omega, by simp,
        hw0, h3, h4, h5, h6, h7, fun _ _ => rfl, by omega⟩
    | cons b bs ih =>
      intro st0 hw0 h3 h4 h5 h6 h7 hlen2
      have hne0 : st0 .w0 ≠ [] := by rw [hw0]; exact List.cons_ne_nil _ _
      have hif : ∃ st1 t1, Exec (.ifTop .w0
          (.seq (copyToCmd .w1 .w3 .w4)
            (.seq (addCmd .w2 .w3 .w5 .w4 .w6 .w7)
              (moveToCmd .w5 .w2 .w4)))
          .nop) st0 st1 t1 ∧
          bitsVal (st1 .w2) = bitsVal (st0 .w2) + (if b then bitsVal (st0 .w1) else 0) ∧
          (st1 .w2).length ≤ (st0 .w1).length + 1 ∧
          st1 .w0 = b :: bs ∧ st1 .w1 = st0 .w1 ∧
          st1 .w3 = [] ∧ st1 .w4 = [] ∧ st1 .w5 = [] ∧ st1 .w6 = [] ∧ st1 .w7 = [] ∧
          (∀ s, s.isW07 = false → st1 s = st0 s) ∧
          t1 ≤ 120 * ((st0 .w1).length + (b :: bs).length) + 100 := by
        cases b
        · refine ⟨st0, 1, Exec.ifTop_false (by simp [hw0]) (Exec.nop st0),
            by simp, by omega,
            hw0, rfl, h3, h4, h5, h6, h7, fun _ _ => rfl, by omega⟩
        · obtain ⟨s1, t1, hcp, hs1_1, hs1_3, hs1_4, hfr1, ht1⟩ :=
            exec_copyTo .w1 .w3 .w4 (by decide) (by decide) (by decide) st0 h3 h4
          have hs1_2 : s1 .w2 = st0 .w2 := hfr1 .w2 (by decide) (by decide)
          have hs1_5 : s1 .w5 = [] := by rw [hfr1 .w5 (by decide) (by decide)]; exact h5
          have hs1_6 : s1 .w6 = [] := by rw [hfr1 .w6 (by decide) (by decide)]; exact h6
          have hs1_7 : s1 .w7 = [] := by rw [hfr1 .w7 (by decide) (by decide)]; exact h7
          obtain ⟨s2, t2, hadd, hs2_5, hs2_2, hs2_3, hs2_4, hs2_6, hs2_7, hfr2, ht2⟩ :=
            exec_add .w2 .w3 .w5 .w4 .w6 .w7 (by decide) s1 hs1_5 hs1_4 hs1_6 hs1_7
          obtain ⟨s3, t3, hmv, hs3_5, hs3_2, hs3_4, hfr3, ht3⟩ :=
            exec_moveTo .w5 .w2 .w4 (by decide) (by decide) (by decide) s2 hs2_2 hs2_4
          have hval_s2 : bitsVal (s2 .w5) = bitsVal (st0 .w2) + bitsVal (st0 .w1) := by
            rw [hs2_5, bitsVal_encodeNat, hs1_2, hs1_3]
          have hlen_s2 : (s2 .w5).length ≤ (st0 .w1).length + 1 := by
            rw [hs2_5, hs1_2, hs1_3]
            apply encodeNat_length_le_of_lt_pow
            have h2lt : bitsVal (st0 .w2) < 2 ^ (st0 .w1).length :=
              lt_of_lt_of_le (bitsVal_lt_two_pow (st0 .w2)) (Nat.pow_le_pow_right (by omega) hlen2)
            have h1lt : bitsVal (st0 .w1) < 2 ^ (st0 .w1).length := bitsVal_lt_two_pow (st0 .w1)
            rw [pow_succ]; omega
          refine ⟨s3, _,
            Exec.ifTop_true (by simp [hw0]) (Exec.seq hcp (Exec.seq hadd hmv)), ?_, ?_, ?_, ?_, ?_, hs3_4, hs3_5, ?_, ?_, ?_, ?_⟩
          · rw [hs3_2, hval_s2]; simp
          · rw [hs3_2]; exact hlen_s2
          · rw [hfr3 .w0 (by decide) (by decide) (by decide), hfr2 .w0 (by decide),
              hfr1 .w0 (by decide) (by decide), hw0]
          · rw [hfr3 .w1 (by decide) (by decide) (by decide), hfr2 .w1 (by decide), hs1_1]
          · rw [hfr3 .w3 (by decide) (by decide) (by decide), hs2_3]
          · rw [hfr3 .w6 (by decide) (by decide) (by decide), hs2_6]
          · rw [hfr3 .w7 (by decide) (by decide) (by decide), hs2_7]
          · intro s hs
            rw [hfr3 s (AMStack.ne_of_isW07_false hs rfl) (AMStack.ne_of_isW07_false hs rfl) (AMStack.ne_of_isW07_false hs rfl),
              hfr2 s (AMStack.not_mem_of_isW07_false hs (by decide)),
              hfr1 s (AMStack.ne_of_isW07_false hs rfl) (AMStack.ne_of_isW07_false hs rfl)]
          · rw [hs1_2, hs1_3] at ht2
            simp only [List.length_cons] at hlen2 ⊢
            omega
      obtain ⟨s1, t1, hif_e, hval1, hlen1, hs1_0, hs1_1, hs1_3, hs1_4, hs1_5, hs1_6, hs1_7, hfr1, ht1⟩ := hif
      have hpop : Exec (.pop .w0) s1 (Function.update s1 .w0 bs) 1 := by
        have h := Exec.pop .w0 s1; rwa [hs1_0, List.tail_cons] at h
      set s2 := Function.update (Function.update s1 .w0 bs) .w1 (false :: st0 .w1)
      have hpush : Exec (.push .w1 false) (Function.update s1 .w0 bs) s2 1 := by
        have h := Exec.push .w1 false (Function.update s1 .w0 bs)
        rwa [Function.update_of_ne (by decide : AMStack.w1 ≠ .w0), hs1_1] at h
      have hs2_1_len : (s2 .w1).length = (st0 .w1).length + 1 := by simp [s2]
      have hs2_2_len : (s2 .w2).length ≤ (s2 .w1).length := by
        have : s2 .w2 = s1 .w2 := by simp [s2]
        rw [this, hs2_1_len]; exact hlen1
      obtain ⟨s3, t3, hrest, hval3, hlen3, hlen1_3, hs3_0, hs3_3, hs3_4, hs3_5, hs3_6, hs3_7, hfr3, ht3⟩ :=
        ih s2 (by simp [s2]) (by simp [s2, hs1_3]) (by simp [s2, hs1_4]) (by simp [s2, hs1_5])
          (by simp [s2, hs1_6]) (by simp [s2, hs1_7]) hs2_2_len
      refine ⟨s3, _, Exec.while_step hne0 (Exec.seq hif_e (Exec.seq hpop hpush)) hrest,
        ?_, ?_, ?_, hs3_0, hs3_3, hs3_4, hs3_5, hs3_6, hs3_7, ?_, ?_⟩
      · rw [hval3]
        have hs2_2 : s2 .w2 = s1 .w2 := by simp [s2]
        have hs2_1 : bitsVal (s2 .w1) = 2 * bitsVal (st0 .w1) := by simp [s2, bitsVal]
        rw [hs2_2, hs2_1, hval1]
        simp only [bitsVal]
        cases b <;> simp <;> ring
      · rw [hs2_1_len] at hlen3; simp only [List.length_cons]; omega
      · rw [hlen1_3, hs2_1_len]; simp only [List.length_cons]; omega
      · intro s hs
        rw [hfr3 s hs]
        simp only [s2, Function.update_of_ne (AMStack.ne_of_isW07_false (t := .w1) hs rfl),
          Function.update_of_ne (AMStack.ne_of_isW07_false (t := .w0) hs rfl)]
        exact hfr1 s hs
      · rw [hs2_1_len] at ht3
        simp only [List.length_cons] at ht1 ⊢
        have h1 : (st0 .w1).length + 1 + bs.length = (st0 .w1).length + (bs.length + 1) := by omega
        rw [h1] at ht3
        nlinarith
  obtain ⟨s1, t1, hL, hval1, hlen1, hlen1_1, hs1_0, hs1_3, hs1_4, hs1_5, hs1_6, hs1_7, hfr1, ht1⟩ :=
    hloop (st .w0) st rfl hw3 hw4 hw5 hw6 hw7 (by rw [hw2]; simp)
  have hD := exec_drain .w1 s1
  set s2 := Function.update s1 .w1 []
  obtain ⟨s3, t3, hT, hs3_2, hs3_4, hs3_7, hfr3, ht3⟩ :=
    exec_trim (dst := .w2) (tmp := .w4) (flg := .w7) (by decide) (by decide) (by decide) s2
      (by simp [s2, hs1_4]) (by simp [s2, hs1_7])
  refine ⟨s3, _, Exec.seq hL (Exec.seq hD hT), ?_, ?_, ?_, ?_, hs3_4, ?_, ?_, hs3_7, ?_, ?_⟩
  · rw [hs3_2, trimBits_eq_encodeNat]
    simp [s2, hval1, hw2, bitsVal]
  · rw [hfr3 .w0 (by decide) (by decide) (by decide)]; simp [s2, hs1_0]
  · rw [hfr3 .w1 (by decide) (by decide) (by decide)]; simp [s2]
  · rw [hfr3 .w3 (by decide) (by decide) (by decide)]; simp [s2, hs1_3]
  · rw [hfr3 .w5 (by decide) (by decide) (by decide)]; simp [s2, hs1_5]
  · rw [hfr3 .w6 (by decide) (by decide) (by decide)]; simp [s2, hs1_6]
  · intro s hs
    rw [hfr3 s (AMStack.ne_of_isW07_false hs rfl) (AMStack.ne_of_isW07_false hs rfl) (AMStack.ne_of_isW07_false hs rfl)]
    simp [s2, AMStack.ne_of_isW07_false (t := .w1) hs rfl, hfr1 s hs]
  · have hs2_2_len : (s2 .w2).length ≤ (st .w1).length + (st .w0).length + 1 := by
      simp [s2]; omega
    nlinarith

private def sqrtStepW : PureCmd AMStack :=
  .seq (copyToCmd .w11 .w0 .w4)
    (.seq (copyToCmd .w9 .w1 .w4)
      (.seq (addCmd .w0 .w1 .w8 .w4 .w6 .w7)
        (.seq (copyToCmd .w8 .w0 .w4)
          (.seq (copyToCmd .w8 .w1 .w4)
            (.seq mulW
              (.seq (copyToCmd .w10 .w0 .w4)
                (.seq (moveToCmd .w2 .w1 .w4)
                  (.seq (subLtCmd .w0 .w1 .w2 .w4 .w6 .w7)
                    (.seq (drainCmd .w2)
                      (.seq (.ifEmpty .w6
                        (.seq (drainCmd .w11) (moveToCmd .w8 .w11 .w4))
                        (.seq (.pop .w6) (drainCmd .w8)))
                        (.pop .w9)))))))))))

private def sqrtW : PureCmd AMStack :=
  .seq (.push .w9 true)
    (.seq (copyToCmd .w10 .w0 .w4)
      (.seq (.whileNonEmpty .w0 (.seq (.pop .w0) (.push .w9 false)))
        (.whileNonEmpty .w9 sqrtStepW)))

private lemma bitsVal_replicate_false_cons_true (k : ℕ) :
    bitsVal (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, bitsVal, Bool.false_eq_true, ↓reduceIte,
      zero_add, ih, pow_succ]
    ring

private lemma exec_sqrtW (st : AMStack → List Bool) (n : ℕ)
    (hw10 : st .w10 = encodeNat n)
    (hclean : ∀ s, s.isW011 = true → s ≠ .w10 → st s = []) :
    ∃ st' t, Exec sqrtW st st' t ∧
      st' .w11 = encodeNat (Nat.sqrt n) ∧
      st' .w10 = encodeNat n ∧
      (∀ s, s.isW011 = true → s ≠ .w10 → s ≠ .w11 → st' s = []) ∧
      (∀ s, s.isW011 = false → st' s = st s) ∧
      t ≤ 2000 * ((encodeNat n).length + 3) ^ 3 := by
  have hL : n < 2 ^ (encodeNat n).length := encodeNat_length_lt_pow n
  set L := (encodeNat n).length
  have hrep_loop : ∀ (w acc : List Bool) (st0 : AMStack → List Bool),
      st0 .w0 = w → st0 .w9 = acc →
      Exec (.whileNonEmpty .w0 (.seq (.pop .w0) (.push .w9 false))) st0
        (Function.update (Function.update st0 .w0 []) .w9 (List.replicate w.length false ++ acc))
        (3 * w.length + 1) := by
    intro w
    induction w with
    | nil =>
      intro acc st0 h0 h9
      have heq : Function.update (Function.update st0 .w0 []) .w9 (List.replicate 0 false ++ acc) = st0 := by
        funext s
        by_cases h1 : s = .w9
        · subst h1; simp [h9]
        · by_cases h2 : s = .w0
          · subst h2; simp [h1, h0]
          · simp [h1, h2]
      simp only [List.length_nil]
      rw [heq]
      exact Exec.while_stop h0
    | cons b bs ih =>
      intro acc st0 h0 h9
      have hne0 : st0 .w0 ≠ [] := by rw [h0]; exact List.cons_ne_nil _ _
      have hpop : Exec (.pop .w0) st0 (Function.update st0 .w0 bs) 1 := by
        have h := Exec.pop .w0 st0; rwa [h0, List.tail_cons] at h
      set st1 := Function.update (Function.update st0 .w0 bs) .w9 (false :: acc)
      have hpush : Exec (.push .w9 false) (Function.update st0 .w0 bs) st1 1 := by
        have h := Exec.push .w9 false (Function.update st0 .w0 bs)
        rwa [Function.update_of_ne (by decide : AMStack.w9 ≠ .w0), h9] at h
      have hrest := ih (false :: acc) st1 (by simp [st1]) (by simp [st1])
      have hupd : Function.update (Function.update st1 .w0 []) .w9 (List.replicate bs.length false ++ false :: acc) =
          Function.update (Function.update st0 .w0 []) .w9 (List.replicate (b :: bs).length false ++ acc) := by
        funext s
        by_cases h1 : s = .w9
        · subst h1
          simp only [Function.update_self, List.length_cons]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases h2 : s = .w0
          · subst h2; simp [st1, h1]
          · simp [st1, h1, h2]
      rw [hupd] at hrest
      have hstep := Exec.while_step hne0 (Exec.seq hpop hpush) hrest
      have ht : 1 + (1 + 1) + (3 * bs.length + 1) = 3 * (b :: bs).length + 1 := by simp; omega
      rwa [ht] at hstep
  have hstep_spec : ∀ (k r : ℕ) (st0 : AMStack → List Bool),
      k ≤ L → r * r ≤ n →
      st0 .w10 = encodeNat n → st0 .w11 = encodeNat r →
      st0 .w9 = List.replicate k false ++ [true] →
      (∀ s, s.isW011 = true → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → st0 s = []) →
      let r' := if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then r + 2 ^ k else r
      ∃ st1 t1, Exec sqrtStepW st0 st1 t1 ∧
        st1 .w10 = encodeNat n ∧ st1 .w11 = encodeNat r' ∧
        st1 .w9 = (List.replicate k false ++ [true]).tail ∧
        (∀ s, s.isW011 = true → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → st1 s = []) ∧
        (∀ s, s.isW011 = false → st1 s = st0 s) ∧
        t1 ≤ 1500 * (L + 3) ^ 2 := by
    intro k r st0 hk hr h10 h11 h9 hcl
    have hcl0 : st0 .w0 = [] := hcl .w0 rfl (by decide) (by decide) (by decide)
    have hcl1 : st0 .w1 = [] := hcl .w1 rfl (by decide) (by decide) (by decide)
    have hcl2 : st0 .w2 = [] := hcl .w2 rfl (by decide) (by decide) (by decide)
    have hcl3 : st0 .w3 = [] := hcl .w3 rfl (by decide) (by decide) (by decide)
    have hcl4 : st0 .w4 = [] := hcl .w4 rfl (by decide) (by decide) (by decide)
    have hcl5 : st0 .w5 = [] := hcl .w5 rfl (by decide) (by decide) (by decide)
    have hcl6 : st0 .w6 = [] := hcl .w6 rfl (by decide) (by decide) (by decide)
    have hcl7 : st0 .w7 = [] := hcl .w7 rfl (by decide) (by decide) (by decide)
    have hcl8 : st0 .w8 = [] := hcl .w8 rfl (by decide) (by decide) (by decide)
    have hr_lt : r < 2 ^ L := by
      by_contra hge
      push Not at hge
      have : 2 ^ L * 2 ^ L ≤ r * r := Nat.mul_le_mul hge hge
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      nlinarith
    have hr_len : (encodeNat r).length ≤ L := encodeNat_length_le_of_lt_pow hr_lt
    obtain ⟨s1, t1, e1, s1_11, s1_0, s1_4, f1, ht1⟩ :=
      exec_copyTo .w11 .w0 .w4 (by decide) (by decide) (by decide) st0 hcl0 hcl4
    obtain ⟨s2, t2, e2, s2_9, s2_1, s2_4, f2, ht2⟩ :=
      exec_copyTo .w9 .w1 .w4 (by decide) (by decide) (by decide) s1 (by rw [f1 .w1 (by decide) (by decide)]; exact hcl1) s1_4
    have s2_0 : s2 .w0 = encodeNat r := by rw [f2 .w0 (by decide) (by decide), s1_0, h11]
    have s2_8 : s2 .w8 = [] := by rw [f2 .w8 (by decide) (by decide), f1 .w8 (by decide) (by decide)]; exact hcl8
    have s2_6 : s2 .w6 = [] := by rw [f2 .w6 (by decide) (by decide), f1 .w6 (by decide) (by decide)]; exact hcl6
    have s2_7 : s2 .w7 = [] := by rw [f2 .w7 (by decide) (by decide), f1 .w7 (by decide) (by decide)]; exact hcl7
    obtain ⟨s3, t3, e3, s3_8, s3_0, s3_1, s3_4, s3_6, s3_7, f3, ht3⟩ :=
      exec_add .w0 .w1 .w8 .w4 .w6 .w7 (by decide) s2 s2_8 s2_4 s2_6 s2_7
    set cand := r + 2 ^ k
    have s3_8_eq : s3 .w8 = encodeNat cand := by
      rw [s3_8, s2_0, s2_1, f1 .w9 (by decide) (by decide), h9, bitsVal_encodeNat,
        bitsVal_replicate_false_cons_true]
    have hcand_len : (encodeNat cand).length ≤ L + 2 := by
      apply encodeNat_length_le_of_lt_pow
      have hpowk : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hk
      rw [pow_succ, pow_succ]; omega
    obtain ⟨s4, t4, e4, s4_8, s4_0, s4_4, f4, ht4⟩ :=
      exec_copyTo .w8 .w0 .w4 (by decide) (by decide) (by decide) s3 s3_0 s3_4
    obtain ⟨s5, t5, e5, s5_8, s5_1, s5_4, f5, ht5⟩ :=
      exec_copyTo .w8 .w1 .w4 (by decide) (by decide) (by decide) s4 (by rw [f4 .w1 (by decide) (by decide)]; exact s3_1) s4_4
    have s5_2 : s5 .w2 = [] := by
      rw [f5 .w2 (by decide) (by decide), f4 .w2 (by decide) (by decide), f3 .w2 (by decide),
        f2 .w2 (by decide) (by decide), f1 .w2 (by decide) (by decide)]; exact hcl2
    have s5_3 : s5 .w3 = [] := by
      rw [f5 .w3 (by decide) (by decide), f4 .w3 (by decide) (by decide), f3 .w3 (by decide),
        f2 .w3 (by decide) (by decide), f1 .w3 (by decide) (by decide)]; exact hcl3
    have s5_5 : s5 .w5 = [] := by
      rw [f5 .w5 (by decide) (by decide), f4 .w5 (by decide) (by decide), f3 .w5 (by decide),
        f2 .w5 (by decide) (by decide), f1 .w5 (by decide) (by decide)]; exact hcl5
    have s5_6 : s5 .w6 = [] := by
      rw [f5 .w6 (by decide) (by decide), f4 .w6 (by decide) (by decide)]; exact s3_6
    have s5_7 : s5 .w7 = [] := by
      rw [f5 .w7 (by decide) (by decide), f4 .w7 (by decide) (by decide)]; exact s3_7
    obtain ⟨s6, t6, e6, s6_2, s6_0, s6_1, s6_3, s6_4, s6_5, s6_6, s6_7, f6, ht6⟩ :=
      exec_mulW s5 s5_2 s5_3 s5_4 s5_5 s5_6 s5_7
    have s5_0_eq : s5 .w0 = encodeNat cand := by rw [f5 .w0 (by decide) (by decide), s4_0, s3_8_eq]
    have s5_1_eq : s5 .w1 = encodeNat cand := by rw [s5_1, s4_8, s3_8_eq]
    have s6_2_eq : s6 .w2 = encodeNat (cand * cand) := by
      rw [s6_2, s5_0_eq, s5_1_eq, bitsVal_encodeNat]
    have hsq_len : (encodeNat (cand * cand)).length ≤ 2 * L + 4 := by
      have := encodeNat_length_mul_le cand cand; omega
    have s6_10 : s6 .w10 = encodeNat n := by
      rw [f6 .w10 rfl, f5 .w10 (by decide) (by decide), f4 .w10 (by decide) (by decide),
        f3 .w10 (by decide), f2 .w10 (by decide) (by decide), f1 .w10 (by decide) (by decide), h10]
    have s6_11 : s6 .w11 = encodeNat r := by
      rw [f6 .w11 rfl, f5 .w11 (by decide) (by decide), f4 .w11 (by decide) (by decide),
        f3 .w11 (by decide), f2 .w11 (by decide) (by decide), s1_11, h11]
    have s6_8 : s6 .w8 = encodeNat cand := by rw [f6 .w8 rfl, s5_8, s4_8, s3_8_eq]
    have s6_9 : s6 .w9 = List.replicate k false ++ [true] := by
      rw [f6 .w9 rfl, f5 .w9 (by decide) (by decide), f4 .w9 (by decide) (by decide),
        f3 .w9 (by decide), s2_9, f1 .w9 (by decide) (by decide), h9]
    obtain ⟨s7, t7, e7, s7_10, s7_0, s7_4, f7, ht7⟩ :=
      exec_copyTo .w10 .w0 .w4 (by decide) (by decide) (by decide) s6 s6_0 s6_4
    obtain ⟨s8, t8, e8, s8_2, s8_1, s8_4, f8, ht8⟩ :=
      exec_moveTo .w2 .w1 .w4 (by decide) (by decide) (by decide) s7
        (by rw [f7 .w1 (by decide) (by decide)]; exact s6_1) s7_4
    have s8_0 : s8 .w0 = encodeNat n := by rw [f8 .w0 (by decide) (by decide) (by decide), s7_0, s6_10]
    have s8_1_eq : s8 .w1 = encodeNat (cand * cand) := by
      rw [s8_1, f7 .w2 (by decide) (by decide), s6_2_eq]
    have s8_6 : s8 .w6 = [] := by
      rw [f8 .w6 (by decide) (by decide) (by decide), f7 .w6 (by decide) (by decide)]; exact s6_6
    have s8_7 : s8 .w7 = [] := by
      rw [f8 .w7 (by decide) (by decide) (by decide), f7 .w7 (by decide) (by decide)]; exact s6_7
    obtain ⟨s9, t9, e9, s9_6, s9_2, s9_0, s9_1, s9_4, s9_7, f9, ht9⟩ :=
      exec_subLt .w0 .w1 .w2 .w4 .w6 .w7 (by decide) s8 s8_2 s8_4 s8_6 s8_7
    have e10 := exec_drain .w2 s9
    set s10 := Function.update s9 .w2 []
    have s10_6 : s10 .w6 = if n < cand * cand then [true] else [] := by
      simp [s10, s9_6, s8_0, s8_1_eq, bitsVal_encodeNat]
    have s10_8 : s10 .w8 = encodeNat cand := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w8 ≠ .w2)]
      rw [f9 .w8 (by decide), f8 .w8 (by decide) (by decide) (by decide), f7 .w8 (by decide) (by decide), s6_8]
    have s10_9 : s10 .w9 = List.replicate k false ++ [true] := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w9 ≠ .w2)]
      rw [f9 .w9 (by decide), f8 .w9 (by decide) (by decide) (by decide), f7 .w9 (by decide) (by decide), s6_9]
    have s10_10 : s10 .w10 = encodeNat n := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w10 ≠ .w2)]
      rw [f9 .w10 (by decide), f8 .w10 (by decide) (by decide) (by decide), s7_10, s6_10]
    have s10_11 : s10 .w11 = encodeNat r := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w11 ≠ .w2)]
      rw [f9 .w11 (by decide), f8 .w11 (by decide) (by decide) (by decide), f7 .w11 (by decide) (by decide), s6_11]
    have s10_3 : s10 .w3 = [] := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w3 ≠ .w2)]
      rw [f9 .w3 (by decide), f8 .w3 (by decide) (by decide) (by decide), f7 .w3 (by decide) (by decide)]; exact s6_3
    have s10_5 : s10 .w5 = [] := by
      simp only [s10, Function.update_of_ne (by decide : AMStack.w5 ≠ .w2)]
      rw [f9 .w5 (by decide), f8 .w5 (by decide) (by decide) (by decide), f7 .w5 (by decide) (by decide)]; exact s6_5
    have s10_clean : ∀ s, s.isW011 = true → s ≠ .w6 → s ≠ .w8 → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → s10 s = [] := by
      intro s hs h6' h8' h9' h10' h11'
      cases s
      all_goals try exact absurd hs (by decide)
      all_goals try exact absurd rfl h6'
      all_goals try exact absurd rfl h8'
      all_goals try exact absurd rfl h9'
      all_goals try exact absurd rfl h10'
      all_goals try exact absurd rfl h11'
      · simp [s10, s9_0]
      · simp [s10, s9_1]
      · simp [s10]
      · exact s10_3
      · simp [s10, s9_4]
      · exact s10_5
      · simp [s10, s9_7]
    have s10_frame : ∀ s, s.isW011 = false → s10 s = st0 s := by
      intro s hs
      simp only [s10, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w2) hs rfl)]
      rw [f9 s (AMStack.not_mem_of_isW011_false hs (by decide)),
        f8 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl),
        f7 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl),
        f6 s (AMStack.isW07_false_of_isW011_false hs),
        f5 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl),
        f4 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl),
        f3 s (AMStack.not_mem_of_isW011_false hs (by decide)),
        f2 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl),
        f1 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl)]
    have hbr : ∃ s11 t11, Exec (.ifEmpty .w6
        (.seq (drainCmd .w11) (moveToCmd .w8 .w11 .w4))
        (.seq (.pop .w6) (drainCmd .w8))) s10 s11 t11 ∧
        s11 .w10 = encodeNat n ∧
        s11 .w11 = encodeNat (if cand * cand ≤ n then cand else r) ∧
        s11 .w9 = List.replicate k false ++ [true] ∧
        (∀ s, s.isW011 = true → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → s11 s = []) ∧
        (∀ s, s.isW011 = false → s11 s = st0 s) ∧
        t11 ≤ 20 * L + 50 := by
      by_cases hle : cand * cand ≤ n
      · have hnotlt : ¬ n < cand * cand := by omega
        have h6_nil : s10 .w6 = [] := by simp [s10_6, hnotlt]
        have eD := exec_drain .w11 s10
        set sa := Function.update s10 .w11 []
        obtain ⟨sb, tb, eM, sb_8, sb_11, sb_4, fM, htb⟩ :=
          exec_moveTo .w8 .w11 .w4 (by decide) (by decide) (by decide) sa (by simp [sa])
            (by simp [sa, s10_clean .w4 rfl (by decide) (by decide) (by decide) (by decide) (by decide)])
        refine ⟨sb, _, Exec.ifEmpty_true h6_nil (Exec.seq eD eM), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [fM .w10 (by decide) (by decide) (by decide)]; simp [sa, s10_10]
        · simp [hle, sb_11, sa, s10_8]
        · rw [fM .w9 (by decide) (by decide) (by decide)]; simp [sa, s10_9]
        · intro s hs h9' h10' h11'
          by_cases h8' : s = .w8
          · subst h8'; exact sb_8
          · by_cases h4' : s = .w4
            · subst h4'; exact sb_4
            · rw [fM s h8' h11' h4']
              simp only [sa, Function.update_of_ne h11']
              by_cases h6' : s = .w6
              · subst h6'; exact h6_nil
              · exact s10_clean s hs h6' h8' h9' h10' h11'
        · intro s hs
          rw [fM s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl)]
          simp [sa, AMStack.ne_of_isW011_false (t := .w11) hs rfl, s10_frame s hs]
        · simp only [sa, Function.update_of_ne (by decide : AMStack.w8 ≠ .w11), s10_8] at htb
          rw [s10_11] at eD ⊢
          omega
      · have hlt_n : n < cand * cand := by omega
        have h6_one : s10 .w6 = [true] := by simp [s10_6, hlt_n]
        have h6_ne : s10 .w6 ≠ [] := by rw [h6_one]; exact List.cons_ne_nil _ _
        have eP : Exec (.pop .w6) s10 (Function.update s10 .w6 []) 1 := by
          have h := Exec.pop .w6 s10; rwa [h6_one, List.tail_cons] at h
        set sa := Function.update s10 .w6 []
        have eD := exec_drain .w8 sa
        set sb := Function.update sa .w8 []
        refine ⟨sb, _, Exec.ifEmpty_false h6_ne (Exec.seq eP eD), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [sb, sa, s10_10]
        · simp [hle, sb, sa, s10_11]
        · simp [sb, sa, s10_9]
        · intro s hs h9' h10' h11'
          by_cases h8' : s = .w8
          · subst h8'; simp [sb]
          · by_cases h6' : s = .w6
            · subst h6'; simp [sb, sa]
            · simp [sb, sa, h8', h6', s10_clean s hs h6' h8' h9' h10' h11']
        · intro s hs
          simp [sb, sa, AMStack.ne_of_isW011_false (t := .w8) hs rfl,
            AMStack.ne_of_isW011_false (t := .w6) hs rfl, s10_frame s hs]
        · have : (sa .w8).length = (encodeNat cand).length := by simp [sa, s10_8]
          omega
    obtain ⟨s11, t11, e11, s11_10, s11_11, s11_9, s11_cl, s11_fr, ht11⟩ := hbr
    have e12 := Exec.pop .w9 s11
    set s12 := Function.update s11 .w9 (s11 .w9).tail
    refine ⟨s12, _,
      Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6
        (Exec.seq e7 (Exec.seq e8 (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 e12)))))))))),
      by simp [s12, s11_10], by simp [s12, s11_11], by simp [s12, s11_9],
      fun s hs h9' h10' h11' => by simp [s12, h9', s11_cl s hs h9' h10' h11'],
      fun s hs => by simp [s12, AMStack.ne_of_isW011_false (t := .w9) hs rfl, s11_fr s hs], ?_⟩
    have hlen_s9_2 : (s9 .w2).length ≤ L + (2 * L + 4) := by
      rw [s9_2]
      split_ifs
      · simp
      · have hsub_le : bitsVal (s8 .w0) - bitsVal (s8 .w1) ≤ n := by
          rw [s8_0, bitsVal_encodeNat]; omega
        have := encodeNat_length_le_of_le hsub_le
        omega
    rw [h11] at ht1
    rw [f1 .w9 (by decide) (by decide), h9, List.length_append, List.length_replicate, List.length_singleton] at ht2
    rw [s2_0, s2_1, f1 .w9 (by decide) (by decide), h9, List.length_append, List.length_replicate, List.length_singleton] at ht3
    rw [s3_8_eq] at ht4
    rw [s4_8, s3_8_eq] at ht5
    rw [s5_0_eq, s5_1_eq] at ht6
    rw [s6_10] at ht7
    rw [f7 .w2 (by decide) (by decide), s6_2_eq] at ht8
    rw [s8_0, s8_1_eq] at ht9
    nlinarith
  have hloop : ∀ (k r : ℕ) (st0 : AMStack → List Bool),
      k ≤ L → r * r ≤ n → n < (r + 2 ^ (k + 1)) * (r + 2 ^ (k + 1)) →
      st0 .w10 = encodeNat n → st0 .w11 = encodeNat r →
      st0 .w9 = List.replicate k false ++ [true] →
      (∀ s, s.isW011 = true → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → st0 s = []) →
      ∃ st1 t1, Exec (.whileNonEmpty .w9 sqrtStepW) st0 st1 t1 ∧
        st1 .w10 = encodeNat n ∧ st1 .w11 = encodeNat (Nat.sqrt n) ∧
        (∀ s, s.isW011 = true → s ≠ .w10 → s ≠ .w11 → st1 s = []) ∧
        (∀ s, s.isW011 = false → st1 s = st0 s) ∧
        t1 ≤ (k + 1) * (1500 * (L + 3) ^ 2 + 2) + 1 := by
    intro k
    induction k with
    | zero =>
      intro r st0 hk hr hlt h10 h11 h9 hcl
      have hne9 : st0 .w9 ≠ [] := by rw [h9]; simp
      obtain ⟨s1, t1, e1, s1_10, s1_11, s1_9, s1_cl, s1_fr, ht1⟩ :=
        hstep_spec 0 r st0 hk hr h10 h11 h9 hcl
      have s1_9_nil : s1 .w9 = [] := by simpa using s1_9
      set r' := if (r + 2 ^ 0) * (r + 2 ^ 0) ≤ n then r + 2 ^ 0 else r
      have hr'_eq : r' = Nat.sqrt n := by
        have h1 : r' * r' ≤ n := by dsimp only [r']; split_ifs with h; exact h; exact hr
        have h2 : n < (r' + 1) * (r' + 1) := by
          dsimp only [r']; split_ifs with h
          · have : r + 2 ^ 0 + 1 = r + 2 ^ 1 := by omega
            rw [this]; exact hlt
          · simpa using h
        have h3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        have h4 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt1 | hgt1
        · have : (r' + 1) * (r' + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul (by omega) (by omega)
          omega
        · have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ r' * r' := Nat.mul_le_mul (by omega) (by omega)
          omega
      refine ⟨s1, _, Exec.while_step hne9 e1 (Exec.while_stop s1_9_nil),
        s1_10, by rw [s1_11, hr'_eq],
        fun s hs h10' h11' => by
          by_cases h9' : s = .w9
          · subst h9'; exact s1_9_nil
          · exact s1_cl s hs h9' h10' h11',
        s1_fr, by omega⟩
    | succ k ih =>
      intro r st0 hk hr hlt h10 h11 h9 hcl
      have hne9 : st0 .w9 ≠ [] := by rw [h9]; simp
      obtain ⟨s1, t1, e1, s1_10, s1_11, s1_9, s1_cl, s1_fr, ht1⟩ :=
        hstep_spec (k + 1) r st0 hk hr h10 h11 h9 hcl
      have s1_9_eq : s1 .w9 = List.replicate k false ++ [true] := by
        simpa [List.replicate_succ] using s1_9
      set r' := if (r + 2 ^ (k + 1)) * (r + 2 ^ (k + 1)) ≤ n then r + 2 ^ (k + 1) else r
      have hr'_le : r' * r' ≤ n := by
        dsimp only [r']; split_ifs with h; exact h; exact hr
      have hr'_lt : n < (r' + 2 ^ (k + 1)) * (r' + 2 ^ (k + 1)) := by
        dsimp only [r']; split_ifs with h
        · have heq : r + 2 ^ (k + 1) + 2 ^ (k + 1) = r + 2 ^ (k + 2) := by rw [pow_succ]; ring
          rw [heq]; exact hlt
        · omega
      obtain ⟨s2, t2, e2, s2_10, s2_11, s2_cl, s2_fr, ht2⟩ :=
        ih r' s1 (by omega) hr'_le hr'_lt s1_10 s1_11 s1_9_eq s1_cl
      refine ⟨s2, _, Exec.while_step hne9 e1 e2, s2_10, s2_11, s2_cl,
        fun s hs => by rw [s2_fr s hs, s1_fr s hs], by nlinarith⟩
  have eP := Exec.push .w9 true st
  set s1 := Function.update st .w9 (true :: st .w9)
  have s1_0 : s1 .w0 = [] := by simp [s1, hclean .w0 rfl (by decide)]
  have s1_4 : s1 .w4 = [] := by simp [s1, hclean .w4 rfl (by decide)]
  obtain ⟨s2, t2, e2, s2_10, s2_0, s2_4, f2, ht2⟩ :=
    exec_copyTo .w10 .w0 .w4 (by decide) (by decide) (by decide) s1 s1_0 s1_4
  have s2_9 : s2 .w9 = [true] := by
    rw [f2 .w9 (by decide) (by decide)]; simp [s1, hclean .w9 rfl (by decide)]
  have e3 := hrep_loop (encodeNat n) [true] s2 (by rw [s2_0]; simp [s1, hw10]) s2_9
  set s3 := Function.update (Function.update s2 .w0 []) .w9 (List.replicate L false ++ [true])
  have s3_10 : s3 .w10 = encodeNat n := by simp [s3, s2_10, s1, hw10]
  have s3_11 : s3 .w11 = encodeNat 0 := by
    simp only [s3, Function.update_of_ne (by decide : AMStack.w11 ≠ .w9),
      Function.update_of_ne (by decide : AMStack.w11 ≠ .w0)]
    rw [f2 .w11 (by decide) (by decide)]; simp [s1, hclean .w11 rfl (by decide), encodeNat_zero]
  have s3_cl : ∀ s, s.isW011 = true → s ≠ .w9 → s ≠ .w10 → s ≠ .w11 → s3 s = [] := by
    intro s hs h9' h10' h11'
    by_cases h0' : s = .w0
    · subst h0'; simp [s3]
    · by_cases h4' : s = .w4
      · subst h4'; simp [s3, s2_4]
      · simp only [s3, Function.update_of_ne h9', Function.update_of_ne h0']
        rw [f2 s h0' h4']; simp [s1, h9', hclean s hs h10']
  have hlt0 : n < (0 + 2 ^ (L + 1)) * (0 + 2 ^ (L + 1)) := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [pow_succ]; nlinarith
  obtain ⟨s4, t4, e4, s4_10, s4_11, s4_cl, s4_fr, ht4⟩ :=
    hloop L 0 s3 le_rfl (by omega) hlt0 s3_10 s3_11 (by simp [s3]) s3_cl
  refine ⟨s4, _, Exec.seq eP (Exec.seq e2 (Exec.seq e3 e4)), s4_11, s4_10, s4_cl, ?_, ?_⟩
  · intro s hs
    rw [s4_fr s hs]
    simp [s3, AMStack.ne_of_isW011_false (t := .w9) hs rfl,
      AMStack.ne_of_isW011_false (t := .w0) hs rfl,
      f2 s (AMStack.ne_of_isW011_false hs rfl) (AMStack.ne_of_isW011_false hs rfl), s1]
  · have : (s1 .w10).length = L := by simp [s1, hw10, L]
    rw [this] at ht2
    nlinarith

private def unpairW : PureCmd AMStack :=
  .seq sqrtW
    (.seq (copyToCmd .w11 .w0 .w4)
      (.seq (copyToCmd .w11 .w1 .w4)
        (.seq mulW
          (.seq (moveToCmd .w10 .w0 .w4)
            (.seq (moveToCmd .w2 .w1 .w4)
              (.seq (subLtCmd .w0 .w1 .w8 .w4 .w6 .w7)
                (.seq (copyToCmd .w8 .w0 .w4)
                  (.seq (copyToCmd .w11 .w1 .w4)
                    (.seq (subLtCmd .w0 .w1 .w2 .w4 .w6 .w7)
                      (.ifEmpty .w6
                        (.seq (drainCmd .w8) (.seq (moveToCmd .w11 .w8 .w4) (moveToCmd .w2 .w9 .w4)))
                        (.seq (.pop .w6) (moveToCmd .w11 .w9 .w4))))))))))))

private lemma exec_unpairW (st : AMStack → List Bool) (z : ℕ)
    (hw10 : st .w10 = encodeNat z)
    (hclean : ∀ s, s.isW011 = true → s ≠ .w10 → st s = []) :
    ∃ st' t, Exec unpairW st st' t ∧
      st' .w8 = encodeNat z.unpair.1 ∧
      st' .w9 = encodeNat z.unpair.2 ∧
      (∀ s, s.isW011 = true → s ≠ .w8 → s ≠ .w9 → st' s = []) ∧
      (∀ s, s.isW011 = false → st' s = st s) ∧
      t ≤ 2500 * ((encodeNat z).length + 4) ^ 3 := by
  set L := (encodeNat z).length
  set s := Nat.sqrt z
  have hs_sq : s * s ≤ z := Nat.sqrt_le z
  have hs_le : s ≤ z := Nat.sqrt_le_self z
  have hs_len : (encodeNat s).length ≤ L := encodeNat_length_le_of_le hs_le
  have hsq_len : (encodeNat (s * s)).length ≤ L := encodeNat_length_le_of_le hs_sq
  have hrem_len : (encodeNat (z - s * s)).length ≤ L := encodeNat_length_le_of_le (Nat.sub_le z _)
  obtain ⟨s1, t1, e1, s1_11, s1_10, s1_cl, s1_fr, ht1⟩ := exec_sqrtW st z hw10 hclean
  obtain ⟨s2, t2, e2, s2_11, s2_0, s2_4, f2, ht2⟩ :=
    exec_copyTo .w11 .w0 .w4 (by decide) (by decide) (by decide) s1
      (s1_cl .w0 rfl (by decide) (by decide)) (s1_cl .w4 rfl (by decide) (by decide))
  obtain ⟨s3, t3, e3, s3_11, s3_1, s3_4, f3, ht3⟩ :=
    exec_copyTo .w11 .w1 .w4 (by decide) (by decide) (by decide) s2
      (by rw [f2 .w1 (by decide) (by decide)]; exact s1_cl .w1 rfl (by decide) (by decide)) s2_4
  obtain ⟨s4, t4, e4, s4_2, s4_0, s4_1, s4_3, s4_4, s4_5, s4_6, s4_7, f4, ht4⟩ :=
    exec_mulW s3
      (by rw [f3 .w2 (by decide) (by decide), f2 .w2 (by decide) (by decide)]; exact s1_cl .w2 rfl (by decide) (by decide))
      (by rw [f3 .w3 (by decide) (by decide), f2 .w3 (by decide) (by decide)]; exact s1_cl .w3 rfl (by decide) (by decide))
      s3_4
      (by rw [f3 .w5 (by decide) (by decide), f2 .w5 (by decide) (by decide)]; exact s1_cl .w5 rfl (by decide) (by decide))
      (by rw [f3 .w6 (by decide) (by decide), f2 .w6 (by decide) (by decide)]; exact s1_cl .w6 rfl (by decide) (by decide))
      (by rw [f3 .w7 (by decide) (by decide), f2 .w7 (by decide) (by decide)]; exact s1_cl .w7 rfl (by decide) (by decide))
  have s3_0 : s3 .w0 = encodeNat s := by rw [f3 .w0 (by decide) (by decide), s2_0, s1_11]
  have s3_1_eq : s3 .w1 = encodeNat s := by rw [s3_1, s2_11, s1_11]
  have s4_2_eq : s4 .w2 = encodeNat (s * s) := by rw [s4_2, s3_0, s3_1_eq, bitsVal_encodeNat]
  have s4_10 : s4 .w10 = encodeNat z := by
    rw [f4 .w10 rfl, f3 .w10 (by decide) (by decide), f2 .w10 (by decide) (by decide), s1_10]
  have s4_11 : s4 .w11 = encodeNat s := by rw [f4 .w11 rfl, s3_11, s2_11, s1_11]
  have s4_8 : s4 .w8 = [] := by
    rw [f4 .w8 rfl, f3 .w8 (by decide) (by decide), f2 .w8 (by decide) (by decide)]
    exact s1_cl .w8 rfl (by decide) (by decide)
  have s4_9 : s4 .w9 = [] := by
    rw [f4 .w9 rfl, f3 .w9 (by decide) (by decide), f2 .w9 (by decide) (by decide)]
    exact s1_cl .w9 rfl (by decide) (by decide)
  obtain ⟨s5, t5, e5, s5_10, s5_0, s5_4, f5, ht5⟩ :=
    exec_moveTo .w10 .w0 .w4 (by decide) (by decide) (by decide) s4 s4_0 s4_4
  obtain ⟨s6, t6, e6, s6_2, s6_1, s6_4, f6, ht6⟩ :=
    exec_moveTo .w2 .w1 .w4 (by decide) (by decide) (by decide) s5
      (by rw [f5 .w1 (by decide) (by decide) (by decide)]; exact s4_1) s5_4
  have s6_0 : s6 .w0 = encodeNat z := by rw [f6 .w0 (by decide) (by decide) (by decide), s5_0, s4_10]
  have s6_1_eq : s6 .w1 = encodeNat (s * s) := by rw [s6_1, f5 .w2 (by decide) (by decide) (by decide), s4_2_eq]
  obtain ⟨s7, t7, e7, s7_6, s7_8, s7_0, s7_1, s7_4, s7_7, f7, ht7⟩ :=
    exec_subLt .w0 .w1 .w8 .w4 .w6 .w7 (by decide) s6
      (by rw [f6 .w8 (by decide) (by decide) (by decide), f5 .w8 (by decide) (by decide) (by decide)]; exact s4_8)
      s6_4
      (by rw [f6 .w6 (by decide) (by decide) (by decide), f5 .w6 (by decide) (by decide) (by decide)]; exact s4_6)
      (by rw [f6 .w7 (by decide) (by decide) (by decide), f5 .w7 (by decide) (by decide) (by decide)]; exact s4_7)
  have hnotlt1 : ¬ z < s * s := by omega
  have s7_6_nil : s7 .w6 = [] := by simp [s7_6, s6_0, s6_1_eq, bitsVal_encodeNat, hnotlt1]
  have s7_8_eq : s7 .w8 = encodeNat (z - s * s) := by simp [s7_8, s6_0, s6_1_eq, bitsVal_encodeNat, hnotlt1]
  have s7_11 : s7 .w11 = encodeNat s := by
    rw [f7 .w11 (by decide), f6 .w11 (by decide) (by decide) (by decide), f5 .w11 (by decide) (by decide) (by decide), s4_11]
  obtain ⟨s8, t8, e8, s8_8, s8_0, s8_4, f8, ht8⟩ :=
    exec_copyTo .w8 .w0 .w4 (by decide) (by decide) (by decide) s7 s7_0 s7_4
  obtain ⟨s9, t9, e9, s9_11, s9_1, s9_4, f9, ht9⟩ :=
    exec_copyTo .w11 .w1 .w4 (by decide) (by decide) (by decide) s8 (by rw [f8 .w1 (by decide) (by decide)]; exact s7_1) s8_4
  have s9_0 : s9 .w0 = encodeNat (z - s * s) := by rw [f9 .w0 (by decide) (by decide), s8_0, s7_8_eq]
  have s9_1_eq : s9 .w1 = encodeNat s := by rw [s9_1, f8 .w11 (by decide) (by decide), s7_11]
  have s9_2 : s9 .w2 = [] := by
    rw [f9 .w2 (by decide) (by decide), f8 .w2 (by decide) (by decide), f7 .w2 (by decide)]; exact s6_2
  have s9_6 : s9 .w6 = [] := by
    rw [f9 .w6 (by decide) (by decide), f8 .w6 (by decide) (by decide)]; exact s7_6_nil
  have s9_7 : s9 .w7 = [] := by
    rw [f9 .w7 (by decide) (by decide), f8 .w7 (by decide) (by decide)]; exact s7_7
  obtain ⟨s10, t10, e10, s10_6, s10_2, s10_0, s10_1, s10_4, s10_7, f10, ht10⟩ :=
    exec_subLt .w0 .w1 .w2 .w4 .w6 .w7 (by decide) s9 s9_2 s9_4 s9_6 s9_7
  have s10_8 : s10 .w8 = encodeNat (z - s * s) := by
    rw [f10 .w8 (by decide), f9 .w8 (by decide) (by decide), s8_8, s7_8_eq]
  have s10_11 : s10 .w11 = encodeNat s := by rw [f10 .w11 (by decide), s9_11, f8 .w11 (by decide) (by decide), s7_11]
  have s10_3 : s10 .w3 = [] := by
    rw [f10 .w3 (by decide), f9 .w3 (by decide) (by decide), f8 .w3 (by decide) (by decide),
      f7 .w3 (by decide), f6 .w3 (by decide) (by decide) (by decide), f5 .w3 (by decide) (by decide) (by decide)]
    exact s4_3
  have s10_5 : s10 .w5 = [] := by
    rw [f10 .w5 (by decide), f9 .w5 (by decide) (by decide), f8 .w5 (by decide) (by decide),
      f7 .w5 (by decide), f6 .w5 (by decide) (by decide) (by decide), f5 .w5 (by decide) (by decide) (by decide)]
    exact s4_5
  have s10_9 : s10 .w9 = [] := by
    rw [f10 .w9 (by decide), f9 .w9 (by decide) (by decide), f8 .w9 (by decide) (by decide),
      f7 .w9 (by decide), f6 .w9 (by decide) (by decide) (by decide), f5 .w9 (by decide) (by decide) (by decide)]
    exact s4_9
  have s10_10 : s10 .w10 = [] := by
    rw [f10 .w10 (by decide), f9 .w10 (by decide) (by decide), f8 .w10 (by decide) (by decide),
      f7 .w10 (by decide), f6 .w10 (by decide) (by decide) (by decide)]
    exact s5_10
  have s10_cl : ∀ q, q.isW011 = true → q ≠ .w2 → q ≠ .w6 → q ≠ .w8 → q ≠ .w11 → s10 q = [] := by
    intro q hq h2' h6' h8' h11'
    cases q
    all_goals try exact absurd hq (by decide)
    all_goals try exact absurd rfl h2'
    all_goals try exact absurd rfl h6'
    all_goals try exact absurd rfl h8'
    all_goals try exact absurd rfl h11'
    · exact s10_0
    · exact s10_1
    · exact s10_3
    · exact s10_4
    · exact s10_5
    · exact s10_7
    · exact s10_9
    · exact s10_10
  have s10_fr : ∀ q, q.isW011 = false → s10 q = st q := by
    intro q hq
    rw [f10 q (AMStack.not_mem_of_isW011_false hq (by decide)),
      f9 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f8 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f7 q (AMStack.not_mem_of_isW011_false hq (by decide)),
      f6 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f5 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f4 q (AMStack.isW07_false_of_isW011_false hq),
      f3 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f2 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      s1_fr q hq]
  have hbr : ∃ s11 t11, Exec (.ifEmpty .w6
      (.seq (drainCmd .w8) (.seq (moveToCmd .w11 .w8 .w4) (moveToCmd .w2 .w9 .w4)))
      (.seq (.pop .w6) (moveToCmd .w11 .w9 .w4))) s10 s11 t11 ∧
      s11 .w8 = encodeNat z.unpair.1 ∧ s11 .w9 = encodeNat z.unpair.2 ∧
      (∀ q, q.isW011 = true → q ≠ .w8 → q ≠ .w9 → s11 q = []) ∧
      (∀ q, q.isW011 = false → s11 q = st q) ∧
      t11 ≤ 30 * L + 20 := by
    by_cases hlt : z - s * s < s
    · have hunp : z.unpair = (z - s * s, s) := by simp [Nat.unpair, s, hlt]
      have h6_one : s10 .w6 = [true] := by simp [s10_6, s9_0, s9_1_eq, bitsVal_encodeNat, hlt]
      have h2_nil : s10 .w2 = [] := by simp [s10_2, s9_0, s9_1_eq, bitsVal_encodeNat, hlt]
      have h6_ne : s10 .w6 ≠ [] := by rw [h6_one]; exact List.cons_ne_nil _ _
      have eP : Exec (.pop .w6) s10 (Function.update s10 .w6 []) 1 := by
        have h := Exec.pop .w6 s10; rwa [h6_one, List.tail_cons] at h
      set sa := Function.update s10 .w6 []
      obtain ⟨sb, tb, eM, sb_11, sb_9, sb_4, fM, htb⟩ :=
        exec_moveTo .w11 .w9 .w4 (by decide) (by decide) (by decide) sa
          (by simp [sa, s10_9]) (by simp [sa, s10_4])
      refine ⟨sb, _, Exec.ifEmpty_false h6_ne (Exec.seq eP eM), ?_, ?_, ?_, ?_, ?_⟩
      · rw [fM .w8 (by decide) (by decide) (by decide)]; simp [sa, s10_8, hunp]
      · simp [sb_9, sa, s10_11, hunp]
      · intro q hq h8' h9'
        by_cases h11' : q = .w11
        · subst h11'; exact sb_11
        · by_cases h4' : q = .w4
          · subst h4'; exact sb_4
          · rw [fM q h11' h9' h4']
            by_cases h6' : q = .w6
            · subst h6'; simp [sa]
            · simp only [sa, Function.update_of_ne h6']
              by_cases h2' : q = .w2
              · subst h2'; exact h2_nil
              · exact s10_cl q hq h2' h6' h8' h11'
      · intro q hq
        rw [fM q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
        simp [sa, AMStack.ne_of_isW011_false (t := .w6) hq rfl, s10_fr q hq]
      · simp only [sa, Function.update_of_ne (by decide : AMStack.w11 ≠ .w6), s10_11] at htb
        omega
    · have hunp : z.unpair = (s, z - s * s - s) := by simp [Nat.unpair, s, hlt]
      have h6_nil : s10 .w6 = [] := by simp [s10_6, s9_0, s9_1_eq, bitsVal_encodeNat, hlt]
      have h2_eq : s10 .w2 = encodeNat (z - s * s - s) := by simp [s10_2, s9_0, s9_1_eq, bitsVal_encodeNat, hlt]
      have h2_len : (s10 .w2).length ≤ L := by rw [h2_eq]; exact encodeNat_length_le_of_le (by omega)
      have eD := exec_drain .w8 s10
      set sa := Function.update s10 .w8 []
      obtain ⟨sb, tb, eM1, sb_11, sb_8, sb_4, fM1, htb⟩ :=
        exec_moveTo .w11 .w8 .w4 (by decide) (by decide) (by decide) sa (by simp [sa]) (by simp [sa, s10_4])
      obtain ⟨sc, tc, eM2, sc_2, sc_9, sc_4, fM2, htc⟩ :=
        exec_moveTo .w2 .w9 .w4 (by decide) (by decide) (by decide) sb
          (by rw [fM1 .w9 (by decide) (by decide) (by decide)]; simp [sa, s10_9]) sb_4
      refine ⟨sc, _, Exec.ifEmpty_true h6_nil (Exec.seq eD (Exec.seq eM1 eM2)), ?_, ?_, ?_, ?_, ?_⟩
      · rw [fM2 .w8 (by decide) (by decide) (by decide)]; simp [sb_8, sa, s10_11, hunp]
      · rw [sc_9, fM1 .w2 (by decide) (by decide) (by decide)]; simp [sa, h2_eq, hunp]
      · intro q hq h8' h9'
        by_cases h2' : q = .w2
        · subst h2'; exact sc_2
        · by_cases h4' : q = .w4
          · subst h4'; exact sc_4
          · rw [fM2 q h2' h9' h4']
            by_cases h11' : q = .w11
            · subst h11'; exact sb_11
            · rw [fM1 q h11' h8' h4']
              simp only [sa, Function.update_of_ne h8']
              by_cases h6' : q = .w6
              · subst h6'; exact h6_nil
              · exact s10_cl q hq h2' h6' h8' h11'
      · intro q hq
        rw [fM2 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
          fM1 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
        simp [sa, AMStack.ne_of_isW011_false (t := .w8) hq rfl, s10_fr q hq]
      · simp only [sa, Function.update_of_ne (by decide : AMStack.w11 ≠ .w8), s10_11] at htb
        rw [fM1 .w2 (by decide) (by decide) (by decide)] at htc
        simp only [sa, Function.update_of_ne (by decide : AMStack.w2 ≠ .w8)] at htc
        rw [s10_8] at eD ⊢
        omega
  obtain ⟨s11, t11, e11, s11_8, s11_9, s11_cl, s11_fr, ht11⟩ := hbr
  refine ⟨s11, _,
    Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5
      (Exec.seq e6 (Exec.seq e7 (Exec.seq e8 (Exec.seq e9 (Exec.seq e10 e11))))))))),
    s11_8, s11_9, s11_cl, s11_fr, ?_⟩
  rw [s1_11] at ht2
  rw [s2_11, s1_11] at ht3
  rw [s3_0, s3_1_eq] at ht4
  rw [s4_10] at ht5
  rw [f5 .w2 (by decide) (by decide) (by decide), s4_2_eq] at ht6
  rw [s6_0, s6_1_eq] at ht7
  rw [s7_8_eq] at ht8
  rw [f8 .w11 (by decide) (by decide), s7_11] at ht9
  rw [s9_0, s9_1_eq] at ht10
  nlinarith

private def pairW : PureCmd AMStack :=
  .seq (copyToCmd .w8 .w0 .w4)
    (.seq (copyToCmd .w9 .w1 .w4)
      (.seq (subLtCmd .w0 .w1 .w2 .w4 .w6 .w7)
        (.seq (drainCmd .w2)
          (.ifEmpty .w6
            (.seq (copyToCmd .w8 .w0 .w4)
              (.seq (copyToCmd .w8 .w1 .w4)
                (.seq mulW
                  (.seq (addCmd .w2 .w8 .w0 .w4 .w6 .w7)
                    (addCmd .w0 .w9 .w10 .w4 .w6 .w7)))))
            (.seq (.pop .w6)
              (.seq (copyToCmd .w9 .w0 .w4)
                (.seq (moveToCmd .w9 .w1 .w4)
                  (.seq mulW (addCmd .w2 .w8 .w10 .w4 .w6 .w7)))))))))

private lemma exec_pairW (st : AMStack → List Bool) (a b : ℕ)
    (hw8 : st .w8 = encodeNat a) (hw9 : st .w9 = encodeNat b)
    (hclean : ∀ s, s.isW011 = true → s ≠ .w8 → s ≠ .w9 → s ≠ .w11 → st s = []) :
    ∃ st' t, Exec pairW st st' t ∧
      st' .w10 = encodeNat (Nat.pair a b) ∧
      st' .w11 = st .w11 ∧
      (∀ s, s.isW011 = true → s ≠ .w10 → s ≠ .w11 → st' s = []) ∧
      (∀ s, s.isW011 = false → st' s = st s) ∧
      t ≤ 800 * ((encodeNat a).length + (encodeNat b).length + 4) ^ 2 := by
  set M := (encodeNat a).length + (encodeNat b).length
  obtain ⟨s1, t1, e1, s1_8, s1_0, s1_4, f1, ht1⟩ :=
    exec_copyTo .w8 .w0 .w4 (by decide) (by decide) (by decide) st
      (hclean .w0 rfl (by decide) (by decide) (by decide))
      (hclean .w4 rfl (by decide) (by decide) (by decide))
  obtain ⟨s2, t2, e2, s2_9, s2_1, s2_4, f2, ht2⟩ :=
    exec_copyTo .w9 .w1 .w4 (by decide) (by decide) (by decide) s1
      (by rw [f1 .w1 (by decide) (by decide)]; exact hclean .w1 rfl (by decide) (by decide) (by decide)) s1_4
  have s2_0 : s2 .w0 = encodeNat a := by rw [f2 .w0 (by decide) (by decide), s1_0, hw8]
  have s2_1_eq : s2 .w1 = encodeNat b := by rw [s2_1, f1 .w9 (by decide) (by decide), hw9]
  obtain ⟨s3, t3, e3, s3_6, s3_2, s3_0, s3_1, s3_4, s3_7, f3, ht3⟩ :=
    exec_subLt .w0 .w1 .w2 .w4 .w6 .w7 (by decide) s2
      (by rw [f2 .w2 (by decide) (by decide), f1 .w2 (by decide) (by decide)]; exact hclean .w2 rfl (by decide) (by decide) (by decide))
      s2_4
      (by rw [f2 .w6 (by decide) (by decide), f1 .w6 (by decide) (by decide)]; exact hclean .w6 rfl (by decide) (by decide) (by decide))
      (by rw [f2 .w7 (by decide) (by decide), f1 .w7 (by decide) (by decide)]; exact hclean .w7 rfl (by decide) (by decide) (by decide))
  have e4 := exec_drain .w2 s3
  set s4 := Function.update s3 .w2 []
  have s4_6 : s4 .w6 = if a < b then [true] else [] := by simp [s4, s3_6, s2_0, s2_1_eq, bitsVal_encodeNat]
  have s4_8 : s4 .w8 = encodeNat a := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w8 ≠ .w2)]
    rw [f3 .w8 (by decide), f2 .w8 (by decide) (by decide), s1_8, hw8]
  have s4_9 : s4 .w9 = encodeNat b := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w9 ≠ .w2)]
    rw [f3 .w9 (by decide), s2_9, f1 .w9 (by decide) (by decide), hw9]
  have s4_11 : s4 .w11 = st .w11 := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w11 ≠ .w2)]
    rw [f3 .w11 (by decide), f2 .w11 (by decide) (by decide), f1 .w11 (by decide) (by decide)]
  have s4_3 : s4 .w3 = [] := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w3 ≠ .w2)]
    rw [f3 .w3 (by decide), f2 .w3 (by decide) (by decide), f1 .w3 (by decide) (by decide)]
    exact hclean .w3 rfl (by decide) (by decide) (by decide)
  have s4_5 : s4 .w5 = [] := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w5 ≠ .w2)]
    rw [f3 .w5 (by decide), f2 .w5 (by decide) (by decide), f1 .w5 (by decide) (by decide)]
    exact hclean .w5 rfl (by decide) (by decide) (by decide)
  have s4_10 : s4 .w10 = [] := by
    simp only [s4, Function.update_of_ne (by decide : AMStack.w10 ≠ .w2)]
    rw [f3 .w10 (by decide), f2 .w10 (by decide) (by decide), f1 .w10 (by decide) (by decide)]
    exact hclean .w10 rfl (by decide) (by decide) (by decide)
  have s4_0 : s4 .w0 = [] := by simp [s4, s3_0]
  have s4_1 : s4 .w1 = [] := by simp [s4, s3_1]
  have s4_2 : s4 .w2 = [] := by simp [s4]
  have s4_4 : s4 .w4 = [] := by simp [s4, s3_4]
  have s4_7 : s4 .w7 = [] := by simp [s4, s3_7]
  have s4_fr : ∀ q, q.isW011 = false → s4 q = st q := by
    intro q hq
    simp only [s4, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w2) hq rfl)]
    rw [f3 q (AMStack.not_mem_of_isW011_false hq (by decide)),
      f2 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f1 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
  have hs3_2_len : (s3 .w2).length ≤ M := by
    rw [s3_2]
    split_ifs
    · simp
    · have := encodeNat_length_le_of_le (Nat.sub_le (bitsVal (s2 .w0)) (bitsVal (s2 .w1)))
      rw [s2_0, bitsVal_encodeNat] at this ⊢; dsimp only [M]; omega
  have hbr : ∃ s5 t5, Exec (.ifEmpty .w6
      (.seq (copyToCmd .w8 .w0 .w4)
        (.seq (copyToCmd .w8 .w1 .w4)
          (.seq mulW
            (.seq (addCmd .w2 .w8 .w0 .w4 .w6 .w7)
              (addCmd .w0 .w9 .w10 .w4 .w6 .w7)))))
      (.seq (.pop .w6)
        (.seq (copyToCmd .w9 .w0 .w4)
          (.seq (moveToCmd .w9 .w1 .w4)
            (.seq mulW (addCmd .w2 .w8 .w10 .w4 .w6 .w7)))))) s4 s5 t5 ∧
      s5 .w10 = encodeNat (Nat.pair a b) ∧ s5 .w11 = st .w11 ∧
      (∀ q, q.isW011 = true → q ≠ .w10 → q ≠ .w11 → s5 q = []) ∧
      (∀ q, q.isW011 = false → s5 q = st q) ∧
      t5 ≤ 700 * (M + 4) ^ 2 := by
    by_cases hlt : a < b
    · have hpair : Nat.pair a b = b * b + a := by simp [Nat.pair, hlt]
      have h6_one : s4 .w6 = [true] := by simp [s4_6, hlt]
      have h6_ne : s4 .w6 ≠ [] := by rw [h6_one]; exact List.cons_ne_nil _ _
      have eP : Exec (.pop .w6) s4 (Function.update s4 .w6 []) 1 := by
        have h := Exec.pop .w6 s4; rwa [h6_one, List.tail_cons] at h
      set sa := Function.update s4 .w6 []
      obtain ⟨sb, tb, eB, sb_9, sb_0, sb_4, fB, htb⟩ :=
        exec_copyTo .w9 .w0 .w4 (by decide) (by decide) (by decide) sa (by simp [sa, s4_0]) (by simp [sa, s4_4])
      obtain ⟨sc, tc, eC, sc_9, sc_1, sc_4, fC, htc⟩ :=
        exec_moveTo .w9 .w1 .w4 (by decide) (by decide) (by decide) sb
          (by rw [fB .w1 (by decide) (by decide)]; simp [sa, s4_1]) sb_4
      obtain ⟨sd, td, eD, sd_2, sd_0, sd_1, sd_3, sd_4, sd_5, sd_6, sd_7, fD, htd⟩ :=
        exec_mulW sc
          (by rw [fC .w2 (by decide) (by decide) (by decide), fB .w2 (by decide) (by decide)]; simp [sa, s4_2])
          (by rw [fC .w3 (by decide) (by decide) (by decide), fB .w3 (by decide) (by decide)]; simp [sa, s4_3])
          sc_4
          (by rw [fC .w5 (by decide) (by decide) (by decide), fB .w5 (by decide) (by decide)]; simp [sa, s4_5])
          (by rw [fC .w6 (by decide) (by decide) (by decide), fB .w6 (by decide) (by decide)]; simp [sa])
          (by rw [fC .w7 (by decide) (by decide) (by decide), fB .w7 (by decide) (by decide)]; simp [sa, s4_7])
      have sc_0 : sc .w0 = encodeNat b := by rw [fC .w0 (by decide) (by decide) (by decide), sb_0]; simp [sa, s4_9]
      have sc_1_eq : sc .w1 = encodeNat b := by rw [sc_1, sb_9]; simp [sa, s4_9]
      have sd_2_eq : sd .w2 = encodeNat (b * b) := by rw [sd_2, sc_0, sc_1_eq, bitsVal_encodeNat]
      have sd_8 : sd .w8 = encodeNat a := by
        rw [fD .w8 rfl, fC .w8 (by decide) (by decide) (by decide), fB .w8 (by decide) (by decide)]; simp [sa, s4_8]
      obtain ⟨se, te, eE, se_10, se_2, se_8, se_4, se_6, se_7, fE, hte⟩ :=
        exec_add .w2 .w8 .w10 .w4 .w6 .w7 (by decide) sd
          (by rw [fD .w10 rfl, fC .w10 (by decide) (by decide) (by decide), fB .w10 (by decide) (by decide)]
              simp [sa, s4_10])
          sd_4 sd_6 sd_7
      refine ⟨se, _, Exec.ifEmpty_false h6_ne (Exec.seq eP (Exec.seq eB (Exec.seq eC (Exec.seq eD eE)))),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [se_10, sd_2_eq, sd_8, bitsVal_encodeNat, bitsVal_encodeNat, hpair]
      · rw [fE .w11 (by decide), fD .w11 rfl, fC .w11 (by decide) (by decide) (by decide),
          fB .w11 (by decide) (by decide)]; simp [sa, s4_11]
      · intro q hq h10' h11'
        cases q
        all_goals try exact absurd hq (by decide)
        all_goals try exact absurd rfl h10'
        all_goals try exact absurd rfl h11'
        · rw [fE .w0 (by decide)]; exact sd_0
        · rw [fE .w1 (by decide)]; exact sd_1
        · exact se_2
        · rw [fE .w3 (by decide)]; exact sd_3
        · exact se_4
        · rw [fE .w5 (by decide)]; exact sd_5
        · exact se_6
        · exact se_7
        · exact se_8
        · rw [fE .w9 (by decide), fD .w9 rfl]; exact sc_9
      · intro q hq
        rw [fE q (AMStack.not_mem_of_isW011_false hq (by decide)),
          fD q (AMStack.isW07_false_of_isW011_false hq),
          fC q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
          fB q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
        simp [sa, AMStack.ne_of_isW011_false (t := .w6) hq rfl, s4_fr q hq]
      · have hbb_len : (encodeNat (b * b)).length ≤ 2 * (encodeNat b).length := by
          have := encodeNat_length_mul_le b b; omega
        simp only [sa, Function.update_of_ne (by decide : AMStack.w9 ≠ .w6), s4_9] at htb
        rw [sb_9] at htc; simp only [sa, Function.update_of_ne (by decide : AMStack.w9 ≠ .w6), s4_9] at htc
        rw [sc_0, sc_1_eq] at htd
        rw [sd_2_eq, sd_8] at hte
        dsimp only [M]; nlinarith
    · have hpair : Nat.pair a b = a * a + a + b := by simp [Nat.pair, hlt]
      have h6_nil : s4 .w6 = [] := by simp [s4_6, hlt]
      obtain ⟨sb, tb, eB, sb_8, sb_0, sb_4, fB, htb⟩ :=
        exec_copyTo .w8 .w0 .w4 (by decide) (by decide) (by decide) s4 s4_0 s4_4
      obtain ⟨sc, tc, eC, sc_8, sc_1, sc_4, fC, htc⟩ :=
        exec_copyTo .w8 .w1 .w4 (by decide) (by decide) (by decide) sb
          (by rw [fB .w1 (by decide) (by decide)]; exact s4_1) sb_4
      obtain ⟨sd, td, eD, sd_2, sd_0, sd_1, sd_3, sd_4, sd_5, sd_6, sd_7, fD, htd⟩ :=
        exec_mulW sc
          (by rw [fC .w2 (by decide) (by decide), fB .w2 (by decide) (by decide)]; exact s4_2)
          (by rw [fC .w3 (by decide) (by decide), fB .w3 (by decide) (by decide)]; exact s4_3)
          sc_4
          (by rw [fC .w5 (by decide) (by decide), fB .w5 (by decide) (by decide)]; exact s4_5)
          (by rw [fC .w6 (by decide) (by decide), fB .w6 (by decide) (by decide)]; exact h6_nil)
          (by rw [fC .w7 (by decide) (by decide), fB .w7 (by decide) (by decide)]; exact s4_7)
      have sc_0 : sc .w0 = encodeNat a := by rw [fC .w0 (by decide) (by decide), sb_0, s4_8]
      have sc_1_eq : sc .w1 = encodeNat a := by rw [sc_1, sb_8, s4_8]
      have sd_2_eq : sd .w2 = encodeNat (a * a) := by rw [sd_2, sc_0, sc_1_eq, bitsVal_encodeNat]
      have sd_8 : sd .w8 = encodeNat a := by rw [fD .w8 rfl, sc_8, sb_8, s4_8]
      obtain ⟨se, te, eE, se_0, se_2, se_8, se_4, se_6, se_7, fE, hte⟩ :=
        exec_add .w2 .w8 .w0 .w4 .w6 .w7 (by decide) sd sd_0 sd_4 sd_6 sd_7
      have se_0_eq : se .w0 = encodeNat (a * a + a) := by rw [se_0, sd_2_eq, sd_8, bitsVal_encodeNat, bitsVal_encodeNat]
      have se_9 : se .w9 = encodeNat b := by
        rw [fE .w9 (by decide), fD .w9 rfl, fC .w9 (by decide) (by decide), fB .w9 (by decide) (by decide), s4_9]
      obtain ⟨sf, tf, eF, sf_10, sf_0, sf_9, sf_4, sf_6, sf_7, fF, htf⟩ :=
        exec_add .w0 .w9 .w10 .w4 .w6 .w7 (by decide) se
          (by rw [fE .w10 (by decide), fD .w10 rfl, fC .w10 (by decide) (by decide), fB .w10 (by decide) (by decide)]
              exact s4_10)
          se_4 se_6 se_7
      refine ⟨sf, _, Exec.ifEmpty_true h6_nil (Exec.seq eB (Exec.seq eC (Exec.seq eD (Exec.seq eE eF)))),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [sf_10, se_0_eq, se_9, bitsVal_encodeNat, bitsVal_encodeNat, hpair]
      · rw [fF .w11 (by decide), fE .w11 (by decide), fD .w11 rfl, fC .w11 (by decide) (by decide),
          fB .w11 (by decide) (by decide), s4_11]
      · intro q hq h10' h11'
        cases q
        all_goals try exact absurd hq (by decide)
        all_goals try exact absurd rfl h10'
        all_goals try exact absurd rfl h11'
        · exact sf_0
        · rw [fF .w1 (by decide), fE .w1 (by decide)]; exact sd_1
        · rw [fF .w2 (by decide)]; exact se_2
        · rw [fF .w3 (by decide), fE .w3 (by decide)]; exact sd_3
        · exact sf_4
        · rw [fF .w5 (by decide), fE .w5 (by decide)]; exact sd_5
        · exact sf_6
        · exact sf_7
        · rw [fF .w8 (by decide)]; exact se_8
        · exact sf_9
      · intro q hq
        rw [fF q (AMStack.not_mem_of_isW011_false hq (by decide)),
          fE q (AMStack.not_mem_of_isW011_false hq (by decide)),
          fD q (AMStack.isW07_false_of_isW011_false hq),
          fC q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
          fB q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
          s4_fr q hq]
      · have haa_len : (encodeNat (a * a)).length ≤ 2 * (encodeNat a).length := by
          have := encodeNat_length_mul_le a a; omega
        have haaa_len : (encodeNat (a * a + a)).length ≤ 3 * (encodeNat a).length + 1 := by
          have := encodeNat_length_add_le (a * a) a; omega
        rw [s4_8] at htb
        rw [sb_8, s4_8] at htc
        rw [sc_0, sc_1_eq] at htd
        rw [sd_2_eq, sd_8] at hte
        rw [se_0_eq, se_9] at htf
        dsimp only [M]; nlinarith
  obtain ⟨s5, t5, e5, s5_10, s5_11, s5_cl, s5_fr, ht5⟩ := hbr
  refine ⟨s5, _, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5))), s5_10, s5_11, s5_cl, s5_fr, ?_⟩
  rw [hw8] at ht1
  rw [f1 .w9 (by decide) (by decide), hw9] at ht2
  rw [s2_0, s2_1_eq] at ht3
  dsimp only [M] at hs3_2_len ht5 ⊢
  nlinarith

private def hornerVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, v => c + v * hornerVal cs v

private def polyCoeffs (p : Polynomial ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)

private lemma hornerVal_eq_eval (p : Polynomial ℕ) (v : ℕ) :
    hornerVal (polyCoeffs p) v = p.eval v := by
  have hgen : ∀ (d : ℕ) (f : ℕ → ℕ),
      hornerVal (List.ofFn (fun i : Fin d => f i)) v = ∑ i ∈ Finset.range d, f i * v ^ i := by
    intro d
    induction d with
    | zero => intro f; simp [hornerVal]
    | succ d ih =>
      intro f
      rw [List.ofFn_succ, hornerVal]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [ih (fun i => f (i + 1)), Finset.sum_range_succ']
      simp only [Finset.mul_sum, pow_zero, mul_one, pow_succ', add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  unfold polyCoeffs
  rw [hgen (p.natDegree + 1) (fun i => p.coeff i), Polynomial.eval_eq_sum_range]

private def hornerW : List ℕ → PureCmd AMStack
  | [] => .nop
  | c :: cs =>
    .seq (hornerW cs)
      (.seq (copyToCmd .w10 .w0 .w4)
        (.seq (moveToCmd .w8 .w1 .w4)
          (.seq mulW
            (.seq (pushBitsCmd .w0 (encodeNat c))
              (addCmd .w0 .w2 .w8 .w4 .w6 .w7)))))

private lemma hornerVal_le_poly (cs : List ℕ) :
    ∃ Q : Polynomial ℕ, ∀ v, hornerVal cs v ≤ Q.eval v := by
  induction cs with
  | nil => exact ⟨0, fun _ => by simp [hornerVal]⟩
  | cons c cs ih =>
    rcases ih with ⟨Q, hQ⟩
    refine ⟨Polynomial.C c + Polynomial.X * Q, fun v => ?_⟩
    simp only [hornerVal, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left v (hQ v)) c

private lemma exec_hornerW (cs : List ℕ) :
    ∃ T : Polynomial ℕ, ∀ (st : AMStack → List Bool) (v : ℕ),
      st .w10 = encodeNat v →
      (∀ s, s.isW011 = true → s ≠ .w10 → st s = []) →
      ∃ st' t, Exec (hornerW cs) st st' t ∧
        st' .w8 = encodeNat (hornerVal cs v) ∧
        st' .w10 = encodeNat v ∧
        (∀ s, s.isW011 = true → s ≠ .w8 → s ≠ .w10 → st' s = []) ∧
        (∀ s, s.isW011 = false → st' s = st s) ∧
        t ≤ T.eval v := by
  induction cs with
  | nil =>
    refine ⟨0, fun st v h10 hcl => ⟨st, 0, Exec.nop st, ?_, h10, ?_, fun _ _ => rfl, by simp⟩⟩
    · simp [hornerVal, encodeNat_zero, hcl .w8 rfl (by decide)]
    · intro s hs _ h10'; exact hcl s hs h10'
  | cons c cs ih =>
    rcases ih with ⟨T_cs, hT_cs⟩
    rcases hornerVal_le_poly cs with ⟨Q_cs, hQ_cs⟩
    let B : Polynomial ℕ := Polynomial.X + Q_cs + Polynomial.C ((encodeNat c).length + 4)
    refine ⟨T_cs + Polynomial.C 400 * B ^ 2 + Polynomial.C 200, fun st v h10 hcl => ?_⟩
    obtain ⟨s1, t1, e1, s1_8, s1_10, s1_cl, s1_fr, ht1⟩ := hT_cs st v h10 hcl
    obtain ⟨s2, t2, e2, s2_10, s2_0, s2_4, f2, ht2⟩ :=
      exec_copyTo .w10 .w0 .w4 (by decide) (by decide) (by decide) s1
        (s1_cl .w0 rfl (by decide) (by decide)) (s1_cl .w4 rfl (by decide) (by decide))
    obtain ⟨s3, t3, e3, s3_8, s3_1, s3_4, f3, ht3⟩ :=
      exec_moveTo .w8 .w1 .w4 (by decide) (by decide) (by decide) s2
        (by rw [f2 .w1 (by decide) (by decide)]; exact s1_cl .w1 rfl (by decide) (by decide)) s2_4
    obtain ⟨s4, t4, e4, s4_2, s4_0, s4_1, s4_3, s4_4, s4_5, s4_6, s4_7, f4, ht4⟩ :=
      exec_mulW s3
        (by rw [f3 .w2 (by decide) (by decide) (by decide), f2 .w2 (by decide) (by decide)]; exact s1_cl .w2 rfl (by decide) (by decide))
        (by rw [f3 .w3 (by decide) (by decide) (by decide), f2 .w3 (by decide) (by decide)]; exact s1_cl .w3 rfl (by decide) (by decide))
        s3_4
        (by rw [f3 .w5 (by decide) (by decide) (by decide), f2 .w5 (by decide) (by decide)]; exact s1_cl .w5 rfl (by decide) (by decide))
        (by rw [f3 .w6 (by decide) (by decide) (by decide), f2 .w6 (by decide) (by decide)]; exact s1_cl .w6 rfl (by decide) (by decide))
        (by rw [f3 .w7 (by decide) (by decide) (by decide), f2 .w7 (by decide) (by decide)]; exact s1_cl .w7 rfl (by decide) (by decide))
    have s3_0 : s3 .w0 = encodeNat v := by rw [f3 .w0 (by decide) (by decide) (by decide), s2_0, s1_10]
    have s3_1_eq : s3 .w1 = encodeNat (hornerVal cs v) := by rw [s3_1, f2 .w8 (by decide) (by decide), s1_8]
    have s4_2_eq : s4 .w2 = encodeNat (v * hornerVal cs v) := by
      rw [s4_2, s3_0, s3_1_eq, bitsVal_encodeNat, bitsVal_encodeNat]
    have e5 := exec_pushBits .w0 (encodeNat c) s4
    set s5 := Function.update s4 .w0 (encodeNat c ++ s4 .w0)
    have s5_0 : s5 .w0 = encodeNat c := by simp [s5, s4_0]
    have s5_2 : s5 .w2 = encodeNat (v * hornerVal cs v) := by simp [s5, s4_2_eq]
    obtain ⟨s6, t6, e6, s6_8, s6_0, s6_2, s6_4, s6_6, s6_7, f6, ht6⟩ :=
      exec_add .w0 .w2 .w8 .w4 .w6 .w7 (by decide) s5
        (by simp [s5, f4 .w8 rfl, s3_8])
        (by simp [s5, s4_4]) (by simp [s5, s4_6]) (by simp [s5, s4_7])
    refine ⟨s6, _, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 e6)))),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [s6_8, s5_0, s5_2, bitsVal_encodeNat, bitsVal_encodeNat]; rfl
    · rw [f6 .w10 (by decide)]; simp [s5, f4 .w10 rfl, f3 .w10 (by decide) (by decide) (by decide), s2_10, s1_10]
    · intro q hq h8' h10'
      cases q
      all_goals try exact absurd hq (by decide)
      all_goals try exact absurd rfl h8'
      all_goals try exact absurd rfl h10'
      · exact s6_0
      · rw [f6 .w1 (by decide)]; simp [s5, s4_1]
      · exact s6_2
      · rw [f6 .w3 (by decide)]; simp [s5, s4_3]
      · exact s6_4
      · rw [f6 .w5 (by decide)]; simp [s5, s4_5]
      · exact s6_6
      · exact s6_7
      · rw [f6 .w9 (by decide)]; simp [s5, f4 .w9 rfl, f3 .w9 (by decide) (by decide) (by decide),
          f2 .w9 (by decide) (by decide), s1_cl .w9 rfl (by decide) (by decide)]
      · rw [f6 .w11 (by decide)]; simp [s5, f4 .w11 rfl, f3 .w11 (by decide) (by decide) (by decide),
          f2 .w11 (by decide) (by decide), s1_cl .w11 rfl (by decide) (by decide)]
    · intro q hq
      rw [f6 q (AMStack.not_mem_of_isW011_false hq (by decide))]
      simp only [s5, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w0) hq rfl)]
      rw [f4 q (AMStack.isW07_false_of_isW011_false hq),
        f3 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
        f2 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
        s1_fr q hq]
    · have hv_len : (encodeNat v).length ≤ v := encodeNat_length_le_self v
      have hcs_len : (encodeNat (hornerVal cs v)).length ≤ Q_cs.eval v :=
        le_trans (encodeNat_length_le_self _) (hQ_cs v)
      have hprod_len : (encodeNat (v * hornerVal cs v)).length ≤ v + Q_cs.eval v := by
        have := encodeNat_length_mul_le v (hornerVal cs v); omega
      have hB_eval : B.eval v = v + Q_cs.eval v + ((encodeNat c).length + 4) := by
        simp [B]
      rw [s1_10] at ht2
      rw [f2 .w8 (by decide) (by decide), s1_8] at ht3
      rw [s3_0, s3_1_eq] at ht4
      rw [s5_0, s5_2] at ht6
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      rw [hB_eval]
      nlinarith

/- ### Part 3D: AM Verifier Oracle Machine and Proof of `H1` -/

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma unpair_left_le (z : ℕ) : z.unpair.1 ≤ z := by
  simp only [Nat.unpair]
  split_ifs
  · omega
  · exact Nat.sqrt_le_self z

private lemma unpair_right_le (z : ℕ) : z.unpair.2 ≤ z := by
  simp only [Nat.unpair]
  split_ifs
  · exact Nat.sqrt_le_self z
  · omega

private def amQuery (x R Y m j i : ℕ) : ℕ :=
  let N := amN m
  let a := Y % 2 ^ N
  let u_ji := (R / 2 ^ (j * N + i * m)) % 2 ^ m
  let a_i := (a / 2 ^ (i * m)) % 2 ^ m
  let y_ji := (Y / 2 ^ ((j + 1) * N + i * m)) % 2 ^ m
  Nat.pair x (Nat.pair (Nat.xor a_i u_ji) y_ji)

private def amState (x R Y m j i cnt : ℕ) (ok : Bool) : AMStack → List Bool
  | .x_reg => encodeNat x
  | .R_cur => encodeNat (R / 2 ^ (j * amN m + (i + 1) * m))
  | .Y_cur => encodeNat (Y / 2 ^ ((j + 1) * amN m + (i + 1) * m))
  | .a_orig => encodeNat (Y % 2 ^ amN m)
  | .a_cur => encodeNat ((Y % 2 ^ amN m) / 2 ^ ((i + 1) * m))
  | .m_reg => encodeNat m
  | .s_reg => encodeNat (amS m)
  | .t_reg => encodeNat (amT m)
  | .j_rem => encodeNat (amK m - j)
  | .i_rem => encodeNat (amT m - i)
  | .cnt_ok => encodeNat cnt
  | .all_ok => if ok then [true] else []
  | .arg => encodeNat (amQuery x R Y m j i)
  | _ => []

private def prepQueryW : PureCmd AMStack :=
  .seq (copyToCmd .m_reg .w0 .w4)
    (.seq (sliceCmd .a_cur .w0 .w8 .w3 .w4 .w7)
      (.seq (copyToCmd .m_reg .w0 .w4)
        (.seq (sliceCmd .R_cur .w0 .w9 .w3 .w4 .w7)
          (.seq (xorCmd .w8 .w9 .w11 .w4 .w7)
            (.seq (copyToCmd .m_reg .w0 .w4)
              (.seq (sliceCmd .Y_cur .w0 .w9 .w3 .w4 .w7)
                (.seq (moveToCmd .w11 .w8 .w4)
                  (.seq pairW
                    (.seq (moveToCmd .w10 .w9 .w4)
                      (.seq (copyToCmd .x_reg .w8 .w4)
                        (.seq pairW (moveToCmd .w10 .arg .w4))))))))))))

private lemma exec_prepQueryW (st : AMStack → List Bool) (x m A U W B : ℕ)
    (hx : st .x_reg = encodeNat x) (hm : st .m_reg = encodeNat m)
    (hA : st .a_cur = encodeNat A) (hU : st .R_cur = encodeNat U) (hW : st .Y_cur = encodeNat W)
    (harg : st .arg = [])
    (hclean : ∀ s, s.isW011 = true → st s = [])
    (hxB : (encodeNat x).length ≤ B) (hAB : (encodeNat A).length ≤ B)
    (hUB : (encodeNat U).length ≤ B) (hWB : (encodeNat W).length ≤ B) :
    ∃ st' t, Exec prepQueryW st st' t ∧
      st' .a_cur = encodeNat (A / 2 ^ m) ∧
      st' .R_cur = encodeNat (U / 2 ^ m) ∧
      st' .Y_cur = encodeNat (W / 2 ^ m) ∧
      st' .arg = encodeNat (Nat.pair x (Nat.pair (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m))) ∧
      (∀ s, s.isW011 = true → st' s = []) ∧
      (∀ s, s.isW011 = false → s ≠ .a_cur → s ≠ .R_cur → s ≠ .Y_cur → s ≠ .arg → st' s = st s) ∧
      t ≤ 10000 * (B + m + 4) ^ 2 := by
  have hAm_len : (encodeNat (A % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt A (by positivity))
  have hUm_len : (encodeNat (U % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt U (by positivity))
  have hWm_len : (encodeNat (W % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt W (by positivity))
  have hxor_len : (encodeNat (Nat.xor (A % 2 ^ m) (U % 2 ^ m))).length ≤ m := by
    have := encodeNat_length_xor_le (A % 2 ^ m) (U % 2 ^ m); omega
  have hp1_len : (encodeNat (Nat.pair (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m))).length ≤ 2 * m + 2 := by
    have := encodeNat_length_pair_le (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m); omega
  have hp2_len : (encodeNat (Nat.pair x (Nat.pair (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m)))).length ≤
      2 * B + 4 * m + 6 := by
    have := encodeNat_length_pair_le x (Nat.pair (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m)); omega
  have hm_len : (encodeNat m).length ≤ m := encodeNat_length_le_self m
  obtain ⟨s1, t1, e1, s1_m, s1_0, s1_4, f1, ht1⟩ :=
    exec_copyTo .m_reg .w0 .w4 (by decide) (by decide) (by decide) st (hclean .w0 rfl) (hclean .w4 rfl)
  obtain ⟨s2, t2, e2, s2_a, s2_8, s2_0, s2_3, s2_4, s2_7, f2, ht2⟩ :=
    exec_slice .a_cur .w0 .w8 .w3 .w4 .w7 (by decide) s1 A m
      (by rw [f1 .a_cur (by decide) (by decide)]; exact hA) (by rw [s1_0, hm])
      (by rw [f1 .w8 (by decide) (by decide)]; exact hclean .w8 rfl)
      (by rw [f1 .w3 (by decide) (by decide)]; exact hclean .w3 rfl) s1_4
      (by rw [f1 .w7 (by decide) (by decide)]; exact hclean .w7 rfl)
  obtain ⟨s3, t3, e3, s3_m, s3_0, s3_4, f3, ht3⟩ :=
    exec_copyTo .m_reg .w0 .w4 (by decide) (by decide) (by decide) s2 s2_0 s2_4
  obtain ⟨s4, t4, e4, s4_R, s4_9, s4_0, s4_3, s4_4, s4_7, f4, ht4⟩ :=
    exec_slice .R_cur .w0 .w9 .w3 .w4 .w7 (by decide) s3 U m
      (by rw [f3 .R_cur (by decide) (by decide), f2 .R_cur (by decide), f1 .R_cur (by decide) (by decide)]; exact hU)
      (by rw [s3_0, f2 .m_reg (by decide), s1_m, hm])
      (by rw [f3 .w9 (by decide) (by decide), f2 .w9 (by decide), f1 .w9 (by decide) (by decide)]; exact hclean .w9 rfl)
      (by rw [f3 .w3 (by decide) (by decide)]; exact s2_3) s3_4
      (by rw [f3 .w7 (by decide) (by decide)]; exact s2_7)
  have s4_8 : s4 .w8 = encodeNat (A % 2 ^ m) := by
    rw [f4 .w8 (by decide), f3 .w8 (by decide) (by decide)]; exact s2_8
  obtain ⟨s5, t5, e5, s5_11, s5_8, s5_9, s5_4, s5_7, f5, ht5⟩ :=
    exec_xor .w8 .w9 .w11 .w4 .w7 (by decide) s4
      (by rw [f4 .w11 (by decide), f3 .w11 (by decide) (by decide), f2 .w11 (by decide), f1 .w11 (by decide) (by decide)]
          exact hclean .w11 rfl) s4_4 s4_7
  have s5_11_eq : s5 .w11 = encodeNat (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) := by
    rw [s5_11, s4_8, s4_9, bitsVal_encodeNat, bitsVal_encodeNat]
  obtain ⟨s6, t6, e6, s6_m, s6_0, s6_4, f6, ht6⟩ :=
    exec_copyTo .m_reg .w0 .w4 (by decide) (by decide) (by decide) s5
      (by rw [f5 .w0 (by decide)]; exact s4_0) s5_4
  obtain ⟨s7, t7, e7, s7_Y, s7_9, s7_0, s7_3, s7_4, s7_7, f7, ht7⟩ :=
    exec_slice .Y_cur .w0 .w9 .w3 .w4 .w7 (by decide) s6 W m
      (by rw [f6 .Y_cur (by decide) (by decide), f5 .Y_cur (by decide), f4 .Y_cur (by decide),
            f3 .Y_cur (by decide) (by decide), f2 .Y_cur (by decide), f1 .Y_cur (by decide) (by decide)]
          exact hW)
      (by rw [s6_0, f5 .m_reg (by decide), f4 .m_reg (by decide), s3_m, f2 .m_reg (by decide), s1_m, hm])
      (by rw [f6 .w9 (by decide) (by decide)]; exact s5_9)
      (by rw [f6 .w3 (by decide) (by decide), f5 .w3 (by decide)]; exact s4_3) s6_4
      (by rw [f6 .w7 (by decide) (by decide)]; exact s5_7)
  obtain ⟨s8, t8, e8, s8_11, s8_8, s8_4, f8, ht8⟩ :=
    exec_moveTo .w11 .w8 .w4 (by decide) (by decide) (by decide) s7
      (by rw [f7 .w8 (by decide), f6 .w8 (by decide) (by decide)]; exact s5_8) s7_4
  have s8_8_eq : s8 .w8 = encodeNat (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) := by
    rw [s8_8, f7 .w11 (by decide), f6 .w11 (by decide) (by decide), s5_11_eq]
  have s8_9_eq : s8 .w9 = encodeNat (W % 2 ^ m) := by
    rw [f8 .w9 (by decide) (by decide) (by decide)]; exact s7_9
  have s8_cl : ∀ q, q.isW011 = true → q ≠ .w8 → q ≠ .w9 → q ≠ .w11 → s8 q = [] := by
    intro q hq h8' h9' h11'
    cases q
    all_goals try exact absurd hq (by decide)
    all_goals try exact absurd rfl h8'
    all_goals try exact absurd rfl h9'
    all_goals try exact absurd rfl h11'
    · rw [f8 .w0 (by decide) (by decide) (by decide)]; exact s7_0
    · rw [f8 .w1 (by decide) (by decide) (by decide), f7 .w1 (by decide), f6 .w1 (by decide) (by decide),
        f5 .w1 (by decide), f4 .w1 (by decide), f3 .w1 (by decide) (by decide), f2 .w1 (by decide),
        f1 .w1 (by decide) (by decide)]; exact hclean .w1 rfl
    · rw [f8 .w2 (by decide) (by decide) (by decide), f7 .w2 (by decide), f6 .w2 (by decide) (by decide),
        f5 .w2 (by decide), f4 .w2 (by decide), f3 .w2 (by decide) (by decide), f2 .w2 (by decide),
        f1 .w2 (by decide) (by decide)]; exact hclean .w2 rfl
    · rw [f8 .w3 (by decide) (by decide) (by decide)]; exact s7_3
    · exact s8_4
    · rw [f8 .w5 (by decide) (by decide) (by decide), f7 .w5 (by decide), f6 .w5 (by decide) (by decide),
        f5 .w5 (by decide), f4 .w5 (by decide), f3 .w5 (by decide) (by decide), f2 .w5 (by decide),
        f1 .w5 (by decide) (by decide)]; exact hclean .w5 rfl
    · rw [f8 .w6 (by decide) (by decide) (by decide), f7 .w6 (by decide), f6 .w6 (by decide) (by decide),
        f5 .w6 (by decide), f4 .w6 (by decide), f3 .w6 (by decide) (by decide), f2 .w6 (by decide),
        f1 .w6 (by decide) (by decide)]; exact hclean .w6 rfl
    · rw [f8 .w7 (by decide) (by decide) (by decide)]; exact s7_7
    · rw [f8 .w10 (by decide) (by decide) (by decide), f7 .w10 (by decide), f6 .w10 (by decide) (by decide),
        f5 .w10 (by decide), f4 .w10 (by decide), f3 .w10 (by decide) (by decide), f2 .w10 (by decide),
        f1 .w10 (by decide) (by decide)]; exact hclean .w10 rfl
  obtain ⟨s9, t9, e9, s9_10, s9_11, s9_cl, f9, ht9⟩ := exec_pairW s8 _ _ s8_8_eq s8_9_eq s8_cl
  obtain ⟨s10, t10, e10, s10_10, s10_9, s10_4, f10, ht10⟩ :=
    exec_moveTo .w10 .w9 .w4 (by decide) (by decide) (by decide) s9
      (s9_cl .w9 rfl (by decide) (by decide)) (s9_cl .w4 rfl (by decide) (by decide))
  obtain ⟨s11, t11, e11, s11_x, s11_8, s11_4, f11, ht11⟩ :=
    exec_copyTo .x_reg .w8 .w4 (by decide) (by decide) (by decide) s10
      (by rw [f10 .w8 (by decide) (by decide) (by decide)]; exact s9_cl .w8 rfl (by decide) (by decide)) s10_4
  have s11_8_eq : s11 .w8 = encodeNat x := by
    rw [s11_8, f10 .x_reg (by decide) (by decide) (by decide), f9 .x_reg rfl,
      f8 .x_reg (by decide) (by decide) (by decide), f7 .x_reg (by decide),
      f6 .x_reg (by decide) (by decide), f5 .x_reg (by decide), f4 .x_reg (by decide),
      f3 .x_reg (by decide) (by decide), f2 .x_reg (by decide), f1 .x_reg (by decide) (by decide), hx]
  have s11_9_eq : s11 .w9 = encodeNat (Nat.pair (Nat.xor (A % 2 ^ m) (U % 2 ^ m)) (W % 2 ^ m)) := by
    rw [f11 .w9 (by decide) (by decide), s10_9, s9_10]
  have s11_11 : s11 .w11 = [] := by
    rw [f11 .w11 (by decide) (by decide), f10 .w11 (by decide) (by decide) (by decide), s9_11, s8_11]
  have s11_cl : ∀ q, q.isW011 = true → q ≠ .w8 → q ≠ .w9 → q ≠ .w11 → s11 q = [] := by
    intro q hq h8' h9' h11'
    by_cases h4' : q = .w4
    · subst h4'; exact s11_4
    · rw [f11 q h8' h4']
      by_cases h10' : q = .w10
      · subst h10'; exact s10_10
      · rw [f10 q h10' h9' h4']; exact s9_cl q hq h10' h11'
  obtain ⟨s12, t12, e12, s12_10, s12_11, s12_cl, f12, ht12⟩ := exec_pairW s11 _ _ s11_8_eq s11_9_eq s11_cl
  obtain ⟨s13, t13, e13, s13_10, s13_arg, s13_4, f13, ht13⟩ :=
    exec_moveTo .w10 .arg .w4 (by decide) (by decide) (by decide) s12
      (by rw [f12 .arg rfl, f11 .arg (by decide) (by decide), f10 .arg (by decide) (by decide) (by decide),
            f9 .arg rfl, f8 .arg (by decide) (by decide) (by decide), f7 .arg (by decide),
            f6 .arg (by decide) (by decide), f5 .arg (by decide), f4 .arg (by decide),
            f3 .arg (by decide) (by decide), f2 .arg (by decide), f1 .arg (by decide) (by decide)]
          exact harg)
      (s12_cl .w4 rfl (by decide) (by decide))
  refine ⟨s13, _,
    Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6
      (Exec.seq e7 (Exec.seq e8 (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 (Exec.seq e12 e13))))))))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f13 .a_cur (by decide) (by decide) (by decide), f12 .a_cur rfl, f11 .a_cur (by decide) (by decide),
      f10 .a_cur (by decide) (by decide) (by decide), f9 .a_cur rfl, f8 .a_cur (by decide) (by decide) (by decide),
      f7 .a_cur (by decide), f6 .a_cur (by decide) (by decide), f5 .a_cur (by decide),
      f4 .a_cur (by decide), f3 .a_cur (by decide) (by decide)]; exact s2_a
  · rw [f13 .R_cur (by decide) (by decide) (by decide), f12 .R_cur rfl, f11 .R_cur (by decide) (by decide),
      f10 .R_cur (by decide) (by decide) (by decide), f9 .R_cur rfl, f8 .R_cur (by decide) (by decide) (by decide),
      f7 .R_cur (by decide), f6 .R_cur (by decide) (by decide), f5 .R_cur (by decide)]; exact s4_R
  · rw [f13 .Y_cur (by decide) (by decide) (by decide), f12 .Y_cur rfl, f11 .Y_cur (by decide) (by decide),
      f10 .Y_cur (by decide) (by decide) (by decide), f9 .Y_cur rfl, f8 .Y_cur (by decide) (by decide) (by decide)]
    exact s7_Y
  · rw [s13_arg, s12_10]
  · intro q hq
    by_cases h10' : q = .w10
    · subst h10'; exact s13_10
    · by_cases h4' : q = .w4
      · subst h4'; exact s13_4
      · rw [f13 q h10' (AMStack.ne_of_isW011_false (t := q) rfl hq).symm h4']
        by_cases h11' : q = .w11
        · subst h11'; rw [s12_11, s11_11]
        · exact s12_cl q hq h10' h11'
  · intro q hq ha hR hY harg'
    rw [f13 q (AMStack.ne_of_isW011_false hq rfl) harg' (AMStack.ne_of_isW011_false hq rfl),
      f12 q hq,
      f11 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f10 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f9 q hq,
      f8 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f7 q (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
               rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
               · exact hY rfl
               all_goals exact absurd hq (by decide)),
      f6 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f5 q (AMStack.not_mem_of_isW011_false hq (by decide)),
      f4 q (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
               rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
               · exact hR rfl
               all_goals exact absurd hq (by decide)),
      f3 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f2 q (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
               rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
               · exact ha rfl
               all_goals exact absurd hq (by decide)),
      f1 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
  · rw [hm] at ht1
    rw [f2 .m_reg (by decide), s1_m, hm] at ht3
    rw [s4_8, s4_9] at ht5
    rw [f5 .m_reg (by decide), f4 .m_reg (by decide), s3_m, f2 .m_reg (by decide), s1_m, hm] at ht6
    rw [f7 .w11 (by decide), f6 .w11 (by decide) (by decide), s5_11_eq] at ht8
    rw [s9_10] at ht10
    rw [f10 .x_reg (by decide) (by decide) (by decide), f9 .x_reg rfl,
      f8 .x_reg (by decide) (by decide) (by decide), f7 .x_reg (by decide),
      f6 .x_reg (by decide) (by decide), f5 .x_reg (by decide), f4 .x_reg (by decide),
      f3 .x_reg (by decide) (by decide), f2 .x_reg (by decide), f1 .x_reg (by decide) (by decide), hx] at ht11
    rw [s12_10] at ht13
    nlinarith

private def amInitUnpack : PureCmd AMStack :=
  .seq (moveToCmd .k₀ .w10 .w4)
    (.seq unpairW
      (.seq (moveToCmd .w8 .x_reg .w4)
        (.seq (moveToCmd .w9 .w10 .w4)
          (.seq unpairW
            (.seq (moveToCmd .w8 .R_cur .w4)
              (.seq (moveToCmd .w9 .Y_cur .w4)
                (.seq (copyToCmd .x_reg .w0 .w4)
                  (lenCmd .w0 .w10 .w4 .w7))))))))

private def amInitHorner (p : Polynomial ℕ) : PureCmd AMStack :=
  .seq (hornerW (polyCoeffs p))
    (.seq (drainCmd .w10)
      (.seq (copyToCmd .w8 .m_reg .w4)
        (.seq (moveToCmd .w8 .w10 .w4)
          (.seq (hornerW [24, 6])
            (.seq (moveToCmd .w8 .s_reg .w4)
              (.seq (hornerW [48, 12])
                (.seq (copyToCmd .w8 .t_reg .w4)
                  (.seq (moveToCmd .w8 .i_rem .w4)
                    (.seq (hornerW [12, 12])
                      (.seq (moveToCmd .w8 .j_rem .w4)
                        (.seq (hornerW [0, 48, 12])
                          (.seq (drainCmd .w10)
                            (moveToCmd .w8 .w0 .w4)))))))))))))

private def amInitSlice : PureCmd AMStack :=
  .seq (sliceCmd .Y_cur .w0 .a_orig .w3 .w4 .w7)
    (.seq (copyToCmd .a_orig .a_cur .w4)
      (.seq (.push .all_ok true) prepQueryW))

private def amInitW (p : Polynomial ℕ) : PureCmd AMStack :=
  .seq amInitUnpack (.seq (amInitHorner p) amInitSlice)

private lemma exec_amInitUnpack (z : ℕ) :
    let x := z.unpair.1
    let R := z.unpair.2.unpair.1
    let Y := z.unpair.2.unpair.2
    let L := (encodeNat x).length
    let n := (encodeNat z).length
    ∃ s9 t, Exec amInitUnpack (Function.update (fun _ => []) .k₀ (encodeNat z)) s9 t ∧
      s9 .x_reg = encodeNat x ∧ s9 .R_cur = encodeNat R ∧ s9 .Y_cur = encodeNat Y ∧
      s9 .w10 = encodeNat L ∧
      (∀ q, q ≠ .x_reg → q ≠ .R_cur → q ≠ .Y_cur → q ≠ .w10 → s9 q = []) ∧
      t ≤ 6000 * (n + 4) ^ 3 := by
  intro x R Y L n
  set z2 := z.unpair.2
  have hx_len : (encodeNat x).length ≤ n := encodeNat_length_le_of_le (unpair_left_le z)
  have hz2_len : (encodeNat z2).length ≤ n := encodeNat_length_le_of_le (unpair_right_le z)
  have hR_len : (encodeNat R).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_left_le z2) (unpair_right_le z))
  have hY_len : (encodeNat Y).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_right_le z2) (unpair_right_le z))
  set s0 : AMStack → List Bool := Function.update (fun _ => []) .k₀ (encodeNat z)
  obtain ⟨s1, t1, e1, s1_k0, s1_10, s1_4, f1, ht1⟩ :=
    exec_moveTo .k₀ .w10 .w4 (by decide) (by decide) (by decide) s0 (by simp [s0]) (by simp [s0])
  have s1_10_eq : s1 .w10 = encodeNat z := by rw [s1_10]; simp [s0]
  have s1_nil : ∀ q, q ≠ .w10 → s1 q = [] := by
    intro q hq
    by_cases h0 : q = .k₀
    · subst h0; exact s1_k0
    · by_cases h4 : q = .w4
      · subst h4; exact s1_4
      · rw [f1 q h0 hq h4]; simp [s0, h0]
  obtain ⟨s2, t2, e2, s2_8, s2_9, s2_cl, f2, ht2⟩ :=
    exec_unpairW s1 z s1_10_eq (fun q _ h10' => s1_nil q h10')
  obtain ⟨s3, t3, e3, s3_8, s3_x, s3_4, f3, ht3⟩ :=
    exec_moveTo .w8 .x_reg .w4 (by decide) (by decide) (by decide) s2
      (by rw [f2 .x_reg rfl]; exact s1_nil .x_reg (by decide)) (s2_cl .w4 rfl (by decide) (by decide))
  obtain ⟨s4, t4, e4, s4_9, s4_10, s4_4, f4, ht4⟩ :=
    exec_moveTo .w9 .w10 .w4 (by decide) (by decide) (by decide) s3
      (by rw [f3 .w10 (by decide) (by decide) (by decide)]; exact s2_cl .w10 rfl (by decide) (by decide)) s3_4
  have s4_10_eq : s4 .w10 = encodeNat z2 := by rw [s4_10, f3 .w9 (by decide) (by decide) (by decide), s2_9]
  have s4_x : s4 .x_reg = encodeNat x := by rw [f4 .x_reg (by decide) (by decide) (by decide), s3_x, s2_8]
  have s4_nil : ∀ q, q ≠ .x_reg → q ≠ .w10 → s4 q = [] := by
    intro q hxq h10q
    by_cases h9q : q = .w9
    · subst h9q; exact s4_9
    · by_cases h4q : q = .w4
      · subst h4q; exact s4_4
      · rw [f4 q h9q h10q h4q]
        by_cases h8q : q = .w8
        · subst h8q; exact s3_8
        · rw [f3 q h8q hxq h4q]
          cases hq11 : q.isW011
          · rw [f2 q hq11]; exact s1_nil q h10q
          · exact s2_cl q hq11 h8q h9q
  obtain ⟨s5, t5, e5, s5_8, s5_9, s5_cl, f5, ht5⟩ :=
    exec_unpairW s4 z2 s4_10_eq (fun q hq h10' => s4_nil q (AMStack.ne_of_isW011_false (s := .x_reg) (t := q) rfl hq).symm h10')
  obtain ⟨s6, t6, e6, s6_8, s6_R, s6_4, f6, ht6⟩ :=
    exec_moveTo .w8 .R_cur .w4 (by decide) (by decide) (by decide) s5
      (by rw [f5 .R_cur rfl]; exact s4_nil .R_cur (by decide) (by decide))
      (s5_cl .w4 rfl (by decide) (by decide))
  obtain ⟨s7, t7, e7, s7_9, s7_Y, s7_4, f7, ht7⟩ :=
    exec_moveTo .w9 .Y_cur .w4 (by decide) (by decide) (by decide) s6
      (by rw [f6 .Y_cur (by decide) (by decide) (by decide), f5 .Y_cur rfl]; exact s4_nil .Y_cur (by decide) (by decide))
      s6_4
  have s7_x : s7 .x_reg = encodeNat x := by
    rw [f7 .x_reg (by decide) (by decide) (by decide), f6 .x_reg (by decide) (by decide) (by decide),
      f5 .x_reg rfl, s4_x]
  have s7_R : s7 .R_cur = encodeNat R := by rw [f7 .R_cur (by decide) (by decide) (by decide), s6_R, s5_8]
  have s7_Y_eq : s7 .Y_cur = encodeNat Y := by rw [s7_Y, f6 .w9 (by decide) (by decide) (by decide), s5_9]
  have s7_nil : ∀ q, q ≠ .x_reg → q ≠ .R_cur → q ≠ .Y_cur → s7 q = [] := by
    intro q hxq hRq hYq
    by_cases h9q : q = .w9
    · subst h9q; exact s7_9
    · by_cases h4q : q = .w4
      · subst h4q; exact s7_4
      · rw [f7 q h9q hYq h4q]
        by_cases h8q : q = .w8
        · subst h8q; exact s6_8
        · rw [f6 q h8q hRq h4q]
          cases hq11 : q.isW011
          · rw [f5 q hq11]; exact s4_nil q hxq (AMStack.ne_of_isW011_false hq11 rfl)
          · exact s5_cl q hq11 h8q h9q
  obtain ⟨s8, t8, e8, s8_x, s8_0, s8_4, f8, ht8⟩ :=
    exec_copyTo .x_reg .w0 .w4 (by decide) (by decide) (by decide) s7
      (s7_nil .w0 (by decide) (by decide) (by decide)) (s7_nil .w4 (by decide) (by decide) (by decide))
  obtain ⟨s9, t9, e9, s9_0, s9_10, s9_4, s9_7, f9, ht9⟩ :=
    exec_len .w0 .w10 .w4 .w7 (by decide) s8
      (by rw [f8 .w10 (by decide) (by decide)]; exact s7_nil .w10 (by decide) (by decide) (by decide))
      s8_4
      (by rw [f8 .w7 (by decide) (by decide)]; exact s7_nil .w7 (by decide) (by decide) (by decide))
  refine ⟨s9, _, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5
    (Exec.seq e6 (Exec.seq e7 (Exec.seq e8 e9))))))),
    by rw [f9 .x_reg (by decide), s8_x, s7_x],
    by rw [f9 .R_cur (by decide), f8 .R_cur (by decide) (by decide), s7_R],
    by rw [f9 .Y_cur (by decide), f8 .Y_cur (by decide) (by decide), s7_Y_eq],
    by rw [s9_10, s8_0, s7_x],
    fun q hxq hRq hYq h10q => by
      by_cases h0q : q = .w0
      · subst h0q; exact s9_0
      · by_cases h4q : q = .w4
        · subst h4q; exact s9_4
        · by_cases h7q : q = .w7
          · subst h7q; exact s9_7
          · rw [f9 q (by simp [h0q, h10q, h4q, h7q]), f8 q h0q h4q]; exact s7_nil q hxq hRq hYq,
    ?_⟩
  simp only [s0, Function.update_self] at ht1
  rw [s2_8] at ht3
  rw [f3 .w9 (by decide) (by decide) (by decide), s2_9] at ht4
  rw [s5_8] at ht6
  rw [f6 .w9 (by decide) (by decide) (by decide), s5_9] at ht7
  rw [s7_x] at ht8
  rw [s8_0, s7_x] at ht9
  have h1 : (encodeNat z2).length + 4 ≤ n + 4 := by omega
  have h2 : ((encodeNat z2).length + 4) ^ 3 ≤ (n + 4) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (24 * L + 40) * L + 1 ≤ 100 * (n + 4) ^ 3 := by
    have ha : (24 * L + 40) * L ≤ 24 * (n + 4) * (n + 4) := Nat.mul_le_mul (by omega) (by omega)
    have hb : (n + 4) * (n + 4) ≤ (n + 4) ^ 3 := by rw [pow_succ, sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hc : 1 ≤ (n + 4) ^ 3 := Nat.one_le_pow 3 (n + 4) (by omega)
    rw [mul_assoc] at ha; omega
  have h4 : n + 4 ≤ (n + 4) ^ 3 := by
    have : (n + 4) ^ 1 ≤ (n + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  dsimp only [x, z2, R, Y, L, n] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 hx_len hz2_len hR_len hY_len h2 h3 h4 ⊢
  omega

private lemma exec_amInitHorner (p : Polynomial ℕ) :
    ∃ T : Polynomial ℕ, ∀ (s9 : AMStack → List Bool) (L n : ℕ),
      let m := p.eval L
      L ≤ n → s9 .w10 = encodeNat L →
      (∀ q, q.isW011 = true → q ≠ .w10 → s9 q = []) →
      s9 .m_reg = [] → s9 .s_reg = [] → s9 .t_reg = [] → s9 .i_rem = [] → s9 .j_rem = [] →
      ∃ s23 t, Exec (amInitHorner p) s9 s23 t ∧
        s23 .m_reg = encodeNat m ∧ s23 .s_reg = encodeNat (amS m) ∧ s23 .t_reg = encodeNat (amT m) ∧
        s23 .i_rem = encodeNat (amT m) ∧ s23 .j_rem = encodeNat (amK m) ∧ s23 .w0 = encodeNat (amN m) ∧
        (∀ q, q.isW011 = true → q ≠ .w0 → s23 q = []) ∧
        (∀ q, q.isW011 = false → q ≠ .m_reg → q ≠ .s_reg → q ≠ .t_reg → q ≠ .i_rem → q ≠ .j_rem → s23 q = s9 q) ∧
        t ≤ T.eval n := by
  obtain ⟨Tp, hTp⟩ := exec_hornerW (polyCoeffs p)
  obtain ⟨Ts, hTs⟩ := exec_hornerW [24, 6]
  obtain ⟨Tt, hTt⟩ := exec_hornerW [48, 12]
  obtain ⟨Tk, hTk⟩ := exec_hornerW [12, 12]
  obtain ⟨TN, hTN⟩ := exec_hornerW [0, 48, 12]
  let P_N : Polynomial ℕ := Polynomial.C 12 * (p + Polynomial.C 4) * p
  let T : Polynomial ℕ :=
    Tp + (Ts + Tt + Tk + TN).comp p + Polynomial.C 1000 * (Polynomial.X + p + P_N + Polynomial.C 4)
  refine ⟨T, fun s9 L n hLn hw10 hcl hm0 hs0 ht0 hi0 hj0 => ?_⟩
  set m := p.eval L
  have hm_le : m ≤ p.eval n := poly_eval_mono p hLn
  obtain ⟨s10, t10, e10, s10_8, s10_10, s10_cl, f10, ht10⟩ := hTp s9 L hw10 hcl
  have s10_8_eq : s10 .w8 = encodeNat m := by rw [s10_8, hornerVal_eq_eval]
  have e11 := exec_drain .w10 s10
  set s11 := Function.update s10 .w10 []
  obtain ⟨s12, t12, e12, s12_8, s12_m, s12_4, f12, ht12⟩ :=
    exec_copyTo .w8 .m_reg .w4 (by decide) (by decide) (by decide) s11
      (by simp [s11, f10 .m_reg rfl, hm0]) (by simp [s11, s10_cl .w4 rfl (by decide) (by decide)])
  obtain ⟨s13, t13, e13, s13_8, s13_10, s13_4, f13, ht13⟩ :=
    exec_moveTo .w8 .w10 .w4 (by decide) (by decide) (by decide) s12
      (by rw [f12 .w10 (by decide) (by decide)]; simp [s11]) s12_4
  have s13_10_eq : s13 .w10 = encodeNat m := by rw [s13_10, s12_8]; simp [s11, s10_8_eq]
  have s13_cl : ∀ q, q.isW011 = true → q ≠ .w10 → s13 q = [] := by
    intro q hq h10q
    by_cases h8q : q = .w8; · subst h8q; exact s13_8
    by_cases h4q : q = .w4; · subst h4q; exact s13_4
    rw [f13 q h8q h10q h4q, f12 q (AMStack.ne_of_isW011_false (s := .m_reg) (t := q) rfl hq).symm h4q]
    simp only [s11, Function.update_of_ne h10q]
    exact s10_cl q hq h8q h10q
  have s13_fr : ∀ q, q.isW011 = false → q ≠ .m_reg → s13 q = s9 q := by
    intro q hq hmq
    rw [f13 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f12 q hmq (AMStack.ne_of_isW011_false hq rfl)]
    simp only [s11, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w10) hq rfl), f10 q hq]
  have s13_m : s13 .m_reg = encodeNat m := by
    rw [f13 .m_reg (by decide) (by decide) (by decide), s12_m]; simp [s11, s10_8_eq]
  obtain ⟨s14, t14, e14, s14_8, s14_10, s14_cl, f14, ht14⟩ := hTs s13 m s13_10_eq s13_cl
  have s14_8_eq : s14 .w8 = encodeNat (amS m) := by rw [s14_8]; congr 1; simp [hornerVal, amS]; omega
  obtain ⟨s15, t15, e15, s15_8, s15_s, s15_4, f15, ht15⟩ :=
    exec_moveTo .w8 .s_reg .w4 (by decide) (by decide) (by decide) s14
      (by rw [f14 .s_reg rfl, s13_fr .s_reg rfl (by decide)]; exact hs0) (s14_cl .w4 rfl (by decide) (by decide))
  have s15_10 : s15 .w10 = encodeNat m := by rw [f15 .w10 (by decide) (by decide) (by decide), s14_10]
  have s15_cl : ∀ q, q.isW011 = true → q ≠ .w10 → s15 q = [] := by
    intro q hq h10q
    by_cases h8q : q = .w8; · subst h8q; exact s15_8
    by_cases h4q : q = .w4; · subst h4q; exact s15_4
    rw [f15 q h8q (AMStack.ne_of_isW011_false (s := .s_reg) (t := q) rfl hq).symm h4q]; exact s14_cl q hq h8q h10q
  obtain ⟨s16, t16, e16, s16_8, s16_10, s16_cl, f16, ht16⟩ := hTt s15 m s15_10 s15_cl
  have s16_8_eq : s16 .w8 = encodeNat (amT m) := by rw [s16_8]; congr 1; simp [hornerVal, amT, amS]; omega
  obtain ⟨s17, t17, e17, s17_8, s17_t, s17_4, f17, ht17⟩ :=
    exec_copyTo .w8 .t_reg .w4 (by decide) (by decide) (by decide) s16
      (by rw [f16 .t_reg rfl, f15 .t_reg (by decide) (by decide) (by decide), f14 .t_reg rfl,
            s13_fr .t_reg rfl (by decide)]; exact ht0) (s16_cl .w4 rfl (by decide) (by decide))
  obtain ⟨s18, t18, e18, s18_8, s18_i, s18_4, f18, ht18⟩ :=
    exec_moveTo .w8 .i_rem .w4 (by decide) (by decide) (by decide) s17
      (by rw [f17 .i_rem (by decide) (by decide), f16 .i_rem rfl, f15 .i_rem (by decide) (by decide) (by decide),
            f14 .i_rem rfl, s13_fr .i_rem rfl (by decide)]; exact hi0) s17_4
  have s18_10 : s18 .w10 = encodeNat m := by
    rw [f18 .w10 (by decide) (by decide) (by decide), f17 .w10 (by decide) (by decide), s16_10]
  have s18_cl : ∀ q, q.isW011 = true → q ≠ .w10 → s18 q = [] := by
    intro q hq h10q
    by_cases h8q : q = .w8; · subst h8q; exact s18_8
    by_cases h4q : q = .w4; · subst h4q; exact s18_4
    rw [f18 q h8q (AMStack.ne_of_isW011_false (s := .i_rem) (t := q) rfl hq).symm h4q,
      f17 q (AMStack.ne_of_isW011_false (s := .t_reg) (t := q) rfl hq).symm h4q]
    exact s16_cl q hq h8q h10q
  obtain ⟨s19, t19, e19, s19_8, s19_10, s19_cl, f19, ht19⟩ := hTk s18 m s18_10 s18_cl
  have s19_8_eq : s19 .w8 = encodeNat (amK m) := by rw [s19_8]; congr 1; simp [hornerVal, amK]; omega
  obtain ⟨s20, t20, e20, s20_8, s20_j, s20_4, f20, ht20⟩ :=
    exec_moveTo .w8 .j_rem .w4 (by decide) (by decide) (by decide) s19
      (by rw [f19 .j_rem rfl, f18 .j_rem (by decide) (by decide) (by decide), f17 .j_rem (by decide) (by decide),
            f16 .j_rem rfl, f15 .j_rem (by decide) (by decide) (by decide), f14 .j_rem rfl,
            s13_fr .j_rem rfl (by decide)]; exact hj0) (s19_cl .w4 rfl (by decide) (by decide))
  have s20_10 : s20 .w10 = encodeNat m := by rw [f20 .w10 (by decide) (by decide) (by decide), s19_10]
  have s20_cl : ∀ q, q.isW011 = true → q ≠ .w10 → s20 q = [] := by
    intro q hq h10q
    by_cases h8q : q = .w8; · subst h8q; exact s20_8
    by_cases h4q : q = .w4; · subst h4q; exact s20_4
    rw [f20 q h8q (AMStack.ne_of_isW011_false (s := .j_rem) (t := q) rfl hq).symm h4q]; exact s19_cl q hq h8q h10q
  obtain ⟨s21, t21, e21, s21_8, s21_10, s21_cl, f21, ht21⟩ := hTN s20 m s20_10 s20_cl
  have s21_8_eq : s21 .w8 = encodeNat (amN m) := by rw [s21_8]; congr 1; simp [hornerVal, amN, amT, amS]; ring
  have e22 := exec_drain .w10 s21
  set s22 := Function.update s21 .w10 []
  obtain ⟨s23, t23, e23, s23_8, s23_0, s23_4, f23, ht23⟩ :=
    exec_moveTo .w8 .w0 .w4 (by decide) (by decide) (by decide) s22
      (by simp [s22, s21_cl .w0 rfl (by decide) (by decide)])
      (by simp [s22, s21_cl .w4 rfl (by decide) (by decide)])
  refine ⟨s23, _,
    Exec.seq e10 (Exec.seq e11 (Exec.seq e12 (Exec.seq e13 (Exec.seq e14 (Exec.seq e15 (Exec.seq e16
      (Exec.seq e17 (Exec.seq e18 (Exec.seq e19 (Exec.seq e20 (Exec.seq e21 (Exec.seq e22 e23)))))))))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f23 .m_reg (by decide) (by decide) (by decide)]
    simp only [s22, Function.update_of_ne (by decide : AMStack.m_reg ≠ .w10)]
    rw [f21 .m_reg rfl, f20 .m_reg (by decide) (by decide) (by decide), f19 .m_reg rfl,
      f18 .m_reg (by decide) (by decide) (by decide), f17 .m_reg (by decide) (by decide),
      f16 .m_reg rfl, f15 .m_reg (by decide) (by decide) (by decide), f14 .m_reg rfl, s13_m]
  · rw [f23 .s_reg (by decide) (by decide) (by decide)]
    simp only [s22, Function.update_of_ne (by decide : AMStack.s_reg ≠ .w10)]
    rw [f21 .s_reg rfl, f20 .s_reg (by decide) (by decide) (by decide), f19 .s_reg rfl,
      f18 .s_reg (by decide) (by decide) (by decide), f17 .s_reg (by decide) (by decide),
      f16 .s_reg rfl, s15_s, s14_8_eq]
  · rw [f23 .t_reg (by decide) (by decide) (by decide)]
    simp only [s22, Function.update_of_ne (by decide : AMStack.t_reg ≠ .w10)]
    rw [f21 .t_reg rfl, f20 .t_reg (by decide) (by decide) (by decide), f19 .t_reg rfl,
      f18 .t_reg (by decide) (by decide) (by decide), s17_t, s16_8_eq]
  · rw [f23 .i_rem (by decide) (by decide) (by decide)]
    simp only [s22, Function.update_of_ne (by decide : AMStack.i_rem ≠ .w10)]
    rw [f21 .i_rem rfl, f20 .i_rem (by decide) (by decide) (by decide), f19 .i_rem rfl,
      s18_i, s17_8, s16_8_eq]
  · rw [f23 .j_rem (by decide) (by decide) (by decide)]
    simp only [s22, Function.update_of_ne (by decide : AMStack.j_rem ≠ .w10)]
    rw [f21 .j_rem rfl, s20_j, s19_8_eq]
  · rw [s23_0]; simp [s22, s21_8_eq]
  · intro q hq h0q
    by_cases h8q : q = .w8; · subst h8q; exact s23_8
    by_cases h4q : q = .w4; · subst h4q; exact s23_4
    rw [f23 q h8q h0q h4q]
    by_cases h10q : q = .w10; · subst h10q; simp [s22]
    simp only [s22, Function.update_of_ne h10q]; exact s21_cl q hq h8q h10q
  · intro q hq hmq hsq htq hiq hjq
    rw [f23 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
    simp only [s22, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w10) hq rfl)]
    rw [f21 q hq, f20 q (AMStack.ne_of_isW011_false hq rfl) hjq (AMStack.ne_of_isW011_false hq rfl),
      f19 q hq, f18 q (AMStack.ne_of_isW011_false hq rfl) hiq (AMStack.ne_of_isW011_false hq rfl),
      f17 q htq (AMStack.ne_of_isW011_false hq rfl), f16 q hq,
      f15 q (AMStack.ne_of_isW011_false hq rfl) hsq (AMStack.ne_of_isW011_false hq rfl),
      f14 q hq, s13_fr q hq hmq]
  · have hTp_le : Tp.eval L ≤ Tp.eval n := poly_eval_mono Tp hLn
    have hTs_le : Ts.eval m ≤ (Ts.comp p).eval n := by rw [Polynomial.eval_comp]; exact poly_eval_mono Ts hm_le
    have hTt_le : Tt.eval m ≤ (Tt.comp p).eval n := by rw [Polynomial.eval_comp]; exact poly_eval_mono Tt hm_le
    have hTk_le : Tk.eval m ≤ (Tk.comp p).eval n := by rw [Polynomial.eval_comp]; exact poly_eval_mono Tk hm_le
    have hTN_le : TN.eval m ≤ (TN.comp p).eval n := by rw [Polynomial.eval_comp]; exact poly_eval_mono TN hm_le
    have hPN_eq : P_N.eval n = 12 * (p.eval n + 4) * p.eval n := by simp [P_N]
    have hN_le : amN m ≤ P_N.eval n := by rw [hPN_eq]; simp only [amN, amT, amS]; exact Nat.mul_le_mul (by omega) hm_le
    have hm_len : (encodeNat m).length ≤ m := encodeNat_length_le_self m
    have hL_len : (encodeNat L).length ≤ n := le_trans (encodeNat_length_le_self L) hLn
    have hs_len : (encodeNat (amS m)).length ≤ 6 * (m + 4) := encodeNat_length_le_self _
    have ht_len : (encodeNat (amT m)).length ≤ 12 * (m + 4) :=
      le_trans (encodeNat_length_le_self _) (by simp only [amT, amS]; omega)
    have hk_len : (encodeNat (amK m)).length ≤ 12 * (m + 1) := encodeNat_length_le_self _
    have hN_len : (encodeNat (amN m)).length ≤ amN m := encodeNat_length_le_self _
    rw [s10_10] at e11 ⊢
    simp only [s11, Function.update_of_ne (by decide : AMStack.w8 ≠ .w10), s10_8_eq] at ht12
    rw [s12_8] at ht13; simp only [s11, Function.update_of_ne (by decide : AMStack.w8 ≠ .w10), s10_8_eq] at ht13
    rw [s14_8_eq] at ht15
    rw [s16_8_eq] at ht17
    rw [s17_8, s16_8_eq] at ht18
    rw [s19_8_eq] at ht20
    rw [s21_10] at e22 ⊢
    simp only [s22, Function.update_of_ne (by decide : AMStack.w8 ≠ .w10), s21_8_eq] at ht23
    have hT_eval : T.eval n = Tp.eval n + ((Ts.comp p).eval n + (Tt.comp p).eval n +
        (Tk.comp p).eval n + (TN.comp p).eval n) + 1000 * (n + p.eval n + P_N.eval n + 4) := by
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_comp]
    rw [hT_eval]
    omega

private lemma exec_amInitSlice (s23 : AMStack → List Bool) (x R Y m n : ℕ)
    (hx : s23 .x_reg = encodeNat x) (hR : s23 .R_cur = encodeNat R) (hY : s23 .Y_cur = encodeNat Y)
    (hm : s23 .m_reg = encodeNat m) (hs : s23 .s_reg = encodeNat (amS m)) (ht : s23 .t_reg = encodeNat (amT m))
    (hj : s23 .j_rem = encodeNat (amK m)) (hi : s23 .i_rem = encodeNat (amT m))
    (hw0 : s23 .w0 = encodeNat (amN m))
    (hcl : ∀ q, q.isW011 = true → q ≠ .w0 → s23 q = [])
    (hnil : ∀ q, q.isW011 = false → q ∉ [.x_reg, .R_cur, .Y_cur, .m_reg, .s_reg, .t_reg, .j_rem, .i_rem] → s23 q = [])
    (hx_len : (encodeNat x).length ≤ n) (hR_len : (encodeNat R).length ≤ n) (hY_len : (encodeNat Y).length ≤ n) :
    ∃ t, Exec amInitSlice s23 (amState x R Y m 0 0 0 true) t ∧
      t ≤ 100 * (amN m + 4) ^ 2 + 10000 * (n + m + 4) ^ 2 + 100 * n + 100 := by
  obtain ⟨s24, t24, e24, s24_Y, s24_ao, s24_0, s24_3, s24_4, s24_7, f24, ht24⟩ :=
    exec_slice .Y_cur .w0 .a_orig .w3 .w4 .w7 (by decide) s23 Y (amN m) hY hw0
      (hnil .a_orig rfl (by decide)) (hcl .w3 rfl (by decide)) (hcl .w4 rfl (by decide)) (hcl .w7 rfl (by decide))
  obtain ⟨s25, t25, e25, s25_ao, s25_ac, s25_4, f25, ht25⟩ :=
    exec_copyTo .a_orig .a_cur .w4 (by decide) (by decide) (by decide) s24
      (by rw [f24 .a_cur (by decide)]; exact hnil .a_cur rfl (by decide)) s24_4
  have e26 := Exec.push .all_ok true s25
  set s26 := Function.update s25 .all_ok (true :: s25 .all_ok)
  have s26_fr : ∀ q, q.isW011 = false → q ≠ .Y_cur → q ≠ .a_orig → q ≠ .a_cur → q ≠ .all_ok → s26 q = s23 q := by
    intro q hq hYq haoq hacq hallq
    simp only [s26, Function.update_of_ne hallq]
    rw [f25 q hacq (AMStack.ne_of_isW011_false hq rfl),
      f24 q (by intro hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hYq rfl
                · exact absurd hq (by decide)
                · exact haoq rfl
                all_goals exact absurd hq (by decide))]
  have s26_cl : ∀ q, q.isW011 = true → s26 q = [] := by
    intro q hq
    simp only [s26, Function.update_of_ne (AMStack.ne_of_isW011_false (s := .all_ok) (t := q) rfl hq).symm]
    by_cases h4q : q = .w4; · subst h4q; exact s25_4
    rw [f25 q (AMStack.ne_of_isW011_false (s := .a_cur) (t := q) rfl hq).symm h4q]
    by_cases h0q : q = .w0; · subst h0q; exact s24_0
    by_cases h3q : q = .w3; · subst h3q; exact s24_3
    by_cases h7q : q = .w7; · subst h7q; exact s24_7
    rw [f24 q (by intro hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd hq (by decide)
                  · exact h0q rfl
                  · exact absurd hq (by decide)
                  · exact h3q rfl
                  · exact h4q rfl
                  · exact h7q rfl)]
    exact hcl q hq h0q
  have ha_len : (encodeNat (Y % 2 ^ amN m)).length ≤ n :=
    le_trans (encodeNat_length_le_of_le (Nat.mod_le Y _)) hY_len
  have hYdiv_len : (encodeNat (Y / 2 ^ amN m)).length ≤ n :=
    le_trans (encodeNat_length_le_of_le (Nat.div_le_self Y _)) hY_len
  obtain ⟨s27, t27, e27, s27_ac, s27_R, s27_Y, s27_arg, s27_cl, f27, ht27⟩ :=
    exec_prepQueryW s26 x m (Y % 2 ^ amN m) R (Y / 2 ^ amN m) n
      (by rw [s26_fr .x_reg rfl (by decide) (by decide) (by decide) (by decide), hx])
      (by rw [s26_fr .m_reg rfl (by decide) (by decide) (by decide) (by decide), hm])
      (by simp only [s26, Function.update_of_ne (by decide : AMStack.a_cur ≠ .all_ok)]; rw [s25_ac, s24_ao])
      (by rw [s26_fr .R_cur rfl (by decide) (by decide) (by decide) (by decide), hR])
      (by simp only [s26, Function.update_of_ne (by decide : AMStack.Y_cur ≠ .all_ok)]
          rw [f25 .Y_cur (by decide) (by decide), s24_Y])
      (by rw [s26_fr .arg rfl (by decide) (by decide) (by decide) (by decide)]; exact hnil .arg rfl (by decide))
      s26_cl hx_len ha_len hR_len hYdiv_len
  have hs27_eq : s27 = amState x R Y m 0 0 0 true := by
    funext q
    cases q
    · rw [f27 .k₀ rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .k₀ rfl (by decide) (by decide) (by decide) (by decide)]; exact hnil .k₀ rfl (by decide)
    · rw [f27 .k₁ rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .k₁ rfl (by decide) (by decide) (by decide) (by decide)]; exact hnil .k₁ rfl (by decide)
    · rw [s27_arg]; simp [amState, amQuery]
    · rw [f27 .done rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .done rfl (by decide) (by decide) (by decide) (by decide)]; exact hnil .done rfl (by decide)
    · rw [f27 .x_reg rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .x_reg rfl (by decide) (by decide) (by decide) (by decide), hx]; rfl
    · rw [s27_R]; simp [amState]
    · rw [s27_Y, Nat.div_div_eq_div_mul, ← pow_add]; simp [amState]
    · rw [f27 .a_orig rfl (by decide) (by decide) (by decide) (by decide)]
      simp only [s26, Function.update_of_ne (by decide : AMStack.a_orig ≠ .all_ok)]; rw [s25_ao, s24_ao]; rfl
    · rw [s27_ac]; simp [amState]
    · rw [f27 .m_reg rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .m_reg rfl (by decide) (by decide) (by decide) (by decide), hm]; rfl
    · rw [f27 .s_reg rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .s_reg rfl (by decide) (by decide) (by decide) (by decide), hs]; rfl
    · rw [f27 .t_reg rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .t_reg rfl (by decide) (by decide) (by decide) (by decide), ht]; rfl
    · rw [f27 .j_rem rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .j_rem rfl (by decide) (by decide) (by decide) (by decide), hj]; simp [amState]
    · rw [f27 .i_rem rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .i_rem rfl (by decide) (by decide) (by decide) (by decide), hi]; simp [amState]
    · rw [f27 .cnt_ok rfl (by decide) (by decide) (by decide) (by decide),
        s26_fr .cnt_ok rfl (by decide) (by decide) (by decide) (by decide), hnil .cnt_ok rfl (by decide)]
      simp [amState, encodeNat_zero]
    · rw [f27 .all_ok rfl (by decide) (by decide) (by decide) (by decide)]
      simp only [s26, Function.update_self]
      rw [f25 .all_ok (by decide) (by decide), f24 .all_ok (by decide), hnil .all_ok rfl (by decide)]; rfl
    all_goals exact s27_cl _ rfl
  have he := Exec.seq e24 (Exec.seq e25 (Exec.seq e26 e27))
  rw [hs27_eq] at he
  refine ⟨_, he, ?_⟩
  rw [s24_ao] at ht25
  have hsq : (24 * amN m + 30) * amN m ≤ 100 * (amN m + 4) ^ 2 := by
    have h1 : 24 * amN m + 30 ≤ 100 * (amN m + 4) := by omega
    have h2 : amN m ≤ amN m + 4 := by omega
    simpa [mul_assoc, sq] using Nat.mul_le_mul h1 h2
  omega

private lemma exec_amInitW (p : Polynomial ℕ) :
    ∃ T : Polynomial ℕ, ∀ z : ℕ,
      let x := z.unpair.1
      let R := z.unpair.2.unpair.1
      let Y := z.unpair.2.unpair.2
      let m := p.eval (encodeNat x).length
      ∃ t, Exec (amInitW p) (Function.update (fun _ => []) .k₀ (encodeNat z))
        (amState x R Y m 0 0 0 true) t ∧ t ≤ T.eval (encodeNat z).length := by
  obtain ⟨Th, hTh⟩ := exec_amInitHorner p
  let P_N : Polynomial ℕ := Polynomial.C 12 * (p + Polynomial.C 4) * p
  let T : Polynomial ℕ :=
    Th + Polynomial.C 6000 * (Polynomial.X + Polynomial.C 4) ^ 3 +
      Polynomial.C 100 * (P_N + Polynomial.C 4) ^ 2 +
      Polynomial.C 10000 * (Polynomial.X + p + Polynomial.C 4) ^ 2 +
      Polynomial.C 100 * Polynomial.X + Polynomial.C 100
  refine ⟨T, fun z => ?_⟩
  set x := z.unpair.1
  set R := z.unpair.2.unpair.1
  set Y := z.unpair.2.unpair.2
  set L := (encodeNat x).length
  set m := p.eval L
  set n := (encodeNat z).length
  have hx_len : L ≤ n := encodeNat_length_le_of_le (unpair_left_le z)
  have hR_len : (encodeNat R).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_left_le z.unpair.2) (unpair_right_le z))
  have hY_len : (encodeNat Y).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_right_le z.unpair.2) (unpair_right_le z))
  have hm_le : m ≤ p.eval n := poly_eval_mono p hx_len
  obtain ⟨s9, t1, e1, s9_x, s9_R, s9_Y, s9_10, s9_nil, ht1⟩ := exec_amInitUnpack z
  obtain ⟨s23, t2, e2, s23_m, s23_s, s23_t, s23_i, s23_j, s23_0, s23_cl, s23_fr, ht2⟩ :=
    hTh s9 L n hx_len s9_10
      (fun q hq h10 => s9_nil q (AMStack.ne_of_isW011_false (s := .x_reg) (t := q) rfl hq).symm
        (AMStack.ne_of_isW011_false (s := .R_cur) (t := q) rfl hq).symm
        (AMStack.ne_of_isW011_false (s := .Y_cur) (t := q) rfl hq).symm h10)
      (s9_nil .m_reg (by decide) (by decide) (by decide) (by decide))
      (s9_nil .s_reg (by decide) (by decide) (by decide) (by decide))
      (s9_nil .t_reg (by decide) (by decide) (by decide) (by decide))
      (s9_nil .i_rem (by decide) (by decide) (by decide) (by decide))
      (s9_nil .j_rem (by decide) (by decide) (by decide) (by decide))
  obtain ⟨t3, e3, ht3⟩ := exec_amInitSlice s23 x R Y m n
    (by rw [s23_fr .x_reg rfl (by decide) (by decide) (by decide) (by decide) (by decide), s9_x])
    (by rw [s23_fr .R_cur rfl (by decide) (by decide) (by decide) (by decide) (by decide), s9_R])
    (by rw [s23_fr .Y_cur rfl (by decide) (by decide) (by decide) (by decide) (by decide), s9_Y])
    s23_m s23_s s23_t s23_j s23_i s23_0 s23_cl
    (fun q hq hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
      rw [s23_fr q hq hmem.2.2.2.1 hmem.2.2.2.2.1 hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2 hmem.2.2.2.2.2.2.1]
      exact s9_nil q hmem.1 hmem.2.1 hmem.2.2.1 (AMStack.ne_of_isW011_false hq rfl))
    hx_len hR_len hY_len
  refine ⟨_, Exec.seq e1 (Exec.seq e2 e3), ?_⟩
  have hN_le : amN m ≤ P_N.eval n := by
    simp only [P_N, amN, amT, amS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul (by omega) hm_le
  have hsq1 : (amN m + 4) ^ 2 ≤ (P_N.eval n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (n + m + 4) ^ 2 ≤ (n + p.eval n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hT_eval : T.eval n = Th.eval n + 6000 * (n + 4) ^ 3 + 100 * (P_N.eval n + 4) ^ 2 +
      10000 * (n + p.eval n + 4) ^ 2 + 100 * n + 100 := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hT_eval]
  have ht1' : t1 ≤ 6000 * (n + 4) ^ 3 := ht1
  omega

private def amStepInc : PureCmd AMStack :=
  .ifTop .arg
    (.seq (.pop .arg) (.seq (incCmd .cnt_ok .w4 .w7) (trimCmd .cnt_ok .w4 .w7)))
    (.pop .arg)

private def amStepHalt : PureCmd AMStack :=
  .seq (drainCmd .x_reg)
    (.seq (drainCmd .R_cur)
      (.seq (drainCmd .Y_cur)
        (.seq (drainCmd .a_orig)
          (.seq (drainCmd .a_cur)
            (.seq (drainCmd .m_reg)
              (.seq (drainCmd .s_reg)
                (.seq (drainCmd .t_reg)
                  (.seq (.ifEmpty .all_ok (.push .k₁ false) (.seq (.pop .all_ok) (.push .k₁ true)))
                    (.push .done true)))))))))

private def amStepNextShift : PureCmd AMStack :=
  .seq (drainCmd .a_cur)
    (.seq (copyToCmd .a_orig .a_cur .w4)
      (.seq (copyToCmd .t_reg .i_rem .w4) prepQueryW))

private def amStepEndShiftPrefix : PureCmd AMStack :=
  .seq (moveToCmd .cnt_ok .w0 .w4)
    (.seq (copyToCmd .s_reg .w1 .w4)
      (.seq (subLtCmd .w0 .w1 .w2 .w4 .w6 .w7)
        (.seq (drainCmd .w2)
          (.seq (.ifEmpty .w6 .nop (.seq (.pop .w6) (drainCmd .all_ok)))
            (decCmd .j_rem .w4 .w7)))))

private def amStepEndShift : PureCmd AMStack :=
  .seq amStepEndShiftPrefix (.ifEmpty .j_rem amStepHalt amStepNextShift)

private def amStepW : PureCmd AMStack :=
  .seq amStepInc (.seq (decCmd .i_rem .w4 .w7) (.ifEmpty .i_rem amStepEndShift prepQueryW))

private lemma exec_amStepInc (st : AMStack → List Bool) (cnt : ℕ) (b : Bool)
    (harg : st .arg = [b]) (hcnt : st .cnt_ok = encodeNat cnt)
    (hw4 : st .w4 = []) (hw7 : st .w7 = []) :
    ∃ st' t, Exec amStepInc st st' t ∧
      st' .arg = [] ∧
      st' .cnt_ok = encodeNat (cnt + if b then 1 else 0) ∧
      st' .w4 = [] ∧ st' .w7 = [] ∧
      (∀ q, q ≠ .arg → q ≠ .cnt_ok → q ≠ .w4 → q ≠ .w7 → st' q = st q) ∧
      t ≤ 24 * (encodeNat cnt).length + 45 := by
  cases b with
  | false =>
    have eP : Exec (.pop .arg) st (Function.update st .arg []) 1 := by
      have h := Exec.pop .arg st; rwa [harg, List.tail_cons] at h
    refine ⟨Function.update st .arg [], _, Exec.ifTop_false (by simp [harg]) eP,
      by simp, by simp [hcnt], by simp [hw4], by simp [hw7],
      fun q h1 _ _ _ => by simp [h1], by omega⟩
  | true =>
    have eP : Exec (.pop .arg) st (Function.update st .arg []) 1 := by
      have h := Exec.pop .arg st; rwa [harg, List.tail_cons] at h
    set s1 := Function.update st .arg []
    obtain ⟨s2, t2, eI, s2_c, s2_4, s2_7, f2, ht2⟩ :=
      exec_inc (x := .cnt_ok) (tmp := .w4) (flg := .w7) (by decide) (by decide) (by decide)
        s1 cnt (by simp [s1, hcnt]) (by simp [s1, hw4]) (by simp [s1, hw7])
    refine ⟨s2, _, Exec.ifTop_true (by simp [harg]) (Exec.seq eP eI),
      by rw [f2 .arg (by decide) (by decide) (by decide)]; simp [s1],
      by simpa using s2_c, s2_4, s2_7,
      fun q h1 h2 h3 h4 => by rw [f2 q h2 h3 h4]; simp [s1, h1],
      by omega⟩

private lemma exec_amStepHalt (st : AMStack → List Bool) (ok : Bool) (B m : ℕ)
    (hall : st .all_ok = if ok then [true] else [])
    (hoth : ∀ q, q ∉ [.x_reg, .R_cur, .Y_cur, .a_orig, .a_cur, .m_reg, .s_reg, .t_reg, .all_ok] → st q = [])
    (hx : (st .x_reg).length ≤ B) (hR : (st .R_cur).length ≤ B) (hY : (st .Y_cur).length ≤ B)
    (hao : (st .a_orig).length ≤ B) (hac : (st .a_cur).length ≤ B)
    (hm : (st .m_reg).length ≤ m) (hs : (st .s_reg).length ≤ 6 * (m + 4))
    (ht : (st .t_reg).length ≤ 12 * (m + 4)) :
    ∃ t ≤ 20 * B + 50 * m + 300,
      Exec amStepHalt st (Function.update (Function.update (fun _ => []) .k₁ [ok]) .done [true]) t := by
  have e1 := exec_drain .x_reg st
  set s1 := Function.update st .x_reg []
  have e2 := exec_drain .R_cur s1
  set s2 := Function.update s1 .R_cur []
  have e3 := exec_drain .Y_cur s2
  set s3 := Function.update s2 .Y_cur []
  have e4 := exec_drain .a_orig s3
  set s4 := Function.update s3 .a_orig []
  have e5 := exec_drain .a_cur s4
  set s5 := Function.update s4 .a_cur []
  have e6 := exec_drain .m_reg s5
  set s6 := Function.update s5 .m_reg []
  have e7 := exec_drain .s_reg s6
  set s7 := Function.update s6 .s_reg []
  have e8 := exec_drain .t_reg s7
  set s8 := Function.update s7 .t_reg []
  have hs8_all : s8 .all_ok = if ok then [true] else [] := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, hall]
  have hs8_nil : ∀ q, q ≠ .all_ok → s8 q = [] := by
    intro q hq
    by_cases h1 : q = .t_reg; · subst h1; simp [s8]
    by_cases h2 : q = .s_reg; · subst h2; simp [s8, s7]
    by_cases h3 : q = .m_reg; · subst h3; simp [s8, s7, s6]
    by_cases h4 : q = .a_cur; · subst h4; simp [s8, s7, s6, s5]
    by_cases h5 : q = .a_orig; · subst h5; simp [s8, s7, s6, s5, s4]
    by_cases h6 : q = .Y_cur; · subst h6; simp [s8, s7, s6, s5, s4, s3]
    by_cases h7 : q = .R_cur; · subst h7; simp [s8, s7, s6, s5, s4, s3, s2]
    by_cases h8 : q = .x_reg; · subst h8; simp [s8, s7, s6, s5, s4, s3, s2, s1]
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5,
      Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h8]
    exact hoth q (by simp [h1, h2, h3, h4, h5, h6, h7, h8, hq])
  have e9 : ∃ t9 ≤ 3, Exec (.ifEmpty .all_ok (.push .k₁ false) (.seq (.pop .all_ok) (.push .k₁ true)))
      s8 (Function.update (fun _ => []) .k₁ [ok]) t9 := by
    cases ok with
    | false =>
      have hnil : s8 .all_ok = [] := by simpa using hs8_all
      have he : Exec (.ifEmpty .all_ok (.push .k₁ false) (.seq (.pop .all_ok) (.push .k₁ true)))
          s8 (Function.update s8 .k₁ (false :: s8 .k₁)) (1 + 1) :=
        Exec.ifEmpty_true hnil (Exec.push .k₁ false s8)
      refine ⟨_, by omega, he.congr_eq ?_⟩
      funext q
      by_cases h1 : q = .k₁
      · subst h1; simp [hs8_nil .k₁ (by decide)]
      · by_cases h2 : q = .all_ok
        · subst h2; simp [hnil]
        · simp [h1, hs8_nil q h2]
    | true =>
      have hone : s8 .all_ok = [true] := by simpa using hs8_all
      have hne : s8 .all_ok ≠ [] := by rw [hone]; exact List.cons_ne_nil _ _
      have ep : Exec (.pop .all_ok) s8 (Function.update s8 .all_ok []) 1 := by
        have h := Exec.pop .all_ok s8; rwa [hone, List.tail_cons] at h
      have he : Exec (.ifEmpty .all_ok (.push .k₁ false) (.seq (.pop .all_ok) (.push .k₁ true)))
          s8 _ _ :=
        Exec.ifEmpty_false hne (Exec.seq ep (Exec.push .k₁ true (Function.update s8 .all_ok [])))
      refine ⟨_, by omega, he.congr_eq ?_⟩
      funext q
      by_cases h1 : q = .k₁
      · subst h1; simp [hs8_nil .k₁ (by decide)]
      · by_cases h2 : q = .all_ok
        · subst h2; simp
        · simp [h1, h2, hs8_nil q h2]
  obtain ⟨t9, ht9, e9⟩ := e9
  have e10 : Exec (.push AMStack.done true) (Function.update (fun _ => []) AMStack.k₁ [ok])
      (Function.update (Function.update (fun _ => []) AMStack.k₁ [ok]) AMStack.done [true]) 1 := by
    simpa using Exec.push AMStack.done true (Function.update (fun _ => []) AMStack.k₁ [ok])
  refine ⟨_, ?_, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5
    (Exec.seq e6 (Exec.seq e7 (Exec.seq e8 (Exec.seq e9 e10))))))))⟩
  have h1 : (s1 .R_cur).length ≤ B := by simp [s1, hR]
  have h2 : (s2 .Y_cur).length ≤ B := by simp [s2, s1, hY]
  have h3 : (s3 .a_orig).length ≤ B := by simp [s3, s2, s1, hao]
  have h4 : (s4 .a_cur).length ≤ B := by simp [s4, s3, s2, s1, hac]
  have h5 : (s5 .m_reg).length ≤ m := by simp [s5, s4, s3, s2, s1, hm]
  have h6 : (s6 .s_reg).length ≤ 6 * (m + 4) := by simp [s6, s5, s4, s3, s2, s1, hs]
  have h7 : (s7 .t_reg).length ≤ 12 * (m + 4) := by simp [s7, s6, s5, s4, s3, s2, s1, ht]
  omega

private lemma exec_amStepEndShiftPrefix (s2 : AMStack → List Bool) (m j cnt' : ℕ) (ok : Bool)
    (hj : j < amK m) (hcnt' : cnt' ≤ amT m + 1)
    (hcnt : s2 .cnt_ok = encodeNat cnt') (hs : s2 .s_reg = encodeNat (amS m))
    (hall : s2 .all_ok = if ok then [true] else []) (hjrem : s2 .j_rem = encodeNat (amK m - j))
    (hcl : ∀ q, q.isW011 = true → s2 q = []) :
    let ok' := ok && decide (amS m ≤ cnt')
    ∃ s8 t8, Exec amStepEndShiftPrefix s2 s8 t8 ∧
      s8 .cnt_ok = [] ∧
      s8 .all_ok = (if ok' then [true] else []) ∧
      s8 .j_rem = encodeNat (amK m - (j + 1)) ∧
      (∀ q, q.isW011 = true → s8 q = []) ∧
      (∀ q, q.isW011 = false → q ≠ .cnt_ok → q ≠ .all_ok → q ≠ .j_rem → s8 q = s2 q) ∧
      t8 ≤ 1500 * (m + 4) + 300 := by
  intro ok'
  have hcnt'_len : (encodeNat cnt').length ≤ 12 * (m + 4) + 1 :=
    le_trans (encodeNat_length_le_self cnt') (by simp only [amT, amS] at hcnt'; omega)
  have hs_len : (encodeNat (amS m)).length ≤ 6 * (m + 4) := encodeNat_length_le_self _
  have hj_sub : amK m - j = (amK m - (j + 1)) + 1 := by omega
  have hj_len : (encodeNat (amK m - j)).length ≤ 12 * (m + 1) :=
    le_trans (encodeNat_length_le_self _) (by simp only [amK]; omega)
  obtain ⟨s3, t3, e3, s3_cnt, s3_0, s3_4, f3, ht3⟩ :=
    exec_moveTo .cnt_ok .w0 .w4 (by decide) (by decide) (by decide) s2 (hcl .w0 rfl) (hcl .w4 rfl)
  obtain ⟨s4, t4, e4, s4_s, s4_1, s4_4, f4, ht4⟩ :=
    exec_copyTo .s_reg .w1 .w4 (by decide) (by decide) (by decide) s3
      (by rw [f3 .w1 (by decide) (by decide) (by decide)]; exact hcl .w1 rfl) s3_4
  have s4_0 : s4 .w0 = encodeNat cnt' := by rw [f4 .w0 (by decide) (by decide), s3_0, hcnt]
  have s4_1_eq : s4 .w1 = encodeNat (amS m) := by
    rw [s4_1, f3 .s_reg (by decide) (by decide) (by decide), hs]
  obtain ⟨s5, t5, e5, s5_6, s5_2, s5_0, s5_1, s5_4, s5_7, f5, ht5⟩ :=
    exec_subLt .w0 .w1 .w2 .w4 .w6 .w7 (by decide) s4
      (by rw [f4 .w2 (by decide) (by decide), f3 .w2 (by decide) (by decide) (by decide)]; exact hcl .w2 rfl)
      s4_4
      (by rw [f4 .w6 (by decide) (by decide), f3 .w6 (by decide) (by decide) (by decide)]; exact hcl .w6 rfl)
      (by rw [f4 .w7 (by decide) (by decide), f3 .w7 (by decide) (by decide) (by decide)]; exact hcl .w7 rfl)
  have e6 := exec_drain .w2 s5
  set s6 := Function.update s5 .w2 []
  have hs5_2_len : (s5 .w2).length ≤ 12 * (m + 4) + 1 := by
    rw [s5_2]; split_ifs
    · simp
    · have := encodeNat_length_le_of_le (Nat.sub_le (bitsVal (s4 .w0)) (bitsVal (s4 .w1)))
      rw [s4_0, bitsVal_encodeNat] at this ⊢; omega
  have s6_6 : s6 .w6 = if cnt' < amS m then [true] else [] := by
    simp [s6, s5_6, s4_0, s4_1_eq, bitsVal_encodeNat]
  have s6_all : s6 .all_ok = if ok then [true] else [] := by
    simp only [s6, Function.update_of_ne (by decide : AMStack.all_ok ≠ .w2)]
    rw [f5 .all_ok (by decide), f4 .all_ok (by decide) (by decide),
      f3 .all_ok (by decide) (by decide) (by decide), hall]
  have s6_cl : ∀ q, q.isW011 = true → q ≠ .w6 → s6 q = [] := by
    intro q hq h6q
    by_cases h2q : q = .w2; · subst h2q; simp [s6]
    simp only [s6, Function.update_of_ne h2q]
    by_cases h0q : q = .w0; · subst h0q; exact s5_0
    by_cases h1q : q = .w1; · subst h1q; exact s5_1
    by_cases h4q : q = .w4; · subst h4q; exact s5_4
    by_cases h7q : q = .w7; · subst h7q; exact s5_7
    rw [f5 q (by simp [h0q, h1q, h2q, h4q, h6q, h7q]), f4 q h1q h4q,
      f3 q (AMStack.ne_of_isW011_false (s := .cnt_ok) (t := q) rfl hq).symm h0q h4q]
    exact hcl q hq
  have s6_fr : ∀ q, q.isW011 = false → q ≠ .cnt_ok → s6 q = s2 q := by
    intro q hq hcq
    simp only [s6, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w2) hq rfl)]
    rw [f5 q (AMStack.not_mem_of_isW011_false hq (by decide)),
      f4 q (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      f3 q hcq (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl)]
  have hbr : ∃ s7 t7, Exec (.ifEmpty .w6 .nop (.seq (.pop .w6) (drainCmd .all_ok))) s6 s7 t7 ∧
      s7 .all_ok = (if ok' then [true] else []) ∧
      (∀ q, q.isW011 = true → s7 q = []) ∧
      (∀ q, q.isW011 = false → q ≠ .all_ok → s7 q = s6 q) ∧
      t7 ≤ 10 := by
    by_cases hlt : cnt' < amS m
    · have h6_one : s6 .w6 = [true] := by simp [s6_6, hlt]
      have h6_ne : s6 .w6 ≠ [] := by rw [h6_one]; exact List.cons_ne_nil _ _
      have eP : Exec (.pop .w6) s6 (Function.update s6 .w6 []) 1 := by
        have h := Exec.pop .w6 s6; rwa [h6_one, List.tail_cons] at h
      set sa := Function.update s6 .w6 []
      have eD := exec_drain .all_ok sa
      set s7 := Function.update sa .all_ok []
      have hok'_f : ok' = false := by
        dsimp only [ok']; have hns : ¬ (amS m ≤ cnt') := by omega
        simp [hns]
      have hsa_len : (sa .all_ok).length ≤ 1 := by
        simp only [sa, Function.update_of_ne (by decide : AMStack.all_ok ≠ .w6), s6_all]
        cases ok <;> simp
      refine ⟨s7, _, Exec.ifEmpty_false h6_ne (Exec.seq eP eD),
        by simp [s7, hok'_f],
        fun q hq => by
          simp only [s7, Function.update_of_ne (AMStack.ne_of_isW011_false (s := .all_ok) (t := q) rfl hq).symm]
          by_cases h6q : q = .w6; · subst h6q; simp [sa]
          simp only [sa, Function.update_of_ne h6q]; exact s6_cl q hq h6q,
        fun q hq haq => by
          simp only [s7, sa, Function.update_of_ne haq, Function.update_of_ne (AMStack.ne_of_isW011_false (t := .w6) hq rfl)],
        by omega⟩
    · have h6_nil : s6 .w6 = [] := by simp [s6_6, hlt]
      have hok'_eq : ok' = ok := by
        dsimp only [ok']; have hle : amS m ≤ cnt' := by omega
        simp [hle]
      refine ⟨s6, 1, Exec.ifEmpty_true h6_nil (Exec.nop s6),
        by rw [hok'_eq]; exact s6_all,
        fun q hq => by
          by_cases h6q : q = .w6; · subst h6q; exact h6_nil
          exact s6_cl q hq h6q,
        fun _ _ _ => rfl, by omega⟩
  obtain ⟨s7, t7, e7, s7_all, s7_cl, s7_fr, ht7⟩ := hbr
  obtain ⟨s8, t8, e8, s8_j, s8_4, s8_7, f8, ht8⟩ :=
    exec_dec (x := .j_rem) (tmp := .w4) (flg := .w7) (by decide) (by decide) (by decide)
      s7 (amK m - (j + 1))
      (by rw [s7_fr .j_rem rfl (by decide), s6_fr .j_rem rfl (by decide), hjrem, hj_sub])
      (s7_cl .w4 rfl) (s7_cl .w7 rfl)
  refine ⟨s8, _, Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 (Exec.seq e7 e8)))),
    ?_, ?_, s8_j, ?_, ?_, ?_⟩
  · rw [f8 .cnt_ok (by decide) (by decide) (by decide), s7_fr .cnt_ok rfl (by decide)]
    simp only [s6, Function.update_of_ne (by decide : AMStack.cnt_ok ≠ .w2)]
    rw [f5 .cnt_ok (by decide), f4 .cnt_ok (by decide) (by decide), s3_cnt]
  · rw [f8 .all_ok (by decide) (by decide) (by decide)]; exact s7_all
  · intro q hq
    by_cases h4q : q = .w4; · subst h4q; exact s8_4
    by_cases h7q : q = .w7; · subst h7q; exact s8_7
    rw [f8 q (AMStack.ne_of_isW011_false (s := .j_rem) (t := q) rfl hq).symm h4q h7q]
    exact s7_cl q hq
  · intro q hq hcq haq hjq
    rw [f8 q hjq (AMStack.ne_of_isW011_false hq rfl) (AMStack.ne_of_isW011_false hq rfl),
      s7_fr q hq haq, s6_fr q hq hcq]
  · rw [hcnt] at ht3
    rw [f3 .s_reg (by decide) (by decide) (by decide), hs] at ht4
    rw [s4_0, s4_1_eq] at ht5
    rw [← hj_sub] at ht8
    omega

private lemma exec_amStepW (x R Y m j i cnt B : ℕ) (ok b : Bool)
    (hj : j < amK m) (hi : i < amT m) (hcnt : cnt ≤ amT m)
    (hxB : (encodeNat x).length ≤ B) (hRB : (encodeNat R).length ≤ B) (hYB : (encodeNat Y).length ≤ B) :
    let st0 := Function.update (amState x R Y m j i cnt ok) .arg [b]
    let cnt' := cnt + if b then 1 else 0
    let ok' := ok && decide (amS m ≤ cnt')
    (i + 1 < amT m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2, Exec amStepW st0 (amState x R Y m j (i + 1) cnt' ok) t) ∧
    (i + 1 = amT m → j + 1 < amK m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2, Exec amStepW st0 (amState x R Y m (j + 1) 0 0 ok') t) ∧
    (i + 1 = amT m → j + 1 = amK m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2,
        Exec amStepW st0 (Function.update (Function.update (fun _ => []) .k₁ [ok']) .done [true]) t) := by
  intro st0 cnt' ok'
  have hcnt_len : (encodeNat cnt).length ≤ 12 * (m + 4) :=
    le_trans (encodeNat_length_le_self cnt) (by simp only [amT, amS] at hcnt; omega)
  have hcnt'_len : (encodeNat cnt').length ≤ 12 * (m + 4) + 1 :=
    le_trans (encodeNat_length_le_self cnt') (by simp only [cnt', amT, amS] at hcnt ⊢; cases b <;> simp <;> omega)
  have hs_len : (encodeNat (amS m)).length ≤ 6 * (m + 4) := encodeNat_length_le_self _
  have ht_len : (encodeNat (amT m)).length ≤ 12 * (m + 4) :=
    le_trans (encodeNat_length_le_self _) (by simp only [amT, amS]; omega)
  have hk_len : (encodeNat (amK m)).length ≤ 12 * (m + 1) := encodeNat_length_le_self _
  have hm_len : (encodeNat m).length ≤ m := encodeNat_length_le_self m
  have ha_len : (encodeNat (Y % 2 ^ amN m)).length ≤ B :=
    le_trans (encodeNat_length_le_of_le (Nat.mod_le Y _)) hYB
  have hac_len : ∀ k, (encodeNat ((Y % 2 ^ amN m) / 2 ^ k)).length ≤ B := fun k =>
    le_trans (encodeNat_length_le_of_le (Nat.div_le_self _ _)) ha_len
  have hRdiv_len : ∀ k, (encodeNat (R / 2 ^ k)).length ≤ B := fun k =>
    le_trans (encodeNat_length_le_of_le (Nat.div_le_self _ _)) hRB
  have hYdiv_len : ∀ k, (encodeNat (Y / 2 ^ k)).length ≤ B := fun k =>
    le_trans (encodeNat_length_le_of_le (Nat.div_le_self _ _)) hYB
  have hi_sub : amT m - i = (amT m - (i + 1)) + 1 := by omega
  have hj_sub : amK m - j = (amK m - (j + 1)) + 1 := by omega
  have hi_len : (encodeNat (amT m - i)).length ≤ 12 * (m + 4) :=
    le_trans (encodeNat_length_le_self _) (by simp only [amT, amS]; omega)
  have hj_len : (encodeNat (amK m - j)).length ≤ 12 * (m + 1) :=
    le_trans (encodeNat_length_le_self _) (by simp only [amK]; omega)
  obtain ⟨s1, t1, e1, s1_arg, s1_cnt, s1_4, s1_7, f1, ht1⟩ :=
    exec_amStepInc st0 cnt b (by simp [st0]) (by simp [st0, amState]) (by simp [st0, amState]) (by simp [st0, amState])
  obtain ⟨s2, t2, e2, s2_i, s2_4, s2_7, f2, ht2⟩ :=
    exec_dec (x := .i_rem) (tmp := .w4) (flg := .w7) (by decide) (by decide) (by decide)
      s1 (amT m - (i + 1))
      (by rw [f1 .i_rem (by decide) (by decide) (by decide) (by decide)]; simp [st0, amState, hi_sub])
      s1_4 s1_7
  have s2_fr : ∀ q, q ≠ .arg → q ≠ .cnt_ok → q ≠ .i_rem → s2 q = amState x R Y m j i cnt ok q := by
    intro q h1 h2 h3
    by_cases h4 : q = .w4
    · subst h4; exact s2_4
    · by_cases h7 : q = .w7
      · subst h7; exact s2_7
      · rw [f2 q h3 h4 h7, f1 q h1 h2 h4 h7]; simp [st0, h1]
  have s2_arg : s2 .arg = [] := by rw [f2 .arg (by decide) (by decide) (by decide)]; exact s1_arg
  have s2_cnt : s2 .cnt_ok = encodeNat cnt' := by rw [f2 .cnt_ok (by decide) (by decide) (by decide)]; exact s1_cnt
  have s2_cl : ∀ q, q.isW011 = true → s2 q = [] := by
    intro q hq
    rw [s2_fr q (AMStack.ne_of_isW011_false (s := .arg) (t := q) rfl hq).symm
      (AMStack.ne_of_isW011_false (s := .cnt_ok) (t := q) rfl hq).symm
      (AMStack.ne_of_isW011_false (s := .i_rem) (t := q) rfl hq).symm]
    cases q <;> first | exact absurd hq (by decide) | rfl
  have hprefix_t : t1 + t2 ≤ 700 * (m + 4) + 100 := by
    rw [← hi_sub] at ht2; omega
  have hlin_sq : 4 * (B + m + 4) ≤ (B + m + 4) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hcnt'_le : cnt' ≤ amT m + 1 := by dsimp only [cnt']; cases b <;> simp <;> omega
  have hcase1 : i + 1 < amT m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2, Exec amStepW st0 (amState x R Y m j (i + 1) cnt' ok) t := by
    intro hi'
    have hi_ne : s2 .i_rem ≠ [] := by
      rw [s2_i]; intro h; have := (encodeNat_eq_nil_iff _).mp h; omega
    obtain ⟨s3, t3, e3, s3_ac, s3_R, s3_Y, s3_arg, s3_cl, f3, ht3⟩ :=
      exec_prepQueryW s2 x m ((Y % 2 ^ amN m) / 2 ^ ((i + 1) * m))
        (R / 2 ^ (j * amN m + (i + 1) * m)) (Y / 2 ^ ((j + 1) * amN m + (i + 1) * m)) B
        (by rw [s2_fr .x_reg (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .m_reg (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .a_cur (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .R_cur (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .Y_cur (by decide) (by decide) (by decide)]; rfl)
        s2_arg s2_cl hxB (hac_len _) (hRdiv_len _) (hYdiv_len _)
    have hs3_eq : s3 = amState x R Y m j (i + 1) cnt' ok := by
      funext q
      cases q
      · rw [f3 .k₀ rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .k₀ (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .k₁ rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .k₁ (by decide) (by decide) (by decide)]; rfl
      · rw [s3_arg]; rfl
      · rw [f3 .done rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .done (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .x_reg rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .x_reg (by decide) (by decide) (by decide)]; rfl
      · rw [s3_R, Nat.div_div_eq_div_mul, ← pow_add]
        simp only [amState]; congr 3; ring
      · rw [s3_Y, Nat.div_div_eq_div_mul, ← pow_add]
        simp only [amState]; congr 3; ring
      · rw [f3 .a_orig rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .a_orig (by decide) (by decide) (by decide)]; rfl
      · rw [s3_ac, Nat.div_div_eq_div_mul, ← pow_add]
        simp only [amState]; congr 3; ring
      · rw [f3 .m_reg rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .m_reg (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .s_reg rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .s_reg (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .t_reg rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .t_reg (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .j_rem rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .j_rem (by decide) (by decide) (by decide)]; rfl
      · rw [f3 .i_rem rfl (by decide) (by decide) (by decide) (by decide), s2_i]; rfl
      · rw [f3 .cnt_ok rfl (by decide) (by decide) (by decide) (by decide), s2_cnt]; rfl
      · rw [f3 .all_ok rfl (by decide) (by decide) (by decide) (by decide),
          s2_fr .all_ok (by decide) (by decide) (by decide)]; rfl
      all_goals exact s3_cl _ rfl
    have he : Exec amStepW st0 s3 _ := Exec.seq e1 (Exec.seq e2 (Exec.ifEmpty_false hi_ne e3))
    rw [hs3_eq] at he
    exact ⟨_, by omega, he⟩
  have hcase2 : i + 1 = amT m → j + 1 < amK m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2, Exec amStepW st0 (amState x R Y m (j + 1) 0 0 ok') t := by
    intro hi' hj'
    have hi_nil : s2 .i_rem = [] := by rw [s2_i, hi', Nat.sub_self]; rfl
    obtain ⟨s8, t8, e8, s8_cnt, s8_all, s8_j, s8_cl, s8_fr, ht8⟩ :=
      exec_amStepEndShiftPrefix s2 m j cnt' ok hj hcnt'_le s2_cnt
        (by rw [s2_fr .s_reg (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .all_ok (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .j_rem (by decide) (by decide) (by decide)]; rfl) s2_cl
    have hj_ne : s8 .j_rem ≠ [] := by
      rw [s8_j]; intro h; have := (encodeNat_eq_nil_iff _).mp h; omega
    have e9 := exec_drain .a_cur s8
    set s9 := Function.update s8 .a_cur []
    obtain ⟨s10, t10, e10, s10_ao, s10_ac, s10_4, f10, ht10⟩ :=
      exec_copyTo .a_orig .a_cur .w4 (by decide) (by decide) (by decide) s9 (by simp [s9])
        (by simp [s9, s8_cl .w4 rfl])
    obtain ⟨s11, t11, e11, s11_t, s11_i, s11_4, f11, ht11⟩ :=
      exec_copyTo .t_reg .i_rem .w4 (by decide) (by decide) (by decide) s10
        (by rw [f10 .i_rem (by decide) (by decide)]
            simp only [s9, Function.update_of_ne (by decide : AMStack.i_rem ≠ .a_cur)]
            rw [s8_fr .i_rem rfl (by decide) (by decide) (by decide), hi_nil]) s10_4
    have hRN : j * amN m + (i + 1) * m = (j + 1) * amN m := by
      rw [hi']; simp only [amN]; ring
    have hYN : (j + 1) * amN m + (i + 1) * m = (j + 2) * amN m := by
      rw [hi']; simp only [amN]; ring
    have s11_x : s11 .x_reg = encodeNat x := by
      rw [f11 .x_reg (by decide) (by decide), f10 .x_reg (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.x_reg ≠ .a_cur)]
      rw [s8_fr .x_reg rfl (by decide) (by decide) (by decide), s2_fr .x_reg (by decide) (by decide) (by decide)]; rfl
    have s11_m : s11 .m_reg = encodeNat m := by
      rw [f11 .m_reg (by decide) (by decide), f10 .m_reg (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.m_reg ≠ .a_cur)]
      rw [s8_fr .m_reg rfl (by decide) (by decide) (by decide), s2_fr .m_reg (by decide) (by decide) (by decide)]; rfl
    have s11_ac : s11 .a_cur = encodeNat (Y % 2 ^ amN m) := by
      rw [f11 .a_cur (by decide) (by decide), s10_ac]
      simp only [s9, Function.update_of_ne (by decide : AMStack.a_orig ≠ .a_cur)]
      rw [s8_fr .a_orig rfl (by decide) (by decide) (by decide), s2_fr .a_orig (by decide) (by decide) (by decide)]; rfl
    have s11_R : s11 .R_cur = encodeNat (R / 2 ^ ((j + 1) * amN m)) := by
      rw [f11 .R_cur (by decide) (by decide), f10 .R_cur (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.R_cur ≠ .a_cur)]
      rw [s8_fr .R_cur rfl (by decide) (by decide) (by decide), s2_fr .R_cur (by decide) (by decide) (by decide)]
      simp only [amState, hRN]
    have s11_Y : s11 .Y_cur = encodeNat (Y / 2 ^ ((j + 2) * amN m)) := by
      rw [f11 .Y_cur (by decide) (by decide), f10 .Y_cur (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.Y_cur ≠ .a_cur)]
      rw [s8_fr .Y_cur rfl (by decide) (by decide) (by decide), s2_fr .Y_cur (by decide) (by decide) (by decide)]
      simp only [amState, hYN]
    have s11_arg : s11 .arg = [] := by
      rw [f11 .arg (by decide) (by decide), f10 .arg (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.arg ≠ .a_cur)]
      rw [s8_fr .arg rfl (by decide) (by decide) (by decide), s2_arg]
    have s11_cl : ∀ q, q.isW011 = true → s11 q = [] := by
      intro q hq
      by_cases h4q : q = .w4
      · subst h4q; exact s11_4
      · rw [f11 q (AMStack.ne_of_isW011_false (s := .i_rem) (t := q) rfl hq).symm h4q,
          f10 q (AMStack.ne_of_isW011_false (s := .a_cur) (t := q) rfl hq).symm h4q]
        simp only [s9, Function.update_of_ne (AMStack.ne_of_isW011_false (s := .a_cur) (t := q) rfl hq).symm]
        exact s8_cl q hq
    obtain ⟨s12, t12, e12, s12_ac, s12_R, s12_Y, s12_arg, s12_cl, f12, ht12⟩ :=
      exec_prepQueryW s11 x m (Y % 2 ^ amN m) (R / 2 ^ ((j + 1) * amN m)) (Y / 2 ^ ((j + 2) * amN m)) B
        s11_x s11_m s11_ac s11_R s11_Y s11_arg s11_cl hxB ha_len (hRdiv_len _) (hYdiv_len _)
    have hs12_eq : s12 = amState x R Y m (j + 1) 0 0 ok' := by
      funext q
      cases q
      · rw [f12 .k₀ rfl (by decide) (by decide) (by decide) (by decide),
          f11 .k₀ (by decide) (by decide), f10 .k₀ (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.k₀ ≠ .a_cur)]
        rw [s8_fr .k₀ rfl (by decide) (by decide) (by decide), s2_fr .k₀ (by decide) (by decide) (by decide)]; rfl
      · rw [f12 .k₁ rfl (by decide) (by decide) (by decide) (by decide),
          f11 .k₁ (by decide) (by decide), f10 .k₁ (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.k₁ ≠ .a_cur)]
        rw [s8_fr .k₁ rfl (by decide) (by decide) (by decide), s2_fr .k₁ (by decide) (by decide) (by decide)]; rfl
      · rw [s12_arg]; simp [amState, amQuery]
      · rw [f12 .done rfl (by decide) (by decide) (by decide) (by decide),
          f11 .done (by decide) (by decide), f10 .done (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.done ≠ .a_cur)]
        rw [s8_fr .done rfl (by decide) (by decide) (by decide), s2_fr .done (by decide) (by decide) (by decide)]; rfl
      · rw [f12 .x_reg rfl (by decide) (by decide) (by decide) (by decide), s11_x]; rfl
      · rw [s12_R, Nat.div_div_eq_div_mul, ← pow_add]; simp [amState]
      · rw [s12_Y, Nat.div_div_eq_div_mul, ← pow_add]; simp [amState]
      · rw [f12 .a_orig rfl (by decide) (by decide) (by decide) (by decide),
          f11 .a_orig (by decide) (by decide), s10_ao]
        simp only [s9, Function.update_of_ne (by decide : AMStack.a_orig ≠ .a_cur)]
        rw [s8_fr .a_orig rfl (by decide) (by decide) (by decide), s2_fr .a_orig (by decide) (by decide) (by decide)]; rfl
      · rw [s12_ac]; simp [amState]
      · rw [f12 .m_reg rfl (by decide) (by decide) (by decide) (by decide), s11_m]; rfl
      · rw [f12 .s_reg rfl (by decide) (by decide) (by decide) (by decide),
          f11 .s_reg (by decide) (by decide), f10 .s_reg (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.s_reg ≠ .a_cur)]
        rw [s8_fr .s_reg rfl (by decide) (by decide) (by decide), s2_fr .s_reg (by decide) (by decide) (by decide)]; rfl
      · rw [f12 .t_reg rfl (by decide) (by decide) (by decide) (by decide), s11_t, f10 .t_reg (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.t_reg ≠ .a_cur)]
        rw [s8_fr .t_reg rfl (by decide) (by decide) (by decide), s2_fr .t_reg (by decide) (by decide) (by decide)]; rfl
      · rw [f12 .j_rem rfl (by decide) (by decide) (by decide) (by decide),
          f11 .j_rem (by decide) (by decide), f10 .j_rem (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.j_rem ≠ .a_cur)]
        rw [s8_j]; rfl
      · rw [f12 .i_rem rfl (by decide) (by decide) (by decide) (by decide), s11_i, f10 .t_reg (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.t_reg ≠ .a_cur)]
        rw [s8_fr .t_reg rfl (by decide) (by decide) (by decide), s2_fr .t_reg (by decide) (by decide) (by decide)]
        simp [amState]
      · rw [f12 .cnt_ok rfl (by decide) (by decide) (by decide) (by decide),
          f11 .cnt_ok (by decide) (by decide), f10 .cnt_ok (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.cnt_ok ≠ .a_cur)]
        rw [s8_cnt]; simp [amState, encodeNat_zero]
      · rw [f12 .all_ok rfl (by decide) (by decide) (by decide) (by decide),
          f11 .all_ok (by decide) (by decide), f10 .all_ok (by decide) (by decide)]
        simp only [s9, Function.update_of_ne (by decide : AMStack.all_ok ≠ .a_cur)]
        rw [s8_all]; rfl
      all_goals exact s12_cl _ rfl
    have he : Exec amStepW st0 s12 _ := Exec.seq e1 (Exec.seq e2 (Exec.ifEmpty_true hi_nil
      (Exec.seq e8 (Exec.ifEmpty_false hj_ne (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 e12)))))))
    rw [hs12_eq] at he
    have hs8_ac : (s8 .a_cur).length ≤ B := by
      rw [s8_fr .a_cur rfl (by decide) (by decide) (by decide), s2_fr .a_cur (by decide) (by decide) (by decide)]
      exact hac_len _
    have hs9_ao : (s9 .a_orig).length ≤ B := by
      simp only [s9, Function.update_of_ne (by decide : AMStack.a_orig ≠ .a_cur)]
      rw [s8_fr .a_orig rfl (by decide) (by decide) (by decide), s2_fr .a_orig (by decide) (by decide) (by decide)]
      exact ha_len
    have hs10_t : (s10 .t_reg).length ≤ 12 * (m + 4) := by
      rw [f10 .t_reg (by decide) (by decide)]
      simp only [s9, Function.update_of_ne (by decide : AMStack.t_reg ≠ .a_cur)]
      rw [s8_fr .t_reg rfl (by decide) (by decide) (by decide), s2_fr .t_reg (by decide) (by decide) (by decide)]
      exact ht_len
    exact ⟨_, by omega, he⟩
  have hcase3 : i + 1 = amT m → j + 1 = amK m →
      ∃ t ≤ 12000 * (B + m + 4) ^ 2,
        Exec amStepW st0 (Function.update (Function.update (fun _ => []) .k₁ [ok']) .done [true]) t := by
    intro hi' hj'
    have hi_nil : s2 .i_rem = [] := by rw [s2_i, hi', Nat.sub_self]; rfl
    obtain ⟨s8, t8, e8, s8_cnt, s8_all, s8_j, s8_cl, s8_fr, ht8⟩ :=
      exec_amStepEndShiftPrefix s2 m j cnt' ok hj hcnt'_le s2_cnt
        (by rw [s2_fr .s_reg (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .all_ok (by decide) (by decide) (by decide)]; rfl)
        (by rw [s2_fr .j_rem (by decide) (by decide) (by decide)]; rfl) s2_cl
    have hj_nil : s8 .j_rem = [] := by rw [s8_j, hj', Nat.sub_self]; rfl
    have hoth : ∀ q, q ∉ [.x_reg, .R_cur, .Y_cur, .a_orig, .a_cur, .m_reg, .s_reg, .t_reg, .all_ok] → s8 q = [] := by
      intro q hq
      cases h11 : q.isW011
      · cases q
        · rw [s8_fr .k₀ rfl (by decide) (by decide) (by decide), s2_fr .k₀ (by decide) (by decide) (by decide)]; rfl
        · rw [s8_fr .k₁ rfl (by decide) (by decide) (by decide), s2_fr .k₁ (by decide) (by decide) (by decide)]; rfl
        · rw [s8_fr .arg rfl (by decide) (by decide) (by decide), s2_arg]
        · rw [s8_fr .done rfl (by decide) (by decide) (by decide), s2_fr .done (by decide) (by decide) (by decide)]; rfl
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact absurd (by decide) hq
        · exact hj_nil
        · rw [s8_fr .i_rem rfl (by decide) (by decide) (by decide), hi_nil]
        · exact s8_cnt
        · exact absurd (by decide) hq
        all_goals exact absurd h11 (by decide)
      · exact s8_cl q h11
    obtain ⟨t9, ht9, e9⟩ := exec_amStepHalt s8 ok' B m s8_all hoth
      (by rw [s8_fr .x_reg rfl (by decide) (by decide) (by decide), s2_fr .x_reg (by decide) (by decide) (by decide)]; exact hxB)
      (by rw [s8_fr .R_cur rfl (by decide) (by decide) (by decide), s2_fr .R_cur (by decide) (by decide) (by decide)]; exact hRdiv_len _)
      (by rw [s8_fr .Y_cur rfl (by decide) (by decide) (by decide), s2_fr .Y_cur (by decide) (by decide) (by decide)]; exact hYdiv_len _)
      (by rw [s8_fr .a_orig rfl (by decide) (by decide) (by decide), s2_fr .a_orig (by decide) (by decide) (by decide)]; exact ha_len)
      (by rw [s8_fr .a_cur rfl (by decide) (by decide) (by decide), s2_fr .a_cur (by decide) (by decide) (by decide)]; exact hac_len _)
      (by rw [s8_fr .m_reg rfl (by decide) (by decide) (by decide), s2_fr .m_reg (by decide) (by decide) (by decide)]; exact hm_len)
      (by rw [s8_fr .s_reg rfl (by decide) (by decide) (by decide), s2_fr .s_reg (by decide) (by decide) (by decide)]; exact hs_len)
      (by rw [s8_fr .t_reg rfl (by decide) (by decide) (by decide), s2_fr .t_reg (by decide) (by decide) (by decide)]; exact ht_len)
    have he : Exec amStepW st0 _ _ := Exec.seq e1 (Exec.seq e2 (Exec.ifEmpty_true hi_nil (Exec.seq e8 (Exec.ifEmpty_true hj_nil e9))))
    exact ⟨_, by omega, he⟩
  exact ⟨hcase1, hcase2, hcase3⟩

private def amSpec (p : Polynomial ℕ) : OracleMachineSpec AMStack where
  k₀ := .k₀
  k₁ := .k₁
  arg := .arg
  done := .done
  harg_ne_done := by decide
  initCmd := amInitW p
  stepCmd := amStepW

private def shiftCount (V : ℕ → Bool) (x R Y m j : ℕ) : ℕ :=
  ((Finset.range (amT m)).filter fun i => V (amQuery x R Y m j i) = true).card

private def partCount (V : ℕ → Bool) (x R Y m j i : ℕ) : ℕ :=
  ((Finset.range i).filter fun i' => V (amQuery x R Y m j i') = true).card

private def prefixOk (V : ℕ → Bool) (x R Y m j : ℕ) : Bool :=
  decide (∀ j' < j, amS m ≤ shiftCount V x R Y m j')

private lemma partCount_succ (V : ℕ → Bool) (x R Y m j i : ℕ) :
    partCount V x R Y m j (i + 1) =
      partCount V x R Y m j i + if V (amQuery x R Y m j i) = true then 1 else 0 := by
  unfold partCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · omega

private lemma partCount_le (V : ℕ → Bool) (x R Y m j i : ℕ) :
    partCount V x R Y m j i ≤ i := by
  unfold partCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma prefixOk_succ (V : ℕ → Bool) (x R Y m j : ℕ) :
    prefixOk V x R Y m (j + 1) =
      (prefixOk V x R Y m j && decide (amS m ≤ shiftCount V x R Y m j)) := by
  unfold prefixOk
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨fun j' hj' => h j' (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ j' hj'
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
    · exact h1 j' hlt
    · exact h2

private lemma amQuery_len_le (x R Y m j i B : ℕ) (hxB : (encodeNat x).length ≤ B) :
    (encodeNat (amQuery x R Y m j i)).length ≤ 2 * B + 4 * m + 6 := by
  unfold amQuery
  dsimp only
  have ha : (encodeNat (((Y % 2 ^ amN m) / 2 ^ (i * m)) % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt _ (by positivity))
  have hu : (encodeNat ((R / 2 ^ (j * amN m + i * m)) % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt _ (by positivity))
  have hy : (encodeNat ((Y / 2 ^ ((j + 1) * amN m + i * m)) % 2 ^ m)).length ≤ m :=
    encodeNat_length_le_of_lt_pow (Nat.mod_lt _ (by positivity))
  have hxor : (encodeNat (Nat.xor (((Y % 2 ^ amN m) / 2 ^ (i * m)) % 2 ^ m)
      ((R / 2 ^ (j * amN m + i * m)) % 2 ^ m))).length ≤ m := by
    have := encodeNat_length_xor_le (((Y % 2 ^ amN m) / 2 ^ (i * m)) % 2 ^ m)
      ((R / 2 ^ (j * amN m + i * m)) % 2 ^ m)
    omega
  have hp1 := encodeNat_length_pair_le
    (Nat.xor (((Y % 2 ^ amN m) / 2 ^ (i * m)) % 2 ^ m) ((R / 2 ^ (j * amN m + i * m)) % 2 ^ m))
    ((Y / 2 ^ ((j + 1) * amN m + i * m)) % 2 ^ m)
  have hp2 := encodeNat_length_pair_le x
    (Nat.pair (Nat.xor (((Y % 2 ^ amN m) / 2 ^ (i * m)) % 2 ^ m) ((R / 2 ^ (j * amN m + i * m)) % 2 ^ m))
      ((Y / 2 ^ ((j + 1) * amN m + i * m)) % 2 ^ m))
  omega

private lemma amTrace (p : Polynomial ℕ) (V : ℕ → Bool) (cost : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → cost a ≤ cost b)
    (x R Y m B : ℕ)
    (hxB : (encodeNat x).length ≤ B) (hRB : (encodeNat R).length ≤ B) (hYB : (encodeNat Y).length ≤ B) :
    let Cq := cost (2 * B + 4 * m + 6) + 2 * (2 * B + 4 * m + 6) + 4 + 12000 * (B + m + 4) ^ 2
    ∀ rem j i, j < amK m → i < amT m →
      rem = (amK m - 1 - j) * amT m + (amT m - 1 - i) →
      ∃ t_tr ≤ (rem + 1) * Cq,
        OracleTrace (amSpec p) V cost
          (amState x R Y m j i (partCount V x R Y m j i) (prefixOk V x R Y m j))
          (Function.update (fun _ => []) .k₁ [prefixOk V x R Y m (amK m)]) t_tr := by
  intro Cq rem
  induction rem with
  | zero =>
    intro j i hj hi hrem
    have hTpos : 0 < amT m := by simp only [amT, amS]; omega
    have hi_end : i + 1 = amT m := by
      have : amT m - 1 - i = 0 := by omega
      omega
    have hj_end : j + 1 = amK m := by
      have hmul0 : (amK m - 1 - j) * amT m = 0 := by omega
      have : amK m - 1 - j = 0 := (Nat.mul_eq_zero.mp hmul0).resolve_right (by omega)
      omega
    have hcnt_le : partCount V x R Y m j i ≤ amT m := le_trans (partCount_le V x R Y m j i) (by omega)
    have hstep := (exec_amStepW x R Y m j i (partCount V x R Y m j i) B (prefixOk V x R Y m j)
      (V (amQuery x R Y m j i)) hj hi hcnt_le hxB hRB hYB).2.2 hi_end hj_end
    obtain ⟨ts, hts, hs⟩ := hstep
    have hcnt_eq : partCount V x R Y m j i + (if V (amQuery x R Y m j i) = true then 1 else 0) =
        shiftCount V x R Y m j := by
      rw [← partCount_succ, hi_end]; rfl
    have hok_eq : (prefixOk V x R Y m j && decide (amS m ≤
        partCount V x R Y m j i + if V (amQuery x R Y m j i) = true then 1 else 0)) =
        prefixOk V x R Y m (amK m) := by
      rw [hcnt_eq, ← prefixOk_succ, hj_end]
    rw [hok_eq] at hs
    have hq_len := amQuery_len_le x R Y m j i B hxB
    have hcost_le := hmono _ _ hq_len
    have htr := OracleTrace.halt (M := amSpec p) (V := V) (cost := cost)
      (amQuery x R Y m j i) rfl hs (by simp [amSpec])
    have hupd : Function.update
        (Function.update (Function.update (fun _ => []) AMStack.k₁ [prefixOk V x R Y m (amK m)]) .done [true])
        (amSpec p).done [] = Function.update (fun _ => []) .k₁ [prefixOk V x R Y m (amK m)] := by
      funext s
      by_cases hd : s = .done
      · subst hd; simp [amSpec]
      · simp [amSpec, hd]
    rw [hupd] at htr
    exact ⟨_, by dsimp only [Cq]; omega, htr⟩
  | succ rem ih =>
    intro j i hj hi hrem
    have hcnt_le : partCount V x R Y m j i ≤ amT m := le_trans (partCount_le V x R Y m j i) (by omega)
    have hq_len := amQuery_len_le x R Y m j i B hxB
    have hcost_le := hmono _ _ hq_len
    by_cases hi' : i + 1 < amT m
    · have hstep := (exec_amStepW x R Y m j i (partCount V x R Y m j i) B (prefixOk V x R Y m j)
        (V (amQuery x R Y m j i)) hj hi hcnt_le hxB hRB hYB).1 hi'
      obtain ⟨ts, hts, hs⟩ := hstep
      have hcnt_eq : partCount V x R Y m j i + (if V (amQuery x R Y m j i) = true then 1 else 0) =
          partCount V x R Y m j (i + 1) := (partCount_succ V x R Y m j i).symm
      rw [hcnt_eq] at hs
      have hrem' : rem = (amK m - 1 - j) * amT m + (amT m - 1 - (i + 1)) := by omega
      obtain ⟨trest, htrest, hrest⟩ := ih j (i + 1) hj hi' hrem'
      have htr := OracleTrace.loop (M := amSpec p) (V := V) (cost := cost)
        (amQuery x R Y m j i) rfl hs rfl hrest
      refine ⟨_, ?_, htr⟩
      have hstep_le : cost (encodeNat (amQuery x R Y m j i)).length +
          2 * (encodeNat (amQuery x R Y m j i)).length + 4 + ts ≤ Cq := by
        dsimp only [Cq]; omega
      nlinarith
    · have hi_end : i + 1 = amT m := by omega
      have hj' : j + 1 < amK m := by
        by_contra hge
        have h1 : amK m - 1 - j = 0 := by omega
        have h2 : amT m - 1 - i = 0 := by omega
        rw [h1, h2] at hrem; simp at hrem
      have hstep := (exec_amStepW x R Y m j i (partCount V x R Y m j i) B (prefixOk V x R Y m j)
        (V (amQuery x R Y m j i)) hj hi hcnt_le hxB hRB hYB).2.1 hi_end hj'
      obtain ⟨ts, hts, hs⟩ := hstep
      have hcnt_eq : partCount V x R Y m j i + (if V (amQuery x R Y m j i) = true then 1 else 0) =
          shiftCount V x R Y m j := by
        rw [← partCount_succ, hi_end]; rfl
      have hok_eq : (prefixOk V x R Y m j && decide (amS m ≤
          partCount V x R Y m j i + if V (amQuery x R Y m j i) = true then 1 else 0)) =
          prefixOk V x R Y m (j + 1) := by
        rw [hcnt_eq, ← prefixOk_succ]
      rw [hok_eq] at hs
      have hrem' : rem = (amK m - 1 - (j + 1)) * amT m + (amT m - 1 - 0) := by
        have h1 : amK m - 1 - j = (amK m - 1 - (j + 1)) + 1 := by omega
        have h2 : amT m - 1 - i = 0 := by omega
        rw [h1, h2, add_mul, one_mul, add_zero] at hrem
        have hTpos : 1 ≤ amT m := by simp only [amT, amS]; omega
        omega
      have hTpos : 0 < amT m := by simp only [amT, amS]; omega
      obtain ⟨trest, htrest, hrest⟩ := ih (j + 1) 0 hj' hTpos hrem'
      have hpc0 : partCount V x R Y m (j + 1) 0 = 0 := by simp [partCount]
      rw [hpc0] at hrest
      have htr := OracleTrace.loop (M := amSpec p) (V := V) (cost := cost)
        (amQuery x R Y m j i) rfl hs rfl hrest
      refine ⟨_, ?_, htr⟩
      have hstep_le : cost (encodeNat (amQuery x R Y m j i)).length +
          2 * (encodeNat (amQuery x R Y m j i)).length + 4 + ts ≤ Cq := by
        dsimp only [Cq]; omega
      nlinarith

private lemma amVerifier_inP (p : Polynomial ℕ) (V : ℕ → Bool) (hV : InP V) :
    InP (amVerifier p V) := by
  obtain ⟨T_init, hT_init⟩ := exec_amInitW p
  let Q_cost : Polynomial ℕ := (Classical.choice hV).time
  let Q_arg : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * p + Polynomial.C 6
  let Q_step : Polynomial ℕ :=
    Q_cost.comp Q_arg + Polynomial.C 2 * Q_arg + Polynomial.C 4 +
      Polynomial.C 12000 * (Polynomial.X + p + Polynomial.C 4) ^ 2
  let Q_cnt : Polynomial ℕ := Polynomial.C 144 * (p + Polynomial.C 1) * (p + Polynomial.C 4)
  let timePoly : Polynomial ℕ := T_init + Q_cnt * Q_step
  refine (amSpec p).computableInPolyTime V hV (amVerifier p V) timePoly fun z => ?_
  set x := z.unpair.1
  set R := z.unpair.2.unpair.1
  set Y := z.unpair.2.unpair.2
  set L := (encodeNat x).length
  set m := p.eval L
  set n := (encodeNat z).length
  obtain ⟨t_init, hinit, ht_init⟩ := hT_init z
  have hx_len : (encodeNat x).length ≤ n := encodeNat_length_le_of_le (unpair_left_le z)
  have hR_len : (encodeNat R).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_left_le z.unpair.2) (unpair_right_le z))
  have hY_len : (encodeNat Y).length ≤ n :=
    encodeNat_length_le_of_le (le_trans (unpair_right_le z.unpair.2) (unpair_right_le z))
  have hm_le : m ≤ p.eval n := poly_eval_mono p hx_len
  have hKpos : 0 < amK m := by simp only [amK]; omega
  have hTpos : 0 < amT m := by simp only [amT, amS]; omega
  have hrem_eq : (amK m - 1 - 0) * amT m + (amT m - 1 - 0) + 1 = amK m * amT m := by
    simp only [Nat.sub_zero]
    have h1 : (amK m - 1) * amT m + amT m = amK m * amT m := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hKpos]
    omega
  obtain ⟨t_tr, ht_tr, htr⟩ := amTrace p V (fun k => Q_cost.eval k)
    (fun _ _ h => poly_eval_mono Q_cost h) x R Y m n hx_len hR_len hY_len
    ((amK m - 1 - 0) * amT m + (amT m - 1 - 0)) 0 0 hKpos hTpos rfl
  have hpc0 : partCount V x R Y m 0 0 = 0 := by simp [partCount]
  have hok0 : prefixOk V x R Y m 0 = true := by simp [prefixOk]
  rw [hpc0, hok0] at htr
  have hfin : prefixOk V x R Y m (amK m) = amVerifier p V z := by
    rw [Bool.eq_iff_iff]
    unfold prefixOk amVerifier
    dsimp only
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [shiftCount, amQuery, x, R, Y, m, L, Finset.mem_range]
    exact Iff.rfl
  rw [hfin] at htr
  refine ⟨amState x R Y m 0 0 0 true, Function.update (fun _ => []) .k₁ [amVerifier p V z],
    t_init, t_tr, hinit, htr, rfl, ?_⟩
  rw [hrem_eq] at ht_tr
  have hcnt_le : amK m * amT m ≤ Q_cnt.eval n := by
    simp only [amK, amT, amS, Q_cnt, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    have : 12 * (m + 1) * (2 * (6 * (m + 4))) = 144 * (m + 1) * (m + 4) := by ring
    rw [this]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 144 (by omega)) (by omega)
  have harg_le : 2 * n + 4 * m + 6 ≤ Q_arg.eval n := by
    simp only [Q_arg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hcost_le : Q_cost.eval (2 * n + 4 * m + 6) ≤ (Q_cost.comp Q_arg).eval n := by
    rw [Polynomial.eval_comp]; exact poly_eval_mono Q_cost harg_le
  have hstep_le : Q_cost.eval (2 * n + 4 * m + 6) + 2 * (2 * n + 4 * m + 6) + 4 +
      12000 * (n + m + 4) ^ 2 ≤ Q_step.eval n := by
    simp only [Q_step, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have hsq : (n + m + 4) ^ 2 ≤ (n + p.eval n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have htr_le : t_tr ≤ Q_cnt.eval n * Q_step.eval n :=
    le_trans ht_tr (Nat.mul_le_mul hcnt_le hstep_le)
  simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul]
  have ht_init' : t_init ≤ T_init.eval n := ht_init
  omega

private lemma main_H1 : OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1.H1 := by
  intro L p V hV hAM _ _ _
  refine ⟨amPoly p, amVerifier p V, amVerifier_inP p V hV, fun x => ?_⟩
  have hL := hAM x
  rw [amPoly_eval]
  exact ⟨fun h => amVerifier_completeness p V x (hL.1 h),
    fun h => amVerifier_soundness p V x (hL.2 h)⟩

end OMA.Proof_opg_unconditional_derandomization_of_mathcal_am_R1_H1

theorem OMA.solution : OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1.H1 :=
  OMA.Proof_opg_unconditional_derandomization_of_mathcal_am_R1_H1.main_H1
