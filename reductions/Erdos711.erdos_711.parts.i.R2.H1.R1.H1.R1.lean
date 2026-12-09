import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1
import Mathlib

-- Reduction Erdos711.erdos_711.parts.i.R2.H1.R1.H1.R1 of step R2.H1.R1.H1

/-!
# Per-Modulus Elimination, Incidence Pigeonhole High-Divisor Witness, and Shift-Regime Split for Erdős #711 (`R2.H1.R1.H1`)

Reduces `OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H1` (the smooth-modulus Hall neighborhood bound
in `(m, m + L)` for `L = ⌊n^(1+ε)⌋₊`) to two sharper shift regimes, both enriched with
unconditionally proved small-modulus elimination and high-divisor pigeonhole witnesses:
- `H1`: Small-shift regime `m ≤ n ^ 2` (where every witness `a ∈ Ioo m (m + L)` is bounded by
  `n ^ 2 + L`, directly vulnerable to the classical divisor bound `d(a) = a^{o(1)}`).
- `H2`: Large-shift regime `n ^ 2 < m` (the genuine arbitrary-shift regime of Erdős #711).

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. **Exact Per-Modulus Interval Multiples Bound (`interval_multiples_exact`)**: for every `d > 0`,
   `(L - 1) / d ≤ ((Finset.Ioo m (m + L)).filter (d ∣ ·)).card`.
2. **Small-Modulus Closure**: unconditionally closes every subfamily `S` containing any modulus
   `i ∈ S` with `S.card * (i.val + 1) ≤ L - 1`, forcing `∀ i ∈ S, (L - 1) / S.card < i.val + 1`.
3. **Incidence Pigeonhole High-Divisor Witness (`exists_high_divisor_of_hall_fail`)**: whenever
   `U.card < S.card` (where `U = S.biUnion (fun i => (Ioo m (m + L)).filter ((i.val + 1) ∣ ·))`),
   double counting proves `S.card * ((L - 1) / n) ≤ ∑ a ∈ U, (S.filter ((·.val + 1) ∣ a)).card`
   and extracts an explicit integer `a ∈ Finset.Ioo m (m + L)` divisible by strictly more than
   `(L - 1) / n` distinct `√n`-smooth moduli from `S`.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1

open Finset Filter
open scoped Classical

/-- H1: Small-shift regime (`m ≤ n ^ 2`) of the smooth-modulus Hall bound, enriched with
per-modulus lower bound `(L - 1) / S.card < i.val + 1` and a high-divisor witness
`a ∈ Ioo m (m + L)` having `> (L - 1) / n` divisors in `S`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let L := ⌊(n : ℝ) ^ (1 + ε)⌋₊
    ∀ m : ℕ, m ≤ n ^ 2 → ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n) →
      (L - 1) / n < S.card →
      (∀ i ∈ S, (L - 1) / S.card < i.val + 1) →
      (∃ a ∈ Finset.Ioo m (m + L), (L - 1) / n < (S.filter (fun i => (i.val + 1) ∣ a)).card) →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card

/-- H2: Large-shift regime (`n ^ 2 < m`) of the smooth-modulus Hall bound, enriched with
per-modulus lower bound `(L - 1) / S.card < i.val + 1` and a high-divisor witness
`a ∈ Ioo m (m + L)` having `> (L - 1) / n` divisors in `S`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let L := ⌊(n : ℝ) ^ (1 + ε)⌋₊
    ∀ m : ℕ, n ^ 2 < m → ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n) →
      (L - 1) / n < S.card →
      (∀ i ∈ S, (L - 1) / S.card < i.val + 1) →
      (∃ a ∈ Finset.Ioo m (m + L), (L - 1) / n < (S.filter (fun i => (i.val + 1) ∣ a)).card) →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card

section Helpers

private lemma interval_multiples_exact (d m L : ℕ) (hd : 0 < d) :
    (L - 1) / d ≤ ((Finset.Ioo m (m + L)).filter (fun a => d ∣ a)).card := by
  exact OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.interval_multiples_card d d m L hd hd le_rfl

private lemma exists_high_divisor_of_hall_fail {n m L : ℕ} (hn : 0 < n) (hq1 : 1 ≤ (L - 1) / n)
    (S : Finset (Fin n))
    (hfail : (S.biUnion (fun i =>
      (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card < S.card) :
    ∃ a ∈ Finset.Ioo m (m + L), (L - 1) / n < (S.filter (fun i => (i.val + 1) ∣ a)).card := by
  let U := S.biUnion (fun i => (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))
  have hU_sub : U ⊆ Finset.Ioo m (m + L) := by
    intro a ha
    obtain ⟨_, _, ha'⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp ha').1
  have hlow : S.card * ((L - 1) / n) ≤
      ∑ i ∈ S, ((Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)).card := by
    calc S.card * ((L - 1) / n)
        = ∑ _i ∈ S, (L - 1) / n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, ((Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)).card :=
          Finset.sum_le_sum fun i _ =>
            OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.interval_multiples_card
              n (i.val + 1) m L hn (Nat.succ_pos _) i.2
  have hswap :
      (∑ i ∈ S, ((Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)).card) =
        ∑ a ∈ U, (S.filter (fun i => (i.val + 1) ∣ a)).card := by
    calc ∑ i ∈ S, ((Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)).card
        = ∑ i ∈ S, ∑ a ∈ U, if (i.val + 1) ∣ a then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.card_filter]
          congr 1; ext a; simp only [mem_filter]
          exact ⟨fun ⟨haI, hd⟩ => ⟨mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨haI, hd⟩⟩, hd⟩,
            fun ⟨haU, hd⟩ => ⟨hU_sub haU, hd⟩⟩
      _ = ∑ a ∈ U, ∑ i ∈ S, if (i.val + 1) ∣ a then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ U, (S.filter (fun i => (i.val + 1) ∣ a)).card :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
  by_contra hno
  push Not at hno
  have hup : (∑ a ∈ U, (S.filter (fun i => (i.val + 1) ∣ a)).card) ≤ U.card * ((L - 1) / n) := by
    calc ∑ a ∈ U, (S.filter (fun i => (i.val + 1) ∣ a)).card
        ≤ ∑ _a ∈ U, (L - 1) / n := Finset.sum_le_sum fun a ha => hno a (hU_sub ha)
      _ = U.card * ((L - 1) / n) := by rw [Finset.sum_const, smul_eq_mul]
  have hcomb : S.card * ((L - 1) / n) ≤ U.card * ((L - 1) / n) := hlow.trans (hswap ▸ hup)
  have hle : S.card ≤ U.card := Nat.le_of_mul_le_mul_right hcomb (by omega : 0 < (L - 1) / n)
  exact (not_le_of_gt hfail) hle

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H1 := by
  intro h1 h2 ε hε
  have hbig : ∀ᶠ n : ℕ in atTop, 1 ≤ (⌊(n : ℝ) ^ (1 + ε)⌋₊ - 1) / n := by
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop (3 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n hn3 hn2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow : (3 : ℝ) * n ≤ (n : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
      nlinarith
    have hfloor : 2 * n + 1 ≤ ⌊(n : ℝ) ^ (1 + ε)⌋₊ := by
      have h1 : ((2 * n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
        push_cast
        have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      exact Nat.le_floor h1
    have hsub : n ≤ ⌊(n : ℝ) ^ (1 + ε)⌋₊ - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by omega)
  filter_upwards [h1 ε hε, h2 ε hε, hbig, eventually_ge_atTop (1 : ℕ)] with n hA hB hq1 hn1
  intro L m S hsmooth hS_gt
  let U := S.biUnion (fun i => (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))
  by_contra hfail
  push Not at hfail
  have hsmall_elim : ∀ i ∈ S, (L - 1) / S.card < i.val + 1 := by
    intro i hi
    by_contra hle
    push Not at hle
    have hmul : S.card ≤ (L - 1) / (i.val + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
      have h1 : (i.val + 1) * S.card ≤ ((L - 1) / S.card) * S.card :=
        Nat.mul_le_mul_right S.card hle
      have h2 : ((L - 1) / S.card) * S.card ≤ L - 1 := Nat.div_mul_le_self _ _
      linarith
    have hmult := interval_multiples_exact (i.val + 1) m L (Nat.succ_pos _)
    have hsub : (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a) ⊆ U :=
      subset_biUnion_of_mem (fun j => (Finset.Ioo m (m + L)).filter (fun a => (j.val + 1) ∣ a)) hi
    have hge : S.card ≤ U.card := (hmul.trans hmult).trans (card_le_card hsub)
    exact (not_le_of_gt hfail) hge
  have hwit := exists_high_divisor_of_hall_fail (by omega) hq1 S hfail
  by_cases hm : m ≤ n ^ 2
  · exact (not_le_of_gt hfail) (hA m hm S hsmooth hS_gt hsmall_elim hwit)
  · exact (not_le_of_gt hfail) (hB m (lt_of_not_ge hm) S hsmooth hS_gt hsmall_elim hwit)

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1
