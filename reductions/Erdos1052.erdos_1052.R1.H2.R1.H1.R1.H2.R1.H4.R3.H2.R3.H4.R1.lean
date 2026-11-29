import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3
import Mathlib

/-!
# Weight-method elimination of all non-near-solution branches for z = 257, m = 8 (mod 16)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H4` (`z = 257`, `4 ∣ e`, `5 ∣ n`,
`3 ∤ 1 + 257 ^ e`, `5 ∤ 1 + 257 ^ e`, `padicValNat 2 n % 16 = 8`) to the two Sylvester-type
near-solution cores containing `{3, 5, 7, 19, 31, 223}` with either `607 ∣ n` (`H1`) or
`991 ∣ n ∧ ¬ 607 ∣ n` (`H2`):

1. Since `4 ∣ m`, `5 ∤ 2 ^ m + 1`, and `5 ∤ 1 + 257 ^ e`, the simple prime `5 ∈ P` must have a
   unique parent `p5 ∈ P` with `5 ∣ p5 + 1`. Meanwhile `3 ∣ 5 + 1` uniquely, so `¬ 3 ∣ p + 1`
   for every `p ∈ P` with `p ≠ 5`, forcing `p % 3 ≠ 2` for every simple prime `p ≠ 5`.
2. This rules out all `p5 < 619` except `p5 ∈ {19, 79, 139}`.
3. A unified `master_257` weight bound separates `8191` from Mersenne leaves (tail `32768 / 32767`)
   and `4111, 16447` from `257`-leaves (tail `(257^3/(257^3-3)) * (264196/264194) * (131584/131582)`),
   proving `padicValNat 2 n ≤ 23` for:
   - all `p5 ≥ 619` (4 cases on `{13, 103, 823}`),
   - `p5 = 139` (`139` consumes `7` as well, pinning `β 7 = 8 / 7`),
   - all of `p5 = 79` (both `13 ∈ P` and `13 ∉ P`),
   - all of `p5 = 19` except `{7, 31, 223, 607} ⊆ P` and `{7, 31, 223, 991} ⊆ P ∧ 607 ∉ P`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H4
-- Credit: @jack-uf

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H4_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mersenne_small tail_bound B_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen zleaf_bound
  fiber_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem balance_q {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < ((257 ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos (by norm_num : 0 < 257) e
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * ((1 + 257 ^ e : ℕ) : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * ((257 ^ e : ℕ) : ℚ) * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have eprod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [eprod]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem lower_kill {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((257 ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos (by norm_num : 0 < 257) e
  have hK : (1 : ℚ) ≤ ((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

private theorem lower_kill_bound {m e M : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P)
    (h2 : (2 : ℚ) ≤ (∏ p ∈ S, (1 + 1 / (p : ℚ))) * (1 + 1 / (M : ℚ))) :
    ∀ r ∈ P, r ∉ S → M < r := by
  intro r hrP hrS
  by_contra hle
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (hP r hrP).1.pos
  have hrM : (r : ℚ) ≤ M := by exact_mod_cast (by omega : r ≤ M)
  have h1 : 1 + 1 / (M : ℚ) ≤ 1 + 1 / (r : ℚ) := by
    have := one_div_le_one_div_of_le hrpos hrM
    linarith
  have hprod0 : (0 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  refine lower_kill hP E (Finset.insert_subset hrP hS) ?_
  rw [Finset.prod_insert hrS, mul_comm]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hprod0)

private theorem step_ge {c t p : ℕ} {wp bc : ℚ} (ht : 2 ≤ t) (htp : t ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti ht htp)) (by positivity)).trans hw

private theorem mersenne_small5 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  by_cases h8 : q < 8191
  · rcases mersenne_small hq hk h8 with rfl | rfl | rfl | rfl <;> omega
  · have hk13 : 13 ≤ k := by
      by_contra h
      have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk17 : k < 17 := by
      by_contra h
      have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    · omega
    · have hq14 : q = 16383 := by omega
      subst hq14; norm_num at hq
    · have hq15 : q = 32767 := by omega
      subst hq15; norm_num at hq
    · have hq16 : q = 65535 := by omega
      subst hq16; norm_num at hq

private theorem mersenne_bound5 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small5 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hq
      exact ⟨h1', by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private theorem z257_leaves_rest {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter (fun x => x ≠ 16447),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582)) := by
  have hz : Nat.Prime 257 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 257 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter (fun x => x ≠ 16447)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 257 ∣ x + 1 ∧ x ≠ 4111 ∧ x ≠ 16447 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    obtain ⟨h5, h6⟩ := Finset.mem_filter.mp h3
    exact ⟨h5, h6, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      16974593 / 16974590 := by
    have h := zleaf_bound (z := 257) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 257 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (257 ^ 3 : ℕ) = 257 ^ 2 * 257 by ring] at h3
          exact hzpow k ((by norm_num : (257 : ℕ) ∣ 257 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (257 ^ 3 : ℕ) = 257 * 257 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 264196 / 264194 := by
    have h := fiber_bound (u := 2 ^ 2 * 257 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 257 hj3) _
        rw [hj2] at hkj
        have hk3 : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hxeq : x = 2 ^ k * 257 ^ 2 - 1 := by rw [← hkj, Nat.add_sub_cancel]
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 131584 / 131582 := by
    have h := fiber_bound (u := 2 ^ 9 * 257) (by norm_num)
      ((S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hk10 : 10 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hne4111 := (hmem x hxS).2.2.1
          have hne16447 := (hmem x hxS).2.2.2
          have hxeq : x = 2 ^ k * 257 - 1 := by rw [← hkj, Nat.add_sub_cancel]
          interval_cases k
          all_goals (rw [hxeq] at hxp hne4111 hne16447;
            first | (norm_num at hne4111; done) | (norm_num at hne16447; done) | (norm_num at hxp))
        refine ⟨k - 9, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 257 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1))
    (fun x => 257 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem master_257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 4111 ∧ 1 ≤ β 16447)
    (hfin : (16777217 / 16777216 : ℚ) * ((4362470402 : ℚ) / 4362470401) *
      (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) *
        (β 4111 * (β 16447 * ((16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582)))))) < 2) :
    False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos (by norm_num : 0 < 257) e) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) :=
    mersenne_bound5 β _ (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
  have hZ4111 : ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x = 4111), β x ≤ β 4111 := by
    have hsub : (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x = 4111) ⊆ ({4111} : Finset ℕ) :=
      fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by rw [Finset.mem_singleton.mp hx]; exact h1.2.2.2.2.2.1)
    rwa [Finset.prod_singleton] at h
  have hZ16447 : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter
      (fun x => x = 16447), β x ≤ β 16447 := by
    have hsub : ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter
        (fun x => x = 16447) ⊆ ({16447} : Finset ℕ) :=
      fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (fun x hx _ => by rw [Finset.mem_singleton.mp hx]; exact h1.2.2.2.2.2.2)
    rwa [Finset.prod_singleton] at h
  have hZrest : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter
      (fun x => x ≠ 16447), β x ≤
      (16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582)) := by
    have hle : ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter
        (fun x => x ≠ 16447), β x ≤
        ∏ x ∈ ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)).filter
        (fun x => x ≠ 16447), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
    exact hle.trans (z257_leaves_rest (fun x hx => hP x (hLP hx)) hleaf)
  have hZ2 : ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111), β x ≤
      β 16447 * ((16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 4111)) (fun x => x = 16447) β]
    refine mul_le_mul hZ16447 hZrest ?_ (by linarith [h1.2.2.2.2.2.2])
    exact Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      β 4111 * (β 16447 * ((16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 257 ∣ x + 1))
      (fun x => x = 4111) β]
    refine mul_le_mul hZ4111 hZ2 ?_ (by linarith [h1.2.2.2.2.2.1])
    exact Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le
  have hX : ∏ x ∈ L, β x ≤
      ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) *
        (β 4111 * (β 16447 * ((16974593 / 16974590 : ℚ) * ((264196 / 264194) * (131584 / 131582))))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    refine mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) ?_
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2.1]
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith [h1.2.2.2.2.1]
    positivity
  have h2m : 1 + 1 / (2 : ℚ) ^ m ≤ 16777217 / 16777216 := by
    have hp24 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at hp24 ⊢; linarith
  have hKK : ((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) ≤ (4362470402 : ℚ) / 4362470401 := by
    have hpow : (257 ^ 4 : ℕ) ≤ 257 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hpowq : ((257 ^ 4 : ℕ) : ℚ) ≤ ((257 ^ e : ℕ) : ℚ) := by exact_mod_cast hpow
    have hpos4 : (0 : ℚ) < ((257 ^ 4 : ℕ) : ℚ) := by norm_num
    have hval : ((257 ^ 4 : ℕ) : ℚ) = 4362470401 := by norm_num
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos4 hpowq) (by norm_num), Nat.cast_add, Nat.cast_one]
    linarith
  have h12 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (16777217 / 16777216 : ℚ) * ((4362470402 : ℚ) / 4362470401) :=
    mul_le_mul h2m hKK (by positivity) (by norm_num)
  have hprod_le := mul_le_mul h12 hX (Finset.prod_nonneg fun x hx => (hpos x hx).le) (by norm_num)
  linarith

private theorem child_cases_z {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * 257 ∣ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = 257
    · right
      have h257k : 257 ∣ k := hqz ▸ hqo.trans hok
      have h514k : 2 * 257 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2k h257k
      have hmuld : c * (2 * 257) ∣ c * k := Nat.mul_dvd_mul_left c h514k
      have heq : 2 * c * 257 = c * (2 * 257) := by ring
      rwa [heq]
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem child_cases_min {N c K : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hsq : ¬ c * c ∣ N)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ c → c' ∣ N → K ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * K ≤ N ∨ 2 * c * 257 ∣ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hck : ¬ c ∣ k := fun h => hsq (Nat.mul_dvd_mul_left c h)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hqc : (k / 2 ^ k.factorization 2).minFac ≠ c := fun h => hck (h ▸ hqo.trans hok)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = 257
    · right
      have h257k : 257 ∣ k := hqz ▸ hqo.trans hok
      have h514k : 2 * 257 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2k h257k
      have hmuld : c * (2 * 257) ∣ c * k := Nat.mul_dvd_mul_left c h514k
      have heq : 2 * c * 257 = c * (2 * 257) := by ring
      rwa [heq]
    · left
      have hKq : K ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz hqc ((hqo.trans hok).mul_left c)
      have hKo : K ≤ k / 2 ^ k.factorization 2 := hKq.trans (Nat.minFac_le hopos)
      calc 2 * c * K = c * (2 * K) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKo)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 61 * 2 ^ 3 ≤ 61 * 2 ^ i := Nat.mul_le_mul_left 61 h1
      omega
    have hp_eq : p = 61 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R61_no487 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 61 ≤ c') (hne0 : p ≠ 487) :
    1951 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 61 * 2 ^ 5 ≤ 61 * 2 ^ i := Nat.mul_le_mul_left 61 h1
      omega
    have hp_eq : p = 61 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem R79_no157 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 79 ≤ c') (hne0 : p ≠ 157) :
    631 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 79 * 2 ^ 3 ≤ 79 * 2 ^ i := Nat.mul_le_mul_left 79 h1
      omega
    have hp_eq : p = 79 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem R79_no157_631 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 79 ≤ c') (hne0 : p ≠ 157) (hne1 : p ≠ 631) :
    10111 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0 hne1
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 79 * 2 ^ 7 ≤ 79 * 2 ^ i := Nat.mul_le_mul_left 79 h1
      omega
    have hp_eq : p = 79 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1; omega

private theorem R103_no823 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 103 ≤ c') (hne0 : p ≠ 823) :
    13183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 103 * 2 ^ 7 ≤ 103 * 2 ^ i := Nat.mul_le_mul_left 103 h1
      omega
    have hp_eq : p = 103 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 127 ≤ c') :
    32257 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 127 * 2 ^ 8 ≤ 127 * 2 ^ i := Nat.mul_le_mul_left 127 h1
      omega
    have hp_eq : p = 127 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R157_no313 {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 157 ≤ c') (hne0 : p ≠ 313) :
    5023 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 157 * 2 ^ 5 ≤ 157 * 2 ^ i := Nat.mul_le_mul_left 157 h1
      omega
    have hp_eq : p = 157 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem R223 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 223 ≤ c') :
    1783 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 223 * 2 ^ 3 ≤ 223 * 2 ^ i := Nat.mul_le_mul_left 223 h1
      omega
    have hp_eq : p = 223 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R223_no1783 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 223 ≤ c') (hne0 : p ≠ 1783) :
    99457 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 223 * 2 ^ 9 ≤ 223 * 2 ^ i := Nat.mul_le_mul_left 223 h1
      omega
    have hp_eq : p = 223 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem R313 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 313 ≤ c') :
    2503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 313 * 2 ^ 3 ≤ 313 * 2 ^ i := Nat.mul_le_mul_left 313 h1
      omega
    have hp_eq : p = 313 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R433 {p : ℕ} (hp : p.Prime) (hd : 433 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 433 ≤ c') :
    3463 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 433 * 2 ^ 3 ≤ 433 * 2 ^ i := Nat.mul_le_mul_left 433 h1
      omega
    have hp_eq : p = 433 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 487 ≤ c') :
    1949 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 487 * 2 ^ 3 ≤ 487 * 2 ^ i := Nat.mul_le_mul_left 487 h1
      omega
    have hp_eq : p = 487 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R607 {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 607 ≤ c') :
    1213 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 1 := by
      by_contra hcon
      have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 607 * 2 ^ 1 ≤ 607 * 2 ^ i := Nat.mul_le_mul_left 607 h1
      omega
    have hp_eq : p = 607 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R607_no1213 {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 607 ≤ c') (hne0 : p ≠ 1213) :
    19423 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 607 * 2 ^ 5 ≤ 607 * 2 ^ i := Nat.mul_le_mul_left 607 h1
      omega
    have hp_eq : p = 607 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

set_option maxHeartbeats 800000 in
private theorem R631 {p : ℕ} (hp : p.Prime) (hd : 631 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 631 ≤ c') :
    324333 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 631 * 2 ^ 10 ≤ 631 * 2 ^ i := Nat.mul_le_mul_left 631 h1
      omega
    have hp_eq : p = 631 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R823 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 823 ≤ c') :
    423021 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 10 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R991 {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 991 ≤ c') :
    7927 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 991 * 2 ^ 3 ≤ 991 * 2 ^ i := Nat.mul_le_mul_left 991 h1
      omega
    have hp_eq : p = 991 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R1213 {p : ℕ} (hp : p.Prime) (hd : 1213 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 1213 ≤ c') :
    623481 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 1213 * 2 ^ 10 ≤ 1213 * 2 ^ i := Nat.mul_le_mul_left 1213 h1
      omega
    have hp_eq : p = 1213 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R1663 {p : ℕ} (hp : p.Prime) (hd : 1663 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 1663 ≤ c') :
    854781 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 1663 * 2 ^ 10 ≤ 1663 * 2 ^ i := Nat.mul_le_mul_left 1663 h1
      omega
    have hp_eq : p = 1663 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R1783 {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 1783 ≤ c') :
    228223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 1783 * 2 ^ 7 ≤ 1783 * 2 ^ i := Nat.mul_le_mul_left 1783 h1
      omega
    have hp_eq : p = 1783 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R4111 {p : ℕ} (hp : p.Prime) (hd : 4111 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 4111 ≤ c') :
    8221 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 1 := by
      by_contra hcon
      have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 4111 * 2 ^ 1 ≤ 4111 * 2 ^ i := Nat.mul_le_mul_left 4111 h1
      omega
    have hp_eq : p = 4111 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R4111_no8221 {p : ℕ} (hp : p.Prime) (hd : 4111 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 4111 ≤ c') (hne0 : p ≠ 8221) :
    32887 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 4111 * 2 ^ 3 ≤ 4111 * 2 ^ i := Nat.mul_le_mul_left 4111 h1
      omega
    have hp_eq : p = 4111 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

set_option maxHeartbeats 1600000 in
private theorem R8191 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 8191 ≤ c') :
    16381 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 1 := by
      by_contra hcon
      have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8191 * 2 ^ 1 ≤ 8191 * 2 ^ i := Nat.mul_le_mul_left 8191 h1
      omega
    have hp_eq : p = 8191 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R8191_no16381 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 8191 ≤ c') (hne0 : p ≠ 16381) :
    262111 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8191 * 2 ^ 5 ≤ 8191 * 2 ^ i := Nat.mul_le_mul_left 8191 h1
      omega
    have hp_eq : p = 8191 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

set_option maxHeartbeats 1600000 in
private theorem R8221 {p : ℕ} (hp : p.Prime) (hd : 8221 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 8221 ≤ c') :
    263071 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8221 * 2 ^ 5 ≤ 8221 * 2 ^ i := Nat.mul_le_mul_left 8221 h1
      omega
    have hp_eq : p = 8221 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R16381 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 16381 ≤ c') :
    8419833 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 16381 * 2 ^ 10 ≤ 16381 * 2 ^ i := Nat.mul_le_mul_left 16381 h1
      omega
    have hp_eq : p = 16381 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R16447 {p : ℕ} (hp : p.Prime) (hd : 16447 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ∣ p + 1 → 16447 ≤ c') :
    8453757 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 16447 * 2 ^ 10 ≤ 16447 * 2 ^ i := Nat.mul_le_mul_left 16447 h1
      omega
    have hp_eq : p = 16447 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R7_ge152 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 7 → c' ∣ p + 1 → 152 ≤ c') (hne0 : p ≠ 13) (hne1 : p ≠ 223) :
    2127 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 7 * 2 ^ 9 ≤ 7 * 2 ^ i := Nat.mul_le_mul_left 7 h1
      omega
    have hp_eq : p = 7 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1; omega

set_option maxHeartbeats 800000 in
private theorem R7_ge263 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 7 → c' ∣ p + 1 → 263 ≤ c') (hne0 : p ≠ 13) (hne1 : p ≠ 223) :
    3583 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 7 * 2 ^ 9 ≤ 7 * 2 ^ i := Nat.mul_le_mul_left 7 h1
      omega
    have hp_eq : p = 7 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1; omega

set_option maxHeartbeats 800000 in
private theorem R13_ge631 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 13 → c' ∣ p + 1 → 631 ≤ c') (hne0 : p ≠ 103) (hne1 : p ≠ 1663) :
    6681 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 13 * 2 ^ 10 ≤ 13 * 2 ^ i := Nat.mul_le_mul_left 13 h1
      omega
    have hp_eq : p = 13 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1; omega

set_option maxHeartbeats 800000 in
private theorem R19_ge152 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 19 → c' ∣ p + 1 → 152 ≤ c') (hne0 : p ≠ 37) (hne1 : p ≠ 151) (hne2 : p ≠ 607) :
    5775 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1 hne2
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 19 * 2 ^ 9 ≤ 19 * 2 ^ i := Nat.mul_le_mul_left 19 h1
      omega
    have hp_eq : p = 19 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1 hne2; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hne2; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1 hne2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1 hne2; omega

set_option maxHeartbeats 800000 in
private theorem R19_ge477 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 19 → c' ∣ p + 1 → 477 ≤ c') (hne0 : p ≠ 37) (hne1 : p ≠ 151) (hne2 : p ≠ 607) :
    18125 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1 hne2
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 10 := by
      by_contra hcon
      have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 19 * 2 ^ 10 ≤ 19 * 2 ^ i := Nat.mul_le_mul_left 19 h1
      omega
    have hp_eq : p = 19 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1 hne2; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hne2; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1 hne2; omega
  · obtain ⟨t, ht⟩ := h
    have ht1 : t = 1 := by clear h2 hp2 hne0 hne1 hne2; omega
    rw [ht1, mul_one] at ht
    have hpeq : p = 9765 := by clear h2 hp2 hne0 hne1 hne2; omega
    rw [hpeq] at hp; norm_num at hp

private theorem R31_ge477 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 31 → c' ∣ p + 1 → 477 ≤ c') (hne0 : p ≠ 61) (hne1 : p ≠ 991) :
    3967 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0 hne1
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 31 * 2 ^ 7 ≤ 31 * 2 ^ i := Nat.mul_le_mul_left 31 h1
      omega
    have hp_eq : p = 31 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0 hne1; first | (norm_num at hne0; done) | (norm_num at hne1; done) | (norm_num at hp))
  · clear h2 hp2 hne0 hne1; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0 hne1; omega

private theorem R37_ge86 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (hsq : ¬ 37 * 37 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 257 → c' ≠ 37 → c' ∣ p + 1 → 86 ≤ c') (hne0 : p ≠ 73) :
    3181 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hsq hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_min (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hsq hmin
  clear hd hsq hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 37 * 2 ^ 7 ≤ 37 * 2 ^ i := Nat.mul_le_mul_left 37 h1
      omega
    have hp_eq : p = 37 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne0; first | (norm_num at hne0; done) | (norm_num at hp))
  · clear h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2 hne0; omega

private theorem pair_7_37 {p : ℕ} (hp : p.Prime) (hc : 7 ∣ p + 1) (hx : 37 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) : 3583 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 7 * 37 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 37)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 518 ∣ p + 1 := by
    have h1 : 2 * (7 * 37) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 7)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 37)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (7 * 37) = 518 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 7 := by omega
  interval_cases j
  · rcases hp.eq_one_or_self_of_dvd 11 ⟨47, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨345, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨518, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 19 ⟨109, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨863, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨1036, by omega⟩

private theorem pair_7_127 {p : ℕ} (hp : p.Prime) (hc : 7 ∣ p + 1) (hx : 127 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) (hne0 : p ≠ 1777) : 3583 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 7 * 127 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 127)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 1778 ∣ p + 1 := by
    have h1 : 2 * (7 * 127) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 7)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 127)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (7 * 127) = 1778 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 3 := by omega
  interval_cases j
  · exact hne0 (by omega)
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨1185, by omega⟩ with h | h <;> omega

private theorem pair_7_19 {p : ℕ} (hp : p.Prime) (hc : 7 ∣ p + 1) (hx : 19 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) (hsqc : ¬ 7 * 7 ∣ p + 1) (hne0 : p ≠ 1063) : 2127 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 7 * 19 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 266 ∣ p + 1 := by
    have h1 : 2 * (7 * 19) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 7)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 19)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (7 * 19) = 266 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 8 := by omega
  interval_cases j
  · rcases hp.eq_one_or_self_of_dvd 5 ⟨53, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨177, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨266, by omega⟩
  · exact hne0 (by omega)
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨443, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨532, by omega⟩
  · exact hsqc ⟨38, by omega⟩

private theorem pair_7_31 {p : ℕ} (hp : p.Prime) (hc : 7 ∣ p + 1) (hx : 31 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) (hne0 : p ≠ 433) : 2127 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 7 * 31 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 434 ∣ p + 1 := by
    have h1 : 2 * (7 * 31) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 7)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 31)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (7 * 31) = 434 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 5 := by omega
  interval_cases j
  · exact hne0 (by omega)
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨289, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨434, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 5 ⟨347, by omega⟩ with h | h <;> omega

private theorem pair_19_31_5775 {p : ℕ} (hp : p.Prime) (hc : 19 ∣ p + 1) (hx : 31 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) : 5775 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 19 * 31 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 1178 ∣ p + 1 := by
    have h1 : 2 * (19 * 31) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 19)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 31)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (19 * 31) = 1178 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 5 := by omega
  interval_cases j
  · rcases hp.eq_one_or_self_of_dvd 11 ⟨107, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨785, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨1178, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 7 ⟨673, by omega⟩ with h | h <;> omega

set_option maxHeartbeats 800000 in
private theorem pair_19_31_18125 {p : ℕ} (hp : p.Prime) (hc : 19 ∣ p + 1) (hx : 31 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) (hno5 : ¬ 5 ∣ p + 1) (hno13 : ¬ 13 ∣ p + 1) : 18125 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 19 * 31 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 1178 ∣ p + 1 := by
    have h1 : 2 * (19 * 31) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 19)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 31)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (19 * 31) = 1178 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 16 := by omega
  interval_cases j
  · rcases hp.eq_one_or_self_of_dvd 11 ⟨107, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨785, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨1178, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 7 ⟨673, by omega⟩ with h | h <;> omega
  · exact hno5 ⟨1178, by omega⟩
  · exact hno3 ⟨2356, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 5 ⟨1649, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨3141, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨3534, by omega⟩
  · exact hno5 ⟨2356, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨4319, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨4712, by omega⟩
  · exact hno13 ⟨1178, by omega⟩
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨5497, by omega⟩ with h | h <;> omega
  · exact hno3 ⟨5890, by omega⟩

private theorem pair_19_223_18125 {p : ℕ} (hp : p.Prime) (hc : 19 ∣ p + 1) (hx : 223 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) : 18125 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hc
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hc hx hno3 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcx : 19 * 223 ∣ p + 1 :=
    ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 223)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hc hx
  have hstep : 8474 ∣ p + 1 := by
    have h1 : 2 * (19 * 223) ∣ p + 1 :=
      (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 19)).mpr (by decide))
        ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 223)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2 hcx
    rwa [show 2 * (19 * 223) = 8474 by norm_num] at h1
  obtain ⟨j, hj⟩ := hstep
  have hj0 : 1 ≤ j := by omega
  have hj_ub : j < 3 := by omega
  interval_cases j
  · rcases hp.eq_one_or_self_of_dvd 37 ⟨229, by omega⟩ with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨5649, by omega⟩ with h | h <;> omega

set_option maxHeartbeats 800000 in
private theorem R7_no13 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1)
    (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 7 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (exfalso; apply h49; rw [hk]; norm_num; done)

set_option maxHeartbeats 800000 in
private theorem R7_no13_223 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (h49 : ¬ 7 * 7 ∣ p + 1) (hne1 : p ≠ 13) (hne2 : p ≠ 223) : 433 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 62 := by omega
  have hp_eq : p = 7 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (exfalso; apply h49; rw [hk]; norm_num; done)

set_option maxHeartbeats 800000 in
private theorem R13_no103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd h3 h5 h7 h11 h17 h43 hsq hne hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 :=
    (show (26 : ℕ) = 2 * 13 by norm_num) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h26
  have hk_ub : k < 64 := by omega
  have hp_eq : p = 26 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h17; rw [hk]; norm_num; done)
    | (exfalso; apply h43; rw [hk]; norm_num; done)
    | (exfalso; apply hsq; rw [hk]; norm_num; done)

private theorem R19_no37 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h31 : ¬ 31 ∣ p + 1)
    (hne : p ≠ 37) : 151 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 8 := by omega
  have hp_eq : p = 19 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (exfalso; apply h31; rw [hk]; norm_num; done)

set_option maxHeartbeats 800000 in
private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hne : p ≠ 61) : 991 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 31 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)

set_option maxHeartbeats 800000 in
private theorem R5_classify {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h25 : ¬ 5 * 5 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1) (h23 : ¬ 23 ∣ p + 1) (h41 : ¬ 41 ∣ p + 1) :
    p = 19 ∨ p = 79 ∨ p = 139 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne19, hne79, hne139, hlt⟩ := hcon
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd h3 h25 h11 h19 h23 h41 hne19 hne79 hne139 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h10 : 10 ∣ p + 1 :=
    (show (10 : ℕ) = 2 * 5 by norm_num) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h10
  have hk_ub : k < 62 := by omega
  have hp_eq : p = 10 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (rw [hp_eq] at hp; norm_num at hp; done)
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h25; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h19; rw [hk]; norm_num; done)
    | (exfalso; apply h23; rw [hk]; norm_num; done)
    | (exfalso; apply h41; rw [hk]; norm_num; done)

private theorem leaf_1a {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h5ge : ∀ p ∈ P, 5 ∣ p + 1 → 619 ≤ p)
    (h13 : 13 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (620 / 618)) else if x = 5 then 6 / 5 * (620 / 618) else if x = 7 then 8 / 7 * (224 / 222) else if x = 31 then 32 / 30 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (620 / 618)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (620 / 618) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 30 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge : 619 ≤ q := h5ge q hq hd
      rw [b5]; exact step_ge (t := 619) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ q := by
        by_cases h5q : 5 ∣ q + 1
        · have := h5ge q hq h5q; omega
        · exact R7_no13 (hP q hq).1 hd (fun h => by rw [T3 q hq h] at hd; norm_num at hd) h5q
            (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
            (F6 7 (by norm_num) (by decide) (by simp) q hq) (fun h => h13 (h ▸ hq))
      rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exfalso; apply hne; rw [b31]; norm_num
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_1b {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h5ge : ∀ p ∈ P, 5 ∣ p + 1 → 619 ≤ p)
    (h13 : 13 ∈ P)
    (h31 : 31 ∉ P)
    (h103 : 103 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (F1 11 (by norm_num) (by decide) (by simp) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (620 / 618)) else if x = 5 then 6 / 5 * (620 / 618) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else if x = 13 then 14 / 13 * (1664 / 1662) else if x = 31 then 1 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (620 / 618)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (620 / 618) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge : 619 ≤ q := h5ge q hq hd
      rw [b5]; exact step_ge (t := 619) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ q := R13_no103 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := h17 (F1 17 (by norm_num) (by decide) (by simp) q hq h); exact this)
        (fun h => by have := h43 (F1 43 (by norm_num) (by decide) (by simp) q hq h); exact this)
        (F6 13 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h103 (h ▸ hq))
      rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_1c {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h5ge : ∀ p ∈ P, 5 ∣ p + 1 → 619 ≤ p)
    (h13 : 13 ∈ P)
    (h103 : 103 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h823 : 823 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (620 / 618)) else if x = 5 then 6 / 5 * (620 / 618) else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) else if x = 13 then 14 / 13 * (104 / 103 * (13184 / 13182)) else if x = 103 then 104 / 103 * (13184 / 13182) else if x = 31 then 1 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (620 / 618)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (620 / 618) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (13184 / 13182) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge : 619 ≤ q := h5ge q hq hd
      rw [b5]; exact step_ge (t := 619) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) (by simp) q hq 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 13183 ≤ q := R103_no823 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h823 (h ▸ hq))
      rw [b103]; exact step_ge (t := 13183) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_1d {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h5ge : ∀ p ∈ P, 5 ∣ p + 1 → 619 ≤ p)
    (h13 : 13 ∈ P)
    (h103 : 103 ∈ P)
    (h823 : 823 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (620 / 618)) else if x = 5 then 6 / 5 * (620 / 618) else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (423022 / 423020)))) else if x = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (423022 / 423020))) else if x = 103 then 104 / 103 * (824 / 823 * (423022 / 423020)) else if x = 823 then 824 / 823 * (423022 / 423020) else if x = 31 then 1 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (620 / 618)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (620 / 618) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (423022 / 423020)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (423022 / 423020))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (423022 / 423020)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (423022 / 423020) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge : 619 ≤ q := h5ge q hq hd
      rw [b5]; exact step_ge (t := 619) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) (by simp) q hq 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : q = 823 := F3 103 (by norm_num) (by decide) (by simp) q hq 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 423021 ≤ q := R823 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b823]; exact step_ge (t := 423021) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_2 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h139 : 139 ∈ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (140 / 138)) else if x = 5 then 6 / 5 * (140 / 138) else if x = 7 then 8 / 7 else if x = 31 then 32 / 30 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (140 / 138)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (140 / 138) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 30 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 139 := F3 5 (by norm_num) (by decide) (by simp) q hq 139 h139 hd (by norm_num)
      rw [b5]; exact step_ge (t := 139) (by norm_num) (le_refl _) (hB 139 hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 139 := F3 7 (by norm_num) (by decide) (by simp) q hq 139 h139 hd (by norm_num)
      have := hmin 5 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e31 : c = 31
    · subst e31
      exfalso; apply hne; rw [b31]; norm_num
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_i {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h13 : 13 ∈ P)
    (h31 : 31 ∉ P)
    (h103 : 103 ∉ P)
    (h127 : 127 ∉ P)
    (h157 : 157 ∉ P)
    (h631 : 631 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (F1 11 (by norm_num) (by decide) (by simp) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (10112 / 10110))) else if x = 5 then 6 / 5 * (80 / 79 * (10112 / 10110)) else if x = 79 then 80 / 79 * (10112 / 10110) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else if x = 13 then 14 / 13 * (1664 / 1662) else if x = 31 then 1 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (10112 / 10110))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (10112 / 10110)) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (10112 / 10110) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e7 e13 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e7 e13 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      have hge : 10111 ≤ q := R79_no157_631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h157 (h ▸ hq)) (fun h => h631 (h ▸ hq))
      rw [b79]; exact step_ge (t := 10111) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ q := R13_no103 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := h17 (F1 17 (by norm_num) (by decide) (by simp) q hq h); exact this)
        (fun h => by have := h43 (F1 43 (by norm_num) (by decide) (by simp) q hq h); exact this)
        (F6 13 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h103 (h ▸ hq))
      rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e7 e13 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_A {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h31 : 31 ∉ P)
    (h103 : 103 ∉ P)
    (h127 : 127 ∉ P)
    (h1663 : 1663 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow : ∀ r ∈ P, r ∉ ({3, 5, 7, 13, 79, 631} : Finset ℕ) → 744 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (6682 / 6680)) else if x = 13 then 14 / 13 * (6682 / 6680) else if x = 31 then 1 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (6682 / 6680)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (6682 / 6680) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e631 e7 e13 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 6681 ≤ q := R13_ge631 (hP q hq).1 hd (F6 13 (by norm_num) (by decide) (by simp) q hq)
        (fun c' h1 h2 h257 hne13 hcd => by
          have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
          have h13le : 13 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
          by_cases hcS : c' ∈ ({3, 5, 7, 13, 79, 631} : Finset ℕ)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
            rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · exact absurd rfl hne13
            · have hq631 : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hcd (by norm_num)
              rw [hq631] at hd; norm_num at hd
            · omega
          · have := hlow c' hcP hcS; omega)
        (fun h => h103 (h ▸ hq)) (fun h => h1663 (h ▸ hq))
      rw [b13]; exact step_ge (t := 6681) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_B1 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h1663 : 1663 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h4111 : 4111 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) else if x = 13 then 14 / 13 * (1664 / 1663 * (854782 / 854780)) else if x = 1663 then 1664 / 1663 * (854782 / 854780) else if x = 31 then 1 else if x = 127 then 1 else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else if x = 4111 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1663 * (854782 / 854780)) := by rw [hβ]; norm_num
  have b1663 : β 1663 = 1664 / 1663 * (854782 / 854780) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 1663 → c ≠ 31 → c ≠ 127 → c ≠ 16447 → c ≠ 4111 → c ≠ 8191 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e1663, if_neg e31, if_neg e127, if_neg e16447, if_neg e4111, if_neg e8191]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e1663 : p = 1663
    · subst e1663; rw [b1663]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; exact absurd hp h4111
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    rw [bd p e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 1663 := F3 13 (by norm_num) (by decide) (by simp) q hq 1663 h1663 hd (by norm_num)
      rw [b13, b1663]; norm_num
    by_cases e1663 : c = 1663
    · subst e1663
      have hge : 854781 ≤ q := R1663 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1663]; exact step_ge (t := 854781) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      exact absurd hc h4111
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111], by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_B2 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h1663 : 1663 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h8221 : 8221 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) else if x = 13 then 14 / 13 * (1664 / 1663 * (854782 / 854780)) else if x = 1663 then 1664 / 1663 * (854782 / 854780) else if x = 31 then 1 else if x = 127 then 1 else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else if x = 4111 then 4112 / 4111 * (32888 / 32886) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1663 * (854782 / 854780)) := by rw [hβ]; norm_num
  have b1663 : β 1663 = 1664 / 1663 * (854782 / 854780) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (32888 / 32886) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 1663 → c ≠ 31 → c ≠ 127 → c ≠ 16447 → c ≠ 4111 → c ≠ 8191 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e1663, if_neg e31, if_neg e127, if_neg e16447, if_neg e4111, if_neg e8191]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e1663 : p = 1663
    · subst e1663; rw [b1663]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    rw [bd p e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 1663 := F3 13 (by norm_num) (by decide) (by simp) q hq 1663 h1663 hd (by norm_num)
      rw [b13, b1663]; norm_num
    by_cases e1663 : c = 1663
    · subst e1663
      have hge : 854781 ≤ q := R1663 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1663]; exact step_ge (t := 854781) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 32887 ≤ q := R4111_no8221 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h8221 (h ▸ hq))
      rw [b4111]; exact step_ge (t := 32887) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8191) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_B3 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h1663 : 1663 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h8221 : 8221 ∈ P)
    (h8191 : 8191 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) else if x = 13 then 14 / 13 * (1664 / 1663 * (854782 / 854780)) else if x = 1663 then 1664 / 1663 * (854782 / 854780) else if x = 31 then 1 else if x = 127 then 1 else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else if x = 4111 then 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) else if x = 8221 then 8222 / 8221 * (263072 / 263070) else if x = 8191 then 1 else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1663 * (854782 / 854780)) := by rw [hβ]; norm_num
  have b1663 : β 1663 = 1664 / 1663 * (854782 / 854780) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) := by rw [hβ]; norm_num
  have b8221 : β 8221 = 8222 / 8221 * (263072 / 263070) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 1663 → c ≠ 31 → c ≠ 127 → c ≠ 16447 → c ≠ 4111 → c ≠ 8221 → c ≠ 8191 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e1663, if_neg e31, if_neg e127, if_neg e16447, if_neg e4111, if_neg e8221, if_neg e8191]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e1663 : p = 1663
    · subst e1663; rw [b1663]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e8221 : p = 8221
    · subst e8221; rw [b8221]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; exact absurd hp h8191
    rw [bd p e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 1663 := F3 13 (by norm_num) (by decide) (by simp) q hq 1663 h1663 hd (by norm_num)
      rw [b13, b1663]; norm_num
    by_cases e1663 : c = 1663
    · subst e1663
      have hge : 854781 ≤ q := R1663 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1663]; exact step_ge (t := 854781) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      obtain rfl : q = 8221 := F3 4111 (by norm_num) (by decide) (by simp) q hq 8221 h8221 hd (by norm_num)
      rw [b4111, b8221]; norm_num
    by_cases e8221 : c = 8221
    · subst e8221
      have hge : 263071 ≤ q := R8221 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8221]; exact step_ge (t := 263071) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      exact absurd hc h8191
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191], by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_B4 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h1663 : 1663 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h8221 : 8221 ∈ P)
    (h16381 : 16381 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) else if x = 13 then 14 / 13 * (1664 / 1663 * (854782 / 854780)) else if x = 1663 then 1664 / 1663 * (854782 / 854780) else if x = 31 then 1 else if x = 127 then 1 else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else if x = 4111 then 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) else if x = 8221 then 8222 / 8221 * (263072 / 263070) else if x = 8191 then 8192 / 8191 * (262112 / 262110) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1663 * (854782 / 854780)) := by rw [hβ]; norm_num
  have b1663 : β 1663 = 1664 / 1663 * (854782 / 854780) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) := by rw [hβ]; norm_num
  have b8221 : β 8221 = 8222 / 8221 * (263072 / 263070) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (262112 / 262110) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 1663 → c ≠ 31 → c ≠ 127 → c ≠ 16447 → c ≠ 4111 → c ≠ 8221 → c ≠ 8191 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e1663, if_neg e31, if_neg e127, if_neg e16447, if_neg e4111, if_neg e8221, if_neg e8191]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e1663 : p = 1663
    · subst e1663; rw [b1663]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e8221 : p = 8221
    · subst e8221; rw [b8221]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    rw [bd p e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 1663 := F3 13 (by norm_num) (by decide) (by simp) q hq 1663 h1663 hd (by norm_num)
      rw [b13, b1663]; norm_num
    by_cases e1663 : c = 1663
    · subst e1663
      have hge : 854781 ≤ q := R1663 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1663]; exact step_ge (t := 854781) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      obtain rfl : q = 8221 := F3 4111 (by norm_num) (by decide) (by simp) q hq 8221 h8221 hd (by norm_num)
      rw [b4111, b8221]; norm_num
    by_cases e8221 : c = 8221
    · subst e8221
      have hge : 263071 ≤ q := R8221 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8221]; exact step_ge (t := 263071) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 262111 ≤ q := R8191_no16381 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h16381 (h ▸ hq))
      rw [b8191]; exact step_ge (t := 262111) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3a_ii_B5 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h13 : 13 ∈ P)
    (h79 : 79 ∈ P)
    (h631 : 631 ∈ P)
    (h1663 : 1663 ∈ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    (h8221 : 8221 ∈ P)
    (h16381 : 16381 ∈ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) else if x = 79 then 80 / 79 * (632 / 631 * (324334 / 324332)) else if x = 631 then 632 / 631 * (324334 / 324332) else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) else if x = 13 then 14 / 13 * (1664 / 1663 * (854782 / 854780)) else if x = 1663 then 1664 / 1663 * (854782 / 854780) else if x = 31 then 1 else if x = 127 then 1 else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else if x = 4111 then 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) else if x = 8221 then 8222 / 8221 * (263072 / 263070) else if x = 8191 then 8192 / 8191 * (16382 / 16381 * (8419834 / 8419832)) else if x = 16381 then 16382 / 16381 * (8419834 / 8419832) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 631 * (324334 / 324332))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 631 * (324334 / 324332)) := by rw [hβ]; norm_num
  have b631 : β 631 = 632 / 631 * (324334 / 324332) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1663 * (854782 / 854780))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1663 * (854782 / 854780)) := by rw [hβ]; norm_num
  have b1663 : β 1663 = 1664 / 1663 * (854782 / 854780) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8221 * (263072 / 263070)) := by rw [hβ]; norm_num
  have b8221 : β 8221 = 8222 / 8221 * (263072 / 263070) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (8419834 / 8419832)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (8419834 / 8419832) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 631 → c ≠ 7 → c ≠ 13 → c ≠ 1663 → c ≠ 31 → c ≠ 127 → c ≠ 16447 → c ≠ 4111 → c ≠ 8221 → c ≠ 8191 → c ≠ 16381 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191 e16381 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e631, if_neg e7, if_neg e13, if_neg e1663, if_neg e31, if_neg e127, if_neg e16447, if_neg e4111, if_neg e8221, if_neg e8191, if_neg e16381]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e631 : p = 631
    · subst e631; rw [b631]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e1663 : p = 1663
    · subst e1663; rw [b1663]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e8221 : p = 8221
    · subst e8221; rw [b8221]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    rw [bd p e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191 e16381]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 631 := F3 79 (by norm_num) (by decide) (by simp) q hq 631 h631 hd (by norm_num)
      rw [b79, b631]; norm_num
    by_cases e631 : c = 631
    · subst e631
      have hge : 324333 ≤ q := R631 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b631]; exact step_ge (t := 324333) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) (by simp) q hq 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : q = 1663 := F3 13 (by norm_num) (by decide) (by simp) q hq 1663 h1663 hd (by norm_num)
      rw [b13, b1663]; norm_num
    by_cases e1663 : c = 1663
    · subst e1663
      have hge : 854781 ≤ q := R1663 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1663]; exact step_ge (t := 854781) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      obtain rfl : q = 8221 := F3 4111 (by norm_num) (by decide) (by simp) q hq 8221 h8221 hd (by norm_num)
      rw [b4111, b8221]; norm_num
    by_cases e8221 : c = 8221
    · subst e8221
      have hge : 263071 ≤ q := R8221 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8221]; exact step_ge (t := 263071) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      obtain rfl : q = 16381 := F3 8191 (by norm_num) (by decide) (by simp) q hq 16381 h16381 hd (by norm_num)
      rw [b8191, b16381]; norm_num
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 8419833 ≤ q := R16381 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16381]; exact step_ge (t := 8419833) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e631 e7 e13 e1663 e31 e127 e16447 e4111 e8221 e8191 e16381) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3b_A {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h13 : 13 ∉ P)
    (h157 : 157 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 630))) else if x = 5 then 6 / 5 * (80 / 79 * (632 / 630)) else if x = 79 then 80 / 79 * (632 / 630) else if x = 7 then 8 / 7 * (224 / 222) else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else if x = 61 then 62 / 61 * (488 / 486) else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 630))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 630)) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (632 / 630) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e7 e31 e61 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e7, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e7 e31 e61 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      have hge : 631 ≤ q := R79_no157 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h157 (h ▸ hq))
      rw [b79]; exact step_ge (t := 631) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h5q => by have h79q := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 h5q (by norm_num); rw [h79q] at hd; norm_num at hd)
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (F6 7 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h13 (h ▸ hq))
      rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) (by simp) q hq 61 h61 hd (by norm_num)
        rw [b31, b61]; norm_num
      · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => h61 (h ▸ hq))
        rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge : 487 ≤ q := R61 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e7 e31 e61 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3b_B {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h157 : 157 ∈ P)
    (h13 : 13 ∉ P)
    (h313 : 313 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (5024 / 5022)))) else if x = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (5024 / 5022))) else if x = 79 then 80 / 79 * (158 / 157 * (5024 / 5022)) else if x = 157 then 158 / 157 * (5024 / 5022) else if x = 7 then 8 / 7 * (224 / 222) else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else if x = 61 then 62 / 61 * (488 / 486) else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (5024 / 5022)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (5024 / 5022))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (158 / 157 * (5024 / 5022)) := by rw [hβ]; norm_num
  have b157 : β 157 = 158 / 157 * (5024 / 5022) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 157 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e157 e7 e31 e61 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e7, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e157 : p = 157
    · subst e157; rw [b157]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e157 e7 e31 e61 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 157 := F3 79 (by norm_num) (by decide) (by simp) q hq 157 h157 hd (by norm_num)
      rw [b79, b157]; norm_num
    by_cases e157 : c = 157
    · subst e157
      have hge : 5023 ≤ q := R157_no313 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h313 (h ▸ hq))
      rw [b157]; exact step_ge (t := 5023) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h5q => by have h79q := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 h5q (by norm_num); rw [h79q] at hd; norm_num at hd)
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (F6 7 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h13 (h ▸ hq))
      rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) (by simp) q hq 61 h61 hd (by norm_num)
        rw [b31, b61]; norm_num
      · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => h61 (h ▸ hq))
        rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge : 487 ≤ q := R61 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e157 e7 e31 e61 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3b_C {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h157 : 157 ∈ P)
    (h313 : 313 ∈ P)
    (h13 : 13 ∉ P)
    (h223 : 223 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) else if x = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) else if x = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) else if x = 157 then 158 / 157 * (314 / 313 * (2504 / 2502)) else if x = 313 then 314 / 313 * (2504 / 2502) else if x = 7 then 8 / 7 * (434 / 432) else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else if x = 61 then 62 / 61 * (488 / 486) else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by rw [hβ]; norm_num
  have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (2504 / 2502) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 432) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 157 → c ≠ 313 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e157 e313 e7 e31 e61 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e157 : p = 157
    · subst e157; rw [b157]; norm_num
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e157 e313 e7 e31 e61 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 157 := F3 79 (by norm_num) (by decide) (by simp) q hq 157 h157 hd (by norm_num)
      rw [b79, b157]; norm_num
    by_cases e157 : c = 157
    · subst e157
      obtain rfl : q = 313 := F3 157 (by norm_num) (by decide) (by simp) q hq 313 h313 hd (by norm_num)
      rw [b157, b313]; norm_num
    by_cases e313 : c = 313
    · subst e313
      have hge : 2503 ≤ q := R313 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b313]; exact step_ge (t := 2503) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 433 ≤ q := R7_no13_223 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h5q => by have h79q := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 h5q (by norm_num); rw [h79q] at hd; norm_num at hd)
        (fun h => h11 (F1 11 (by norm_num) (by decide) (by simp) q hq h))
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (F6 7 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h13 (h ▸ hq)) (fun h => h223 (h ▸ hq))
      rw [b7]; exact step_ge (t := 433) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) (by simp) q hq 61 h61 hd (by norm_num)
        rw [b31, b61]; norm_num
      · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => h61 (h ▸ hq))
        rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge : 487 ≤ q := R61 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e157 e313 e7 e31 e61 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3b_D {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h157 : 157 ∈ P)
    (h313 : 313 ∈ P)
    (h223 : 223 ∈ P)
    (h13 : 13 ∉ P)
    (h487 : 487 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) else if x = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) else if x = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) else if x = 157 then 158 / 157 * (314 / 313 * (2504 / 2502)) else if x = 313 then 314 / 313 * (2504 / 2502) else if x = 7 then 8 / 7 * (224 / 223 * (1784 / 1782)) else if x = 223 then 224 / 223 * (1784 / 1782) else if x = 31 then 32 / 31 * (62 / 61 * (1952 / 1950)) else if x = 61 then 62 / 61 * (1952 / 1950) else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by rw [hβ]; norm_num
  have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (2504 / 2502) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1782) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (1952 / 1950)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (1952 / 1950) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 157 → c ≠ 313 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e157 e313 e7 e223 e31 e61 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e223, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e157 : p = 157
    · subst e157; rw [b157]; norm_num
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e157 e313 e7 e223 e31 e61 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 157 := F3 79 (by norm_num) (by decide) (by simp) q hq 157 h157 hd (by norm_num)
      rw [b79, b157]; norm_num
    by_cases e157 : c = 157
    · subst e157
      obtain rfl : q = 313 := F3 157 (by norm_num) (by decide) (by simp) q hq 313 h313 hd (by norm_num)
      rw [b157, b313]; norm_num
    by_cases e313 : c = 313
    · subst e313
      have hge : 2503 ≤ q := R313 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b313]; exact step_ge (t := 2503) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 223 := F3 7 (by norm_num) (by decide) (by simp) q hq 223 h223 hd (by norm_num)
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1783 ≤ q := R223 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b223]; exact step_ge (t := 1783) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) (by simp) q hq 61 h61 hd (by norm_num)
        rw [b31, b61]; norm_num
      · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => h61 (h ▸ hq))
        rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge : 1951 ≤ q := R61_no487 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h487 (h ▸ hq))
      rw [b61]; exact step_ge (t := 1951) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e157 e313 e7 e223 e31 e61 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_3b_E {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P)
    (h157 : 157 ∈ P)
    (h313 : 313 ∈ P)
    (h223 : 223 ∈ P)
    (h487 : 487 ∈ P)
    (h13 : 13 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) else if x = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) else if x = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) else if x = 157 then 158 / 157 * (314 / 313 * (2504 / 2502)) else if x = 313 then 314 / 313 * (2504 / 2502) else if x = 7 then 8 / 7 * (224 / 223 * (1784 / 1782)) else if x = 223 then 224 / 223 * (1784 / 1782) else if x = 31 then 32 / 31 * (62 / 61 * (488 / 487 * (1950 / 1948))) else if x = 61 then 62 / 61 * (488 / 487 * (1950 / 1948)) else if x = 487 then 488 / 487 * (1950 / 1948) else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by rw [hβ]; norm_num
  have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by rw [hβ]; norm_num
  have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (2504 / 2502) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1782) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 487 * (1950 / 1948))) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 487 * (1950 / 1948)) := by rw [hβ]; norm_num
  have b487 : β 487 = 488 / 487 * (1950 / 1948) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 79 → c ≠ 157 → c ≠ 313 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 61 → c ≠ 487 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e223, if_neg e31, if_neg e61, if_neg e487, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e79 : p = 79
    · subst e79; rw [b79]; norm_num
    by_cases e157 : p = 157
    · subst e157; rw [b157]; norm_num
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e487 : p = 487
    · subst e487; rw [b487]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 79 := F3 5 (by norm_num) (by decide) (by simp) q hq 79 h79 hd (by norm_num)
      rw [b5, b79]; norm_num
    by_cases e79 : c = 79
    · subst e79
      obtain rfl : q = 157 := F3 79 (by norm_num) (by decide) (by simp) q hq 157 h157 hd (by norm_num)
      rw [b79, b157]; norm_num
    by_cases e157 : c = 157
    · subst e157
      obtain rfl : q = 313 := F3 157 (by norm_num) (by decide) (by simp) q hq 313 h313 hd (by norm_num)
      rw [b157, b313]; norm_num
    by_cases e313 : c = 313
    · subst e313
      have hge : 2503 ≤ q := R313 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b313]; exact step_ge (t := 2503) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 223 := F3 7 (by norm_num) (by decide) (by simp) q hq 223 h223 hd (by norm_num)
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1783 ≤ q := R223 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b223]; exact step_ge (t := 1783) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases h61 : 61 ∈ P
      · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) (by simp) q hq 61 h61 hd (by norm_num)
        rw [b31, b61]; norm_num
      · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
          (fun h => h61 (h ▸ hq))
        rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      obtain rfl : q = 487 := F3 61 (by norm_num) (by decide) (by simp) q hq 487 h487 hd (by norm_num)
      rw [b61, b487]; norm_num
    by_cases e487 : c = 487
    · subst e487
      have hge : 1949 ≤ q := R487 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b487]; exact step_ge (t := 1949) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_4a {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h19 : 19 ∈ P)
    (h7 : 7 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 18)) else if x = 5 then 6 / 5 * (20 / 18) else if x = 7 then 1 else if x = 31 then 32 / 30 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 18)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 18) := by rw [hβ]; norm_num
  have b7 : β 7 = 1 := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 30 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; exact absurd hp h7
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5]; exact step_ge (t := 19) (by norm_num) (le_refl _) (hB 19 hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      exact absurd hc h7
    by_cases e31 : c = 31
    · subst e31
      exfalso; apply hne; rw [b31]; norm_num
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7], by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_4b_i {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h19 : 19 ∈ P)
    (h13 : 13 ∉ P)
    (h31 : 31 ∉ P)
    (h37 : 37 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150))) else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150)) else if x = 19 then 20 / 19 * (152 / 150) else if x = 7 then 8 / 7 * (224 / 222) else if x = 31 then 1 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (152 / 150)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (152 / 150) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 151 ≤ q := R19_no37 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (fun h => h31 (F1 31 (by norm_num) (by decide) (by simp) q hq h))
        (fun h => h37 (h ▸ hq))
      rw [b19]; exact step_ge (t := 151) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h5q => by have h19q := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 h5q (by norm_num); rw [h19q] at hd; norm_num at hd)
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (F6 7 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h13 (h ▸ hq))
      rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4b_ii {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h37 : 37 ∈ P)
    (h13 : 13 ∉ P)
    (h31 : 31 ∉ P)
    (h127 : 127 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow85 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 85 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h73 : 73 ∉ P := fun h => by have := hlow85 73 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180)) else if x = 37 then 38 / 37 * (3182 / 3180) else if x = 7 then 8 / 7 * (224 / 222) else if x = 31 then 1 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (38 / 37 * (3182 / 3180)) := by rw [hβ]; norm_num
  have b37 : β 37 = 38 / 37 * (3182 / 3180) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 37 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e37 : p = 37
    · subst e37; rw [b37]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 37 := F3 19 (by norm_num) (by decide) (by simp) q hq 37 h37 hd (by norm_num)
      rw [b19, b37]; norm_num
    by_cases e37 : c = 37
    · subst e37
      have hge : 3181 ≤ q := R37_ge86 (hP q hq).1 hd (F6 37 (by norm_num) (by decide) (by simp) q hq)
        (fun c' h1 h2 h257 hne37 hcd => by
          have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
          have h37le : 37 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
          have hnotS : c' ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have := hlow85 c' hcP hnotS; omega)
        (fun h => h73 (h ▸ hq))
      rw [b37]; exact step_ge (t := 3181) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h5q => by have h19q := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 h5q (by norm_num); rw [h19q] at hd; norm_num at hd)
        (fun h => h13 (F1 13 (by norm_num) (by decide) (by simp) q hq h))
        (F6 7 (by norm_num) (by decide) (by simp) q hq)
        (fun h => h13 (h ▸ hq))
      rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4b_iii_A {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h37 : 37 ∈ P)
    (h127 : 127 ∈ P)
    (h13 : 13 ∉ P)
    (h31 : 31 ∉ P)
    (h1777 : 1777 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow85 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 85 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h73 : 73 ∉ P := fun h => by have := hlow85 73 h (by decide); omega
  have hlow262 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 37, 127} : Finset ℕ) → 262 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h223 : 223 ∉ P := fun h => by have := hlow262 223 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180)) else if x = 37 then 38 / 37 * (3182 / 3180) else if x = 7 then 8 / 7 * (3584 / 3582) else if x = 31 then 1 else if x = 127 then 128 / 127 * (32258 / 32256) else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (38 / 37 * (3182 / 3180)) := by rw [hβ]; norm_num
  have b37 : β 37 = 38 / 37 * (3182 / 3180) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (3584 / 3582) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 37 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e37 : p = 37
    · subst e37; rw [b37]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 37 := F3 19 (by norm_num) (by decide) (by simp) q hq 37 h37 hd (by norm_num)
      rw [b19, b37]; norm_num
    by_cases e37 : c = 37
    · subst e37
      have hge : 3181 ≤ q := R37_ge86 (hP q hq).1 hd (F6 37 (by norm_num) (by decide) (by simp) q hq)
        (fun c' h1 h2 h257 hne37 hcd => by
          have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
          have h37le : 37 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
          have hnotS : c' ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have := hlow85 c' hcP hnotS; omega)
        (fun h => h73 (h ▸ hq))
      rw [b37]; exact step_ge (t := 3181) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 3583 ≤ q := by
        by_cases h37q : 37 ∣ q + 1
        · exact pair_7_37 (hP q hq).1 hd h37q (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        by_cases h127q : 127 ∣ q + 1
        · exact pair_7_127 (hP q hq).1 hd h127q (fun h => by rw [T3 q hq h] at hd; norm_num at hd) (fun h => h1777 (h ▸ hq))
        exact R7_ge263 (hP q hq).1 hd (F6 7 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne7 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h7le : 7 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · exact absurd rfl hne7
              · have hq37 : q = 37 := F3 19 (by norm_num) (by decide) (by simp) q hq 37 h37 hcd (by norm_num)
                rw [hq37] at hd; norm_num at hd
              · exact absurd hcd h37q
              · exact absurd hcd h127q
            · have := hlow262 c' hcP hcS; omega)
          (fun h => h13 (h ▸ hq)) (fun h => h223 (h ▸ hq))
      rw [b7]; exact step_ge (t := 3583) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ q := R127 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e37 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4b_iii_B {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h37 : 37 ∈ P)
    (h1777 : 1777 ∈ P)
    (h31 : 31 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow85 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 85 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h73 : 73 ∉ P := fun h => by have := hlow85 73 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180)) else if x = 37 then 38 / 37 * (3182 / 3180) else if x = 7 then 8 / 7 * (1778 / 1776) else if x = 127 then 128 / 127 else if x = 31 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (38 / 37 * (3182 / 3180)) := by rw [hβ]; norm_num
  have b37 : β 37 = 38 / 37 * (3182 / 3180) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (1778 / 1776) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 37 → c ≠ 7 → c ≠ 127 → c ≠ 31 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e37 e7 e127 e31 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e127, if_neg e31, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e37 : p = 37
    · subst e37; rw [b37]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e37 e7 e127 e31 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 37 := F3 19 (by norm_num) (by decide) (by simp) q hq 37 h37 hd (by norm_num)
      rw [b19, b37]; norm_num
    by_cases e37 : c = 37
    · subst e37
      have hge : 3181 ≤ q := R37_ge86 (hP q hq).1 hd (F6 37 (by norm_num) (by decide) (by simp) q hq)
        (fun c' h1 h2 h257 hne37 hcd => by
          have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
          have h37le : 37 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
          have hnotS : c' ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have := hlow85 c' hcP hnotS; omega)
        (fun h => h73 (h ▸ hq))
      rw [b37]; exact step_ge (t := 3181) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 1777 := F3 7 (by norm_num) (by decide) (by simp) q hq 1777 h1777 hd (by norm_num)
      rw [b7]; exact step_ge (t := 1777) (by norm_num) (le_refl _) (hB 1777 hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      obtain rfl : q = 1777 := F3 127 (by norm_num) (by decide) (by simp) q hq 1777 h1777 hd (by norm_num)
      have := hmin 7 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e37 e7 e127 e31 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_4c_i_A1 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h223 : 223 ∉ P)
    (h433 : 433 ∉ P)
    (h607 : 607 ∉ P)
    (h1063 : 1063 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else if x = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else if x = 19 then 20 / 19 * (5776 / 5774) else if x = 7 then 8 / 7 * (2128 / 2126) else if x = 31 then 32 / 31 * (992 / 990) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2128 / 2126) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_19_31_5775 (hP q hq).1 hd h31q (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        exact R19_ge152 (hP q hq).1 hd (F6 19 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne19 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h19le : 19 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · exact absurd rfl hne19
              · exact absurd hcd h31q
            · have := hlow151 c' hcP hcS; omega)
          (fun h => h37 (h ▸ hq)) (fun h => h151 (h ▸ hq)) (fun h => h607 (h ▸ hq))
      rw [b19]; exact step_ge (t := 5775) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2127 ≤ q := by
        by_cases h19q : 19 ∣ q + 1
        · exact pair_7_19 (hP q hq).1 hd h19q (fun h => by rw [T3 q hq h] at hd; norm_num at hd) (F6 7 (by norm_num) (by decide) (by simp) q hq) (fun h => h1063 (h ▸ hq))
        by_cases h31q : 31 ∣ q + 1
        · exact pair_7_31 (hP q hq).1 hd h31q (fun h => by rw [T3 q hq h] at hd; norm_num at hd) (fun h => h433 (h ▸ hq))
        exact R7_ge152 (hP q hq).1 hd (F6 7 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne7 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h7le : 7 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · exact absurd rfl hne7
              · exact absurd hcd h19q
              · exact absurd hcd h31q
            · have := hlow151 c' hcP hcS; omega)
          (fun h => h13 (h ▸ hq)) (fun h => h223 (h ▸ hq))
      rw [b7]; exact step_ge (t := 2127) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => h61 (h ▸ hq))
      rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem leaf_4c_i_A2 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h1063 : 1063 ∈ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19)) else if x = 5 then 6 / 5 * (20 / 19) else if x = 19 then 20 / 19 else if x = 7 then 8 / 7 * (1064 / 1062) else if x = 31 then 32 / 31 * (992 / 990) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (1064 / 1062) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 1063 := F3 19 (by norm_num) (by decide) (by simp) q hq 1063 h1063 hd (by norm_num)
      have := hmin 7 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 1063 := F3 7 (by norm_num) (by decide) (by simp) q hq 1063 h1063 hd (by norm_num)
      rw [b7]; exact step_ge (t := 1063) (by norm_num) (le_refl _) (hB 1063 hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => h61 (h ▸ hq))
      rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_i_B {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h607 : 607 ∈ P)
    (h223 : 223 ∉ P)
    (h433 : 433 ∉ P)
    (h1213 : 1213 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else if x = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else if x = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else if x = 607 then 608 / 607 * (19424 / 19422) else if x = 7 then 8 / 7 * (2128 / 2126) else if x = 31 then 32 / 31 * (992 / 990) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2128 / 2126) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hd (by norm_num)
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ q := R607_no1213 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h1213 (h ▸ hq))
      rw [b607]; exact step_ge (t := 19423) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2127 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_7_31 (hP q hq).1 hd h31q (fun h => by rw [T3 q hq h] at hd; norm_num at hd) (fun h => h433 (h ▸ hq))
        exact R7_ge152 (hP q hq).1 hd (F6 7 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne7 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h7le : 7 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · exact absurd rfl hne7
              · have hq607 : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hcd (by norm_num)
                rw [hq607] at hd; norm_num at hd
              · exact absurd hcd h31q
            · have := hlow151 c' hcP hcS; omega)
          (fun h => h13 (h ▸ hq)) (fun h => h223 (h ▸ hq))
      rw [b7]; exact step_ge (t := 2127) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => h61 (h ▸ hq))
      rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_i_C {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h607 : 607 ∈ P)
    (h1213 : 1213 ∈ P)
    (h223 : 223 ∉ P)
    (h433 : 433 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))))) else if x = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480)))) else if x = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))) else if x = 607 then 608 / 607 * (1214 / 1213 * (623482 / 623480)) else if x = 1213 then 1214 / 1213 * (623482 / 623480) else if x = 7 then 8 / 7 * (2128 / 2126) else if x = 31 then 32 / 31 * (992 / 990) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (623482 / 623480)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (623482 / 623480) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2128 / 2126) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e607 e1213 e7 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hd (by norm_num)
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : q = 1213 := F3 607 (by norm_num) (by decide) (by simp) q hq 1213 h1213 hd (by norm_num)
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 623481 ≤ q := R1213 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1213]; exact step_ge (t := 623481) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2127 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_7_31 (hP q hq).1 hd h31q (fun h => by rw [T3 q hq h] at hd; norm_num at hd) (fun h => h433 (h ▸ hq))
        exact R7_ge152 (hP q hq).1 hd (F6 7 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne7 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h7le : 7 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · exact absurd rfl hne7
              · have hq607 : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hcd (by norm_num)
                rw [hq607] at hd; norm_num at hd
              · exact absurd hcd h31q
            · have := hlow151 c' hcP hcS; omega)
          (fun h => h13 (h ▸ hq)) (fun h => h223 (h ▸ hq))
      rw [b7]; exact step_ge (t := 2127) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
        (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        (fun h => h61 (h ▸ hq))
      rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_ii_A {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h433 : 433 ∈ P)
    (h607 : 607 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else if x = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else if x = 19 then 20 / 19 * (5776 / 5774) else if x = 7 then 8 / 7 * (434 / 433 * (3464 / 3462)) else if x = 433 then 434 / 433 * (3464 / 3462) else if x = 31 then 32 / 31 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3462)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3462) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e433 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e433, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e433 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_19_31_5775 (hP q hq).1 hd h31q (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        exact R19_ge152 (hP q hq).1 hd (F6 19 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne19 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h19le : 19 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · exact absurd rfl hne19
              · exact absurd hcd h31q
            · have := hlow151 c' hcP hcS; omega)
          (fun h => h37 (h ▸ hq)) (fun h => h151 (h ▸ hq)) (fun h => h607 (h ▸ hq))
      rw [b19]; exact step_ge (t := 5775) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 433 := F3 7 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 3463 ≤ q := R433 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b433]; exact step_ge (t := 3463) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : q = 433 := F3 31 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      have := hmin 7 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e433 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_ii_B {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h433 : 433 ∈ P)
    (h607 : 607 ∈ P)
    (h1213 : 1213 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else if x = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else if x = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else if x = 607 then 608 / 607 * (19424 / 19422) else if x = 7 then 8 / 7 * (434 / 433 * (3464 / 3462)) else if x = 433 then 434 / 433 * (3464 / 3462) else if x = 31 then 32 / 31 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3462)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3462) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e433 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e433, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e433 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hd (by norm_num)
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ q := R607_no1213 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h1213 (h ▸ hq))
      rw [b607]; exact step_ge (t := 19423) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 433 := F3 7 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 3463 ≤ q := R433 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b433]; exact step_ge (t := 3463) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : q = 433 := F3 31 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      have := hmin 7 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e433 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_ii_C {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h433 : 433 ∈ P)
    (h607 : 607 ∈ P)
    (h1213 : 1213 ∈ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow151 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 151 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h13 : 13 ∉ P := fun h => by have := hlow151 13 h (by decide); omega
  have h37 : 37 ∉ P := fun h => by have := hlow151 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow151 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow151 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow151 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))))) else if x = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480)))) else if x = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))) else if x = 607 then 608 / 607 * (1214 / 1213 * (623482 / 623480)) else if x = 1213 then 1214 / 1213 * (623482 / 623480) else if x = 7 then 8 / 7 * (434 / 433 * (3464 / 3462)) else if x = 433 then 434 / 433 * (3464 / 3462) else if x = 31 then 32 / 31 else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (623482 / 623480))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (623482 / 623480)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (623482 / 623480) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3462)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3462) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e433 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e433, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e607 e1213 e7 e433 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : q = 607 := F3 19 (by norm_num) (by decide) (by simp) q hq 607 h607 hd (by norm_num)
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : q = 1213 := F3 607 (by norm_num) (by decide) (by simp) q hq 1213 h1213 hd (by norm_num)
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 623481 ≤ q := R1213 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1213]; exact step_ge (t := 623481) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 433 := F3 7 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 3463 ≤ q := R433 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b433]; exact step_ge (t := 3463) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : q = 433 := F3 31 (by norm_num) (by decide) (by simp) q hq 433 h433 hd (by norm_num)
      have := hmin 7 (by norm_num) (by decide) (by simp) (by norm_num); omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e433 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_iii_A1 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h223 : 223 ∈ P)
    (h607 : 607 ∉ P)
    (h991 : 991 ∉ P)
    (h1783 : 1783 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow476 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 476 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h37 : 37 ∉ P := fun h => by have := hlow476 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow476 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow476 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow476 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (18126 / 18124))) else if x = 5 then 6 / 5 * (20 / 19 * (18126 / 18124)) else if x = 19 then 20 / 19 * (18126 / 18124) else if x = 7 then 8 / 7 * (224 / 223 * (99458 / 99456)) else if x = 223 then 224 / 223 * (99458 / 99456) else if x = 31 then 32 / 31 * (3968 / 3966) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (18126 / 18124))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (18126 / 18124)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (18126 / 18124) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (99458 / 99456)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (99458 / 99456) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e223 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 18125 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_19_31_18125 (hP q hq).1 hd h31q
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
            (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        by_cases h223q : 223 ∣ q + 1
        · exact pair_19_223_18125 (hP q hq).1 hd h223q (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        exact R19_ge477 (hP q hq).1 hd (F6 19 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne19 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h19le : 19 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · exact absurd rfl hne19
              · exact absurd hcd h31q
              · exact absurd hcd h223q
            · have := hlow476 c' hcP hcS; omega)
          (fun h => h37 (h ▸ hq)) (fun h => h151 (h ▸ hq)) (fun h => h607 (h ▸ hq))
      rw [b19]; exact step_ge (t := 18125) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 223 := F3 7 (by norm_num) (by decide) (by simp) q hq 223 h223 hd (by norm_num)
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 99457 ≤ q := R223_no1783 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h1783 (h ▸ hq))
      rw [b223]; exact step_ge (t := 99457) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ q := by
        by_cases h223q : 223 ∣ q + 1
        · have h2q : 2 ∣ q + 1 := by
            have hqp := (hP q hq).1; have hq2 := (hP q hq).2
            rcases hqp.eq_two_or_odd with h | h
            · exact absurd h hq2
            · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h])
          have h6913 : 31 * 223 ∣ q + 1 := ((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 223)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hd h223q
          have h13826 : 2 * (31 * 223) ∣ q + 1 := (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 31)).mpr (by decide)) ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 223)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2q h6913
          have hle := Nat.le_of_dvd (Nat.succ_pos q) h13826
          exact Nat.le_of_succ_le_succ ((by norm_num : 3967 + 1 ≤ 2 * (31 * 223)).trans hle)
        exact R31_ge477 (hP q hq).1 hd (F6 31 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne31 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h31le : 31 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · omega
              · exact absurd rfl hne31
              · exact absurd hcd h223q
            · have := hlow476 c' hcP hcS; omega)
          (fun h => h61 (h ▸ hq)) (fun h => h991 (h ▸ hq))
      rw [b31]; exact step_ge (t := 3967) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e223 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

set_option maxHeartbeats 800000 in
private theorem leaf_4c_iii_A2 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h7 : 7 ∈ P)
    (h19 : 19 ∈ P)
    (h31 : 31 ∈ P)
    (h223 : 223 ∈ P)
    (h1783 : 1783 ∈ P)
    (h607 : 607 ∉ P)
    (h991 : 991 ∉ P)
    : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hlow476 : ∀ r ∈ P, r ∉ ({3, 5, 7, 19, 31, 223} : Finset ℕ) → 476 < r :=
    lower_kill_bound hP E (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
  have h37 : 37 ∉ P := fun h => by have := hlow476 37 h (by decide); omega
  have h61 : 61 ∉ P := fun h => by have := hlow476 61 h (by decide); omega
  have h127 : 127 ∉ P := fun h => by have := hlow476 127 h (by decide); omega
  have h151 : 151 ∉ P := fun h => by have := hlow476 151 h (by decide); omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x = if x = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (18126 / 18124))) else if x = 5 then 6 / 5 * (20 / 19 * (18126 / 18124)) else if x = 19 then 20 / 19 * (18126 / 18124) else if x = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else if x = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else if x = 1783 then 1784 / 1783 * (228224 / 228222) else if x = 31 then 32 / 31 * (3968 / 3966) else if x = 127 then 1 else if x = 8191 then 8192 / 8191 * (16382 / 16380) else if x = 4111 then 4112 / 4111 * (8222 / 8220) else if x = 16447 then 16448 / 16447 * (8453758 / 8453756) else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (18126 / 18124))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (18126 / 18124)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (18126 / 18124) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
  have b4111 : β 4111 = 4112 / 4111 * (8222 / 8220) := by rw [hβ]; norm_num
  have b16447 : β 16447 = 16448 / 16447 * (8453758 / 8453756) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ 4111 → c ≠ 16447 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e127 e8191 e4111 e16447 => by rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e127, if_neg e8191, if_neg e4111, if_neg e16447]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e4111 : p = 4111
    · subst e4111; rw [b4111]; norm_num
    by_cases e16447 : p = 16447
    · subst e16447; rw [b16447]; norm_num
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e127 e8191 e4111 e16447]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_257 hP E hm he β hB ?_ ?_ ?_
  · intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : q = 5 := T3 q hq hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 18125 ≤ q := by
        by_cases h31q : 31 ∣ q + 1
        · exact pair_19_31_18125 (hP q hq).1 hd h31q
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (fun h => by have := hmin 5 (by norm_num) (by decide) (by simp) h; omega)
            (fun h => by have := hmin 13 (by norm_num) (by decide) (by simp) h; omega)
        by_cases h223q : 223 ∣ q + 1
        · exact pair_19_223_18125 (hP q hq).1 hd h223q (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
        exact R19_ge477 (hP q hq).1 hd (F6 19 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne19 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h19le : 19 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · exact absurd rfl hne19
              · exact absurd hcd h31q
              · exact absurd hcd h223q
            · have := hlow476 c' hcP hcS; omega)
          (fun h => h37 (h ▸ hq)) (fun h => h151 (h ▸ hq)) (fun h => h607 (h ▸ hq))
      rw [b19]; exact step_ge (t := 18125) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : q = 223 := F3 7 (by norm_num) (by decide) (by simp) q hq 223 h223 hd (by norm_num)
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : q = 1783 := F3 223 (by norm_num) (by decide) (by simp) q hq 1783 h1783 hd (by norm_num)
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ q := R1783 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b1783]; exact step_ge (t := 228223) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ q := by
        by_cases h223q : 223 ∣ q + 1
        · have h2q : 2 ∣ q + 1 := by
            have hqp := (hP q hq).1; have hq2 := (hP q hq).2
            rcases hqp.eq_two_or_odd with h | h
            · exact absurd h hq2
            · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h])
          have h6913 : 31 * 223 ∣ q + 1 := ((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 223)).mpr (by decide)).mul_dvd_of_dvd_of_dvd hd h223q
          have h13826 : 2 * (31 * 223) ∣ q + 1 := (Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 31)).mpr (by decide)) ((Nat.coprime_primes Nat.prime_two (by norm_num : Nat.Prime 223)).mpr (by decide))).mul_dvd_of_dvd_of_dvd h2q h6913
          have hle := Nat.le_of_dvd (Nat.succ_pos q) h13826
          exact Nat.le_of_succ_le_succ ((by norm_num : 3967 + 1 ≤ 2 * (31 * 223)).trans hle)
        exact R31_ge477 (hP q hq).1 hd (F6 31 (by norm_num) (by decide) (by simp) q hq)
          (fun c' h1 h2 h257 hne31 hcd => by
            have hcP : c' ∈ P := F1 c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) q hq hcd
            have h31le : 31 ≤ c' := hmin c' h1 h2 (fun hm' => h257 (Finset.mem_singleton.mp hm')) hcd
            by_cases hcS : c' ∈ ({3, 5, 7, 19, 31, 223} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
              rcases hcS with rfl | rfl | rfl | rfl | rfl | rfl
              · omega
              · omega
              · omega
              · omega
              · exact absurd rfl hne31
              · exact absurd hcd h223q
            · have := hlow476 c' hcP hcS; omega)
          (fun h => h61 (h ▸ hq)) (fun h => h991 (h ▸ hq))
      rw [b31]; exact step_ge (t := 3967) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 16381 ≤ q := R8191 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e4111 : c = 4111
    · subst e4111
      have hge : 8221 ≤ q := R4111 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b4111]; exact step_ge (t := 8221) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e16447 : c = 16447
    · subst e16447
      have hge : 8453757 ≤ q := R16447 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b16447]; exact step_ge (t := 8453757) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e127 e8191 e4111 e16447) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127], by rw [b8191]; norm_num, by rw [b4111]; norm_num, by rw [b16447]; norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b4111, b16447]; norm_num

private theorem prime_dvd_finset_prod {c : ℕ} (hc : c.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hd : c ∣ ∏ p ∈ S, f p) : ∃ p ∈ S, c ∣ f p := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hd; exact absurd hd hc.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨p, hp, hdp⟩ := ih h
      exact ⟨p, Finset.mem_insert_of_mem hp, hdp⟩

private theorem kill_subset {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False :=
  lower_kill hP E hS h2

private theorem not_five_dvd_two_pow_of_mod16 {m : ℕ} (hm : m % 16 = 8) : ¬ 5 ∣ 2 ^ m + 1 := by
  intro hd
  have h4 : m = 4 * (m / 4) := by omega
  have hmod : (2 ^ m + 1) % 5 = 2 := by
    rw [h4, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have h0 : (2 ^ m + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem dispatch_big {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h5ge : ∀ p ∈ P, 5 ∣ p + 1 → 619 ≤ p) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by decide) (by simp) 13 h13 (by norm_num)
    have h31 : 31 ∉ P := fun h => kill_subset hP E (S := {3, 5, 7, 13, 31})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
    by_cases h103 : 103 ∈ P
    · have h127 : 127 ∉ P := fun h => kill_subset hP E (S := {3, 5, 7, 13, 103, 127})
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
      by_cases h823 : 823 ∈ P
      · exact leaf_1d hP E hm he h3P h5P T3 h5ge h13 h103 h823 h31 h127
      · exact leaf_1c hP E hm he h3P h5P T3 h5ge h13 h103 h31 h127 h823
    · exact leaf_1b hP E hm he h3P h5P T3 h5ge h13 h31 h103
  · exact leaf_1a hP E hm he h3P h5P T3 h5ge h13

private theorem dispatch_79 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h79 : 79 ∈ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by decide) (by simp) 13 h13 (by norm_num)
    have hlow : ∀ r ∈ P, r ∉ ({3, 5, 7, 13, 79} : Finset ℕ) → 171 < r :=
      lower_kill_bound hP E
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
    have h31 : 31 ∉ P := fun h => by have := hlow 31 h (by decide); omega
    have h103 : 103 ∉ P := fun h => by have := hlow 103 h (by decide); omega
    have h127 : 127 ∉ P := fun h => by have := hlow 127 h (by decide); omega
    have h157 : 157 ∉ P := fun h => by have := hlow 157 h (by decide); omega
    by_cases h631 : 631 ∈ P
    · by_cases h1663 : 1663 ∈ P
      · by_cases h4111 : 4111 ∈ P
        · by_cases h8221 : 8221 ∈ P
          · by_cases h8191 : 8191 ∈ P
            · by_cases h16381 : 16381 ∈ P
              · exact leaf_3a_ii_B5 hP E hm he h3P h5P T3 h13 h79 h631 h1663 h31 h127 h8221 h16381
              · exact leaf_3a_ii_B4 hP E hm he h3P h5P T3 h13 h79 h631 h1663 h31 h127 h8221 h16381
            · exact leaf_3a_ii_B3 hP E hm he h3P h5P T3 h13 h79 h631 h1663 h31 h127 h8221 h8191
          · exact leaf_3a_ii_B2 hP E hm he h3P h5P T3 h13 h79 h631 h1663 h31 h127 h8221
        · exact leaf_3a_ii_B1 hP E hm he h3P h5P T3 h13 h79 h631 h1663 h31 h127 h4111
      · exact leaf_3a_ii_A hP E hm he h3P h5P T3 h7 h13 h79 h631 h31 h103 h127 h1663
    · exact leaf_3a_i hP E hm he h3P h5P T3 h79 h13 h31 h103 h127 h157 h631
  · by_cases h157 : 157 ∈ P
    · by_cases h313 : 313 ∈ P
      · by_cases h223 : 223 ∈ P
        · by_cases h487 : 487 ∈ P
          · exact leaf_3b_E hP E hm he h3P h5P T3 h79 h157 h313 h223 h487 h13
          · exact leaf_3b_D hP E hm he h3P h5P T3 h79 h157 h313 h223 h13 h487
        · exact leaf_3b_C hP E hm he h3P h5P T3 h79 h157 h313 h13 h223
      · exact leaf_3b_B hP E hm he h3P h5P T3 h79 h157 h13 h313
    · exact leaf_3b_A hP E hm he h3P h5P T3 h79 h13 h157

private theorem dispatch_19 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h19 : 19 ∈ P) :
    (7 ∈ P ∧ 31 ∈ P ∧ 223 ∈ P ∧ 607 ∈ P) ∨
      (7 ∈ P ∧ 31 ∈ P ∧ 223 ∈ P ∧ 991 ∈ P ∧ 607 ∉ P) := by
  by_cases h7 : 7 ∈ P
  · have h13 : 13 ∉ P := fun h => kill_subset hP E (S := {3, 5, 7, 13, 19})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
    by_cases h31 : 31 ∈ P
    · by_cases h223 : 223 ∈ P
      · by_cases h607 : 607 ∈ P
        · exact Or.inl ⟨h7, h31, h223, h607⟩
        · by_cases h991 : 991 ∈ P
          · exact Or.inr ⟨h7, h31, h223, h991, h607⟩
          · exfalso
            by_cases h1783 : 1783 ∈ P
            · exact leaf_4c_iii_A2 hP E hm he h3P h5P T3 h7 h19 h31 h223 h1783 h607 h991
            · exact leaf_4c_iii_A1 hP E hm he h3P h5P T3 h7 h19 h31 h223 h607 h991 h1783
      · exfalso
        by_cases h433 : 433 ∈ P
        · by_cases h607 : 607 ∈ P
          · by_cases h1213 : 1213 ∈ P
            · exact leaf_4c_ii_C hP E hm he h3P h5P T3 h7 h19 h31 h433 h607 h1213
            · exact leaf_4c_ii_B hP E hm he h3P h5P T3 h7 h19 h31 h433 h607 h1213
          · exact leaf_4c_ii_A hP E hm he h3P h5P T3 h7 h19 h31 h433 h607
        · by_cases h607 : 607 ∈ P
          · by_cases h1213 : 1213 ∈ P
            · exact leaf_4c_i_C hP E hm he h3P h5P T3 h7 h19 h31 h607 h1213 h223 h433
            · exact leaf_4c_i_B hP E hm he h3P h5P T3 h7 h19 h31 h607 h223 h433 h1213
          · by_cases h1063 : 1063 ∈ P
            · exact leaf_4c_i_A2 hP E hm he h3P h5P T3 h7 h19 h31 h1063
            · exact leaf_4c_i_A1 hP E hm he h3P h5P T3 h7 h19 h31 h223 h433 h607 h1063
    · exfalso
      by_cases h37 : 37 ∈ P
      · by_cases h127 : 127 ∈ P
        · by_cases h1777 : 1777 ∈ P
          · exact leaf_4b_iii_B hP E hm he h3P h5P T3 h7 h19 h37 h1777 h31
          · exact leaf_4b_iii_A hP E hm he h3P h5P T3 h7 h19 h37 h127 h13 h31 h1777
        · exact leaf_4b_ii hP E hm he h3P h5P T3 h7 h19 h37 h13 h31 h127
      · exact leaf_4b_i hP E hm he h3P h5P T3 h19 h13 h31 h37
  · exact False.elim (leaf_4a hP E hm he h3P h5P T3 h19 h7)

/-- Core near-solution branch with `7, 19, 31, 223, 607 ∣ n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    5 ∣ n → 4 ∣ n.factorization 257 → (¬ 3 ∣ 1 + 257 ^ n.factorization 257) →
    (¬ 5 ∣ 1 + 257 ^ n.factorization 257) →
    padicValNat 2 n % 16 = 8 →
    7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    padicValNat 2 n ≤ A

/-- Core near-solution branch with `7, 19, 31, 223, 991 ∣ n` and `¬ 607 ∣ n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    5 ∣ n → 4 ∣ n.factorization 257 → (¬ 3 ∣ 1 + 257 ^ n.factorization 257) →
    (¬ 5 ∣ 1 + 257 ^ n.factorization 257) →
    padicValNat 2 n % 16 = 8 →
    7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → (¬ 607 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 23 (max A1 A2), ?_⟩
  intro n hn hS h5n h4e hno3 hno5 hm16
  by_cases hm24 : 24 ≤ padicValNat 2 n
  · obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn.2.ne' hS
    have hz : Nat.Prime 257 := by norm_num
    have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hsim
    rw [Nat.factorization_def n Nat.prime_two] at E
    set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
    have he2 : 2 ≤ n.factorization 257 :=
      (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
    have he4 : 4 ≤ n.factorization 257 := by obtain ⟨k, hk⟩ := h4e; omega
    have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
    have h5P : 5 ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn.2.ne'⟩⟩, by simp⟩
    have h3P : 3 ∈ P := F1 3 Nat.prime_three (by decide) (by simp) 5 h5P (by norm_num)
    have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
      F3 3 Nat.prime_three (by decide) (by simp) p hp 5 h5P hd (by norm_num)
    have h5prod : 5 ∣ ∏ p ∈ P, (p + 1) := by
      have h5rhs : 5 ∣ 2 ^ (padicValNat 2 n + 1) * 257 ^ n.factorization 257 * ∏ p ∈ P, p :=
        Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) h5P) _
      rw [← E] at h5rhs
      have h5p : Nat.Prime 5 := by norm_num
      have hno5a : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := not_five_dvd_two_pow_of_mod16 hm16
      have hno5ab : ¬ 5 ∣ (2 ^ padicValNat 2 n + 1) * (1 + 257 ^ n.factorization 257) :=
        fun h => (h5p.dvd_mul.mp h).elim hno5a hno5
      exact (h5p.dvd_mul.mp h5rhs).resolve_left hno5ab
    obtain ⟨p5, hp5P, hp5d⟩ := prime_dvd_finset_prod (by norm_num) P (fun p => p + 1) h5prod
    have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = p5 := fun p hp hd =>
      F3 5 (by norm_num) (by decide) (by simp) p hp p5 hp5P hd hp5d
    have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
    have h23 : 23 ∉ P := fun h => by have := T3 23 h (by norm_num); omega
    have h41 : 41 ∉ P := fun h => by have := T3 41 h (by norm_num); omega
    have hp5_ne5 : p5 ≠ 5 := by rintro rfl; norm_num at hp5d
    have hp5_no3 : ¬ 3 ∣ p5 + 1 := fun h => hp5_ne5 (T3 p5 hp5P h)
    have hp5_no25 : ¬ 5 * 5 ∣ p5 + 1 := F6 5 (by norm_num) (by decide) (by simp) p5 hp5P
    have hp5_no11 : ¬ 11 ∣ p5 + 1 := fun h => h11 (F1 11 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no23 : ¬ 23 ∣ p5 + 1 := fun h => h23 (F1 23 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no41 : ¬ 41 ∣ p5 + 1 := fun h => h41 (F1 41 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no19 : ¬ 19 ∣ p5 + 1 := fun h => by
      have h19P : 19 ∈ P := F1 19 (by norm_num) (by decide) (by simp) p5 hp5P h
      have hp5eq : p5 = 19 := (T5 19 h19P (by norm_num)).symm
      rw [hp5eq] at h; norm_num at h
    rcases R5_classify (hP p5 hp5P).1 hp5d hp5_no3 hp5_no25 hp5_no11 hp5_no19 hp5_no23 hp5_no41 with
      rfl | rfl | rfl | h619
    · rcases dispatch_19 hP E hm24 he4 h3P h5P T3 hp5P with
        ⟨h7, h31, h223, h607⟩ | ⟨h7, h31, h223, h991, h607⟩
      · have hdvd : ∀ q ∈ P, q ∣ n := fun q hq =>
          Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
        exact (hA1 n hn hS h5n h4e hno3 hno5 hm16 (hdvd 7 h7) (hdvd 19 hp5P) (hdvd 31 h31)
          (hdvd 223 h223) (hdvd 607 h607)).trans ((le_max_left A1 A2).trans (le_max_right 23 _))
      · have hdvd : ∀ q ∈ P, q ∣ n := fun q hq =>
          Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
        have hno607 : ¬ 607 ∣ n := fun h => h607 (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h, hn.2.ne'⟩⟩, by simp⟩)
        exact (hA2 n hn hS h5n h4e hno3 hno5 hm16 (hdvd 7 h7) (hdvd 19 hp5P) (hdvd 31 h31)
          (hdvd 223 h223) (hdvd 991 h991) hno607).trans ((le_max_right A1 A2).trans (le_max_right 23 _))
    · exact False.elim (dispatch_79 hP E hm24 he4 h3P h5P T3 hp5P)
    · exact False.elim (leaf_2 hP E hm24 he4 h3P h5P T3 hp5P)
    · exact False.elim (dispatch_big hP E hm24 he4 h3P h5P T3 (fun p hp hd => by
        have := T5 p hp hd; omega))
  · exact le_trans (by omega : padicValNat 2 n ≤ 23) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H4_R1
