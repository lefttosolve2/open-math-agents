import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Reduce `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1` by proving the complete
modular base-`p` cofactor-carry sieve for unbounded-depth small and medium primes:
1. Bound the number of `m`-digit base-`p` residues `u < p^m` whose digits all lie below `p / 2`
   by `((p + 1) / 2) ^ m` (`low_digits_card_le`), and combine with coprime progression counting
   modulo `p ^ (m + 1)` (`carry_fail_mod_card_le`).
2. Eliminate all primes `p ≤ M` above `16 * (k + 1) * C₀` unconditionally for large `T`
   (`fixed_primes_bad_card_le`) via exponential decay `(2 / 3) ^ R₁`.
3. Truncate `t ≤ T / (4 * C₀)` and prove (`log_band_of_carry_fail`) that any remaining failure at
   cofactor `q = (M * (t + 1) - 1 - i) / p` with `p ^ (R + 2) ≤ M * T` localizes `r = Nat.«log» p q`
   to `R ≤ r ≤ M * T` and `p ^ (r + 1) < M * T < p ^ (r + 3)` (automatically discharging
   `p ^ (r + 1) = M * T` via a carry at `j = r + 1`).
4. Sum the modular carry-failure bound over all power bands `r ≥ R` (`medium_tail_bad_card_le`),
   decoupling into bounded-root smoothness and finite-window cofactor carry (`H1`, `M * T < p ^ (R + 2)`
   with `1 ≤ j ≤ R + 1` and exact upper-half characterization `p ^ 2 ≤ 2 * X` above `√(M * T)`)
   and the unconditional power-band prime reciprocal bound (`H2`).
-/

-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset
open scoped Classical

private lemma exp_dominates : ∀ m : ℕ, m * 2 ^ m ≤ 3 ^ m
  | 0 => by simp
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := exp_dominates (n + 2)
    have hstep : 2 * (n + 3) ≤ 3 * (n + 2) := by omega
    calc (n + 3) * 2 ^ (n + 3)
        = (2 * (n + 3)) * 2 ^ (n + 2) := by rw [pow_succ]; ring
      _ ≤ (3 * (n + 2)) * 2 ^ (n + 2) := Nat.mul_le_mul_right _ hstep
      _ = 3 * ((n + 2) * 2 ^ (n + 2)) := by ring
      _ ≤ 3 * 3 ^ (n + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 3) := by rw [pow_succ]; ring

private lemma geom_two_three_sum (R : ℕ) :
    ∀ d : ℕ, (∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + d + 1) =
      3 ^ (d + 1) * 2 ^ R
  | 0 => by
    simp only [zero_add, range_one, sum_singleton, Nat.«sub_zero», pow_zero, one_mul, pow_one]
    rw [pow_succ]
    ring
  | d + 1 => by
    have ih := geom_two_three_sum R d
    rw [sum_range_succ]
    have hsum : ∑ s ∈ range (d + 1), 3 ^ (d + 1 - s) * 2 ^ (R + s) =
        3 * ∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro s hs
      have hsd : s ≤ d := by have := mem_range.«mp» hs; omega
      have hexp : d + 1 - s = (d - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsum, Nat.«sub_self», pow_zero, one_mul]
    have hpow : 2 ^ (R + (d + 1) + 1) = 2 * 2 ^ (R + d + 1) := by
      have : R + (d + 1) + 1 = (R + d + 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    calc 3 * (∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + (d + 1)) +
          2 * 2 ^ (R + d + 1)
        = 3 * ((∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + d + 1)) := by
          have : R + (d + 1) = R + d + 1 := by omega
          rw [this]
          ring
      _ = 3 * (3 ^ (d + 1) * 2 ^ R) := by rw [ih]
      _ = 3 ^ (d + 1 + 1) * 2 ^ R := by rw [pow_succ]; ring

private lemma three_pow_mul_half_pow_le {p : ℕ} (hp3 : 3 ≤ p) (m : ℕ) :
    3 ^ m * ((p + 1) / 2) ^ m ≤ 2 ^ m * p ^ m := by
  have hbase : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  calc 3 ^ m * ((p + 1) / 2) ^ m
      = (3 * ((p + 1) / 2)) ^ m := (Nat.mul_pow 3 ((p + 1) / 2) m).symm
    _ ≤ (2 * p) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ m * p ^ m := Nat.mul_pow 2 p m

private lemma digit_mul_pow_le_mod (u p s : ℕ) (hp : 0 < p) :
    ((u / p ^ s) % p) * p ^ s ≤ u % p ^ (s + 1) := by
  have hps : 0 < p ^ s := pow_pos hp s
  have hmod1 : u % p ^ s < p ^ s := Nat.«mod_lt» u hps
  have hmod2 : (u / p ^ s) % p < p := Nat.«mod_lt» (u / p ^ s) hp
  have hlt : ((u / p ^ s) % p) * p ^ s + u % p ^ s < p ^ (s + 1) := by
    have hle : ((u / p ^ s) % p + 1) * p ^ s ≤ p * p ^ s :=
      Nat.mul_le_mul_right (p ^ s) (by omega)
    have hps1 : p * p ^ s = p ^ (s + 1) := by rw [pow_succ]; ring
    nlinarith
  have hu : u = p ^ (s + 1) * ((u / p ^ s) / p) +
      (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
    have h1 := (Nat.div_add_mod u (p ^ s)).symm
    have h2 := (Nat.div_add_mod (u / p ^ s) p).symm
    calc u = p ^ s * (u / p ^ s) + u % p ^ s := h1
      _ = p ^ s * (p * ((u / p ^ s) / p) + (u / p ^ s) % p) + u % p ^ s := by
        nth_rw 1 [h2]
      _ = p ^ (s + 1) * ((u / p ^ s) / p) + (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
        rw [pow_succ]; ring
  have hmod_eq : u % p ^ (s + 1) = ((u / p ^ s) % p) * p ^ s + u % p ^ s := by
    conv_lhs => rw [hu]
    rw [Nat.mul_add_mod, Nat.«mod_eq_of_lt» hlt]
  rw [hmod_eq]
  exact Nat.«le_add_right» _ _

private lemma low_digits_card_le {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ m : ℕ, ((range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)).card ≤
      ((p + 1) / 2) ^ m
  | 0 => by
    simpa only [pow_zero, card_range] using
      card_filter_le (range 1) (fun u => ∀ s < 0, 2 * ((u / p ^ s) % p) < p)
  | m + 1 => by
    let prev := (range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)
    have hbound :
        ((range (p ^ (m + 1))).filter (fun u => ∀ s < m + 1, 2 * ((u / p ^ s) % p) < p)).card ≤
          (prev ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun u : ℕ => (u / p, u % p))
      · intro u hu
        obtain ⟨hr, hdig⟩ := mem_filter.«mp» hu
        have hult : u < p ^ (m + 1) := mem_range.«mp» hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
          simpa only [pow_succ] using hult
        · intro s hs
          have h1 := hdig (s + 1) (by omega)
          have heq : (u / p) / p ^ s = u / p ^ (s + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (p ^ s) p]
          rwa [heq]
        · have h0 := hdig 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h0
          change u % p < (p + 1) / 2
          omega
      · intro a _ b _ hab
        have hdiv : a / p = b / p := congrArg Prod.«fst» hab
        have hmod : a % p = b % p := congrArg Prod.snd hab
        rw [← Nat.«mod_add_div» a p, hdiv, hmod, Nat.«mod_add_div»]
    rw [card_product, card_range] at hbound
    exact hbound.trans (by
      simpa only [pow_succ] using Nat.mul_le_mul_right ((p + 1) / 2) (low_digits_card_le hp2 m))

private lemma coprime_congruence_card_le (M a d T : ℕ) (hd : d.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ a [MOD d])).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  apply card_le_card_of_injOn (fun t => t / d)
  · intro t ht
    have htT := mem_range.«mp» (mem_filter.«mp» ht).1
    exact mem_range.mpr (Nat.«lt_succ_of_le» (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have h := ((mem_filter.«mp» ht).2.trans (mem_filter.«mp» hu).2.symm).cancel_left_of_coprime hd
    have hmod : t % d = u % d := Nat.ModEq.add_right_cancel' 1 h
    have hsum := Nat.«mod_add_div» t d
    change t / d = u / d at heq
    simpa only [heq, hmod, Nat.«mod_add_div»] using hsum.symm

private lemma carry_fail_mod_card_le {k M i p m T : ℕ}
    (hM : k + 1 < M) (hik : i ≤ k) (hp : p.Prime) (hcop : p.Coprime M) :
    ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j)).card ≤
      ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1) := by
  let Low := (range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)
  let Hit (u : ℕ) := (range T).filter (fun t => M * (t + 1) ≡ p * u + 1 + i [MOD p ^ (m + 1)])
  have hsub : ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j)) ⊆
      Low.«biUnion» Hit := by
    intro t ht
    obtain ⟨htT, hpdvd, hlow⟩ := mem_filter.«mp» ht
    let X := M * (t + 1) - 1 - i
    let q := X / p
    let u := q % p ^ m
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hu_lt : u < p ^ m := Nat.«mod_lt» q hpm_pos
    have hu_low : u ∈ Low := by
      refine mem_filter.mpr ⟨mem_range.mpr hu_lt, ?_⟩
      intro s hs
      have hj : 2 * (q % p ^ (s + 1)) < p ^ (s + 1) := hlow (s + 1) (by omega) (by omega)
      have humod : u % p ^ (s + 1) = q % p ^ (s + 1) :=
        Nat.«mod_mod_of_dvd» q (pow_dvd_pow p (by omega : s + 1 ≤ m))
      have hdig := digit_mul_pow_le_mod u p s hp.pos
      rw [humod] at hdig
      have hmul : (2 * ((u / p ^ s) % p)) * p ^ s < p * p ^ s := by
        calc (2 * ((u / p ^ s) % p)) * p ^ s
            = 2 * (((u / p ^ s) % p) * p ^ s) := by ring
          _ ≤ 2 * (q % p ^ (s + 1)) := Nat.mul_le_mul_left 2 hdig
          _ < p ^ (s + 1) := hj
          _ = p * p ^ s := by rw [pow_succ]; ring
      exact Nat.«lt_of_mul_lt_mul_right» hmul
    have hMt_ge : 1 + i < M * (t + 1) := by
      have : M ≤ M * (t + 1) := Nat.«le_mul_of_pos_right» M (by omega)
      omega
    have hpq : p * q = X := Nat.mul_div_cancel' hpdvd
    have hMt_eq : M * (t + 1) = p ^ (m + 1) * (q / p ^ m) + (p * u + 1 + i) := by
      have hq_div := (Nat.div_add_mod q (p ^ m)).symm
      have hX_eq : M * (t + 1) = p * q + 1 + i := by omega
      calc M * (t + 1) = p * q + 1 + i := hX_eq
        _ = p * (p ^ m * (q / p ^ m) + u) + 1 + i := by nth_rw 1 [hq_div]
        _ = p ^ (m + 1) * (q / p ^ m) + (p * u + 1 + i) := by rw [pow_succ]; ring
    have hcong : M * (t + 1) ≡ p * u + 1 + i [MOD p ^ (m + 1)] := by
      change (M * (t + 1)) % p ^ (m + 1) = (p * u + 1 + i) % p ^ (m + 1)
      rw [hMt_eq, Nat.mul_add_mod]
    exact mem_biUnion.mpr ⟨u, hu_low, mem_filter.mpr ⟨htT, hcong⟩⟩
  calc _ ≤ (Low.«biUnion» Hit).card := card_le_card hsub
    _ ≤ ∑ u ∈ Low, (Hit u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ Low, (T / p ^ (m + 1) + 1) :=
        sum_le_sum (fun u _ => coprime_congruence_card_le M (p * u + 1 + i) (p ^ (m + 1)) T
          (hcop.pow_left (m + 1)))
    _ = Low.card * (T / p ^ (m + 1) + 1) := by simp
    _ ≤ ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1) :=
        Nat.mul_le_mul_right _ (low_digits_card_le hp.two_le m)

private lemma fixed_primes_bad_card_le {k C₀ M T : ℕ} (hC₀ : 2 ≤ C₀) (hM : k + 1 < M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 16 * (k + 1) * C₀)
    (hT : 16 * C₀ * (k + 1) * (M + 1) * (2 * (M + 1)) ^ (16 * C₀ * (k + 1) * (M + 1)) ≤ T) :
    8 * C₀ * ((range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ p ≤ M ∧
        p ∣ M * (t + 1) - 1 - i ∧
        ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))).card ≤ T := by
  let B := 16 * (k + 1) * C₀
  let R₁ := 16 * C₀ * (k + 1) * (M + 1)
  let Pr := (range (M + 1)).filter (fun p => p.Prime ∧ B < p)
  let FailMod (i p : ℕ) := (range T).filter (fun t =>
    p ∣ M * (t + 1) - 1 - i ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ R₁ → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j)
  let FixedBad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ p ≤ M ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))
  change 8 * C₀ * FixedBad.card ≤ T
  have hsub : FixedBad ⊆ (range (k + 1)).«biUnion» (fun i => Pr.«biUnion» (FailMod i)) := by
    intro t ht
    obtain ⟨htT, i, hik, p, hp, hBp, hpM, hpdvd, hno⟩ := mem_filter.«mp» ht
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hBp⟩, ?_⟩
    refine mem_filter.mpr ⟨htT, hpdvd, ?_⟩
    intro j hj1 _
    by_contra hge
    exact hno ⟨j, hj1, by omega⟩
  have hp_bound : ∀ i ∈ range (k + 1), ∀ p ∈ Pr,
      3 ^ R₁ * (FailMod i p).card ≤ 2 ^ R₁ * T + (2 * (M + 1)) ^ R₁ := by
    intro i hi p hpPr
    have hik : i ≤ k := by have := mem_range.«mp» hi; omega
    obtain ⟨hpM1, hp, hBp⟩ := mem_filter.«mp» hpPr
    have hp_le_M1 : p ≤ M + 1 := Nat.«le_of_lt» (mem_range.«mp» hpM1)
    have hcop : p.Coprime M := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have := hsmooth p hp hdvd
      omega
    have hB_ge : 32 ≤ B := by dsimp [B]; nlinarith
    have hp3 : 3 ≤ p := by omega
    have hcard : (FailMod i p).card ≤ ((p + 1) / 2) ^ R₁ * (T / p ^ (R₁ + 1) + 1) :=
      carry_fail_mod_card_le (m := R₁) (T := T) hM hik hp hcop
    have h3pow := three_pow_mul_half_pow_le hp3 R₁
    have hdiv : p ^ R₁ * (T / p ^ (R₁ + 1)) ≤ T := by
      have hp_pow : p ^ R₁ ≤ p ^ (R₁ + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ R₁ * (T / p ^ (R₁ + 1))
          ≤ p ^ (R₁ + 1) * (T / p ^ (R₁ + 1)) := Nat.mul_le_mul_right _ hp_pow
        _ ≤ T := Nat.mul_div_le T (p ^ (R₁ + 1))
    have hpowM : 2 ^ R₁ * p ^ R₁ ≤ (2 * (M + 1)) ^ R₁ := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) R₁
    calc 3 ^ R₁ * (FailMod i p).card
        ≤ 3 ^ R₁ * (((p + 1) / 2) ^ R₁ * (T / p ^ (R₁ + 1) + 1)) :=
          Nat.mul_le_mul_left (3 ^ R₁) hcard
      _ = (3 ^ R₁ * ((p + 1) / 2) ^ R₁) * (T / p ^ (R₁ + 1) + 1) := by ring
      _ ≤ (2 ^ R₁ * p ^ R₁) * (T / p ^ (R₁ + 1) + 1) := Nat.mul_le_mul_right _ h3pow
      _ = 2 ^ R₁ * (p ^ R₁ * (T / p ^ (R₁ + 1))) + 2 ^ R₁ * p ^ R₁ := by ring
      _ ≤ 2 ^ R₁ * T + (2 * (M + 1)) ^ R₁ :=
          Nat.add_le_add (Nat.mul_le_mul_left (2 ^ R₁) hdiv) hpowM
  have hrow : ∀ i ∈ range (k + 1),
      3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card ≤
        (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by
    intro i hi
    have hPr_card : Pr.card ≤ M + 1 := by
      simpa only [card_range] using card_filter_le (range (M + 1)) (fun p => p.Prime ∧ B < p)
    calc 3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card
        ≤ 3 ^ R₁ * ∑ p ∈ Pr, (FailMod i p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Pr, 3 ^ R₁ * (FailMod i p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ Pr, (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) :=
          sum_le_sum (fun p hp => hp_bound i hi p hp)
      _ = Pr.card * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by simp
      _ ≤ (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := Nat.mul_le_mul_right _ hPr_card
  have htot : 3 ^ R₁ * FixedBad.card ≤
      (k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by
    calc 3 ^ R₁ * FixedBad.card
        ≤ 3 ^ R₁ * ((range (k + 1)).«biUnion» (fun i => Pr.«biUnion» (FailMod i))).card :=
          Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ 3 ^ R₁ * ∑ i ∈ range (k + 1), (Pr.«biUnion» (FailMod i)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range (k + 1), 3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range (k + 1), (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) :=
          sum_le_sum hrow
      _ = (k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by simp [Nat.mul_assoc]
  have hexp : R₁ * 2 ^ R₁ ≤ 3 ^ R₁ := exp_dominates R₁
  have h3pos : 0 < 3 ^ R₁ := pow_pos (by omega) R₁
  have h1_3pow : 1 ≤ 3 ^ R₁ := h3pos
  have h2mul : (2 * 3 ^ R₁) * (8 * C₀ * FixedBad.card) ≤ (2 * 3 ^ R₁) * T := by
    have hscale := Nat.mul_le_mul_left (16 * C₀) htot
    have hrew1 : 16 * C₀ * (3 ^ R₁ * FixedBad.card) =
        (2 * 3 ^ R₁) * (8 * C₀ * FixedBad.card) := by ring
    have hrew2 : 16 * C₀ * ((k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁)) =
        (R₁ * 2 ^ R₁) * T + R₁ * (2 * (M + 1)) ^ R₁ := by
      dsimp [R₁]; ring
    rw [hrew1, hrew2] at hscale
    have ht1 : (R₁ * 2 ^ R₁) * T ≤ 3 ^ R₁ * T := Nat.mul_le_mul_right T hexp
    have ht2 : R₁ * (2 * (M + 1)) ^ R₁ ≤ 3 ^ R₁ * T := by
      have hT' : R₁ * (2 * (M + 1)) ^ R₁ ≤ T := hT
      calc R₁ * (2 * (M + 1)) ^ R₁ ≤ T := hT'
        _ = 1 * T := (one_mul T).symm
        _ ≤ 3 ^ R₁ * T := Nat.mul_le_mul_right T h1_3pow
    nlinarith
  exact Nat.«le_of_mul_le_mul_left» h2mul (by positivity)

private lemma log_band_of_carry_fail {k C₀ M T t i p R : ℕ}
    (hC₀ : 2 ≤ C₀) (hM : k + 1 < M) (hik : i ≤ k)
    (ht_lo : T / (4 * C₀) + 1 ≤ t) (ht_hi : t < T)
    (hp : p.Prime) (hBp : 16 * (k + 1) * C₀ < p) (hR : p ^ (R + 2) ≤ M * T)
    (hpdvd : p ∣ M * (t + 1) - 1 - i)
    (hfail : ¬ (((M * (t + 1) - 1 - i) / p < p ∧ p ≤ 2 * ((M * (t + 1) - 1 - i) / p)) ∨
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))) :
    let q := (M * (t + 1) - 1 - i) / p
    let r := Nat.«log» p q
    R ≤ r ∧ r ≤ M * T ∧ p ^ (r + 1) < M * T ∧ M * T < p ^ (r + 3) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → 2 * (q % p ^ j) < p ^ j := by
  intro q r
  let X := M * (t + 1) - 1 - i
  have hMt_pos : k + 2 ≤ M * (t + 1) := by
    have : M ≤ M * (t + 1) := Nat.«le_mul_of_pos_right» M (by omega)
    omega
  have hXpos : 0 < X := by dsimp [X]; omega
  have hpq : p * q = X := Nat.mul_div_cancel' hpdvd
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hpq
    omega
  have hpr_le : p ^ r ≤ q := Nat.pow_log_le_self p hq_ne
  have hq_lt : q < p ^ (r + 1) := Nat.«lt_pow_succ_log_self» hp.«one_lt» q
  have hX_lt_MT : X < M * T := by
    have hMt_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    dsimp [X]; omega
  have hpr1_lt : p ^ (r + 1) < M * T := by
    have hp_mul : p ^ (r + 1) ≤ p * q := by
      calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ]; ring
        _ ≤ p * q := Nat.mul_le_mul_left p hpr_le
    omega
  have h2q_lt : 2 * q < p ^ (r + 1) := by
    by_contra hge
    apply hfail
    right
    refine ⟨r + 1, by omega, ?_⟩
    change p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1))
    rw [Nat.«mod_eq_of_lt» hq_lt]
    omega
  have hMT_lt_4CX : M * T < 4 * C₀ * X := by
    have h4C_pos : 0 < 4 * C₀ := by omega
    have hdiv := Nat.div_add_mod T (4 * C₀)
    have hrem := Nat.«mod_lt» T h4C_pos
    have hT_lt : T < 4 * C₀ * t := by nlinarith
    have hMT_le : M * (T + 1) ≤ M * (4 * C₀ * t) := Nat.mul_le_mul_left M (by omega)
    have hX_ge : M * t + 1 ≤ X := by
      dsimp [X]
      have : M * (t + 1) = M * t + M := by ring
      omega
    nlinarith
  have hMT_lt_pr3 : M * T < p ^ (r + 3) := by
    have h2C_lt_p : 2 * C₀ < p := by nlinarith
    have h1 : 4 * C₀ * X < 2 * C₀ * p ^ (r + 2) := by
      have hrew : 4 * C₀ * X = (2 * C₀ * p) * (2 * q) := by
        calc 4 * C₀ * X = 4 * C₀ * (p * q) := by rw [hpq]
          _ = (2 * C₀ * p) * (2 * q) := by ring
      have hrew2 : 2 * C₀ * p ^ (r + 2) = (2 * C₀ * p) * p ^ (r + 1) := by
        rw [pow_succ]; ring
      rw [hrew, hrew2]
      exact Nat.mul_lt_mul_of_pos_left h2q_lt (Nat.mul_pos (by omega : 0 < 2 * C₀) hp.pos)
    have h2 : 2 * C₀ * p ^ (r + 2) < p ^ (r + 3) := by
      have hrew : p ^ (r + 3) = p * p ^ (r + 2) := by rw [pow_succ]; ring
      rw [hrew]
      exact Nat.mul_lt_mul_of_pos_right h2C_lt_p (pow_pos hp.pos (r + 2))
    omega
  have hR_le_r : R ≤ r := by
    by_contra hlt
    have hle : r + 3 ≤ R + 2 := by omega
    have hpow := Nat.pow_le_pow_right hp.pos hle
    omega
  have hr_le_MT : r ≤ M * T := by
    have hlt_pow : r + 1 < p ^ (r + 1) := Nat.«lt_pow_self» hp.«one_lt»
    omega
  refine ⟨hR_le_r, hr_le_MT, hpr1_lt, hMT_lt_pr3, ?_⟩
  intro j hj1 _
  by_contra hge
  exact hfail (Or.inr ⟨j, hj1, Nat.«le_of_not_lt» hge⟩)

private lemma medium_tail_bad_card_le {k C₀ K M T : ℕ}
    (hC₀ : 2 ≤ C₀) (hK1 : 1 ≤ K) (hM : k + 1 < M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 16 * (k + 1) * C₀)
    (hK : ∀ X T r : ℕ, 1 ≤ r →
      ∑ p ∈ (range X).filter (fun p => p.Prime ∧ p ^ (r + 1) < X ∧ X < p ^ (r + 3)),
        T / p ≤ K * T) :
    8 * C₀ * ((range T).filter (fun t =>
      T / (4 * C₀) + 1 ≤ t ∧
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ M < p ∧
        p ^ ((48 * (k + 1) * C₀ * K + 1) + 2) ≤ M * T ∧
        p ∣ M * (t + 1) - 1 - i ∧
        ¬ (((M * (t + 1) - 1 - i) / p < p ∧ p ≤ 2 * ((M * (t + 1) - 1 - i) / p)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)))).card ≤ T := by
  let R := 48 * (k + 1) * C₀ * K + 1
  let B := 16 * (k + 1) * C₀
  let TailBad := (range T).filter (fun t =>
    T / (4 * C₀) + 1 ≤ t ∧
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ M < p ∧ p ^ (R + 2) ≤ M * T ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ¬ (((M * (t + 1) - 1 - i) / p < p ∧ p ≤ 2 * ((M * (t + 1) - 1 - i) / p)) ∨
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)))
  change 8 * C₀ * TailBad.card ≤ T
  have hR2 : 2 ≤ R := by
    have hpos : 0 < 48 * (k + 1) * C₀ * K :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    dsimp [R]
    omega
  by_cases hRMT : M * T < R
  · have hemp : TailBad = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨htr, ht_lo, i, hik, p, hp, hBp, _, hRpow, hpdvd, hfail⟩ := mem_filter.«mp» ht
      have ht_hi := mem_range.«mp» htr
      have hloc := log_band_of_carry_fail hC₀ hM hik ht_lo ht_hi hp hBp hRpow hpdvd hfail
      omega
    rw [hemp, card_empty, mul_zero]
    exact Nat.«zero_le» T
  · have hR_le_MT : R ≤ M * T := Nat.«le_of_not_lt» hRMT
    let d := M * T - R
    let Band (r : ℕ) := (range (M * T)).filter
      (fun p => p.Prime ∧ p ^ (r + 1) < M * T ∧ M * T < p ^ (r + 3))
    let FailMod (i r p : ℕ) : Finset ℕ :=
      if B < p ∧ M < p then
        (range T).filter (fun t =>
          p ∣ M * (t + 1) - 1 - i ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j)
      else ∅
    have hsub : TailBad ⊆ (range (k + 1)).«biUnion» (fun i =>
        (range (d + 1)).«biUnion» (fun s => (Band (R + s)).«biUnion» (FailMod i (R + s)))) := by
      intro t ht
      obtain ⟨htr, ht_lo, i, hik, p, hp, hBp, hMp, hRpow, hpdvd, hfail⟩ := mem_filter.«mp» ht
      have ht_hi := mem_range.«mp» htr
      let r := Nat.«log» p ((M * (t + 1) - 1 - i) / p)
      have hloc := log_band_of_carry_fail hC₀ hM hik ht_lo ht_hi hp hBp hRpow hpdvd hfail
      have hR_le_r : R ≤ r := hloc.1
      have hr_le_MT : r ≤ M * T := hloc.2.1
      have hpr1_lt : p ^ (r + 1) < M * T := hloc.2.2.1
      have hMT_lt_pr3 : M * T < p ^ (r + 3) := hloc.2.2.2.1
      have hdigs : ∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j :=
        hloc.2.2.2.2
      have hs_lt : r - R < d + 1 := by dsimp [d]; omega
      have hrs : R + (r - R) = r := by omega
      have hp_lt_MT : p < M * T := by
        have hp_le_pow : p ≤ p ^ (r + 1) := Nat.«le_self_pow» (by omega) p
        omega
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      refine mem_biUnion.mpr ⟨r - R, mem_range.mpr hs_lt, ?_⟩
      rw [hrs]
      refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hp_lt_MT, hp, hpr1_lt, hMT_lt_pr3⟩, ?_⟩
      have hBpB : B < p := hBp
      simp only [FailMod, if_pos (And.intro hBpB hMp)]
      exact mem_filter.mpr ⟨htr, hpdvd, hdigs⟩
    have hp_hit : ∀ i ∈ range (k + 1), ∀ r : ℕ, R ≤ r → ∀ p ∈ Band r,
        3 ^ (r - 1) * (FailMod i r p).card ≤ 2 ^ r * (T / p) := by
      intro i hi r hrR p hpBand
      have hik : i ≤ k := by have := mem_range.«mp» hi; omega
      simp only [FailMod]
      split_ifs with hcond
      · rcases hcond with ⟨hBp, hMp⟩
        obtain ⟨_, hp, hpr1_lt, _⟩ := mem_filter.«mp» hpBand
        have hcop : p.Coprime M := by
          rw [hp.coprime_iff_not_dvd]
          intro hdvd
          have := hsmooth p hp hdvd
          dsimp [B] at hBp
          omega
        have hr1 : (r - 1) + 1 = r := by omega
        let Inner := (range T).filter (fun t =>
          p ∣ M * (t + 1) - 1 - i ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j)
        have hcard : Inner.card ≤ ((p + 1) / 2) ^ (r - 1) * (T / p ^ r + 1) := by
          have hc := carry_fail_mod_card_le (m := r - 1) (T := T) hM hik hp hcop
          rwa [hr1] at hc
        have hTpos : 0 < T := by
          by_contra hT0
          have : T = 0 := by omega
          rw [this, mul_zero] at hpr1_lt
          omega
        have hpr_lt_T : p ^ r < T := by
          have h1 : p * p ^ r < p * T := by
            calc p * p ^ r = p ^ (r + 1) := by rw [pow_succ]; ring
              _ < M * T := hpr1_lt
              _ < p * T := Nat.mul_lt_mul_of_pos_right hMp hTpos
          exact (Nat.mul_lt_mul_left hp.pos).«mp» h1
        have hdiv1 : 1 ≤ T / p ^ r := Nat.div_pos (by omega) (pow_pos hp.pos r)
        have hB_ge : 32 ≤ B := by dsimp [B]; nlinarith
        have hp3 : 3 ≤ p := by omega
        have h3pow := three_pow_mul_half_pow_le hp3 (r - 1)
        have hdiv_p : p ^ (r - 1) * (T / p ^ r) ≤ T / p := by
          rw [Nat.«le_div_iff_mul_le» hp.pos]
          calc p ^ (r - 1) * (T / p ^ r) * p
              = (T / p ^ r) * (p ^ (r - 1) * p) := by ring
            _ = (T / p ^ r) * p ^ r := by rw [← pow_succ, hr1]
            _ ≤ T := Nat.div_mul_le_self T (p ^ r)
        change 3 ^ (r - 1) * Inner.card ≤ 2 ^ r * (T / p)
        calc 3 ^ (r - 1) * Inner.card
            ≤ 3 ^ (r - 1) * (((p + 1) / 2) ^ (r - 1) * (T / p ^ r + 1)) :=
              Nat.mul_le_mul_left _ hcard
          _ ≤ 3 ^ (r - 1) * (((p + 1) / 2) ^ (r - 1) * (2 * (T / p ^ r))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = (3 ^ (r - 1) * ((p + 1) / 2) ^ (r - 1)) * (2 * (T / p ^ r)) := by ring
          _ ≤ (2 ^ (r - 1) * p ^ (r - 1)) * (2 * (T / p ^ r)) := Nat.mul_le_mul_right _ h3pow
          _ = (2 ^ (r - 1) * 2) * (p ^ (r - 1) * (T / p ^ r)) := by ring
          _ = 2 ^ r * (p ^ (r - 1) * (T / p ^ r)) := by rw [← pow_succ, hr1]
          _ ≤ 2 ^ r * (T / p) := Nat.mul_le_mul_left (2 ^ r) hdiv_p
      · simp
    have hband_sum : ∀ i ∈ range (k + 1), ∀ r : ℕ, R ≤ r →
        3 ^ (r - 1) * ((Band r).«biUnion» (FailMod i r)).card ≤ 2 ^ r * (K * T) := by
      intro i hi r hrR
      calc 3 ^ (r - 1) * ((Band r).«biUnion» (FailMod i r)).card
          ≤ 3 ^ (r - 1) * ∑ p ∈ Band r, (FailMod i r p).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ Band r, 3 ^ (r - 1) * (FailMod i r p).card := Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ Band r, 2 ^ r * (T / p) :=
            sum_le_sum (fun p hp => hp_hit i hi r hrR p hp)
        _ = 2 ^ r * ∑ p ∈ Band r, (T / p) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 ^ r * (K * T) := Nat.mul_le_mul_left (2 ^ r) (hK (M * T) T r (by omega))
    have hi_sum : ∀ i ∈ range (k + 1),
        3 ^ (R - 1) * ((range (d + 1)).«biUnion»
          (fun s => (Band (R + s)).«biUnion» (FailMod i (R + s)))).card ≤
          6 * 2 ^ (R - 1) * K * T := by
      intro i hi
      let Row (s : ℕ) := ((Band (R + s)).«biUnion» (FailMod i (R + s))).card
      have hscaled : 3 ^ d * (3 ^ (R - 1) * ∑ s ∈ range (d + 1), Row s) ≤
          3 ^ d * (6 * 2 ^ (R - 1) * K * T) := by
        calc 3 ^ d * (3 ^ (R - 1) * ∑ s ∈ range (d + 1), Row s)
            = ∑ s ∈ range (d + 1), (3 ^ d * 3 ^ (R - 1)) * Row s := by
              rw [← Nat.mul_assoc, Finset.mul_sum]
          _ = ∑ s ∈ range (d + 1), 3 ^ (d - s) * (3 ^ (R + s - 1) * Row s) := by
              apply sum_congr rfl
              intro s hs
              have hsd : s ≤ d := by have := mem_range.«mp» hs; omega
              have hexp : d + (R - 1) = (d - s) + (R + s - 1) := by omega
              rw [← pow_add, hexp, pow_add, Nat.mul_assoc]
          _ ≤ ∑ s ∈ range (d + 1), 3 ^ (d - s) * (2 ^ (R + s) * (K * T)) :=
              sum_le_sum (fun s _ => Nat.mul_le_mul_left _ (hband_sum i hi (R + s) (by omega)))
          _ = (∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) * (K * T) := by
              rw [Finset.sum_mul]
              apply sum_congr rfl
              intro s _
              ring
          _ ≤ (3 ^ (d + 1) * 2 ^ R) * (K * T) :=
              Nat.mul_le_mul_right _ ((Nat.«le_add_right» _ _).trans (geom_two_three_sum R d).«le»)
          _ = 3 ^ d * (6 * 2 ^ (R - 1) * K * T) := by
              have hR1 : R = (R - 1) + 1 := by omega
              conv_lhs => rw [pow_succ, hR1, pow_succ]
              ring
      have hsum_le := Nat.«le_of_mul_le_mul_left» hscaled (pow_pos (by omega : 0 < 3) d)
      exact (Nat.mul_le_mul_left (3 ^ (R - 1)) card_biUnion_le).trans hsum_le
    have htot : 3 ^ (R - 1) * (8 * C₀ * TailBad.card) ≤ 3 ^ (R - 1) * T := by
      have hbi : 3 ^ (R - 1) * TailBad.card ≤ (k + 1) * (6 * 2 ^ (R - 1) * K * T) := by
        calc 3 ^ (R - 1) * TailBad.card
            ≤ 3 ^ (R - 1) * ((range (k + 1)).«biUnion» (fun i =>
                (range (d + 1)).«biUnion» (fun s =>
                  (Band (R + s)).«biUnion» (FailMod i (R + s))))).card :=
              Nat.mul_le_mul_left _ (card_le_card hsub)
          _ ≤ 3 ^ (R - 1) * ∑ i ∈ range (k + 1),
                ((range (d + 1)).«biUnion» (fun s =>
                  (Band (R + s)).«biUnion» (FailMod i (R + s)))).card :=
              Nat.mul_le_mul_left _ card_biUnion_le
          _ = ∑ i ∈ range (k + 1), 3 ^ (R - 1) *
                ((range (d + 1)).«biUnion» (fun s =>
                  (Band (R + s)).«biUnion» (FailMod i (R + s)))).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _i ∈ range (k + 1), 6 * 2 ^ (R - 1) * K * T := sum_le_sum hi_sum
          _ = (k + 1) * (6 * 2 ^ (R - 1) * K * T) := by simp
      have hmul := Nat.mul_le_mul_left (8 * C₀) hbi
      have hrew1 : 8 * C₀ * (3 ^ (R - 1) * TailBad.card) =
          3 ^ (R - 1) * (8 * C₀ * TailBad.card) := by ring
      have hrew2 : 8 * C₀ * ((k + 1) * (6 * 2 ^ (R - 1) * K * T)) =
          ((R - 1) * 2 ^ (R - 1)) * T := by
        have hRsub : R - 1 = 48 * (k + 1) * C₀ * K := by dsimp [R]
        rw [hRsub]
        ring
      rw [hrew1, hrew2] at hmul
      exact hmul.trans (Nat.mul_le_mul_right T (exp_dominates (R - 1)))
    exact Nat.«le_of_mul_le_mul_left» htot (pow_pos (by omega : 0 < 3) (R - 1))

def H1 : Prop :=
  ∀ k : ℕ, ∃ C₀ : ℕ, 2 ≤ C₀ ∧
    ∀ R : ℕ, 1 ≤ R →
    ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 16 * (k + 1) * C₀) →
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S₁ : Finset ℕ, S₁ ⊆ range T ∧ T < C₀ * S₁.card ∧
        ∀ t ∈ S₁, ∀ p : ℕ, p.Prime → 16 * (k + 1) * C₀ < p → M * T < p ^ (R + 2) →
          4 * p ≤ M * T → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
            let q := (M * (t + 1) - 1 - i) / p
            (M * T < p ^ 2 → p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)) ∧
            (p ^ 2 ≤ M * T → ∃ j ∈ Icc 1 (R + 1), p ^ j ≤ 2 * (q % p ^ j))

def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ X T r : ℕ, 1 ≤ r →
    ∑ p ∈ (range X).filter (fun p => p.Prime ∧ p ^ (r + 1) < X ∧ X < p ^ (r + 3)),
      T / p ≤ K * T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k
  obtain ⟨C₀, hC₀, hS₁⟩ := h1 k
  obtain ⟨K, hK1, hK⟩ := h2
  let C := 4 * C₀
  have hC2 : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC2, ?_⟩
  intro M hM hMsmooth T₀
  have hMsmooth' : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 16 * (k + 1) * C₀ := by
    intro p hp hdvd
    have h := hMsmooth p hp hdvd
    dsimp [C] at h
    linarith
  let R := 48 * (k + 1) * C₀ * K + 1
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  let R₁ := 16 * C₀ * (k + 1) * (M + 1)
  let T_fixed := R₁ * (2 * (M + 1)) ^ R₁
  let T₁ := max (max T₀ (8 * C₀)) T_fixed
  obtain ⟨T, hTge, S₁, hS₁_sub, hS₁_card, hS₁_prop⟩ := hS₁ R hR1 M hM hMsmooth' T₁
  have hT_T0 : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTge
  have hT_8C : 8 * C₀ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTge
  have hT_fix : T_fixed ≤ T := le_trans (le_max_right _ _) hTge
  let Low := range (T / (4 * C₀) + 1)
  let FixedBad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ p ≤ M ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))
  let TailBad := (range T).filter (fun t =>
    T / (4 * C₀) + 1 ≤ t ∧
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 16 * (k + 1) * C₀ < p ∧ M < p ∧ p ^ (R + 2) ≤ M * T ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ¬ (((M * (t + 1) - 1 - i) / p < p ∧ p ≤ 2 * ((M * (t + 1) - 1 - i) / p)) ∨
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)))
  let S := ((S₁ \ Low) \ FixedBad) \ TailBad
  have hS_sub : S ⊆ range T :=
    Subset.trans sdiff_subset (Subset.trans sdiff_subset (Subset.trans sdiff_subset hS₁_sub))
  have hLow_bound : 8 * C₀ * Low.card ≤ 3 * T := by
    have hcard : Low.card = T / (4 * C₀) + 1 := card_range _
    have hdiv : 4 * C₀ * (T / (4 * C₀)) ≤ T := Nat.mul_div_le T (4 * C₀)
    rw [hcard]
    nlinarith
  have hFixed_bound : 8 * C₀ * FixedBad.card ≤ T :=
    fixed_primes_bad_card_le hC₀ hM hMsmooth' hT_fix
  have hTail_bound : 8 * C₀ * TailBad.card ≤ T :=
    medium_tail_bad_card_le hC₀ hK1 hM hMsmooth' hK
  have hS₁_split : S₁.card ≤ S.card + Low.card + FixedBad.card + TailBad.card := by
    have hu : S₁ ⊆ ((S ∪ TailBad) ∪ FixedBad) ∪ Low := by
      intro x hx
      by_cases hxl : x ∈ Low
      · exact mem_union_right _ hxl
      · apply mem_union_left
        by_cases hxf : x ∈ FixedBad
        · exact mem_union_right _ hxf
        · apply mem_union_left
          by_cases hxt : x ∈ TailBad
          · exact mem_union_right _ hxt
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hxl⟩, hxf⟩, hxt⟩)
    have hc1 := (card_le_card hu).trans (card_union_le _ _)
    have hc2 := card_union_le (S ∪ TailBad) FixedBad
    have hc3 := card_union_le S TailBad
    omega
  have hS_card : T < C * S.card := by
    have h8S₁ : 8 * T + 8 ≤ 8 * C₀ * S₁.card := by nlinarith
    have h8split : 8 * C₀ * S₁.card ≤
        8 * C₀ * S.card + 8 * C₀ * Low.card + 8 * C₀ * FixedBad.card + 8 * C₀ * TailBad.card := by
      have := Nat.mul_le_mul_left (8 * C₀) hS₁_split
      linarith
    have h8S : 2 * T < 8 * C₀ * S.card := by omega
    have hrew : 8 * C₀ * S.card = 2 * (C * S.card) := by dsimp [C]; ring
    omega
  refine ⟨T, hT_T0, S, hS_sub, hS_card, ?_⟩
  intro t htS p hp hBp h4p i hik hpdvd
  have ht1 : t ∈ (S₁ \ Low) \ FixedBad := (mem_sdiff.«mp» htS).1
  have ht_not_tail : t ∉ TailBad := (mem_sdiff.«mp» htS).2
  have ht2 : t ∈ S₁ \ Low := (mem_sdiff.«mp» ht1).1
  have ht_not_fixed : t ∉ FixedBad := (mem_sdiff.«mp» ht1).2
  have htS₁ : t ∈ S₁ := (mem_sdiff.«mp» ht2).1
  have ht_not_low : t ∉ Low := (mem_sdiff.«mp» ht2).2
  have ht_lo : T / (4 * C₀) + 1 ≤ t := by
    by_contra hlt
    exact ht_not_low (mem_range.mpr (by omega))
  have ht_range : t ∈ range T := hS₁_sub htS₁
  have hBp' : 16 * (k + 1) * C₀ < p := by
    have hrew : 4 * (k + 1) * C = 16 * (k + 1) * C₀ := by dsimp [C]; ring
    omega
  by_cases hpow : M * T < p ^ (R + 2)
  · obtain ⟨hlarge, hmed⟩ := hS₁_prop t htS₁ p hp hBp' hpow h4p i hik hpdvd
    by_cases hp2 : M * T < p ^ 2
    · left
      have hp2X : p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i) := hlarge hp2
      let q := (M * (t + 1) - 1 - i) / p
      have hpq : p * q = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hpdvd
      have hX_lt_MT : M * (t + 1) - 1 - i < M * T := by
        have ht_lt : t < T := mem_range.«mp» ht_range
        have hMt_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
        have hMt_pos : k + 2 ≤ M * (t + 1) := by
          have : M ≤ M * (t + 1) := Nat.«le_mul_of_pos_right» M (by omega)
          omega
        omega
      have hq_lt_p : q < p := by
        have hlt : p * q < p * p := by
          calc p * q = M * (t + 1) - 1 - i := hpq
            _ < M * T := hX_lt_MT
            _ < p ^ 2 := hp2
            _ = p * p := sq p
        exact (Nat.mul_lt_mul_left hp.pos).«mp» hlt
      have hp_le_2q : p ≤ 2 * q := by
        have hle : p * p ≤ p * (2 * q) := by
          calc p * p = p ^ 2 := (sq p).symm
            _ ≤ 2 * (M * (t + 1) - 1 - i) := hp2X
            _ = 2 * (p * q) := by rw [hpq]
            _ = p * (2 * q) := by ring
        exact Nat.«le_of_mul_le_mul_left» hle hp.pos
      exact ⟨hq_lt_p, hp_le_2q⟩
    · right
      obtain ⟨j, hjIcc, hjc⟩ := hmed (by omega)
      exact ⟨j, (mem_Icc.«mp» hjIcc).1, hjc⟩
  · by_cases hpM : p ≤ M
    · right
      by_contra hno
      apply ht_not_fixed
      exact mem_filter.mpr ⟨ht_range, i, hik, p, hp, hBp', hpM, hpdvd, hno⟩
    · by_contra hfail
      apply ht_not_tail
      exact mem_filter.mpr ⟨ht_range, ht_lo, i, hik, p, hp, hBp', by omega, by omega, hpdvd, hfail⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
