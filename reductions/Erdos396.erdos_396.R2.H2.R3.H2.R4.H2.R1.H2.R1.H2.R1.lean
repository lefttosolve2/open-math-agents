import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
import Mathlib

/-!
# Cofactor Digit-Box Sieve, Budget Absorption, and Upper-Band Closure (`R1`)

We reduce `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H2` by unconditionally proving the
entire small/medium-prime cofactor digit-box sieve, budget absorption, and upper-band closure in
`main`:
1. Exact digit-box count: for every prime `p` and depth `R`, the residues `c < p ^ R` whose `R`
   base-`p` digits are all `< p / 2` number at most `((p + 1) / 2) ^ R`.
2. Exact cofactor equidistribution fiber bound: for every prime `p ∤ M` and shift `i + 1 < M`,
   the parameters `t < T` with `p ∣ M * (t + 1) - 1 - i` whose cofactor `(M * (t + 1) - 1 - i) / p`
   has all `R` bottom base-`p` digits `< p / 2` number at most
   `(T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R`.
3. Complete removal of all primes `B < p ≤ Y` (`Y ^ (r₀ + 1) ≤ T`, `R p := Nat.log p T - 1`):
   deleting the bad parameters `BadAll` for `B < p ≤ Y` and `i ≤ k` removes at most `T / (4 * D)`
   elements from `G` via `H1`, while choosing `B := max B₀ (4 * D * (k + 1))` and
   `T₀ := 16 * D ^ 2 * (k + 1) ^ 2 * M + 4 * D * (k + 1) + 1` absorbs
   `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` into `3 * T / (4 * D)`.
4. Complete upper-band `s = 0` closure: for every prime `p > Y` dividing `n - i` with
   `n - i < p ^ 2 ≤ 2 * (n - i)`, the quotient `q = (n - i) / p` satisfies `q < p` and
   `p ≤ 2 * q`, closing `s = 0` unconditionally.
5. Clean 2-hypothesis split:
   - `H1` (directly provable analytic number theory): Chebyshev/hyperbolic-block upper bound on
     the logarithmic-depth digit-sieve sum over `B₀ < p ≤ Y` whenever `Y ^ (r₀ + 1) ≤ T`.
   - `H2` (pure elementary large-prime `p > Y` smoothness + cofactor high-digit core at positive
     density `T < D * G.card`, completely free of `T / B`, `Nat.sqrt`, all `B < p ≤ Y`, and the
     upper band `n - i < p ^ 2 ≤ 2 * (n - i)`).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1

open Finset

/-- Analytic digit-sieve bound at logarithmic depth `R p = Nat.log p T - 1` for `Y ^ (r₀ + 1) ≤ T`. -/
def H1 : Prop :=
  ∀ (k D : ℕ), 0 < D → ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ B₀ : ℕ, 2 * k + 2 ≤ B₀ ∧
    ∀ (T Y : ℕ), Y ^ (r₀ + 1) ≤ T →
      4 * D * ((k + 1) * ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
        (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) ≤ T

/-- Pure elementary large-prime smoothness and cofactor high-digit core at positive density. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ r₀ B : ℕ, 1 ≤ r₀ → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∀ T₀ : ℕ, ∃ T Y : ℕ, T₀ ≤ T ∧ Y ^ (r₀ + 1) ≤ T ∧
        ∃ G : Finset ℕ, G ⊆ range T ∧ T < D * G.card ∧
          ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i) ∧
              (p ^ 2 ≤ M * (t + 1) - 1 - i →
                ∃ s : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p))

section Helpers

private lemma digit_mod_pow {q p R s : ℕ} (hp : 0 < p) (hs : s < R) :
    ((q % p ^ R) / p ^ s) % p = (q / p ^ s) % p := by
  have hR : R = s + (1 + (R - 1 - s)) := by omega
  have hpow : p ^ R = p ^ s * (p * p ^ (R - 1 - s)) := by
    conv_lhs => rw [hR]
    rw [pow_add, pow_add, pow_one]
  have hq : q = p ^ s * (p * (p ^ (R - 1 - s) * (q / p ^ R))) + q % p ^ R := by
    calc q = p ^ R * (q / p ^ R) + q % p ^ R := (Nat.div_add_mod q (p ^ R)).symm
      _ = p ^ s * (p * (p ^ (R - 1 - s) * (q / p ^ R))) + q % p ^ R := by rw [hpow]; ring
  have hdiv : q / p ^ s = p * (p ^ (R - 1 - s) * (q / p ^ R)) + (q % p ^ R) / p ^ s := by
    conv_lhs => rw [hq]
    rw [Nat.mul_add_div (pow_pos hp s)]
  rw [hdiv, Nat.mul_add_mod]

private lemma digit_box_card_le {p : ℕ} (hp : 0 < p) :
    ∀ R : ℕ,
      ((range (p ^ R)).filter fun c => ∀ s ∈ range R, 2 * ((c / p ^ s) % p) < p).card ≤
        ((p + 1) / 2) ^ R := by
  intro R
  induction R with
  | zero =>
    calc ((range (p ^ 0)).filter fun c => ∀ s ∈ range 0, 2 * ((c / p ^ s) % p) < p).card
        ≤ (range (p ^ 0)).card := Finset.card_filter_le _ _
      _ = ((p + 1) / 2) ^ 0 := by simp
  | succ R ih =>
    refine le_trans (Finset.card_le_card_of_injOn (fun c => (c / p, c % p))
      (t := ((range (p ^ R)).filter fun c => ∀ s ∈ range R, 2 * ((c / p ^ s) % p) < p) ×ˢ
        range ((p + 1) / 2)) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hcR, hcdig⟩ := Finset.mem_filter.mp hc
      have hclt : c < p ^ R * p := by simpa [pow_succ] using Finset.mem_range.mp hcR
      have hdiv_lt : c / p < p ^ R := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hmod_lt : c % p < (p + 1) / 2 := by
        have h0 := hcdig 0 (Finset.mem_range.mpr (Nat.succ_pos R))
        simp only [pow_zero, Nat.div_one] at h0
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdiv_lt, ?_⟩,
        Finset.mem_range.mpr hmod_lt⟩
      intro s hs
      have hslt : s < R := Finset.mem_range.mp hs
      have h1 := hcdig (s + 1) (Finset.mem_range.mpr (by omega))
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h1
    · intro c₁ _ c₂ _ heq
      have hdiv : c₁ / p = c₂ / p := congrArg Prod.fst heq
      have hmod : c₁ % p = c₂ % p := congrArg Prod.snd heq
      rw [← Nat.div_add_mod c₁ p, ← Nat.div_add_mod c₂ p, hdiv, hmod]
    · rw [Finset.card_product, Finset.card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

private lemma fiber_card_le {M T p R i c : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i + 1 < M) :
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ((M * (t + 1) - 1 - i) / p) % p ^ R = c).card ≤
      T / p ^ (R + 1) + 1 := by
  let F := (range T).filter fun t =>
    p ∣ M * (t + 1) - 1 - i ∧ ((M * (t + 1) - 1 - i) / p) % p ^ R = c
  have hle_eq : ∀ u ∈ F, ∀ v ∈ F, u ≤ v → u / p ^ (R + 1) = v / p ^ (R + 1) → u = v := by
    intro u hu v hv huv hdiv
    obtain ⟨_, hpu, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hpv, hcv⟩ := Finset.mem_filter.mp hv
    set qu := (M * (u + 1) - 1 - i) / p
    set qv := (M * (v + 1) - 1 - i) / p
    have hpu_eq : p * qu = M * (u + 1) - 1 - i := Nat.mul_div_cancel' hpu
    have hpv_eq : p * qv = M * (v + 1) - 1 - i := Nat.mul_div_cancel' hpv
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
    have hMv : M ≤ M * (v + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos v)
    have hMuv : M * (u + 1) ≤ M * (v + 1) := Nat.mul_le_mul_left M (by omega)
    have hquv : qu ≤ qv := by
      have hpq : p * qu ≤ p * qv := by omega
      exact Nat.le_of_mul_le_mul_left hpq hp.pos
    have hsub_eq : p * (qv - qu) = M * (v - u) := by
      have h1 : p * (qv - qu) = p * qv - p * qu := Nat.mul_sub_left_distrib p qv qu
      have h2 : M * (v + 1) - M * (u + 1) = M * (v - u) := by
        rw [← Nat.mul_sub_left_distrib, show v + 1 - (u + 1) = v - u by omega]
      omega
    have hq_dvd : p ^ R ∣ qv - qu := (Nat.modEq_iff_dvd' hquv).mp (hcu.trans hcv.symm)
    have hpR1_dvd : p ^ (R + 1) ∣ M * (v - u) := by
      rw [← hsub_eq, pow_succ']
      exact mul_dvd_mul_left p hq_dvd
    have hcop : Nat.Coprime (p ^ (R + 1)) M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left (R + 1)
    have hvu_dvd : p ^ (R + 1) ∣ v - u := hcop.dvd_of_dvd_mul_left hpR1_dvd
    have hmod : u % p ^ (R + 1) = v % p ^ (R + 1) := (Nat.modEq_iff_dvd' huv).mpr hvu_dvd
    rw [← Nat.div_add_mod u (p ^ (R + 1)), ← Nat.div_add_mod v (p ^ (R + 1)), hdiv, hmod]
  have hcard : F.card ≤ (range (T / p ^ (R + 1) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t / p ^ (R + 1)) ?_ ?_
    · intro t ht
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hle : t / p ^ (R + 1) ≤ T / p ^ (R + 1) := Nat.div_le_div_right (le_of_lt htT)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro u hu v hv hdiv
      rcases le_total u v with huv | hvu
      · exact hle_eq u hu v hv huv hdiv
      · exact (hle_eq v hv u hu hvu hdiv.symm).symm
  simpa using hcard

private lemma cofactor_sieve_one {M T p R i : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i + 1 < M) :
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ s ∈ range R, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p) < p).card ≤
      (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R := by
  let Bad := (range T).filter fun t =>
    p ∣ M * (t + 1) - 1 - i ∧
    ∀ s ∈ range R, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p) < p
  let Box := (range (p ^ R)).filter fun c => ∀ s ∈ range R, 2 * ((c / p ^ s) % p) < p
  let Fib (c : ℕ) := (range T).filter fun t =>
    p ∣ M * (t + 1) - 1 - i ∧ ((M * (t + 1) - 1 - i) / p) % p ^ R = c
  have hsub : Bad ⊆ Box.biUnion Fib := by
    intro t ht
    obtain ⟨htT, hpdvd, hdig⟩ := Finset.mem_filter.mp ht
    let c := ((M * (t + 1) - 1 - i) / p) % p ^ R
    refine Finset.mem_biUnion.mpr ⟨c, ?_, Finset.mem_filter.mpr ⟨htT, hpdvd, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos R)), ?_⟩
    intro s hs
    have hslt : s < R := Finset.mem_range.mp hs
    rw [digit_mod_pow hp.pos hslt]
    exact hdig s hs
  calc Bad.card ≤ (Box.biUnion Fib).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Box, (Fib c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Box, (T / p ^ (R + 1) + 1) :=
        Finset.sum_le_sum fun c _ => fiber_card_le hp hpM hiM
    _ = Box.card * (T / p ^ (R + 1) + 1) := by simp
    _ ≤ ((p + 1) / 2) ^ R * (T / p ^ (R + 1) + 1) :=
        Nat.mul_le_mul_right _ (digit_box_card_le hp.pos R)
    _ = (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R := mul_comm _ _

private lemma budget_div_bound {D k B T : ℕ} (hB : 4 * D * (k + 1) ≤ B) :
    4 * (D * ((k + 1) * (T / B))) ≤ T := by
  calc 4 * (D * ((k + 1) * (T / B)))
      = (4 * D * (k + 1)) * (T / B) := by ring
    _ ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) hB
    _ ≤ T := Nat.mul_div_le T B

private lemma budget_sqrt_bound {D k M T : ℕ} (hT : 16 * D ^ 2 * (k + 1) ^ 2 * M ≤ T) :
    4 * (D * ((k + 1) * Nat.sqrt (M * T))) ≤ T := by
  have hsq : (4 * (D * ((k + 1) * Nat.sqrt (M * T)))) ^ 2 ≤ T ^ 2 := by
    have h1 : Nat.sqrt (M * T) ^ 2 ≤ M * T := by simpa [sq] using Nat.sqrt_le (M * T)
    have h2 : (4 * (D * ((k + 1) * Nat.sqrt (M * T)))) ^ 2 =
        16 * D ^ 2 * (k + 1) ^ 2 * Nat.sqrt (M * T) ^ 2 := by ring
    rw [h2]
    calc 16 * D ^ 2 * (k + 1) ^ 2 * Nat.sqrt (M * T) ^ 2
        ≤ 16 * D ^ 2 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ h1
      _ = (16 * D ^ 2 * (k + 1) ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right T hT
      _ = T ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨D, hD_pos, h2_core⟩ := h2 k
  obtain ⟨r₀, hr₀, B₀, hB₀, h1_bound⟩ := h1 k D hD_pos
  let B : ℕ := max B₀ (4 * D * (k + 1))
  have hkB : 2 * k + 2 ≤ B := le_trans hB₀ (le_max_left _ _)
  have hB₀_le : B₀ ≤ B := le_max_left _ _
  have h4D_le : 4 * D * (k + 1) ≤ B := le_max_right _ _
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  let T₀ : ℕ := 16 * D ^ 2 * (k + 1) ^ 2 * M + 4 * D * (k + 1) + 1
  obtain ⟨T, Y, hT_ge, hY_le, G, hGT, hG_card, hG_good⟩ :=
    h2_core r₀ B hr₀ hkB M hM hMsmooth T₀
  let R : ℕ → ℕ := fun p => Nat.log p T - 1
  let BadAll : Finset ℕ :=
    (range (k + 1)).biUnion fun i =>
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p =>
        (range T).filter fun t =>
          p ∣ M * (t + 1) - 1 - i ∧
          ∀ s ∈ range (R p), 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p) < p
  refine ⟨T, G \ BadAll, sdiff_subset.trans hGT, ?_, ?_⟩
  · -- Cardinality bound: budget + BadAll.card < G.card
    have hone : ∀ i ∈ range (k + 1), ∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        ((range T).filter fun t =>
          p ∣ M * (t + 1) - 1 - i ∧
          ∀ s ∈ range (R p), 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p) < p).card ≤
        (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) := by
      intro i hi p hp
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hpM : ¬ p ∣ M := fun hd => by
        have := hMsmooth p hpP hd
        omega
      have hiM : i + 1 < M := by have := Finset.mem_range.mp hi; omega
      have hpow : p ^ (r₀ + 1) ≤ T := (Nat.pow_le_pow_left hIoc.2 (r₀ + 1)).trans hY_le
      have hlog : r₀ + 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hpP.one_lt hpow
      have hR1 : R p + 1 = Nat.log p T := by dsimp only [R]; omega
      have h := cofactor_sieve_one (T := T) (R := R p) hpP hpM hiM
      rwa [hR1] at h
    have hBad_card :
        BadAll.card ≤ (k + 1) * ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
          (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) := by
      have hsub : (Finset.Ioc B Y).filter Nat.Prime ⊆ (Finset.Ioc B₀ Y).filter Nat.Prime := by
        intro p hp
        obtain ⟨hIoc, hpP⟩ := Finset.mem_filter.mp hp
        obtain ⟨hBp, hpY⟩ := Finset.mem_Ioc.mp hIoc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpY⟩, hpP⟩
      have h1' : BadAll.card ≤
          ∑ i ∈ range (k + 1), ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) :=
        Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun i hi => Finset.card_biUnion_le.trans (Finset.sum_le_sum (hone i hi)))
      have h2' : (∑ i ∈ range (k + 1), ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) =
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact h1'.trans (h2' ▸ Nat.mul_le_mul_left (k + 1) (Finset.sum_le_sum_of_subset hsub))
    have hterm1 : 4 * (D * ((k + 1) * (T / B))) ≤ T := budget_div_bound h4D_le
    have hterm2 : 4 * (D * ((k + 1) * Nat.sqrt (M * T))) ≤ T :=
      budget_sqrt_bound (by dsimp only [T₀] at hT_ge; omega)
    have hterm3 : 4 * (D * (k + 1)) ≤ T := by
      dsimp only [T₀] at hT_ge
      have hmul : 4 * (D * (k + 1)) = 4 * D * (k + 1) := by ring
      omega
    have hterm4 : 4 * (D * BadAll.card) ≤ T := by
      have h4D_bad : 4 * D * BadAll.card ≤
          4 * D * ((k + 1) * ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
            (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) :=
        Nat.mul_le_mul_left _ hBad_card
      have hbound := h1_bound T Y hY_le
      linarith
    have h4D : 4 * (D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + BadAll.card)) ≤ 4 * T := by
      linarith
    have hD_lt : D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + BadAll.card) < D * G.card := by
      omega
    have hlt : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + BadAll.card < G.card :=
      Nat.lt_of_mul_lt_mul_left hD_lt
    have hsd := Finset.le_card_sdiff BadAll G
    omega
  · -- Cofactor high-digit closure for all primes p > B
    intro t ht p hp hBp i hik hdvd
    obtain ⟨htG, htNotBad⟩ := Finset.mem_sdiff.mp ht
    by_cases hYp : Y < p
    · obtain ⟨hp2_2m, hlow⟩ := hG_good t htG p hp hBp hYp i hik hdvd
      by_cases hle_m : p ^ 2 ≤ M * (t + 1) - 1 - i
      · exact hlow hle_m
      · -- Upper band n - i < p ^ 2 ≤ 2 * (n - i): closes at s = 0
        refine ⟨0, ?_⟩
        set q := (M * (t + 1) - 1 - i) / p
        have hmul : p * q = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hdvd
        have hq_lt : q < p := by
          have hpq : p * q < p * p := by
            rw [hmul]
            simpa [sq] using (show M * (t + 1) - 1 - i < p ^ 2 by omega)
          exact Nat.lt_of_mul_lt_mul_left hpq
        have hp_le_2q : p ≤ 2 * q := by
          have hp2 : p * p ≤ p * (2 * q) := by
            have : p * p = p ^ 2 := by ring
            have : p * (2 * q) = 2 * (p * q) := by ring
            omega
          exact Nat.le_of_mul_le_mul_left hp2 hp.pos
        simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hq_lt]
        exact hp_le_2q
    · -- Medium/small prime B < p ≤ Y: closed via t ∉ BadAll
      by_contra hno
      push Not at hno
      apply htNotBad
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, by omega⟩, hp⟩,
          Finset.mem_filter.mpr ⟨hGT htG, hdvd, fun s _ => hno s⟩⟩⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
