import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3
import Mathlib

/-!
# Modularity via Prime-Level Normalized Hecke Eigenforms and Euler Product Recurrence

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2` (existence of a level `N > 0`
and weight-2 cusp form `f ∈ S₂(Γ₀(N))` whose `q`-expansion coefficients match
`E.LFunction n` for all `n ≥ 1`) to two canonical components:

- `H1` (Wiles-BCDT prime modularity for normalized Hecke eigenforms): every elliptic
  curve `E/ℚ` admits `N > 0` and `f ∈ S₂(Γ₀(N))` whose Fourier coefficients `c n` are
  normalized (`c 1 = 1`), multiplicative on coprime pairs, agree with `E.LFunction p`
  at every prime `p`, and satisfy the local weight-2 Hecke recurrence at every prime
  power `p^(k+2)` (with good/bad reduction intrinsically detected by whether
  `(E.LFunction (p^2) : ℂ) = (E.LFunction p : ℂ)^2`).
- `H2` (Euler product multiplicativity and local recurrence of `E.LFunction`): the
  Hasse-Weil coefficients `a n = (E.LFunction n : ℂ)` are normalized, multiplicative on
  coprime pairs, and satisfy the same local Euler recurrence at every prime power.

In `main`, we prove `c (p^k) = a (p^k)` by two-step induction on `k` for every prime `p`,
and deduce `c n = a n` for all `n ≥ 1` by strong induction factoring out the prime-power
component of `n.minFac`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1

private lemma eq_on_prime_pow {c a : ℕ → ℂ} {p : ℕ}
    (hc1 : c 1 = 1) (ha1 : a 1 = 1)
    (hcp : c p = a p)
    (hrec_good : a (p ^ 2) ≠ (a p) ^ 2 →
      (∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
      (∀ k, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℂ) * a (p ^ k)))
    (hrec_bad : a (p ^ 2) = (a p) ^ 2 →
      (∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1))) ∧
      (∀ k, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))) :
    ∀ k : ℕ, c (p ^ k) = a (p ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hc1, ha1]
    | 1 => simpa using hcp
    | k + 2 =>
      have hk1 : c (p ^ (k + 1)) = a (p ^ (k + 1)) := ih (k + 1) (by omega)
      have hk0 : c (p ^ k) = a (p ^ k) := ih k (by omega)
      by_cases hbad : a (p ^ 2) = (a p) ^ 2
      · obtain ⟨hc_rec, ha_rec⟩ := hrec_bad hbad
        rw [hc_rec k, ha_rec k, hcp, hk1]
      · obtain ⟨hc_rec, ha_rec⟩ := hrec_good hbad
        rw [hc_rec k, ha_rec k, hcp, hk1, hk0]

private lemma eq_of_mult_of_prime_pow {c a : ℕ → ℂ}
    (hc1 : c 1 = 1) (ha1 : a 1 = 1)
    (hcmul : ∀ m n : ℕ, Nat.Coprime m n → c (m * n) = c m * c n)
    (hamul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (hpp : ∀ p k : ℕ, Nat.Prime p → c (p ^ k) = a (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · rw [hn1, hc1, ha1]
    · have hgt : 1 < n := by omega
      have hne : n ≠ 0 := by omega
      let p : ℕ := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let k : ℕ := n.factorization p
      have hkpos : 0 < k := hp.factorization_pos_of_dvd hne hpdvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m : ℕ := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hkpos)
      have hm_pos : 1 ≤ m :=
        Nat.pos_of_ne_zero fun hm0 ↦ by
          rw [hm0, mul_zero] at hmul
          exact hne hmul.symm
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hmul
      have hcop : Nat.Coprime (p ^ k) m := by
        refine Nat.Coprime.pow_left k ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpk1_dvd : p ^ (k + 1) ∣ n := by
          obtain ⟨q, hq⟩ := hpm
          refine ⟨q, ?_⟩
          calc n = p ^ k * m := hmul.symm
            _ = p ^ k * (p * q) := by rw [hq]
            _ = p ^ (k + 1) * q := by rw [pow_succ]; ring
        have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hne).mp hpk1_dvd
        omega
      rw [← hmul, hcmul (p ^ k) m hcop, hamul (p ^ k) m hcop, hpp p k hp, ih m hm_lt hm_pos]

/-- Prime-level modularity for normalized Hecke eigenforms: every elliptic curve `E/ℚ`
admits a level `N > 0` and weight-2 cusp form `f ∈ S₂(Γ₀(N))` whose `q`-expansion
coefficients are normalized, multiplicative on coprime pairs, match `E.LFunction p` at
every prime `p`, and satisfy the local weight-2 Hecke recurrence at every prime power. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, Nat.Coprime m n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, Nat.Prime p → c p = (E.LFunction p : ℂ)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) ≠ (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) = (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)))

/-- Euler product structure of `E.LFunction`: the Hasse-Weil coefficients are normalized,
multiplicative on coprime pairs, and satisfy the local good/bad reduction recurrence at
every prime power. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) ≠ (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℂ) * a (p ^ k)) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) = (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H2 := by
  intro h1 h2 E _
  obtain ⟨N, hN, f, hc1, hcmul, hcp, hc_good, hc_bad⟩ := h1 E
  obtain ⟨ha1, hamul, ha_good, ha_bad⟩ := h2 E
  refine ⟨N, hN, f, ?_⟩
  let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hpp : ∀ p k : ℕ, Nat.Prime p → c (p ^ k) = a (p ^ k) := by
    intro p k hp
    exact eq_on_prime_pow hc1 ha1 (hcp p hp)
      (fun hgood ↦ ⟨hc_good p hp hgood, ha_good p hp hgood⟩)
      (fun hbad ↦ ⟨hc_bad p hp hbad, ha_bad p hp hbad⟩) k
  exact eq_of_mult_of_prime_pow hc1 ha1 hcmul hamul hpp

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1
