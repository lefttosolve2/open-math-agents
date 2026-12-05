import OMAStatements.S_mo_151489
import Mathlib

open scoped PowerSeries

/-!
# Proof of OMA.S_mo_151489.main

Suppose `(Q : ℂ⟦X⟧) * F = (P : ℂ⟦X⟧)` with `Q.coeff 0 ≠ 0`, where `F` is the ordinary
generating series of the prime indicator function `χ n = if n.Prime then 1 else 0`.
For every `n > max P.natDegree Q.natDegree`, extracting the `n`-th coefficient gives a
constant-coefficient linear recurrence with leading coefficient `Q.coeff 0 ≠ 0`. Since `χ`
takes values in `{0, 1}`, the pigeonhole principle on `Fin Q.natDegree → Bool` forces `χ`
to be eventually periodic with some period `T ≥ 1`. Choosing a prime `p` beyond the
preperiod yields that `p + p * T = p * (1 + T)` is prime, a contradiction.
-/

namespace OMA.P_mo_151489

private noncomputable def chi (n : ℕ) : ℂ :=
  if n.Prime then 1 else 0

private lemma chi_inj {m n : ℕ} (h : chi m = chi n) : m.Prime ↔ n.Prime := by
  by_cases hm : m.Prime <;> by_cases hn : n.Prime <;> simp [chi, hm, hn] at h ⊢

end OMA.P_mo_151489

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F
  rintro ⟨P, Q, hQ0, hPQ⟩
  let d : ℕ := Q.natDegree
  let M : ℕ := max P.natDegree d + 1
  have hrec : ∀ n : ℕ, M ≤ n →
      Q.coeff 0 * OMA.P_mo_151489.chi n +
        ∑ i ∈ Finset.Ico 1 (d + 1), Q.coeff i * OMA.P_mo_151489.chi (n - i) = 0 := by
    intro n hn
    have hcoeff : PowerSeries.coeff n ((Q : ℂ⟦X⟧) * F) = PowerSeries.coeff n (P : ℂ⟦X⟧) :=
      congrArg (PowerSeries.coeff n) hPQ
    have hP0 : PowerSeries.coeff n (P : ℂ⟦X⟧) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, PowerSeries.coeff_mul] at hcoeff
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff j F)] at hcoeff
    have hanti : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff (n - i) F =
        ∑ i ∈ Finset.range (n + 1), Q.coeff i * OMA.P_mo_151489.chi (n - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hF : PowerSeries.coeff (n - i) F = OMA.P_mo_151489.chi (n - i) := by
        dsimp [F, OMA.P_mo_151489.chi]
        rw [PowerSeries.coeff_mk]
      rw [Polynomial.coeff_coe, hF]
    rw [hanti] at hcoeff
    have hsub : ∑ i ∈ Finset.range (n + 1), Q.coeff i * OMA.P_mo_151489.chi (n - i) =
        ∑ i ∈ Finset.range (d + 1), Q.coeff i * OMA.P_mo_151489.chi (n - i) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + 1)) ?_).symm
      intro i _ hid
      have hgt : d < i := by
        simp only [Finset.mem_range, not_lt] at hid
        exact hid
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hsub] at hcoeff
    have hrange : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)] at hcoeff
    simpa [Nat.sub_zero] using hcoeff
  let tuple : ℕ → Fin d → Bool := fun k j => decide (k + j.1).Prime
  let g : Fin (2 ^ d + 1) → Fin d → Bool := fun t => tuple (M + t.1)
  have hcard : Fintype.card (Fin d → Bool) < Fintype.card (Fin (2 ^ d + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hneval : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hne
  obtain ⟨u, v, hMu, huv, htuple⟩ :
      ∃ u v : ℕ, M ≤ u ∧ u < v ∧ tuple u = tuple v := by
    rcases Nat.lt_or_gt_of_ne hneval with hlt | hlt
    · exact ⟨M + t₁.1, M + t₂.1, Nat.le_add_right M t₁.1, by omega, heq⟩
    · exact ⟨M + t₂.1, M + t₁.1, Nat.le_add_right M t₂.1, by omega, heq.symm⟩
  let T : ℕ := v - u
  have hTpos : 0 < T := by omega
  have huT : u + T = v := by omega
  have hper_r : ∀ r : ℕ, (u + r).Prime ↔ (u + r + T).Prime := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r < d
      · have hbit := congrFun htuple ⟨r, hr⟩
        dsimp [tuple] at hbit
        have hsum : v + r = u + r + T := by omega
        rw [hsum] at hbit
        exact decide_eq_decide.mp hbit
      · have h1 := hrec (u + r) (by omega)
        have h2 := hrec (u + r + T) (by omega)
        have hsum : ∑ i ∈ Finset.Ico 1 (d + 1), Q.coeff i * OMA.P_mo_151489.chi (u + r - i) =
            ∑ i ∈ Finset.Ico 1 (d + 1), Q.coeff i * OMA.P_mo_151489.chi (u + r + T - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_Ico] at hi
          have hri : r - i < r := by omega
          have hiff := ih (r - i) hri
          have ha : u + r - i = u + (r - i) := by omega
          have hb : u + r + T - i = u + (r - i) + T := by omega
          rw [ha, hb]
          by_cases hp : (u + (r - i)).Prime
          · have hp' : (u + (r - i) + T).Prime := hiff.mp hp
            simp [OMA.P_mo_151489.chi, hp, hp']
          · have hp' : ¬ (u + (r - i) + T).Prime := fun h => hp (hiff.mpr h)
            simp [OMA.P_mo_151489.chi, hp, hp']
        have hmul : Q.coeff 0 * OMA.P_mo_151489.chi (u + r) =
            Q.coeff 0 * OMA.P_mo_151489.chi (u + r + T) := by
          linear_combination h1 - h2 - hsum
        exact OMA.P_mo_151489.chi_inj (mul_left_cancel₀ hQ0 hmul)
  have hper : ∀ m : ℕ, u ≤ m → (m.Prime ↔ (m + T).Prime) := by
    intro m hm
    have heq' := hper_r (m - u)
    have h1 : u + (m - u) = m := by omega
    rw [h1] at heq'
    exact heq'
  obtain ⟨p, hpu, hp⟩ := Nat.exists_infinite_primes u
  have hstep : ∀ j : ℕ, (p + j * T).Prime := by
    intro j
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      have hge : u ≤ p + j * T := by omega
      have hmul : p + (j + 1) * T = p + j * T + T := by ring
      rw [hmul]
      exact (hper (p + j * T) hge).mp ih
  have hpprod : (p * (1 + T)).Prime := by
    have hring : p * (1 + T) = p + p * T := by ring
    rw [hring]
    exact hstep p
  exact Nat.not_prime_mul hp.ne_one (by omega : 1 + T ≠ 1) hpprod
