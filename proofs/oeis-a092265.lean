import OMAStatements.S_oeis_a092265
import Mathlib

/-!
# Proof of OEIS A092265 (Beck / Chern partition identity)

We prove that for every natural number `n`, the sum of the smallest parts over all nonempty
distinct partitions of `n` equals `a034296 n + a237665 n`, where `a034296 n` counts gap-free
partitions of `n` and `a237665 n` counts gap-free partitions with at least two distinct part sizes.

The proof works in two stages:
1. An exact formal power series identity in `PowerSeries ℤ`: for every `1 ≤ k ≤ R`,
   `∑ M ∈ Icc k R, geom M * subSum M k = geom k * subSum R k`,
   proved by multiplying by `(1 - X^k) * ∏_{i=1}^k (1 - X^i)`, applying the `q`-binomial
   identity `qPoch k * subSum M k = X^(k*(k-1)/2) * qFall M k`, telescoping, and cancelling
   the unit factor.
2. Comparing the `N`-th coefficient on both sides and summing over `1 ≤ k ≤ N` yields
   `a N = a034296 N + a237665 N` via direct bijections (shifting distinct partitions on the
   left, and Ferrers conjugation of gap-free partitions on the right).
-/

namespace OMA.S_oeis_a092265_Proof

open Finset OMA.S_oeis_a092265

/-! ### Part 1: Exact `PowerSeries ℤ` identity -/

noncomputable def qX : PowerSeries ℤ := PowerSeries.X

noncomputable def qPoch (k : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.Icc 1 k, (1 - qX ^ i)

noncomputable def qFall (M k : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range k, (1 - qX ^ (M - j))

noncomputable def subSum (M k : ℕ) : PowerSeries ℤ :=
  ∑ t ∈ (Finset.range M).powersetCard k, qX ^ (t.sum id)

noncomputable def geom (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if m ∣ n ∧ 0 < n then 1 else 0)

lemma qPoch_zero : qPoch 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ (k : ℕ) : qPoch (k + 1) = qPoch k * (1 - qX ^ (k + 1)) := by
  unfold qPoch
  have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h, prod_insert (by simp), mul_comm]

lemma subSum_zero_right (M : ℕ) : subSum M 0 = 1 := by
  simp [subSum]

lemma subSum_self (M : ℕ) : subSum M M = qX ^ (M * (M - 1) / 2) := by
  unfold subSum
  have h : (Finset.range M).powersetCard M = {Finset.range M} := by
    simpa [Finset.card_range] using Finset.powersetCard_self (Finset.range M)
  rw [h, sum_singleton]
  congr 1
  exact Finset.sum_range_id M

lemma qFall_self (M : ℕ) : qFall M M = qPoch M := by
  unfold qFall qPoch
  refine Finset.prod_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [mem_range] at hj₁ hj₂
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨M - i, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

lemma qFall_succ_succ (M k : ℕ) : qFall (M + 1) (k + 1) = (1 - qX ^ (M + 1)) * qFall M k := by
  unfold qFall
  rw [Finset.prod_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right, mul_comm]

lemma qFall_succ_right (M k : ℕ) : qFall M (k + 1) = qFall M k * (1 - qX ^ (M - k)) := by
  unfold qFall
  rw [Finset.prod_range_succ]

lemma qFall_pred_eq_zero {k : ℕ} (hk : 1 ≤ k) : qFall (k - 1) k = 0 := by
  unfold qFall
  refine Finset.prod_eq_zero (i := k - 1) (mem_range.mpr (by omega)) ?_
  simp

lemma subSum_succ (M k : ℕ) : subSum (M + 1) (k + 1) = subSum M (k + 1) + qX ^ M * subSum M k := by
  unfold subSum
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self]
  rw [Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hM : M ∉ t := by
        intro hMt
        exact Finset.notMem_range_self ((Finset.mem_powersetCard.mp ht).1 hMt)
      rw [Finset.sum_insert hM, id_eq, pow_add]
    · intro t₁ ht₁ t₂ ht₂ heq
      have h₁ : M ∉ t₁ := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp ht₁).1 h)
      have h₂ : M ∉ t₂ := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp ht₂).1 h)
      have := congrArg (fun s => s.erase M) heq
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using this
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact Finset.notMem_range_self ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self M t))

lemma tri_add_eq (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h1 : (n + 1) * n = 2 * ((n + 1) * n / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd).symm
    have h2 : (n + 2) * (n + 1) = 2 * ((n + 2) * (n + 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd).symm
    have h3 : (n + 1 + 1) * (n + 1) = (n + 2) * (n + 1) := rfl
    have h4 : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    omega

lemma qPoch_mul_subSum : ∀ M k : ℕ, k ≤ M →
    qPoch k * subSum M k = qX ^ (k * (k - 1) / 2) * qFall M k := by
  intro M
  induction M with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [qPoch, subSum, qFall]
  | succ M ih =>
    intro k hk
    cases k with
    | zero =>
      simp [qPoch, subSum, qFall]
    | succ k =>
      by_cases hkm : k + 1 ≤ M
      · rw [subSum_succ, mul_add, ih (k + 1) hkm]
        have hkm' : k ≤ M := by omega
        have hstep : qPoch (k + 1) * (qX ^ M * subSum M k) =
            (1 - qX ^ (k + 1)) * qX ^ M * (qPoch k * subSum M k) := by
          rw [qPoch_succ]; ring
        rw [hstep, ih k hkm', qFall_succ_right, qFall_succ_succ]
        have hexp : M + k * (k - 1) / 2 = (k + 1) * k / 2 + (M - k) := by
          have := tri_add_eq k
          omega
        have hpow : qX ^ M * qX ^ (k * (k - 1) / 2) =
            qX ^ ((k + 1) * k / 2) * qX ^ (M - k) := by
          rw [← pow_add, ← pow_add, hexp]
        have hpow2 : qX ^ (k + 1) * qX ^ (M - k) = qX ^ (M + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          qX ^ ((k + 1) * k / 2) * (qFall M k * (1 - qX ^ (M - k))) +
              (1 - qX ^ (k + 1)) * qX ^ M * (qX ^ (k * (k - 1) / 2) * qFall M k)
            = qX ^ ((k + 1) * k / 2) * (qFall M k * (1 - qX ^ (M - k))) +
              (1 - qX ^ (k + 1)) * (qX ^ M * qX ^ (k * (k - 1) / 2)) * qFall M k := by ring
          _ = qX ^ ((k + 1) * k / 2) * (qFall M k * (1 - qX ^ (M - k))) +
              (1 - qX ^ (k + 1)) * (qX ^ ((k + 1) * k / 2) * qX ^ (M - k)) * qFall M k := by
                rw [hpow]
          _ = qX ^ ((k + 1) * k / 2) * qFall M k *
              (1 - qX ^ (k + 1) * qX ^ (M - k)) := by ring
          _ = qX ^ ((k + 1) * k / 2) * ((1 - qX ^ (M + 1)) * qFall M k) := by
                rw [hpow2]; ring
      · have heq : k + 1 = M + 1 := by omega
        rw [heq, subSum_self, qFall_self, mul_comm]

lemma one_sub_X_pow_mul_geom {m : ℕ} (hm : 1 ≤ m) :
    (1 - qX ^ m) * geom m = qX ^ m := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  simp only [qX, geom, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    by_cases heq : n = m
    · rw [heq, if_pos rfl]
      have h1 : m ∣ m ∧ 0 < m := ⟨dvd_refl m, by omega⟩
      have h2 : ¬ (m ∣ (m - m) ∧ 0 < m - m) := by omega
      rw [if_pos h1, if_neg h2, sub_zero]
    · rw [if_neg heq]
      have hdvd : (m ∣ n) ↔ (m ∣ (n - m)) := by
        constructor
        · rintro ⟨c, hc⟩
          exact ⟨c - 1, by rw [Nat.mul_sub_left_distrib, mul_one, ← hc]⟩
        · rintro ⟨c, hc⟩
          exact ⟨c + 1, by rw [Nat.mul_add, mul_one, ← hc]; omega⟩
      have hpos1 : 0 < n := by omega
      have hpos2 : 0 < n - m := by omega
      by_cases hdiv : m ∣ n
      · rw [if_pos ⟨hdiv, hpos1⟩, if_pos ⟨hdvd.mp hdiv, hpos2⟩, sub_self]
      · have hndiv : ¬ m ∣ (n - m) := fun h => hdiv (hdvd.mpr h)
        rw [if_neg (fun h => hdiv h.1), if_neg (fun h => hndiv h.1), sub_self]
  · rw [if_neg hmn]
    have hneq : n ≠ m := by omega
    have hndvd : ¬(m ∣ n ∧ 0 < n) := by
      rintro ⟨h1, h2⟩
      exact hmn (Nat.le_of_dvd h2 h1)
    rw [if_neg hndvd, if_neg hneq, sub_zero]

lemma constantCoeff_one_sub_qX_pow {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.constantCoeff (1 - qX ^ m) = 1 := by
  have hm0 : m ≠ 0 := by omega
  simp [qX, PowerSeries.constantCoeff_X, zero_pow hm0]

lemma isUnit_qPoch (k : ℕ) : IsUnit (qPoch k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (qPoch k) = 1 := by
    unfold qPoch
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi =>
      constantCoeff_one_sub_qX_pow (Finset.mem_Icc.mp hi).1
  rw [h]
  exact isUnit_one

lemma telescoping_step {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    (1 - qX ^ k) * qPoch k * (geom M * subSum M k) =
      qX ^ (k * (k + 1) / 2) * (qFall M k - qFall (M - 1) k) := by
  have hM : 1 ≤ M := by omega
  have hM1 : M = (M - 1) + 1 := by omega
  have hk1 : k = (k - 1) + 1 := by omega
  have hqM : qFall M k = (1 - qX ^ M) * qFall (M - 1) (k - 1) := by
    have h := qFall_succ_succ (M - 1) (k - 1)
    rwa [← hM1, ← hk1] at h
  have hqM1 : qFall (M - 1) k = qFall (M - 1) (k - 1) * (1 - qX ^ (M - k)) := by
    have h := qFall_succ_right (M - 1) (k - 1)
    rw [← hk1] at h
    have hsub : M - 1 - (k - 1) = M - k := by omega
    rwa [hsub] at h
  have htri : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
    have := tri_add_eq k
    rw [mul_comm (k + 1) k] at this
    exact this.symm
  have hpowMk : qX ^ k * qX ^ (M - k) = qX ^ M := by
    rw [← pow_add]; congr 1; omega
  calc
    (1 - qX ^ k) * qPoch k * (geom M * subSum M k)
      = (1 - qX ^ k) * geom M * (qPoch k * subSum M k) := by ring
    _ = (1 - qX ^ k) * geom M * (qX ^ (k * (k - 1) / 2) * qFall M k) := by
          rw [qPoch_mul_subSum M k hkM]
    _ = (1 - qX ^ k) * qX ^ (k * (k - 1) / 2) *
        ((1 - qX ^ M) * geom M) * qFall (M - 1) (k - 1) := by
          rw [hqM]; ring
    _ = (1 - qX ^ k) * qX ^ (k * (k - 1) / 2) * qX ^ M * qFall (M - 1) (k - 1) := by
          rw [one_sub_X_pow_mul_geom hM]
    _ = qX ^ (k * (k - 1) / 2) * (qX ^ k * (qX ^ (M - k) - qX ^ M)) *
        qFall (M - 1) (k - 1) := by
          have : qX ^ k * (qX ^ (M - k) - qX ^ M) = (1 - qX ^ k) * qX ^ M := by
            rw [mul_sub, hpowMk]; ring
          rw [this]; ring
    _ = qX ^ (k * (k + 1) / 2) * (qFall M k - qFall (M - 1) k) := by
          rw [htri, pow_add, hqM, hqM1]; ring

lemma sum_sub_pred_Icc {α : Type*} [AddCommGroup α] (f : ℕ → α) {k R : ℕ}
    (hkR : k ≤ R) :
    ∑ M ∈ Finset.Icc k R, (f M - f (M - 1)) = f R - f (k - 1) := by
  induction R, hkR using Nat.le_induction with
  | base =>
    simp
  | succ R hR ih =>
    have hIcc : Finset.Icc k (R + 1) = insert (R + 1) (Finset.Icc k R) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    abel

lemma sum_geom_mul_subSum {k R : ℕ} (hk : 1 ≤ k) (hkR : k ≤ R) :
    ∑ M ∈ Finset.Icc k R, geom M * subSum M k = geom k * subSum R k := by
  have hu : IsUnit ((1 - qX ^ k) * qPoch k) := by
    refine IsUnit.mul ?_ (isUnit_qPoch k)
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_sub_qX_pow hk]
    exact isUnit_one
  apply hu.mul_left_cancel
  rw [Finset.mul_sum]
  have hlhs : ∑ M ∈ Finset.Icc k R, (1 - qX ^ k) * qPoch k * (geom M * subSum M k) =
      qX ^ (k * (k + 1) / 2) * qFall R k := by
    calc
      ∑ M ∈ Finset.Icc k R, (1 - qX ^ k) * qPoch k * (geom M * subSum M k)
        = ∑ M ∈ Finset.Icc k R,
            qX ^ (k * (k + 1) / 2) * (qFall M k - qFall (M - 1) k) := by
              refine Finset.sum_congr rfl fun M hM =>
                telescoping_step hk (Finset.mem_Icc.mp hM).1
      _ = qX ^ (k * (k + 1) / 2) *
            ∑ M ∈ Finset.Icc k R, (qFall M k - qFall (M - 1) k) := by
              rw [← Finset.mul_sum]
      _ = qX ^ (k * (k + 1) / 2) * (qFall R k - qFall (k - 1) k) := by
              rw [sum_sub_pred_Icc (fun M => qFall M k) hkR]
      _ = qX ^ (k * (k + 1) / 2) * qFall R k := by
              rw [qFall_pred_eq_zero hk, sub_zero]
  have htri : k * (k + 1) / 2 = k + k * (k - 1) / 2 := by
    have := tri_add_eq k
    rw [mul_comm (k + 1) k] at this
    omega
  have hrhs : (1 - qX ^ k) * qPoch k * (geom k * subSum R k) =
      qX ^ (k * (k + 1) / 2) * qFall R k := by
    calc
      (1 - qX ^ k) * qPoch k * (geom k * subSum R k)
        = ((1 - qX ^ k) * geom k) * (qPoch k * subSum R k) := by ring
      _ = qX ^ k * (qX ^ (k * (k - 1) / 2) * qFall R k) := by
            rw [one_sub_X_pow_mul_geom hk, qPoch_mul_subSum R k hkR]
      _ = qX ^ (k * (k + 1) / 2) * qFall R k := by
            rw [htri, pow_add]; ring
  rw [hlhs, hrhs]

/-! ### Part 2: Extracting `coeff N` from the `PowerSeries` identity -/

lemma coeff_geom_mul_subSum_gen (N m R k : ℕ) :
    PowerSeries.coeff N (geom m * subSum R k) =
      (((Finset.range R).powersetCard k).filter
        (fun t => t.sum id < N ∧ m ∣ (N - t.sum id))).card := by
  unfold subSum
  rw [Finset.mul_sum, map_sum]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  simp only [qX, geom, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, id_eq]
  by_cases hle : ∑ x ∈ t, x ≤ N
  · rw [if_pos hle]
    by_cases hlt : ∑ x ∈ t, x < N
    · have hpos : 0 < N - ∑ x ∈ t, x := by omega
      by_cases hdvd : m ∣ (N - ∑ x ∈ t, x)
      · rw [if_pos ⟨hdvd, hpos⟩, if_pos ⟨hlt, hdvd⟩]; norm_cast
      · rw [if_neg (fun h => hdvd h.1), if_neg (fun h => hdvd h.2)]; norm_cast
    · have heq : ¬ (0 < N - ∑ x ∈ t, x) := by omega
      rw [if_neg (fun h => heq h.2), if_neg (fun h => hlt h.1)]; norm_cast
  · have hlt : ¬ (∑ x ∈ t, x < N) := by omega
    rw [if_neg hle, if_neg (fun h => hlt h.1)]; norm_cast

lemma coeff_geom_mul_subSum (N M k : ℕ) :
    PowerSeries.coeff N (geom M * subSum M k) =
      (((Finset.range M).powersetCard k).filter
        (fun t => t.sum id < N ∧ M ∣ (N - t.sum id))).card :=
  coeff_geom_mul_subSum_gen N M M k

def lhsSet (N k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (N + 1)).powersetCard k).filter
    (fun t => t.sum id < N ∧ k ∣ (N - t.sum id))

def rhsSet (N M k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range M).powersetCard k).filter
    (fun t => t.sum id < N ∧ M ∣ (N - t.sum id))

lemma lhsSet_card_eq_sum_rhsSet_card {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (lhsSet N k).card = ∑ M ∈ Finset.Icc k N, (rhsSet N M k).card := by
  have hps := congrArg (PowerSeries.coeff N) (sum_geom_mul_subSum hk (show k ≤ N + 1 by omega))
  rw [map_sum, coeff_geom_mul_subSum_gen] at hps
  have hsplit : Finset.Icc k (N + 1) = insert (N + 1) (Finset.Icc k N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)] at hps
  have htop : PowerSeries.coeff N (geom (N + 1) * subSum (N + 1) k) = 0 := by
    rw [coeff_geom_mul_subSum]
    have hempty : ((Finset.range (N + 1)).powersetCard k).filter
        (fun t => t.sum id < N ∧ (N + 1) ∣ (N - t.sum id)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ ⟨hlt, hdvd⟩
      have hpos : 0 < N - t.sum id := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    rw [hempty]
    simp
  rw [htop, zero_add] at hps
  have hrhs : ∑ M ∈ Finset.Icc k N, PowerSeries.coeff N (geom M * subSum M k) =
      ((∑ M ∈ Finset.Icc k N, (rhsSet N M k).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun M _ => coeff_geom_mul_subSum N M k
  rw [hrhs] at hps
  exact Int.ofNat.inj hps.symm

/-! ### Part 3: Combinatorial bijection for the LHS `a N` -/

lemma a_eq_sum_min_subsets (N : ℕ) :
    a N = ∑ s ∈ ((Finset.Icc 1 N).powerset).filter (fun s => s.Nonempty ∧ s.sum id = N),
      if h : s.Nonempty then s.min' h else 0 := by
  unfold a smallestPart
  refine Finset.sum_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hp ⊢
    rcases hp with ⟨hnodup, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [mem_Icc]
      exact ⟨Nat.pos_of_ne_zero (p.parts_pos hx).ne',
        (Multiset.le_sum_of_mem hx).trans_eq p.parts_sum⟩
    · rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    · have : p.parts.toFinset.val = p.parts := Multiset.dedup_eq_self.mpr hnodup
      rw [Finset.sum, this]
      simpa using p.parts_sum
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    ext1
    have h1 : p₁.parts.toFinset.val = p₁.parts := Multiset.dedup_eq_self.mpr hp₁.1
    have h2 : p₂.parts.toFinset.val = p₂.parts := Multiset.dedup_eq_self.mpr hp₂.1
    rw [← h1, ← h2, heq]
  · intro s hs
    simp only [mem_filter, mem_powerset] at hs
    rcases hs with ⟨hsub, hne, hsum⟩
    let p : Nat.Partition N := {
      parts := s.val
      parts_pos := fun {x} hx => by
        have := (mem_Icc.mp (hsub (Finset.mem_def.mpr hx))).1
        omega
      parts_sum := by
        have h : s.val.sum = s.sum id := by
          unfold Finset.sum
          rw [Multiset.map_id]
        exact h.trans hsum
    }
    refine ⟨p, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨s.nodup, ?_⟩
      intro h0
      change s.val = 0 at h0
      rcases hne with ⟨x, hx⟩
      have : x ∈ s.val := hx
      rw [h0] at this
      exact Multiset.notMem_zero x this
    · ext x
      simp [p]
  · intro p _
    rfl

lemma sum_min_subsets_card_eq_lhsSet (N k : ℕ) (hk : 1 ≤ k) (_hkN : k ≤ N) :
    ∑ s ∈ ((Finset.Icc 1 N).powersetCard k).filter (fun s => s.sum id = N),
      (if h : s.Nonempty then s.min' h else 0) = (lhsSet N k).card := by
  have hcard : ∀ s ∈ ((Finset.Icc 1 N).powersetCard k).filter (fun s => s.sum id = N),
      (if h : s.Nonempty then s.min' h else 0) =
      (Finset.Icc 1 (if h : s.Nonempty then s.min' h else 0)).card := by
    intro s _
    simp
  rw [Finset.sum_congr rfl hcard, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun sm _ => sm.1.image (· - sm.2)) ?_ ?_ ?_
  · rintro ⟨s, m⟩ hsm
    simp only [mem_sigma, mem_filter, mem_powersetCard, mem_Icc] at hsm
    rcases hsm with ⟨⟨⟨hsub, hscard⟩, hsum⟩, hm1, hmle⟩
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hsne] at hmle
    have hle_all : ∀ x ∈ s, m ≤ x := fun x hx => hmle.trans (Finset.min'_le s x hx)
    have hinj : Set.InjOn (· - m) (s : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := hle_all x hx
      have hy' := hle_all y hy
      omega
    have hsum_img : (s.image (· - m)).sum id + k * m = N := by
      rw [Finset.sum_image hinj]
      have h1 : ∑ x ∈ s, (x - m) + ∑ _x ∈ s, m = ∑ x ∈ s, x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hle_all x hx)
      rw [Finset.sum_const, hscard, smul_eq_mul] at h1
      simpa [id_eq] using h1.trans hsum
    simp only [lhsSet, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxN := (mem_Icc.mp (hsub hx)).2
      rw [mem_range]
      omega
    · rw [Finset.card_image_of_injOn hinj, hscard]
    · have hkm : 0 < k * m := Nat.mul_pos (by omega) (by omega)
      omega
    · exact ⟨m, by omega⟩
  · rintro ⟨s₁, m₁⟩ h₁ ⟨s₂, m₂⟩ h₂ heq
    simp only [mem_sigma, mem_filter, mem_powersetCard, mem_Icc] at h₁ h₂
    rcases h₁ with ⟨⟨⟨_, hc₁⟩, hs₁⟩, hm₁, hle₁⟩
    rcases h₂ with ⟨⟨⟨_, hc₂⟩, hs₂⟩, hm₂, hle₂⟩
    have hne₁ : s₁.Nonempty := Finset.card_pos.mp (by omega)
    have hne₂ : s₂.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hne₁] at hle₁
    rw [dif_pos hne₂] at hle₂
    have hall₁ : ∀ x ∈ s₁, m₁ ≤ x := fun x hx => hle₁.trans (Finset.min'_le s₁ x hx)
    have hall₂ : ∀ x ∈ s₂, m₂ ≤ x := fun x hx => hle₂.trans (Finset.min'_le s₂ x hx)
    have hinj₁ : Set.InjOn (· - m₁) (s₁ : Set ℕ) := fun x hx y hy h => by
      dsimp only at h; have := hall₁ x hx; have := hall₁ y hy; omega
    have hinj₂ : Set.InjOn (· - m₂) (s₂ : Set ℕ) := fun x hx y hy h => by
      dsimp only at h; have := hall₂ x hx; have := hall₂ y hy; omega
    have hsum₁ : (s₁.image (· - m₁)).sum id + k * m₁ = N := by
      rw [Finset.sum_image hinj₁]
      have h1 : ∑ x ∈ s₁, (x - m₁) + ∑ _x ∈ s₁, m₁ = ∑ x ∈ s₁, x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hall₁ x hx)
      rw [Finset.sum_const, hc₁, smul_eq_mul] at h1
      simpa [id_eq] using h1.trans hs₁
    have hsum₂ : (s₂.image (· - m₂)).sum id + k * m₂ = N := by
      rw [Finset.sum_image hinj₂]
      have h1 : ∑ x ∈ s₂, (x - m₂) + ∑ _x ∈ s₂, m₂ = ∑ x ∈ s₂, x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hall₂ x hx)
      rw [Finset.sum_const, hc₂, smul_eq_mul] at h1
      simpa [id_eq] using h1.trans hs₂
    have hm_eq : m₁ = m₂ := by
      rw [heq] at hsum₁
      have : k * m₁ = k * m₂ := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hm_eq
    have hs_eq : s₁ = s₂ := by
      ext x
      constructor
      · intro hx
        have hmem : x - m₁ ∈ s₂.image (· - m₁) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        have := hall₁ x hx; have := hall₂ y hy
        have : y = x := by omega
        rwa [← this]
      · intro hx
        have hmem : x - m₁ ∈ s₁.image (· - m₁) := by
          rw [heq]; exact Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        have := hall₁ y hy; have := hall₂ x hx
        have : y = x := by omega
        rwa [← this]
    exact Sigma.ext hs_eq (heq_of_eq rfl)
  · intro t ht
    simp only [lhsSet, mem_filter, mem_powersetCard] at ht
    rcases ht with ⟨⟨hsub, htcard⟩, hlt, hdvd⟩
    let m := (N - t.sum id) / k
    have hkm : k * m = N - t.sum id := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos (fun hp => h hp)
      rw [hm0, mul_zero] at hkm
      omega
    let s := t.image (· + m)
    have hinj : Function.Injective (· + m) := fun a b h => by dsimp only at h; omega
    have hscard : s.card = k := by
      rw [Finset.card_image_of_injective t hinj, htcard]
    have hssum : s.sum id = N := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have h1 : ∑ y ∈ t, (y + m) = t.sum id + k * m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, htcard, smul_eq_mul]
        rfl
      simpa [h1, hkm] using Nat.add_sub_of_le (le_of_lt hlt)
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hssub : s ⊆ Finset.Icc 1 N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [mem_Icc]
      refine ⟨by omega, ?_⟩
      have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      rw [hssum] at hle
      exact hle
    have hmin : m ≤ s.min' hsne := by
      rw [Finset.le_min'_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      omega
    refine ⟨⟨s, m⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_powersetCard, mem_Icc]
      exact ⟨⟨⟨hssub, hscard⟩, hssum⟩, hm1, by rwa [dif_pos hsne]⟩
    · ext y
      simp only [s, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨y + m, ⟨y, hy, rfl⟩, by omega⟩

lemma a_eq_sum_lhsSet (N : ℕ) :
    a N = ∑ k ∈ Finset.Icc 1 N, (lhsSet N k).card := by
  rw [a_eq_sum_min_subsets]
  have hpart : ((Finset.Icc 1 N).powerset).filter (fun s => s.Nonempty ∧ s.sum id = N) =
      (Finset.Icc 1 N).biUnion
        (fun k => ((Finset.Icc 1 N).powersetCard k).filter (fun s => s.sum id = N)) := by
    ext s
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hsub, hne, hsum⟩
      refine ⟨s.card, ⟨Finset.card_pos.mpr hne, ?_⟩, ⟨hsub, rfl⟩, hsum⟩
      have := Finset.card_le_card hsub
      simpa using this
    · rintro ⟨k, ⟨hk1, _⟩, ⟨hsub, hcard⟩, hsum⟩
      exact ⟨hsub, Finset.card_pos.mp (by omega), hsum⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k hk => ?_
    exact sum_min_subsets_card_eq_lhsSet N k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 := (mem_powersetCard.mp (mem_filter.mp hs₁).1).2
    have h2 := (mem_powersetCard.mp (mem_filter.mp hs₂).1).2
    exact hne (h1.symm.trans h2)

/-! ### Part 4: Combinatorial bijection for the RHS `a034296 N + a237665 N` -/

/-- The support of `g(j) = l + #{y ∈ s | j < y}` on `j ∈ range M` is `Icc l (l + s.card)`. -/
lemma image_conj_eq_Icc {M l : ℕ} {s : Finset ℕ} (hM : 1 ≤ M) (hs : s ⊆ Finset.Ioo 0 M) :
    (Finset.range M).image (fun j => l + (s.filter (fun y => j < y)).card) =
      Finset.Icc l (l + s.card) := by
  let g : ℕ → ℕ := fun j => l + (s.filter (fun y => j < y)).card
  have hg0 : g 0 = l + s.card := by
    dsimp [g]
    congr 1
    rw [Finset.filter_true_of_mem]
    intro y hy
    exact (mem_Ioo.mp (hs hy)).1
  have hgM : g (M - 1) = l := by
    dsimp [g]
    have hempty : s.filter (fun y => M - 1 < y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy
      have := (mem_Ioo.mp (hs hy)).2
      omega
    rw [hempty]
    simp
  have hg_step : ∀ j, g (j + 1) ≤ g j ∧ g j ≤ g (j + 1) + 1 := by
    intro j
    dsimp [g]
    have hsub : s.filter (fun y => j + 1 < y) ⊆ s.filter (fun y => j < y) := by
      intro y hy
      simp only [mem_filter] at hy ⊢
      exact ⟨hy.1, by omega⟩
    have hsub2 : s.filter (fun y => j < y) ⊆ insert (j + 1) (s.filter (fun y => j + 1 < y)) := by
      intro y hy
      simp only [mem_filter, mem_insert] at hy ⊢
      by_cases hyj : y = j + 1
      · left; exact hyj
      · right; exact ⟨hy.1, by omega⟩
    have h1 := Finset.card_le_card hsub
    have h2 := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
    omega
  ext x
  simp only [mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨j, _, rfl⟩
    have hle : (s.filter (fun y => j < y)).card ≤ s.card := Finset.card_filter_le _ _
    omega
  · rintro ⟨hxl, hxu⟩
    suffices ∀ m, m ≤ M - 1 → g m ≤ x → x ≤ g 0 → ∃ j ≤ m, g j = x by
      rcases this (M - 1) le_rfl (hgM ▸ hxl) (hg0 ▸ hxu) with ⟨j, hj, hgj⟩
      exact ⟨j, by omega, hgj⟩
    intro m
    induction m with
    | zero =>
      intro _ h1 h2
      exact ⟨0, le_rfl, by omega⟩
    | succ m ih =>
      intro hm h1 h2
      by_cases hgm : g m ≤ x
      · rcases ih (by omega) hgm h2 with ⟨j, hj, hgj⟩
        exact ⟨j, by omega, hgj⟩
      · have hstep := hg_step m
        exact ⟨m + 1, le_rfl, by omega⟩

/-- Sum of `g(j) = l + #{y ∈ s | j < y}` over `j ∈ range M` is `l * M + s.sum id`. -/
lemma sum_conj_eq {M l : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Ioo 0 M) :
    ∑ j ∈ Finset.range M, (l + (s.filter (fun y => j < y)).card) = l * M + s.sum id := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M l]
  congr 1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyM : y < M := (mem_Ioo.mp (hs hy)).2
  rw [← Finset.card_filter]
  have heq : (Finset.range M).filter (fun j => j < y) = Finset.range y := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [heq, Finset.card_range, id_eq]

/-- Tail-count characterization of `Multiset ℕ` equality. -/
lemma multiset_eq_of_filter_ge_card_eq {m₁ m₂ : Multiset ℕ}
    (h : ∀ k : ℕ, (m₁.filter (fun x => k ≤ x)).card = (m₂.filter (fun x => k ≤ x)).card) :
    m₁ = m₂ := by
  ext a
  have hpart : ∀ m : Multiset ℕ,
      (m.filter (fun x => a ≤ x)).card =
        m.count a + (m.filter (fun x => a + 1 ≤ x)).card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      by_cases hxa : x = a
      · subst hxa
        have h1 : x ≤ x := le_rfl
        have h2 : ¬ (x + 1 ≤ x) := by omega
        rw [Multiset.filter_cons_of_pos (p := fun y => x ≤ y) m h1,
          Multiset.filter_cons_of_neg (p := fun y => x + 1 ≤ y) m h2,
          Multiset.card_cons, Multiset.count_cons_self, ih]
        omega
      · by_cases hlt : a + 1 ≤ x
        · have hle : a ≤ x := by omega
          rw [Multiset.filter_cons_of_pos (p := fun y => a ≤ y) m hle,
            Multiset.filter_cons_of_pos (p := fun y => a + 1 ≤ y) m hlt,
            Multiset.card_cons, Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm hxa), ih]
          omega
        · have hle : ¬ (a ≤ x) := by omega
          rw [Multiset.filter_cons_of_neg (p := fun y => a ≤ y) m hle,
            Multiset.filter_cons_of_neg (p := fun y => a + 1 ≤ y) m hlt,
            Multiset.count_cons_of_ne (Ne.symm hxa), ih]
  have h1 := h a
  have h2 := h (a + 1)
  rw [hpart m₁, hpart m₂] at h1
  omega

/-- For `s ⊆ Ioo 0 M` and `1 ≤ i ≤ s.card`, the number of `j ∈ range M` with
`#{y ∈ s | j < y} ≥ i` is the `i`-th largest element of `s`, and as `i` ranges
over `Icc 1 s.card`, these values are precisely `s`. -/
lemma image_tail_card_conj {M : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Ioo 0 M) :
    (Finset.Icc 1 s.card).image
      (fun i => ((Finset.range M).filter
        (fun j => i ≤ (s.filter (fun y => j < y)).card)).card) = s := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rw [mem_image]
    let i := (s.filter (fun z => y ≤ z)).card
    have hi1 : 1 ≤ i := Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, le_rfl⟩⟩
    have his : i ≤ s.card := Finset.card_filter_le _ _
    refine ⟨i, mem_Icc.mpr ⟨hi1, his⟩, ?_⟩
    have hyM : y < M := (mem_Ioo.mp (hs hy)).2
    have hfilt : (Finset.range M).filter (fun j => i ≤ (s.filter (fun z => j < z)).card) =
        Finset.range y := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨_, hij⟩
        by_contra hge
        have hsub : s.filter (fun z => j < z) ⊂ s.filter (fun z => y ≤ z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [mem_filter] at hz ⊢
            exact ⟨hz.1, by omega⟩
          · have hmem : y ∈ s.filter (fun z => y ≤ z) := mem_filter.mpr ⟨hy, le_rfl⟩
            rw [← heq, mem_filter] at hmem
            omega
        have := Finset.card_lt_card hsub
        omega
      · intro hjy
        refine ⟨by omega, ?_⟩
        refine Finset.card_le_card fun z hz => ?_
        simp only [mem_filter] at hz ⊢
        exact ⟨hz.1, by omega⟩
    rw [hfilt, Finset.card_range]
  · calc
      ((Finset.Icc 1 s.card).image _).card ≤ (Finset.Icc 1 s.card).card := Finset.card_image_le
      _ = s.card := by simp

/-- Two strictly decreasing functions on `Icc 1 r` with the same image are equal on `Icc 1 r`. -/
lemma eq_of_strictAntiOn_image_eq {r : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r, i < j → f j < f i)
    (hg : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r, i < j → g j < g i)
    (him : (Finset.Icc 1 r).image f = (Finset.Icc 1 r).image g) :
    ∀ i ∈ Finset.Icc 1 r, f i = g i := by
  have hcard : ∀ (h : ℕ → ℕ),
      (∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r, i < j → h j < h i) →
      ∀ i ∈ Finset.Icc 1 r,
        (((Finset.Icc 1 r).image h).filter (fun y => h i < y)).card = i - 1 := by
    intro h hh i hi
    have heq : ((Finset.Icc 1 r).image h).filter (fun y => h i < y) =
        (Finset.Ico 1 i).image h := by
      ext y
      simp only [mem_filter, mem_image, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
        have hji : j < i := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hij
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hh i hi j (mem_Icc.mpr hj) hij)
        exact ⟨j, ⟨hj.1, hji⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hji⟩, rfl⟩
        have hj : j ∈ Finset.Icc 1 r := mem_Icc.mpr ⟨hj1, by have := (mem_Icc.mp hi).2; omega⟩
        exact ⟨⟨j, mem_Icc.mp hj, rfl⟩, hh j hj i hi hji⟩
    rw [heq, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha_ico := mem_Ico.mp ha
      have hb_ico := mem_Ico.mp hb
      have hi_icc := mem_Icc.mp hi
      have ha' : a ∈ Finset.Icc 1 r := mem_Icc.mpr ⟨ha_ico.1, by omega⟩
      have hb' : b ∈ Finset.Icc 1 r := mem_Icc.mpr ⟨hb_ico.1, by omega⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_gt (hh a ha' b hb' hlt))
      · rfl
      · exact absurd hab (ne_of_lt (hh b hb' a ha' hgt))
  intro i hi
  have hmem : f i ∈ (Finset.Icc 1 r).image g := by
    rw [← him]; exact Finset.mem_image_of_mem f hi
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hgj⟩
  have hc1 := hcard f hf i hi
  have hc2 := hcard g hg j hj
  rw [him, ← hgj] at hc1
  have hij : i = j := by
    have hi1 := (mem_Icc.mp hi).1
    have hj1 := (mem_Icc.mp hj).1
    omega
  rw [← hij] at hgj
  exact hgj.symm

/-- Properties of `GapFree` partitions: unique `l, r`, strict decrease of tail counts, and sum. -/
lemma gapFree_params {N : ℕ} {p : Nat.Partition N} (hp : GapFree p) :
    ∃ (hne : p.parts.toFinset.Nonempty),
      let l := p.parts.toFinset.min' hne
      let r := p.parts.toFinset.max' hne - l
      1 ≤ l ∧ p.parts.toFinset = Finset.Icc l (l + r) := by
  rcases hp with ⟨l₀, r₀, heq⟩
  have hne : p.parts.toFinset.Nonempty := by
    rw [heq]
    exact ⟨l₀, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right l₀ r₀⟩⟩
  refine ⟨hne, ?_⟩
  dsimp only
  have hmin : p.parts.toFinset.min' hne = l₀ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by rw [heq]; exact mem_Icc.mpr ⟨le_rfl, Nat.le_add_right l₀ r₀⟩)
    · rw [Finset.le_min'_iff]
      intro x hx
      rw [heq, mem_Icc] at hx
      exact hx.1
  have hmax : p.parts.toFinset.max' hne = l₀ + r₀ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      rw [heq, mem_Icc] at hx
      exact hx.2
    · exact Finset.le_max' _ _ (by rw [heq]; exact mem_Icc.mpr ⟨Nat.le_add_right l₀ r₀, le_rfl⟩)
  have hlpos : 1 ≤ l₀ := by
    have hmem : l₀ ∈ p.parts := by
      rw [← Multiset.mem_toFinset, heq]
      exact mem_Icc.mpr ⟨le_rfl, Nat.le_add_right l₀ r₀⟩
    exact Nat.pos_of_ne_zero (p.parts_pos hmem).ne'
  rw [hmin, hmax]
  refine ⟨hlpos, ?_⟩
  have : l₀ + (l₀ + r₀ - l₀) = l₀ + r₀ := by omega
  rw [this, heq]

def gapFreeFwd {N : ℕ} (p : Nat.Partition N) : Σ _M : ℕ, Finset ℕ :=
  if h : p.parts.toFinset.Nonempty then
    let l := p.parts.toFinset.min' h
    let r := p.parts.toFinset.max' h - l
    ⟨p.parts.card, (Finset.Icc 1 r).image (fun i => (p.parts.filter (fun x => l + i ≤ x)).card)⟩
  else
    ⟨0, ∅⟩

def gapFreeTarget (N : ℕ) : Finset (Σ _M : ℕ, Finset ℕ) :=
  (Finset.Icc 1 N).sigma fun M =>
    ((Finset.Ioo 0 M).powerset).filter (fun s => s.sum id < N ∧ M ∣ (N - s.sum id))

def consecTarget (N : ℕ) : Finset (Σ _M : ℕ, Finset ℕ) :=
  (Finset.Icc 1 N).sigma fun M =>
    ((Finset.Ioo 0 M).powerset).filter (fun s => s.Nonempty ∧ s.sum id < N ∧ M ∣ (N - s.sum id))

lemma gapFreeFwd_props {N : ℕ} {p : Nat.Partition N} (hp : GapFree p) :
    gapFreeFwd p ∈ gapFreeTarget N ∧
      (ConsecutiveDistinctParts p ↔ (gapFreeFwd p).2.Nonempty) := by
  rcases gapFree_params hp with ⟨hne, hl1, heq⟩
  set l := p.parts.toFinset.min' hne
  set r := p.parts.toFinset.max' hne - l
  set f : ℕ → ℕ := fun i => (p.parts.filter (fun x => l + i ≤ x)).card
  have hfwd : gapFreeFwd p = ⟨p.parts.card, (Finset.Icc 1 r).image f⟩ := by
    simp [gapFreeFwd, hne, l, r, f]
  have hM1 : 1 ≤ p.parts.card := by
    rcases hne with ⟨x, hx⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_toFinset.mp hx⟩
  have hMN : p.parts.card ≤ N := by
    have hcard_le : ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) → m.card ≤ m.sum := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        simp only [Multiset.card_cons, Multiset.sum_cons]
        have ha : 1 ≤ a := hm a (Multiset.mem_cons_self a m)
        have hm' := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
        omega
    exact (hcard_le p.parts (fun x hx => Nat.pos_of_ne_zero (p.parts_pos hx).ne')).trans_eq p.parts_sum
  have hf_anti : ∀ i j, i < j → j ≤ r + 1 → f j < f i := by
    intro i j hij hjr
    dsimp [f]
    have hsub : p.parts.filter (fun x => l + j ≤ x) ⊆ p.parts.filter (fun x => l + i ≤ x) := by
      intro x hx
      rw [Multiset.mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hcount_le : ∀ x, (p.parts.filter (fun y => l + j ≤ y)).count x ≤
        (p.parts.filter (fun y => l + i ≤ y)).count x := by
      intro x
      by_cases hxj : l + j ≤ x
      · have hxi : l + i ≤ x := by omega
        simp [hxj, hxi]
      · simp [Multiset.count_filter, hxj]
    have hle_m : p.parts.filter (fun y => l + j ≤ y) ≤ p.parts.filter (fun y => l + i ≤ y) :=
      Multiset.le_iff_count.mpr hcount_le
    have hlt_m : p.parts.filter (fun y => l + j ≤ y) < p.parts.filter (fun y => l + i ≤ y) := by
      refine lt_of_le_of_ne hle_m ?_
      intro heqm
      have hmem : l + i ∈ p.parts := by
        rw [← Multiset.mem_toFinset, heq, mem_Icc]
        omega
      have h1 : l + i ∈ p.parts.filter (fun y => l + i ≤ y) :=
        Multiset.mem_filter.mpr ⟨hmem, le_rfl⟩
      rw [← heqm, Multiset.mem_filter] at h1
      omega
    exact Multiset.card_lt_card hlt_m
  have hf0 : f 0 = p.parts.card := by
    dsimp [f]
    rw [Multiset.filter_eq_self.mpr]
    intro x hx
    rw [← Multiset.mem_toFinset, heq, mem_Icc] at hx
    omega
  have hfr1 : f (r + 1) = 0 := by
    dsimp [f]
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro x hx
    rw [← Multiset.mem_toFinset, heq, mem_Icc] at hx
    omega
  have hsub : (Finset.Icc 1 r).image f ⊆ Finset.Ioo 0 p.parts.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [mem_Icc] at hi
    rw [mem_Ioo]
    have h1 : f (r + 1) < f i := hf_anti i (r + 1) (by omega) le_rfl
    have h2 : f i < f 0 := hf_anti 0 i (by omega) (by omega)
    omega
  have hinj : Set.InjOn f (Finset.Icc 1 r : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_gt (hf_anti a b hlt (by omega)))
    · rfl
    · exact absurd hab (ne_of_lt (hf_anti b a hgt (by omega)))
  have hsum : l * p.parts.card + ((Finset.Icc 1 r).image f).sum id = N := by
    rw [Finset.sum_image hinj]
    have hdouble : ∑ i ∈ Finset.Icc 1 r, f i = (p.parts.map (fun x => x - l)).sum := by
      dsimp [f]
      have hgen : ∀ m : Multiset ℕ, (∀ x ∈ m, l ≤ x ∧ x ≤ l + r) →
          ∑ i ∈ Finset.Icc 1 r, (m.filter (fun x => l + i ≤ x)).card =
            (m.map (fun x => x - l)).sum := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          have ha := hm a (Multiset.mem_cons_self a m)
          have hm' : ∀ x ∈ m, l ≤ x ∧ x ≤ l + r := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.map_cons, Multiset.sum_cons]
          have hstep : ∀ i ∈ Finset.Icc 1 r, ((a ::ₘ m).filter (fun x => l + i ≤ x)).card =
              (if l + i ≤ a then 1 else 0) + (m.filter (fun x => l + i ≤ x)).card := by
            intro i _
            by_cases h : l + i ≤ a
            · rw [Multiset.filter_cons_of_pos (p := fun x => l + i ≤ x) m h, if_pos h,
                Multiset.card_cons, Nat.add_comm]
            · rw [Multiset.filter_cons_of_neg (p := fun x => l + i ≤ x) m h, if_neg h, zero_add]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hm']
          congr 1
          rw [← Finset.card_filter]
          have hf_eq : (Finset.Icc 1 r).filter (fun i => l + i ≤ a) = Finset.Icc 1 (a - l) := by
            ext i; simp only [mem_filter, mem_Icc]; omega
          rw [hf_eq, Nat.card_Icc]
          omega
      exact hgen p.parts (fun x hx => by rw [← Multiset.mem_toFinset, heq, mem_Icc] at hx; exact hx)
    simp only [id_eq]
    rw [hdouble]
    have hadd : ∀ m : Multiset ℕ, (∀ x ∈ m, l ≤ x) →
        l * m.card + (m.map (fun x => x - l)).sum = m.sum := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        have ha := hm a (Multiset.mem_cons_self a m)
        have hm' := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        rw [Nat.mul_add, mul_one]
        omega
    exact (hadd p.parts (fun x hx => (mem_Icc.mp (by rwa [← heq, Multiset.mem_toFinset])).1)).trans p.parts_sum
  rw [hfwd]
  refine ⟨?_, ?_⟩
  · simp only [gapFreeTarget, mem_sigma, mem_Icc, mem_filter, mem_powerset]
    refine ⟨⟨hM1, hMN⟩, hsub, ?_, ?_⟩
    · have : 0 < l * p.parts.card := Nat.mul_pos (by omega) (by omega)
      omega
    · refine ⟨l, ?_⟩
      rw [mul_comm]
      omega
  · constructor
    · rintro ⟨l₁, r₁, hr₁, heq₁⟩
      have hr_eq : r = r₁ := by
        have h1 : (Finset.Icc l (l + r)).card = (Finset.Icc l₁ (l₁ + r₁)).card := by
          rw [← heq, ← heq₁]
        simp at h1
        omega
      exact ⟨f 1, Finset.mem_image_of_mem f (mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
    · rintro ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨i, hi, _⟩
      rw [mem_Icc] at hi
      exact ⟨l, r, by omega, heq⟩

open Classical in
lemma gapFreeFwd_injOn (N : ℕ) :
    Set.InjOn (gapFreeFwd (N := N))
      ((Finset.univ.filter (fun p : Nat.Partition N => GapFree p) : Finset _) : Set _) := by
  intro p₁ hp₁ p₂ hp₂ hfeq
  rw [Finset.mem_coe, mem_filter] at hp₁ hp₂
  rcases gapFree_params hp₁.2 with ⟨hne₁, hl₁, heq₁⟩
  rcases gapFree_params hp₂.2 with ⟨hne₂, hl₂, heq₂⟩
  set l₁ := p₁.parts.toFinset.min' hne₁
  set r₁ := p₁.parts.toFinset.max' hne₁ - l₁
  set f₁ : ℕ → ℕ := fun i => (p₁.parts.filter (fun x => l₁ + i ≤ x)).card
  set l₂ := p₂.parts.toFinset.min' hne₂
  set r₂ := p₂.parts.toFinset.max' hne₂ - l₂
  set f₂ : ℕ → ℕ := fun i => (p₂.parts.filter (fun x => l₂ + i ≤ x)).card
  have hfwd₁ : gapFreeFwd p₁ = ⟨p₁.parts.card, (Finset.Icc 1 r₁).image f₁⟩ := by
    simp [gapFreeFwd, hne₁, l₁, r₁, f₁]
  have hfwd₂ : gapFreeFwd p₂ = ⟨p₂.parts.card, (Finset.Icc 1 r₂).image f₂⟩ := by
    simp [gapFreeFwd, hne₂, l₂, r₂, f₂]
  rw [hfwd₁, hfwd₂] at hfeq
  have hcard : p₁.parts.card = p₂.parts.card := congrArg Sigma.fst hfeq
  have him : (Finset.Icc 1 r₁).image f₁ = (Finset.Icc 1 r₂).image f₂ := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp hfeq).2
  have hanti : ∀ (p : Nat.Partition N) (hne : p.parts.toFinset.Nonempty) (l r : ℕ),
      p.parts.toFinset = Finset.Icc l (l + r) →
      ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r, i < j →
        (p.parts.filter (fun x => l + j ≤ x)).card < (p.parts.filter (fun x => l + i ≤ x)).card := by
    intro p _ l r heqp i hi j hj hij
    have hle_m : p.parts.filter (fun y => l + j ≤ y) ≤ p.parts.filter (fun y => l + i ≤ y) := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hxj : l + j ≤ x
      · have hxi : l + i ≤ x := by omega
        simp [hxj, hxi]
      · simp [Multiset.count_filter, hxj]
    have hlt_m : p.parts.filter (fun y => l + j ≤ y) < p.parts.filter (fun y => l + i ≤ y) := by
      refine lt_of_le_of_ne hle_m ?_
      intro heqm
      have hmem : l + i ∈ p.parts := by
        rw [← Multiset.mem_toFinset, heqp, mem_Icc]
        have := (mem_Icc.mp hi).2; omega
      have h1 : l + i ∈ p.parts.filter (fun y => l + i ≤ y) :=
        Multiset.mem_filter.mpr ⟨hmem, le_rfl⟩
      rw [← heqm, Multiset.mem_filter] at h1
      omega
    exact Multiset.card_lt_card hlt_m
  have hf₁_anti := hanti p₁ hne₁ l₁ r₁ heq₁
  have hf₂_anti := hanti p₂ hne₂ l₂ r₂ heq₂
  have hinj₁ : Set.InjOn f₁ (Finset.Icc 1 r₁ : Set ℕ) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_gt (hf₁_anti a ha b hb h))
    · rfl
    · exact absurd hab (ne_of_lt (hf₁_anti b hb a ha h))
  have hinj₂ : Set.InjOn f₂ (Finset.Icc 1 r₂ : Set ℕ) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_gt (hf₂_anti a ha b hb h))
    · rfl
    · exact absurd hab (ne_of_lt (hf₂_anti b hb a ha h))
  have hr_eq : r₁ = r₂ := by
    have h1 : ((Finset.Icc 1 r₁).image f₁).card = ((Finset.Icc 1 r₂).image f₂).card :=
      congrArg Finset.card him
    rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂] at h1
    simpa using h1
  have hsum_eq : ∀ (p : Nat.Partition N) (l r : ℕ),
      p.parts.toFinset = Finset.Icc l (l + r) →
      (∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r, i < j →
        (p.parts.filter (fun x => l + j ≤ x)).card < (p.parts.filter (fun x => l + i ≤ x)).card) →
      l * p.parts.card + ((Finset.Icc 1 r).image (fun i => (p.parts.filter (fun x => l + i ≤ x)).card)).sum id = N := by
    intro p l r heqp hpanti
    have hinjp : Set.InjOn (fun i => (p.parts.filter (fun x => l + i ≤ x)).card) (Finset.Icc 1 r : Set ℕ) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (ne_of_gt (hpanti a ha b hb h))
      · rfl
      · exact absurd hab (ne_of_lt (hpanti b hb a ha h))
    rw [Finset.sum_image hinjp]
    have hgen : ∀ m : Multiset ℕ, (∀ x ∈ m, l ≤ x ∧ x ≤ l + r) →
        l * m.card + ∑ i ∈ Finset.Icc 1 r, (m.filter (fun x => l + i ≤ x)).card = m.sum := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        have ha := hm a (Multiset.mem_cons_self a m)
        have hm' := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
        rw [Multiset.card_cons, Multiset.sum_cons, Nat.mul_add, mul_one]
        have hstep : ∀ i ∈ Finset.Icc 1 r, ((a ::ₘ m).filter (fun x => l + i ≤ x)).card =
            (if l + i ≤ a then 1 else 0) + (m.filter (fun x => l + i ≤ x)).card := by
          intro i _
          by_cases h : l + i ≤ a
          · rw [Multiset.filter_cons_of_pos (p := fun x => l + i ≤ x) m h, if_pos h,
              Multiset.card_cons, Nat.add_comm]
          · rw [Multiset.filter_cons_of_neg (p := fun x => l + i ≤ x) m h, if_neg h, zero_add]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
        have hf_eq : (Finset.Icc 1 r).filter (fun i => l + i ≤ a) = Finset.Icc 1 (a - l) := by
          ext i; simp only [mem_filter, mem_Icc]; omega
        rw [hf_eq, Nat.card_Icc]
        omega
    simp only [id_eq]
    exact (hgen p.parts (fun x hx => by rw [← Multiset.mem_toFinset, heqp, mem_Icc] at hx; exact hx)).trans p.parts_sum
  have hs₁ : l₁ * p₁.parts.card + ((Finset.Icc 1 r₁).image f₁).sum id = N :=
    hsum_eq p₁ l₁ r₁ heq₁ hf₁_anti
  have hs₂ : l₂ * p₂.parts.card + ((Finset.Icc 1 r₂).image f₂).sum id = N :=
    hsum_eq p₂ l₂ r₂ heq₂ hf₂_anti
  have hMpos : 0 < p₁.parts.card := by
    rcases hne₁ with ⟨x, hx⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_toFinset.mp hx⟩
  have hl_eq : l₁ = l₂ := by
    rw [hcard, him] at hs₁
    have : l₁ * p₂.parts.card = l₂ * p₂.parts.card := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hfeq_pt : ∀ i ∈ Finset.Icc 1 r₁, f₁ i = f₂ i := by
    rw [← hr_eq] at him hf₂_anti
    exact eq_of_strictAntiOn_image_eq hf₁_anti hf₂_anti him
  ext1
  apply multiset_eq_of_filter_ge_card_eq
  intro k
  by_cases hkl : k ≤ l₁
  · have h1 : p₁.parts.filter (fun x => k ≤ x) = p₁.parts :=
      Multiset.filter_eq_self.mpr fun x hx => by
        rw [← Multiset.mem_toFinset, heq₁, mem_Icc] at hx; omega
    have h2 : p₂.parts.filter (fun x => k ≤ x) = p₂.parts :=
      Multiset.filter_eq_self.mpr fun x hx => by
        rw [← Multiset.mem_toFinset, heq₂, mem_Icc] at hx; omega
    rw [h1, h2, hcard]
  · by_cases hku : k ≤ l₁ + r₁
    · have hi : k - l₁ ∈ Finset.Icc 1 r₁ := mem_Icc.mpr ⟨by omega, by omega⟩
      have hfi := hfeq_pt (k - l₁) hi
      dsimp [f₁, f₂] at hfi
      have h1 : l₁ + (k - l₁) = k := by omega
      have h2 : l₂ + (k - l₁) = k := by omega
      rwa [h1, h2] at hfi
    · have h1 : p₁.parts.filter (fun x => k ≤ x) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by
          rw [← Multiset.mem_toFinset, heq₁, mem_Icc] at hx; omega
      have h2 : p₂.parts.filter (fun x => k ≤ x) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by
          rw [← Multiset.mem_toFinset, heq₂, mem_Icc] at hx; omega
      rw [h1, h2]

lemma gapFreeFwd_surj (N : ℕ) :
    ∀ Ms ∈ gapFreeTarget N,
      ∃ p : Nat.Partition N, GapFree p ∧ gapFreeFwd p = Ms := by
  rintro ⟨M, s⟩ hMs
  simp only [gapFreeTarget, mem_sigma, mem_Icc, mem_filter, mem_powerset] at hMs
  rcases hMs with ⟨⟨hM1, hMN⟩, hsub, hlt, hdvd⟩
  let l := (N - s.sum id) / M
  have hlM : l * M = N - s.sum id := by
    rw [mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hl1 : 1 ≤ l := by
    by_contra h
    have hl0 : l = 0 := Nat.eq_zero_of_not_pos (fun hp => h hp)
    rw [hl0, zero_mul] at hlM
    omega
  let g : ℕ → ℕ := fun j => l + (s.filter (fun y => j < y)).card
  let p : Nat.Partition N := {
    parts := (Finset.range M).val.map g
    parts_pos := fun {x} hx => by
      rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
      dsimp [g]
      omega
    parts_sum := by
      have : ((Finset.range M).val.map g).sum = ∑ j ∈ Finset.range M, g j := rfl
      rw [this, sum_conj_eq hsub, hlM]
      exact Nat.sub_add_cancel (le_of_lt hlt)
  }
  have hsupp : p.parts.toFinset = Finset.Icc l (l + s.card) := by
    have : p.parts.toFinset = (Finset.range M).image g := by
      ext x
      simp [p, Multiset.mem_toFinset, Finset.mem_image]
    rw [this]
    exact image_conj_eq_Icc hM1 hsub
  have hgf : GapFree p := ⟨l, s.card, hsupp⟩
  have hne : p.parts.toFinset.Nonempty := by
    rw [hsupp]
    exact ⟨l, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right l s.card⟩⟩
  have hmin : p.parts.toFinset.min' hne = l := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by rw [hsupp]; exact mem_Icc.mpr ⟨le_rfl, Nat.le_add_right l s.card⟩)
    · rw [Finset.le_min'_iff]
      intro x hx; rw [hsupp, mem_Icc] at hx; exact hx.1
  have hmax : p.parts.toFinset.max' hne = l + s.card := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx; rw [hsupp, mem_Icc] at hx; exact hx.2
    · exact Finset.le_max' _ _ (by rw [hsupp]; exact mem_Icc.mpr ⟨Nat.le_add_right l s.card, le_rfl⟩)
  refine ⟨p, hgf, ?_⟩
  simp only [gapFreeFwd, dif_pos hne, hmin, hmax]
  have hrc : l + s.card - l = s.card := by omega
  have hpcard : p.parts.card = M := by simp [p]
  rw [hrc]
  refine Sigma.ext hpcard (heq_of_eq ?_)
  have hfilt_eq : ∀ i, (p.parts.filter (fun x => l + i ≤ x)).card =
      ((Finset.range M).filter (fun j => i ≤ (s.filter (fun y => j < y)).card)).card := by
    intro i
    simp only [p, Multiset.filter_map, Multiset.card_map]
    change ((Finset.range M).filter (fun j => l + i ≤ g j)).card = _
    congr 1
    ext j
    simp only [mem_filter, g]
    constructor <;> rintro ⟨hj, h⟩ <;> exact ⟨hj, by omega⟩
  simp_rw [hfilt_eq]
  exact image_tail_card_conj hsub

open Classical in
lemma a034296_eq_card_gapFreeTarget (N : ℕ) :
    a034296 N = (gapFreeTarget N).card := by
  unfold a034296
  refine Finset.card_bij (fun p _ => gapFreeFwd p) ?_ ?_ ?_
  · intro p hp
    exact (gapFreeFwd_props (mem_filter.mp hp).2).1
  · intro p₁ hp₁ p₂ hp₂ heq
    exact gapFreeFwd_injOn N hp₁ hp₂ heq
  · intro Ms hMs
    rcases gapFreeFwd_surj N Ms hMs with ⟨p, hgf, hfwd⟩
    exact ⟨p, mem_filter.mpr ⟨mem_univ p, hgf⟩, hfwd⟩

open Classical in
lemma a237665_eq_card_consecTarget (N : ℕ) :
    a237665 N = (consecTarget N).card := by
  unfold a237665
  refine Finset.card_bij (fun p _ => gapFreeFwd p) ?_ ?_ ?_
  · intro p hp
    have hcp : ConsecutiveDistinctParts p := (mem_filter.mp hp).2
    have hgf : GapFree p := by
      rcases hcp with ⟨l, r, _, heq⟩
      exact ⟨l, r, heq⟩
    have hprops := gapFreeFwd_props hgf
    have hmem := hprops.1
    have hne := hprops.2.mp hcp
    simp only [gapFreeTarget, consecTarget, mem_sigma, mem_filter] at hmem ⊢
    exact ⟨hmem.1, hmem.2.1, hne, hmem.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hgf₁ : GapFree p₁ := by
      rcases (mem_filter.mp hp₁).2 with ⟨l, r, _, h⟩; exact ⟨l, r, h⟩
    have hgf₂ : GapFree p₂ := by
      rcases (mem_filter.mp hp₂).2 with ⟨l, r, _, h⟩; exact ⟨l, r, h⟩
    exact gapFreeFwd_injOn N (mem_filter.mpr ⟨mem_univ p₁, hgf₁⟩)
      (mem_filter.mpr ⟨mem_univ p₂, hgf₂⟩) heq
  · intro Ms hMs
    have hMs' : Ms ∈ gapFreeTarget N := by
      simp only [consecTarget, gapFreeTarget, mem_sigma, mem_filter] at hMs ⊢
      exact ⟨hMs.1, hMs.2.1, hMs.2.2.2⟩
    have hne : Ms.2.Nonempty := by
      simp only [consecTarget, mem_sigma, mem_filter] at hMs
      exact hMs.2.2.1
    rcases gapFreeFwd_surj N Ms hMs' with ⟨p, hgf, hfwd⟩
    have hcp : ConsecutiveDistinctParts p := by
      rw [(gapFreeFwd_props hgf).2, hfwd]
      exact hne
    exact ⟨p, mem_filter.mpr ⟨mem_univ p, hcp⟩, hfwd⟩

lemma sum_rhsSet_eq_targets (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ M ∈ Finset.Icc k N, (rhsSet N M k).card =
      (gapFreeTarget N).card + (consecTarget N).card := by
  have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ M ∈ Finset.Icc k N, (rhsSet N M k).card =
      ∑ M ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 M, (rhsSet N M k).card := by
    have h1 : ∀ k ∈ Finset.Icc 1 N, ∑ M ∈ Finset.Icc k N, (rhsSet N M k).card =
        ∑ M ∈ Finset.Icc 1 N, if k ≤ M then (rhsSet N M k).card else 0 := by
      intro k hk
      rw [← Finset.sum_filter]
      congr 1
      ext M; simp only [mem_Icc, mem_filter]; have := (mem_Icc.mp hk).1; omega
    have h2 : ∀ M ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 M, (rhsSet N M k).card =
        ∑ k ∈ Finset.Icc 1 N, if k ≤ M then (rhsSet N M k).card else 0 := by
      intro M hM
      rw [← Finset.sum_filter]
      congr 1
      ext k; simp only [mem_Icc, mem_filter]; have := (mem_Icc.mp hM).2; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun M hM => (h2 M hM).symm
  rw [hswap]
  unfold gapFreeTarget consecTarget
  rw [Finset.card_sigma, Finset.card_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hM1 : 1 ≤ M := (mem_Icc.mp hM).1
  have hpart : ∑ k ∈ Finset.Icc 1 M, (rhsSet N M k).card =
      (((Finset.range M).powerset).filter
        (fun t => t.Nonempty ∧ t.sum id < N ∧ M ∣ (N - t.sum id))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [rhsSet, mem_biUnion, mem_Icc, mem_filter, mem_powersetCard, mem_powerset]
      constructor
      · rintro ⟨k, ⟨hk1, _⟩, ⟨hsub, hcard⟩, hlt, hdvd⟩
        exact ⟨hsub, Finset.card_pos.mp (by omega), hlt, hdvd⟩
      · rintro ⟨hsub, hne, hlt, hdvd⟩
        refine ⟨t.card, ⟨Finset.card_pos.mpr hne, ?_⟩, ⟨hsub, rfl⟩, hlt, hdvd⟩
        have := Finset.card_le_card hsub
        simpa using this
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have h1 := (mem_powersetCard.mp (mem_filter.mp ht₁).1).2
      have h2 := (mem_powersetCard.mp (mem_filter.mp ht₂).1).2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  set T := ((Finset.range M).powerset).filter
    (fun t => t.Nonempty ∧ t.sum id < N ∧ M ∣ (N - t.sum id))
  have hsplit : T.card = (T.filter (fun t => 0 ∈ t)).card + (T.filter (fun t => 0 ∉ t)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [mem_union, mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact (mem_filter.mp ht₂).2 (mem_filter.mp ht₁).2
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun t _ => t.erase 0) ?_ ?_ ?_
    · intro t ht
      simp only [T, mem_filter, mem_powerset] at ht ⊢
      rcases ht with ⟨⟨hsub, _, hlt, hdvd⟩, h0⟩
      have hsum : (t.erase 0).sum id = t.sum id := by
        have := Finset.sum_erase_add t id h0
        simpa using this
      refine ⟨?_, by rwa [hsum], by rwa [hsum]⟩
      intro x hx
      rw [mem_erase] at hx
      have := mem_range.mp (hsub hx.2)
      rw [mem_Ioo]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      have h0₁ : 0 ∈ t₁ := (mem_filter.mp ht₁).2
      have h0₂ : 0 ∈ t₂ := (mem_filter.mp ht₂).2
      rw [← Finset.insert_erase h0₁, ← Finset.insert_erase h0₂, heq]
    · intro s hs
      simp only [mem_filter, mem_powerset] at hs
      rcases hs with ⟨hsub, hlt, hdvd⟩
      have h0s : 0 ∉ s := fun h => by have := (mem_Ioo.mp (hsub h)).1; omega
      have hsum : (insert 0 s).sum id = s.sum id := by
        rw [Finset.sum_insert h0s]; simp
      refine ⟨insert 0 s, ?_, Finset.erase_insert h0s⟩
      simp only [T, mem_filter, mem_powerset]
      refine ⟨⟨?_, Finset.insert_nonempty 0 s, by rwa [hsum], by rwa [hsum]⟩,
        Finset.mem_insert_self 0 s⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hxs
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (mem_Ioo.mp (hsub hxs)).2
  · congr 1
    ext t
    simp only [T, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hne, hlt, hdvd⟩, h0⟩
      refine ⟨?_, hne, hlt, hdvd⟩
      intro x hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      have hxM := mem_range.mp (hsub hx)
      rw [mem_Ioo]
      omega
    · rintro ⟨hsub, hne, hlt, hdvd⟩
      refine ⟨⟨?_, hne, hlt, hdvd⟩, ?_⟩
      · intro x hx
        exact mem_range.mpr (mem_Ioo.mp (hsub hx)).2
      · intro h0
        have := (mem_Ioo.mp (hsub h0)).1
        omega

end OMA.S_oeis_a092265_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092265.main := by
  intro N
  rw [OMA.S_oeis_a092265_Proof.a_eq_sum_lhsSet N]
  have h1 : ∑ k ∈ Finset.Icc 1 N, (OMA.S_oeis_a092265_Proof.lhsSet N k).card =
      ∑ k ∈ Finset.Icc 1 N, ∑ M ∈ Finset.Icc k N,
        (OMA.S_oeis_a092265_Proof.rhsSet N M k).card := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact OMA.S_oeis_a092265_Proof.lhsSet_card_eq_sum_rhsSet_card
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [h1, OMA.S_oeis_a092265_Proof.sum_rhsSet_eq_targets N,
    ← OMA.S_oeis_a092265_Proof.a034296_eq_card_gapFreeTarget N,
    ← OMA.S_oeis_a092265_Proof.a237665_eq_card_consecTarget N]

