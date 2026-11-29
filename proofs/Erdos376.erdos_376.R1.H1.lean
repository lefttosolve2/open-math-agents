import OMAReductions.R_Erdos376_erdos_376_R1
import Mathlib.Data.Nat.Choose.Factorization

open Set

namespace Erdos376Work

def SmallDigitsBelow (p k n : ℕ) : Prop :=
  ∀ i < k, 2 * (n / p ^ i % p) < p

def SmallDigits (p n : ℕ) : Prop :=
  ∀ i, 2 * (n / p ^ i % p) < p

theorem smallDigitsBelow_iff_remainders {p k n : ℕ} :
    SmallDigitsBelow p k n ↔ ∀ j ≤ k, 2 * (n % p ^ j) < p ^ j := by
  induction k with
  | zero =>
    simp [SmallDigitsBelow, Nat.mod_one]
  | succ k ih =>
    have hrem : n % p ^ (k + 1) = n % p ^ k + p ^ k * (n / p ^ k % p) := by
      rw [pow_succ, Nat.mod_mul]
    constructor
    · intro h j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact (ih.mp fun i hi => h i (Nat.lt_succ_of_lt hi)) j (Nat.le_of_lt_succ hj)
      · have hlow := (ih.mp fun i hi => h i (Nat.lt_succ_of_lt hi)) k le_rfl
        have hhigh : 2 * (n / p ^ k % p) + 1 ≤ p := h k (Nat.lt_succ_self k)
        rw [hrem, pow_succ]
        calc
          2 * (n % p ^ k + p ^ k * (n / p ^ k % p)) =
              2 * (n % p ^ k) + p ^ k * (2 * (n / p ^ k % p)) := by ring
          _ < p ^ k + p ^ k * (2 * (n / p ^ k % p)) := Nat.add_lt_add_right hlow _
          _ = p ^ k * (2 * (n / p ^ k % p) + 1) := by ring
          _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hhigh
    · intro h i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | heq
      · exact (ih.mpr fun j hj => h j (Nat.le_succ_of_le hj)) i hi
      · subst i
        have htop := h (k + 1) le_rfl
        rw [hrem, pow_succ] at htop
        have hmul : p ^ k * (2 * (n / p ^ k % p)) < p ^ k * p := calc
          _ = 2 * (p ^ k * (n / p ^ k % p)) := by ring
          _ ≤ 2 * (n % p ^ k + p ^ k * (n / p ^ k % p)) :=
            Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          _ < _ := htop
        exact Nat.lt_of_mul_lt_mul_left hmul

theorem smallDigits_iff_remainders {p n : ℕ} :
    SmallDigits p n ↔ ∀ k : ℕ, 2 * (n % p ^ k) < p ^ k := by
  constructor
  · intro h k
    exact smallDigitsBelow_iff_remainders.mp (fun i _ => h i) k le_rfl
  · intro h i
    exact smallDigitsBelow_iff_remainders.mpr (fun j _ => h j) i (Nat.lt_succ_self i)

theorem prime_not_dvd_centralBinom_iff {p n : ℕ} (hp : p.Prime) :
    ¬ p ∣ n.centralBinom ↔ SmallDigits p n := by
  rw [smallDigits_iff_remainders, hp.dvd_iff_one_le_factorization
    (Nat.centralBinom_ne_zero n), not_le, Nat.lt_one_iff]
  have hcentral : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  constructor
  · intro h k
    by_cases hk : k = 0
    · subst k
      simp [Nat.mod_one]
    · let b := max (Nat.log p (n + n)) k + 1
      have hb : Nat.log p (n + n) < b := Nat.lt_succ_of_le (le_max_left _ _)
      have hkb : k < b := Nat.lt_succ_of_le (le_max_right _ _)
      rw [hcentral, Nat.factorization_choose' hp hb, Finset.card_eq_zero] at h
      by_contra! hcarry
      have hmem : k ∈ (Finset.Ico 1 b).filter
          (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hkb⟩, by omega⟩
      simp [h] at hmem
  · intro h
    rw [hcentral, Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (n + n))),
      Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have hle := (Finset.mem_filter.mp hk).2
    have hk := h k
    omega

def Good (n : ℕ) : Prop :=
  SmallDigits 3 n ∧ SmallDigits 5 n ∧ SmallDigits 7 n

theorem coprime_105_iff_good (n : ℕ) : n.centralBinom.Coprime 105 ↔ Good n := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  change n.centralBinom.Coprime (3 * (5 * 7)) ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  rw [Nat.coprime_comm (n := n.centralBinom) (m := 3),
    Nat.coprime_comm (n := n.centralBinom) (m := 5),
    Nat.coprime_comm (n := n.centralBinom) (m := 7)]
  rw [h3.coprime_iff_not_dvd, h5.coprime_iff_not_dvd, h7.coprime_iff_not_dvd,
    prime_not_dvd_centralBinom_iff h3, prime_not_dvd_centralBinom_iff h5,
    prime_not_dvd_centralBinom_iff h7]
  rfl

theorem target_iff_unbounded : (type_of% @Erdos376.erdos_376) ↔
    ∀ B : ℕ, ∃ n > B, Good n := by
  rw [Set.infinite_iff_exists_gt]
  simp only [Set.mem_ofPred_eq, coprime_105_iff_good, and_comm (a := Good _)]

end Erdos376Work

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1.H1 := by
  intro witnesses
  apply Erdos376Work.target_iff_unbounded.mpr
  intro b
  obtain ⟨n, hn, h3, h5, h7⟩ := witnesses (b + 1)
  refine ⟨n, by omega, ?_, ?_, ?_⟩
  · intro i
    change 2 * (n / 3 ^ i % 3) < 3
    have hd := h3 i
    omega
  · intro i
    change 2 * (n / 5 ^ i % 5) < 5
    have hd := h5 i
    omega
  · intro i
    change 2 * (n / 7 ^ i % 7) < 7
    have hd := h7 i
    omega
