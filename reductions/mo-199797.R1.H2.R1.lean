import OMAReductions.R_mo_199797_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- Reduction mo-199797.R1.H2.R1 of step mo-199797.R1.H2
-- Credit: @flash631

namespace OMA.R_mo_199797_R1_H2_R1

open OMA.S_mo_199797

/-- A useful cycle gives growth in the interval from one to the alphabet
size. Its absence gives zero growth. -/
def H1 : Prop := by
  classical
  exact ∀ (A : InputNFA),
    let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
    let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
    (wordCount B 1 = 0 → growthRate A = 0) ∧
      (wordCount B 1 ≠ 0 → 1 ≤ growthRate A ∧ growthRate A ≤ A.alphabetSize)

/-- Length-m blocks from the normalized language control the original growth
rate. Only a bounded number of blocks may cross components. -/
def H2 : Prop := by
  classical
  exact ∀ (A : InputNFA),
    let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
    let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
    ∀ m : ℕ, 0 < m → wordCount B 1 ≠ 0 →
      growthRate A ^ m ≤ (wordCount B m : ℝ)

/-- Closable words with a fixed endpoint pair give the finite-count upper
bound. The additional length pays for the shortest return path. -/
def H3 : Prop := by
  classical
  exact ∀ (A : InputNFA),
    let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
    let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
    ∀ m : ℕ, 0 < m → wordCount B 1 ≠ 0 →
      (wordCount B m : ℝ) ≤ (A.stateCount : ℝ) ^ 2 *
        growthRate A ^ (m + (A.stateCount - 1))

theorem numericalTransfer (s a k : ℕ) (hk : 2 ≤ k) {g c e z : ℝ}
    (hg : 1 ≤ g) (hga : g ≤ a) :
    let m := 2 * k * (1 + 2 * s + a * (s - 1))
    g ^ m ≤ c → c ≤ (s : ℝ) ^ 2 * g ^ (m + (s - 1)) →
    (3 / 4 : ℝ) * c ≤ e → e ≤ (5 / 4 : ℝ) * c →
    |z - e ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ)) →
    |z - g| ≤ g / (k : ℝ) := by
  intro m hlow hu heLow heHigh hz
  let K := 1 + 2 * s + a * (s - 1)
  let δ : ℝ := 1 / (2 * (k : ℝ))
  have hm : m = (2 * k) * K := rfl
  have hK : 0 < K := by dsimp [K]; omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 ≤ δ := by positivity
  have hδone : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    linarith
  have hmpos : 0 < m := by rw [hm]; positivity
  have hBern : (2 : ℝ) ≤ (1 + δ) ^ (2 * k) := by
    have hb := one_add_mul_le_pow (a := δ) (by linarith) (2 * k)
    have hone : 1 + ((2 * k : ℕ) : ℝ) * δ = 2 := by
      push_cast
      change 1 + (2 * (k : ℝ)) * (1 / (2 * (k : ℝ))) = 2
      rw [mul_one_div_cancel (by positivity : (2 * (k : ℝ)) ≠ 0)]
      norm_num
    simpa only [hone] using hb
  have hpowers : (2 : ℝ) ^ K ≤ (1 + δ) ^ m := by
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hBern K
  have hbig : (2 : ℝ) ≤ (1 + δ) ^ m := by
    calc
      _ = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
      _ ≤ _ := hpowers
  have hs : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast s.lt_two_pow_self.le
  have hA : (a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast a.lt_two_pow_self.le
  have hsPow : (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * s) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs 2
  have hg0 : 0 ≤ g := by linarith
  have hgPow : g ^ (s - 1) ≤ (2 : ℝ) ^ (a * (s - 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hg0 (hga.trans hA) _
  have hconstant : (5 / 4 : ℝ) * (s : ℝ) ^ 2 * g ^ (s - 1) ≤ (2 : ℝ) ^ K := by
    dsimp [K]
    rw [pow_add, pow_add, pow_one]
    exact mul_le_mul (mul_le_mul (by norm_num) hsPow (by positivity) (by norm_num))
      hgPow (by positivity) (by positivity)
  have hUpper : e ≤ ((1 + δ) * g) ^ m := calc
    e ≤ (5 / 4 : ℝ) * c := heHigh
    _ ≤ (5 / 4 : ℝ) * ((s : ℝ) ^ 2 * g ^ (m + (s - 1))) :=
      mul_le_mul_of_nonneg_left hu (by norm_num)
    _ = ((5 / 4 : ℝ) * (s : ℝ) ^ 2 * g ^ (s - 1)) * g ^ m := by rw [pow_add]; ring
    _ ≤ (1 + δ) ^ m * g ^ m :=
      mul_le_mul_of_nonneg_right (hconstant.trans hpowers) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
  have hminus : 0 ≤ 1 - δ := sub_nonneg.mpr hδone
  have hmul : (1 - δ) * (1 + δ) ≤ 1 := by nlinarith [sq_nonneg δ]
  have hpmul : (1 - δ) ^ m * (1 + δ) ^ m ≤ 1 := by
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hmul m
  have hsmall : (1 - δ) ^ m ≤ (3 / 4 : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hbig (pow_nonneg hminus m)
    linarith
  have hLower : ((1 - δ) * g) ^ m ≤ e := calc
    _ = (1 - δ) ^ m * g ^ m := mul_pow _ _ _
    _ ≤ (3 / 4 : ℝ) * g ^ m := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ (3 / 4 : ℝ) * c := mul_le_mul_of_nonneg_left hlow (by norm_num)
    _ ≤ e := heLow
  have hlo0 : 0 ≤ (1 - δ) * g := mul_nonneg hminus hg0
  have hhi0 : 0 ≤ (1 + δ) * g := by positivity
  have he0 : 0 ≤ e := (pow_nonneg hlo0 m).trans hLower
  have hrootLow := Real.rpow_le_rpow (pow_nonneg hlo0 m) hLower
    (by positivity : 0 ≤ 1 / (m : ℝ))
  have hrootHigh := Real.rpow_le_rpow he0 hUpper (by positivity : 0 ≤ 1 / (m : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast hlo0 hmpos.ne'] at hrootLow
  rw [one_div, Real.pow_rpow_inv_natCast hhi0 hmpos.ne'] at hrootHigh
  have habs : |e ^ (1 / (m : ℝ)) - g| ≤ δ * g := by
    simp only [one_div, abs_le]
    constructor <;> linarith only [hrootLow, hrootHigh]
  have hδg : δ ≤ δ * g := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg hδ
  calc
    |z - g| ≤ |z - e ^ (1 / (m : ℝ))| + |e ^ (1 / (m : ℝ)) - g| :=
      abs_sub_le _ _ _
    _ ≤ δ + δ * g := add_le_add hz habs
    _ ≤ δ * g + δ * g := add_le_add hδg le_rfl
    _ = g / (k : ℝ) := by dsimp [δ]; ring

theorem main : H1 → H2 → H3 → OMA.R_mo_199797_R1.H2 := by
  classical
  intro hcycle hlow hhigh
  unfold OMA.R_mo_199797_R1.H2
  intro A k hk u B m e z h
  by_cases hzero : wordCount B 1 = 0
  · rw [if_pos hzero] at h
    have hg : growthRate A = 0 := (hcycle A).1 hzero
    rw [h, hg]
    simp
  · rw [if_neg hzero] at h
    obtain ⟨heLow, heHigh, hz⟩ := h
    obtain ⟨hg, hga⟩ := (hcycle A).2 hzero
    have hm : 0 < m := by dsimp [m]; positivity
    exact numericalTransfer A.stateCount A.alphabetSize k hk hg hga
      (hlow A m hm hzero) (hhigh A m hm hzero) heLow heHigh hz

end OMA.R_mo_199797_R1_H2_R1
