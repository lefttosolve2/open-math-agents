import OMAReductions.R_Erdos282_erdos_282_R1

namespace OMA.R_Erdos282_erdos_282_R1_H2_R1

open Erdos282

/-- Finite initial lemma. The consecutive odd reciprocals eventually sum past one.
Stop once the unused tail contains every eligible odd denominator and x ≤ 1/3. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Odd b → Nat.Coprime a b →
    ∃ k : ℕ, ∃ A : Set ℕ, ∃ c d : ℕ, Odd d ∧ 3*c ≤ d ∧
      (0 < ((c : ℚ) / d) → ∀ m : ℕ, 1 / ((c : ℚ) / d) ≤ (m : ℚ) → (m ∈ A ↔ Odd m)) ∧
      ∀ t : ℕ, greedyUnitFractionRem {n | Odd n} ((a : ℚ) / b) (k+t) =
        greedyUnitFractionRem A ((c : ℚ) / d) t

/-- Local descent in the odd rounding recurrence. Intermediate numerators
may increase. No bound on the length of a descent block is imposed. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 3*a ≤ b → Odd b →
    ∀ P : ℕ → ℕ → Prop,
    (∀ u v : ℕ, u < a → P u v) →
    (∀ i j n g c d : ℕ, 0 < i → Odd n → j ≤ i*n → i*n < j + 2*i →
      i*n = j + g*c → j*n = g*d → P c d → P i j) →
    P a b

lemma simulate (a b n g c d : ℕ) (ha : 0 < a) (hn : Odd n)
    (lo : b ≤ a*n) (hi : a*n < b + 2*a)
    (num : a*n = b + g*c) (den : b*n = g*d)
    (ih : ∀ B : Set ℕ, 3*c ≤ d → Odd d → (0 < ((c : ℚ) / d) → ∀ m : ℕ, 1 / ((c : ℚ) / d) ≤ (m : ℚ) → (m ∈ B ↔ Odd m)) → (∃ t : ℕ, greedyUnitFractionRem B ((c : ℚ) / d) t = 0))
    (A : Set ℕ) (small : 3*a ≤ b) (odd : Odd b)
    (ready : (0 < ((a : ℚ) / b) → ∀ m : ℕ, 1 / ((a : ℚ) / b) ≤ (m : ℚ) → (m ∈ A ↔ Odd m))) : (∃ t : ℕ, greedyUnitFractionRem A ((a : ℚ) / b) t = 0) := by
    have hb : 0 < b := by omega
    have np := hn.pos
    have od : Odd d := (Nat.odd_mul.mp (den ▸ odd.mul hn : Odd (g*d))).2
    have dp := od.pos
    have gp : 0 < g := by
      by_contra! h
      have := Nat.mul_pos hb np
      simp [show g = 0 by omega] at den
      omega
    have xp : 0 < (a : ℚ) / b := by positivity
    have elig (m : ℕ) : 1 / ((a : ℚ) / b) ≤ m ↔ b ≤ a*m := by
      rw [one_div, inv_div, div_le_iff₀ (by positivity : (0 : ℚ) < a), mul_comm]
      norm_cast
    have pick : sInf {m : ℕ | m ∈ A ∧ 1 / ((a : ℚ) / b) ≤ m} = n := by
      have e := (elig n).mpr lo
      have mem : n ∈ {m : ℕ | m ∈ A ∧ 1 / ((a : ℚ) / b) ≤ m} :=
        ⟨(ready xp n e).mpr hn, e⟩
      apply le_antisymm (Nat.sInf_le mem)
      apply le_csInf ⟨n, mem⟩
      intro m hm
      have om := (ready xp m hm.2).mp hm.1
      have lm := (elig m).mp hm.2
      by_contra! h
      obtain ⟨i, ei⟩ := hn
      obtain ⟨j, ej⟩ := om
      have := Nat.mul_le_mul_left a (show m+2 ≤ n by omega)
      nlinarith
    have bound : c*n < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := g)
      rw [← mul_assoc, ← den]
      exact Nat.mul_lt_mul_of_pos_right (by omega) np
    have three : 3 ≤ n := by
      by_contra! h
      have := Nat.mul_le_mul_left a (show n ≤ 2 by omega)
      nlinarith
    have next : 0 < (c : ℚ) / d → ∀ m : ℕ, 1 / ((c : ℚ) / d) ≤ (m : ℚ) → (m ∈ A \ {n} ↔ Odd m) := by
      intro cp m em
      have z : c ≠ 0 := by intro h; simp [h] at cp
      have cm : d ≤ c*m := by
        rw [one_div, inv_div, div_le_iff₀ (by positivity : (0 : ℚ) < c), mul_comm] at em
        exact_mod_cast em
      have nm : n < m := Nat.lt_of_mul_lt_mul_left (bound.trans_le cm)
      simp [Set.mem_diff, ne_of_gt nm, ready xp m ((elig m).mpr
        (lo.trans (Nat.mul_le_mul_left a nm.le)))]
    have eq : (a : ℚ) / b - 1 / n = (c : ℚ) / d := by
      have hnum : (a : ℚ)*n = b + g*c := by exact_mod_cast num
      have hden : (b : ℚ)*n = g*d := by exact_mod_cast den
      field_simp
      linear_combination (d : ℚ)*hnum - (c : ℚ)*hden
    obtain ⟨t, ht⟩ := ih _ (by nlinarith) od next
    refine ⟨t+1, ?_⟩
    rw [greedyUnitFractionRem]
    simpa only [if_neg xp.not_ge, pick, eq] using ht

theorem main : H1 → H2 → OMA.R_Erdos282_erdos_282_R1.H2 := by
  intro initial descend a b ha hab ob cop
  obtain ⟨k,A,c,d,od,small,ready,link⟩ := initial a b ha hab ob cop
  suffices (∃ t : ℕ, greedyUnitFractionRem A ((c : ℚ) / d) t = 0) by
    obtain ⟨t, ht⟩ := this
    exact ⟨k+t, (link t).trans ht⟩
  clear link
  induction c using Nat.strong_induction_on generalizing A d with
  | h c ih =>
    by_cases z : c = 0
    · subst c
      exact ⟨0, by simp [greedyUnitFractionRem]⟩
    let P := fun i j : ℕ => ∀ B : Set ℕ, 3*i ≤ j → Odd j →
      (0 < ((i : ℚ) / j) → ∀ m : ℕ, 1 / ((i : ℚ) / j) ≤ (m : ℚ) → (m ∈ B ↔ Odd m)) → (∃ t : ℕ, greedyUnitFractionRem B ((i : ℚ) / j) t = 0)
    exact descend c d (by omega) small od P
      (fun u v lt B s o r => ih u lt B v o s r) simulate A small od ready

end OMA.R_Erdos282_erdos_282_R1_H2_R1
