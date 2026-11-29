import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1
import Mathlib

/-! Erdos 28, step R1.H1.R2.H2.R1.H1: the two-carry construction.
If every n is a sum of two elements of A in at most g ordered ways, then the set T of
numbers whose base-m remainder and quotient both lie in A is again an exact basis, and
every n has at most 2 g^2 ordered representations: a pair (a, b) with a + b = n is
determined by its remainders and quotients, and these form a representation of
(n % m, n / m) when there is no carry, or of (n % m + m, n / m - 1) when there is one. -/

open Finset AdditiveCombinatorics
open scoped Classical

namespace OMA.E28Lift

/-- Ordered representations of k as a sum of two elements of A. -/
noncomputable def P (A : Set ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal k).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)

/-- Split both components into remainder and quotient. -/
def f (m : ℕ) (p : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((p.1 % m, p.2 % m), (p.1 / m, p.2 / m))

theorem f_inj (m : ℕ) : Function.Injective (f m) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ha := Nat.mod_add_div a m
  have hc := Nat.mod_add_div c m
  have hb := Nat.mod_add_div b m
  have hd := Nat.mod_add_div d m
  rw [h1, h3] at ha
  rw [h2, h4] at hb
  have e1 : a = c := ha.symm.trans hc
  have e2 : b = d := hb.symm.trans hd
  rw [e1, e2]

theorem mem_P (A : Set ℕ) (k : ℕ) (p : ℕ × ℕ) :
    p ∈ P A k ↔ p.1 + p.2 = k ∧ p.1 ∈ A ∧ p.2 ∈ A := by
  unfold P
  rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]

theorem P_card (A : Set ℕ) (g : ℕ) (hg : ∀ n, sumRep A n ≤ g) (k : ℕ) : (P A k).card ≤ g := by
  have h := hg k
  rw [sumRep_def] at h
  unfold P
  convert h

theorem cover (A : Set ℕ) (m : ℕ) (hm : 0 < m)
    (hc : ∀ n, ∃ a ∈ A, ∃ b ∈ A, a + b = n) (n : ℕ) :
    ∃ a ∈ {x : ℕ | x % m ∈ A ∧ x / m ∈ A}, ∃ b ∈ {x : ℕ | x % m ∈ A ∧ x / m ∈ A}, a + b = n := by
  obtain ⟨a0, ha0, b0, hb0, h0⟩ := hc (n % m)
  obtain ⟨a1, ha1, b1, hb1, h1⟩ := hc (n / m)
  have hr : n % m < m := Nat.mod_lt _ hm
  have ha0lt : a0 < m := by omega
  have hb0lt : b0 < m := by omega
  have key : ∀ x0 x1 : ℕ, x0 < m → x0 ∈ A → x1 ∈ A →
      (x0 + m * x1) ∈ {x : ℕ | x % m ∈ A ∧ x / m ∈ A} := by
    intro x0 x1 hx hx0 hx1
    have e1 : (x0 + m * x1) % m = x0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have e2 : (x0 + m * x1) / m = x1 := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx, Nat.zero_add]
    show (x0 + m * x1) % m ∈ A ∧ (x0 + m * x1) / m ∈ A
    rw [e1, e2]
    exact ⟨hx0, hx1⟩
  refine ⟨a0 + m * a1, key a0 a1 ha0lt ha0 ha1, b0 + m * b1, key b0 b1 hb0lt hb0 hb1, ?_⟩
  have hn := Nat.mod_add_div n m
  calc a0 + m * a1 + (b0 + m * b1) = (a0 + b0) + m * (a1 + b1) := by ring
    _ = n % m + m * (n / m) := by rw [h0, h1]
    _ = n := hn

theorem count (A : Set ℕ) (g m : ℕ) (hm : 0 < m) (hg : ∀ n, sumRep A n ≤ g) (n : ℕ) :
    sumRep {x : ℕ | x % m ∈ A ∧ x / m ∈ A} n ≤ 2 * g ^ 2 := by
  have hsub : (P {x : ℕ | x % m ∈ A ∧ x / m ∈ A} n).image (f m) ⊆
      (P A (n % m) ×ˢ P A (n / m)) ∪ (P A (n % m + m) ×ˢ P A (n / m - 1)) := by
    intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have hp' := (mem_P _ _ _).mp hp
    have hab : a + b = n := hp'.1
    have hA : a % m ∈ A ∧ a / m ∈ A := hp'.2.1
    have hB : b % m ∈ A ∧ b / m ∈ A := hp'.2.2
    have hmod : n % m = (a % m + b % m) % m := by rw [← hab, Nat.add_mod]
    have hdiv : n / m = a / m + b / m + if m ≤ a % m + b % m then 1 else 0 := by
      rw [← hab, Nat.add_div hm]
    have ham : a % m < m := Nat.mod_lt _ hm
    have hbm : b % m < m := Nat.mod_lt _ hm
    by_cases hcar : m ≤ a % m + b % m
    · rw [if_pos hcar] at hdiv
      have h2 : (a % m + b % m) % m = a % m + b % m - m := by
        rw [Nat.mod_eq_sub_mod hcar]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h2] at hmod
      have e1 : a % m + b % m = n % m + m := by omega
      have e2 : a / m + b / m = n / m - 1 := by rw [hdiv, Nat.add_sub_cancel]
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact (mem_P _ _ _).mpr ⟨e1, hA.1, hB.1⟩
      · exact (mem_P _ _ _).mpr ⟨e2, hA.2, hB.2⟩
    · rw [if_neg hcar] at hdiv
      have h2 : (a % m + b % m) % m = a % m + b % m := Nat.mod_eq_of_lt (by omega)
      rw [h2] at hmod
      have e1 : a % m + b % m = n % m := hmod.symm
      have e2 : a / m + b / m = n / m := by rw [hdiv, Nat.add_zero]
      refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact (mem_P _ _ _).mpr ⟨e1, hA.1, hB.1⟩
      · exact (mem_P _ _ _).mpr ⟨e2, hA.2, hB.2⟩
  have hP := P_card A g hg
  have hcard : (P {x : ℕ | x % m ∈ A ∧ x / m ∈ A} n).card ≤ 2 * g ^ 2 := by
    calc (P {x : ℕ | x % m ∈ A ∧ x / m ∈ A} n).card
        = ((P {x : ℕ | x % m ∈ A ∧ x / m ∈ A} n).image (f m)).card :=
          (Finset.card_image_of_injective _ (f_inj m)).symm
      _ ≤ ((P A (n % m) ×ˢ P A (n / m)) ∪ (P A (n % m + m) ×ˢ P A (n / m - 1))).card :=
          Finset.card_le_card hsub
      _ ≤ (P A (n % m) ×ˢ P A (n / m)).card + (P A (n % m + m) ×ˢ P A (n / m - 1)).card :=
          Finset.card_union_le _ _
      _ ≤ g * g + g * g := by
          rw [Finset.card_product, Finset.card_product]
          exact Nat.add_le_add (Nat.mul_le_mul (hP _) (hP _)) (Nat.mul_le_mul (hP _) (hP _))
      _ = 2 * g ^ 2 := by ring
  rw [sumRep_def]
  unfold P at hcard
  convert hcard

end OMA.E28Lift

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1
  intro A g m hm hc hg
  exact ⟨fun n => OMA.E28Lift.cover A m hm hc n, fun n => OMA.E28Lift.count A g m hm hg n⟩
