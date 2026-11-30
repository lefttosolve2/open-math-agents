import OMAStatements.S_mo_413429
import Mathlib

namespace OMA.P413429

/-- A nonabelian finite group has center of index at least 4. -/
theorem center_bound (G : Type) [Group G] [Finite G] (h : ¬ ∀ a b : G, a * b = b * a) :
    4 * Nat.card (Subgroup.center G) ≤ Nat.card G := by
  have hi := (Subgroup.center G).card_mul_index
  have h4 : 4 ≤ (Subgroup.center G).index := by
    by_contra hlt
    push_neg at hlt
    apply h
    have h0 : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have cyc : ∀ p : ℕ, p.Prime → (Subgroup.center G).index = p →
        ∀ a b : G, a * b = b * a := by
      intro p hp hpi a b
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hpi
      exact commutative_of_cyclic_center_quotient (QuotientGroup.mk' (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk']) a b
    rcases (show (Subgroup.center G).index = 1 ∨ (Subgroup.center G).index = 2 ∨
        (Subgroup.center G).index = 3 by omega) with h1 | h2 | h3
    · intro a b
      have : b ∈ Subgroup.center G := by
        rw [Subgroup.index_eq_one.mp h1]
        exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.mp this a
    · exact cyc 2 Nat.prime_two h2
    · exact cyc 3 Nat.prime_three h3
  nlinarith

open Classical in
/-- An element outside the center commutes with at most half of the group. -/
theorem cent_bound (G : Type) [Group G] [Fintype G] (a : G)
    (ha : a ∉ Subgroup.center G) :
    2 * (Finset.univ.filter (fun b : G => Commute a b)).card ≤ Fintype.card G := by
  have e : (Finset.univ.filter (fun b : G => Commute a b)).card =
      Nat.card (Subgroup.centralizer ({a} : Set G)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
  rw [e]
  have hi := (Subgroup.centralizer ({a} : Set G)).card_mul_index
  have hne : (Subgroup.centralizer ({a} : Set G)).index ≠ 1 := by
    intro h1
    apply ha
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.index_eq_one.mp h1]
      exact Subgroup.mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.mp this
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h0 : (Subgroup.centralizer ({a} : Set G)).index ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    omega
  have h2 : 2 ≤ (Subgroup.centralizer ({a} : Set G)).index := by omega
  rw [← Nat.card_eq_fintype_card (α := G), ← hi]
  nlinarith

end OMA.P413429

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  intro G _ _ hp
  classical
  by_contra hnot
  have _ : Fintype G := Fintype.ofFinite G
  set n := Fintype.card G with hn
  have hZ := OMA.P413429.center_bound G hnot
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hZ
  set z := Fintype.card (Subgroup.center G) with hz
  -- count commuting pairs
  have hS : Fintype.card {p : G × G // Commute p.1 p.2} =
      ∑ a : G, (Finset.univ.filter (fun b : G => Commute a b)).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.card_filter]
  have hpt : ∀ a : G, 2 * (Finset.univ.filter (fun b : G => Commute a b)).card ≤
      n + (if a ∈ Subgroup.center G then n else 0) := by
    intro a
    by_cases ha : a ∈ Subgroup.center G
    · rw [if_pos ha]
      have : (Finset.univ.filter (fun b : G => Commute a b)).card ≤ n := Finset.card_le_univ _
      omega
    · rw [if_neg ha]
      exact OMA.P413429.cent_bound G a ha
  have hsum : 2 * Fintype.card {p : G × G // Commute p.1 p.2} ≤ n * n + n * z := by
    rw [hS, Finset.mul_sum]
    calc ∑ a : G, 2 * (Finset.univ.filter (fun b : G => Commute a b)).card
        ≤ ∑ a : G, (n + (if a ∈ Subgroup.center G then n else 0)) := Finset.sum_le_sum (fun a _ => hpt a)
      _ = n * n + n * z := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hz, Fintype.card_subtype]
        ring
  have hpos : 0 < n := Fintype.card_pos
  have h8 : 8 * Fintype.card {p : G × G // Commute p.1 p.2} ≤ 5 * (n * n) := by
    have := Nat.mul_le_mul_left n hZ
    nlinarith
  rw [commProb_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hn] at hp
  have hnq : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  rw [lt_div_iff₀ hnq] at hp
  have : (8 * Fintype.card {p : G × G // Commute p.1 p.2} : ℚ) ≤ 5 * ((n : ℚ) * n) := by
    exact_mod_cast h8
  nlinarith
