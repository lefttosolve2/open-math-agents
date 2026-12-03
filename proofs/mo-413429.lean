import OMAStatements.S_mo_413429
import Mathlib

namespace OMA.W293

theorem comm_of_cyc (G : Type) [Group G] [IsCyclic (G ⧸ Subgroup.center G)] (a b : G) :
    a * b = b * a := by
  have h := (QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk'])
  exact h.is_comm.comm a b

theorem center_small (G : Type) [Group G] [Finite G] (a b : G) (hab : a * b ≠ b * a) :
    4 * Nat.card (Subgroup.center G) ≤ Nat.card G := by
  have h1 := Subgroup.index_mul_card (Subgroup.center G)
  have h0 : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h4 : 4 ≤ (Subgroup.center G).index := by
    by_contra hlt
    have hc : IsCyclic (G ⧸ Subgroup.center G) := by
      have hi : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index := rfl
      have h3 : (Subgroup.center G).index = 1 ∨ (Subgroup.center G).index = 2
          ∨ (Subgroup.center G).index = 3 := by omega
      rcases h3 with h | h | h
      · have : Subsingleton (G ⧸ Subgroup.center G) :=
          (Nat.card_eq_one_iff_unique.mp (hi.trans h)).1
        exact isCyclic_of_subsingleton
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card (hi.trans h)
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isCyclic_of_prime_card (hi.trans h)
    exact hab (comm_of_cyc G a b)
  calc 4 * Nat.card (Subgroup.center G) ≤ (Subgroup.center G).index * Nat.card (Subgroup.center G) :=
        Nat.mul_le_mul_right _ h4
    _ = Nat.card G := h1

theorem cent_card (G : Type) [Group G] [Finite G] (a : G) :
    Nat.card {b : G // Commute a b} ≤ Nat.card G ∧
    (a ∉ Subgroup.center G → 2 * Nat.card {b : G // Commute a b} ≤ Nat.card G) := by
  refine ⟨Finite.card_subtype_le _, ?_⟩
  intro ha
  have e : Nat.card {b : G // Commute a b} = Nat.card (Subgroup.centralizer ({a} : Set G)) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro b
    constructor
    · intro h
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      exact h
    · intro h
      rw [Subgroup.mem_centralizer_iff] at h
      exact h a rfl
  rw [e]
  have h1 := Subgroup.index_mul_card (Subgroup.centralizer ({a} : Set G))
  have h0 : (Subgroup.centralizer ({a} : Set G)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hne : (Subgroup.centralizer ({a} : Set G)).index ≠ 1 := by
    intro h
    rw [Subgroup.index_eq_one] at h
    apply ha
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({a} : Set G) := by rw [h]; exact Subgroup.mem_top g
    rw [Subgroup.mem_centralizer_iff] at hg
    exact (hg a rfl).symm
  have h2 : 2 ≤ (Subgroup.centralizer ({a} : Set G)).index := by omega
  calc 2 * Nat.card (Subgroup.centralizer ({a} : Set G))
      ≤ (Subgroup.centralizer ({a} : Set G)).index * Nat.card (Subgroup.centralizer ({a} : Set G)) :=
        Nat.mul_le_mul_right _ h2
    _ = Nat.card G := h1

theorem bound (G : Type) [Group G] [Finite G] (a b : G) (hab : a * b ≠ b * a) :
    commProb G ≤ 5 / 8 := by
  classical
  cases nonempty_fintype G
  have hz := center_small G a b hab
  have hS : Nat.card {p : G × G // Commute p.1 p.2} = ∑ a : G, Nat.card {b : G // Commute a b} := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : G => Commute a b)),
      Nat.card_sigma]
  have hsum : ∑ a : G, 2 * Nat.card {b : G // Commute a b}
      ≤ ∑ a : G, (Nat.card G + if a ∈ Subgroup.center G then Nat.card G else 0) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a ∈ Subgroup.center G
    · rw [if_pos ha]
      have := (cent_card G a).1
      omega
    · rw [if_neg ha]
      have := (cent_card G a).2 ha
      omega
  have hzc : (Finset.univ.filter (fun a : G => a ∈ Subgroup.center G)).card
      = Nat.card (Subgroup.center G) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrhs : ∑ a : G, (Nat.card G + if a ∈ Subgroup.center G then Nat.card G else 0)
      = Nat.card G * Nat.card G + Nat.card (Subgroup.center G) * Nat.card G := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, hzc,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp
  rw [← Finset.mul_sum, ← hS, hrhs] at hsum
  have hn : 0 < Nat.card G := Nat.card_pos
  have hfin : 8 * Nat.card {p : G × G // Commute p.1 p.2} ≤ 5 * (Nat.card G) ^ 2 := by nlinarith
  rw [commProb_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (by linarith : Nat.card {p : G × G // Commute p.1 p.2} * 8 ≤ 5 * (Nat.card G) ^ 2)

end OMA.W293

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  intro G _ _ h a b
  by_contra hab
  exact absurd (OMA.W293.bound G a b hab) (not_le.mpr h)
