import OMAStatements.S_mo_509800

namespace OMA.R_mo_509800_R1

open OMA.S_mo_509800

/-- A perfect p-group with an increasing finite exhaustion and a proper subgroup
meeting each stage's conjugacy classes by conjugation in the next stage. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G),
    Group.IsPerfect G ∧ IsPGroup p G ∧
    (∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H) ∧
    ∃ (K : ℕ → Subgroup G) (L : Subgroup G),
      Monotone K ∧ (∀ n, Finite (K n)) ∧ (∀ x : G, ∃ n, x ∈ K n) ∧ L ≠ ⊤ ∧
      ∀ n (x : G), x ∈ K n → ∃ g : G, g ∈ K (n + 1) ∧ g⁻¹ * x * g ∈ L

/-- Solvable groups are invariably generated. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsSolvable G → InvariablyGenerated G

section

private theorem finiteStage {G : Type} [Group G] (K : ℕ → Subgroup G)
    (hmono : Monotone K) (hexh : ∀ x : G, ∃ n, x ∈ K n) (s : Finset G) :
    ∃ n, (s : Set G) ⊆ K n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
      obtain ⟨i, hi⟩ := hexh a
      obtain ⟨j, hj⟩ := ih
      refine ⟨max i j, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hmono (le_max_left i j) hi, hj.trans (hmono (le_max_right i j))⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_509800.main := by
  intro h1 h2 p hp
  obtain ⟨G, gG, hperfect, hpG, hsol, K, L, hmono, hfinite, hexh, hL, hcapture⟩ := h1 p hp
  refine ⟨G, gG, ?_, hperfect, hpG, ?_, fun H hH => h2 H (hsol H hH)⟩
  · intro H hH
    obtain ⟨s, hs⟩ := hH
    obtain ⟨n, hn⟩ := finiteStage K hmono hexh s
    have hle : H ≤ K n := by
      rw [← hs, Subgroup.closure_le]
      exact hn
    have : Finite (K n) := hfinite n
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  · intro hig
    obtain ⟨x, hx⟩ := hig L hL
    obtain ⟨n, hn⟩ := hexh x
    obtain ⟨g, _, hg⟩ := hcapture n x hn
    exact hx g hg

end OMA.R_mo_509800_R1
