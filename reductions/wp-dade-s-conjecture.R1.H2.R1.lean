import OMAReductions.R_wp_dade_s_conjecture_R1

/-! Bounds and Sylow support for the defect in Dade's ordinary blockwise chain sum. -/

open OMA.S_wp_dade_s_conjecture
open scoped BigOperators Classical

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1

universe u

private lemma subgroup_valuation_le {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    padicValNat p (Nat.card H) ≤ padicValNat p (Nat.card G) := by
  apply (padicValNat_dvd_iff_le_of_ne_one hp.ne_one Nat.card_pos.ne').mp
  exact ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one Nat.card_pos.ne').mpr le_rfl).trans
    H.card_subgroup_dvd_card

/-- A subgroup has full ambient p-valuation exactly when it contains a Sylow subgroup. -/
theorem subgroup_valuation_eq_iff_contains_sylow {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    padicValNat p (Nat.card H) = padicValNat p (Nat.card G) ↔
      ∃ S : Sylow p G, (S : Subgroup G) ≤ H := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    let T : Sylow p H := Classical.choice inferInstance
    let K : Subgroup G := (T : Subgroup H).map H.subtype
    have hcard : Nat.card K = p ^ (Nat.card G).factorization p := by
      calc
        Nat.card K = Nat.card T :=
          (Nat.card_congr ((T : Subgroup H).equivMapOfInjective H.subtype Subtype.val_injective).toEquiv).symm
        _ = p ^ (Nat.card G).factorization p := by
          rw [T.card_eq_multiplicity, Nat.factorization_def _ hp, Nat.factorization_def _ hp, h]
    refine ⟨Sylow.ofCard K hcard, ?_⟩
    change K ≤ H
    intro x hx
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.property
  · rintro ⟨S, hS⟩
    apply le_antisymm (subgroup_valuation_le hp H)
    apply (padicValNat_dvd_iff_le_of_ne_one hp.ne_one Nat.card_pos.ne').mp
    rw [← Nat.factorization_def _ hp, ← S.card_eq_multiplicity]
    exact Subgroup.card_dvd_of_le hS

private lemma le_chainNormalizer_iff {G : Type u} [Group G] (H : Subgroup G)
    (C : List (Subgroup G)) :
    H ≤ chainNormalizer C ↔ ∀ Q ∈ C, H ≤ Subgroup.normalizer (Q : Set G) := by
  induction C with
  | nil => simp [chainNormalizer]
  | cons Q C ih =>
    change H ≤ Subgroup.normalizer (Q : Set G) ⊓ chainNormalizer C ↔ _
    rw [le_inf_iff, ih, List.forall_mem_cons]

/-- A Sylow subgroup normalizes a p-chain exactly when the chain consists of subgroups
normal in that same Sylow subgroup. -/
theorem sylow_le_chainNormalizer_iff {G : Type u} [Group G] {p : ℕ}
    (C : List (Subgroup G)) (hC : IsPChain p C) (S : Sylow p G) :
    (S : Subgroup G) ≤ chainNormalizer C ↔
      ∀ Q ∈ C, Q ≤ (S : Subgroup G) ∧ (Q.subgroupOf (S : Subgroup G)).Normal := by
  rw [le_chainNormalizer_iff]
  constructor
  · intro h Q hQ
    have hn := h Q hQ
    have hsup := S.isPGroup'.to_sup_of_normal_right' (hC.2 Q hQ).2 hn
    have hle : Q ≤ (S : Subgroup G) :=
      (le_sup_right : Q ≤ (S : Subgroup G) ⊔ Q).trans_eq (S.is_maximal' hsup le_sup_left)
    exact ⟨hle, (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mpr hn⟩
  · intro h Q hQ
    obtain ⟨hle, hn⟩ := h Q hQ
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hn

private lemma localCount_eq_zero_of_valuation_lt {G : Type u} [Group G] [Finite G]
    {p d : ℕ} (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G)
    (H : Subgroup G) (hd : padicValNat p (Nat.card H) < d) :
    localCount p d P χ H = 0 := by
  unfold localCount
  let : IsEmpty {φ : IrreducibleCharacter H //
      defect p φ = d ∧ InducesToBlock P H φ χ} :=
    ⟨fun φ => (not_le_of_gt hd) (φ.property.1 ▸ Nat.sub_le _ _)⟩
  simp

/-- At defect d, omit any chain whose normalizer has p-valuation below d. -/
theorem alternatingCount_restrict_defect {G : Type u} [Group G] [Finite G]
    (p d : ℕ) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    alternatingCount p d P χ =
      ∑ᶠ C : List (Subgroup G),
        if IsPChain p C ∧ d ≤ padicValNat p (Nat.card (chainNormalizer C)) then
          let H := chainNormalizer C
          (-1 : ℤ)^C.length * (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
        else 0 := by
  unfold alternatingCount
  apply finsum_congr
  intro C
  by_cases hC : IsPChain p C
  · rw [if_pos hC]
    by_cases hd : d ≤ padicValNat p (Nat.card (chainNormalizer C))
    · rw [if_pos ⟨hC, hd⟩]
    · rw [if_neg (fun h => hd h.2)]
      dsimp only
      rw [localCount_eq_zero_of_valuation_lt P χ _ (lt_of_not_ge hd), Nat.cast_zero, mul_zero]
  · rw [if_neg hC, if_neg (fun h => hC h.1)]

/-- Defects above the ambient p-valuation contribute zero, for every block and every chain. -/
theorem alternatingCount_eq_zero_of_valuation_lt {G : Type u} [Group G] [Finite G]
    {p d : ℕ} (hp : p.Prime) (hd : padicValNat p (Nat.card G) < d)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    alternatingCount p d P χ = 0 := by
  rw [alternatingCount_restrict_defect]
  conv_rhs => rw [← finsum_zero (α := List (Subgroup G)) (M := ℤ)]
  apply finsum_congr
  intro C
  rw [if_neg (fun h => (not_le_of_gt hd) (h.2.trans (subgroup_valuation_le hp _)))]

private lemma defect_eq_top_iff {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hpos : 0 < padicValNat p (Nat.card G))
    (H : Subgroup G) (φ : IrreducibleCharacter H) :
    defect p φ = padicValNat p (Nat.card G) ↔
      (∃ S : Sylow p G, (S : Subgroup G) ≤ H) ∧ ¬ p ∣ φ.degree := by
  let : Fact p.Prime := ⟨hp⟩
  have hle := subgroup_valuation_le hp H
  rw [← subgroup_valuation_eq_iff_contains_sylow hp H,
    dvd_iff_padicValNat_ne_zero φ.positive.ne', not_ne_iff]
  unfold defect
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h, hzero⟩
    rw [h, hzero, Nat.sub_zero]

/-- At top defect, only Sylow-containing normalizers and p-prime character degrees contribute. -/
theorem alternatingCount_top_defect {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    alternatingCount p (padicValNat p (Nat.card G)) P χ =
      ∑ᶠ C : List (Subgroup G),
        if IsPChain p C ∧ (∃ S : Sylow p G,
          ∀ Q ∈ C, Q ≤ (S : Subgroup G) ∧ (Q.subgroupOf (S : Subgroup G)).Normal) then
          let H := chainNormalizer C
          (-1 : ℤ)^C.length * (Nat.card H : ℤ) *
            (Nat.card {φ : IrreducibleCharacter H // ¬ p ∣ φ.degree ∧ InducesToBlock P H φ χ} : ℤ)
        else 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < padicValNat p (Nat.card G) :=
    one_le_padicValNat_of_dvd Nat.card_pos.ne' hpG
  unfold alternatingCount
  apply finsum_congr
  intro C
  by_cases hC : IsPChain p C
  · rw [if_pos hC]
    let H := chainNormalizer C
    have hcond : (∃ S : Sylow p G,
        ∀ Q ∈ C, Q ≤ (S : Subgroup G) ∧ (Q.subgroupOf (S : Subgroup G)).Normal) ↔
        ∃ S : Sylow p G, (S : Subgroup G) ≤ H :=
      exists_congr fun S => (sylow_le_chainNormalizer_iff C hC S).symm
    rw [hcond]
    by_cases hS : ∃ S : Sylow p G, (S : Subgroup G) ≤ H
    · rw [if_pos (And.intro hC hS)]
      have heq : ∀ φ : IrreducibleCharacter H,
          (defect p φ = padicValNat p (Nat.card G) ∧ InducesToBlock P H φ χ) ↔
            (¬ p ∣ φ.degree ∧ InducesToBlock P H φ χ) := by
        intro φ
        rw [defect_eq_top_iff hp hpos H φ, and_iff_right hS]
      have hcount : localCount p (padicValNat p (Nat.card G)) P χ H =
          Nat.card {φ : IrreducibleCharacter H // ¬ p ∣ φ.degree ∧ InducesToBlock P H φ χ} := by
        unfold localCount
        exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) heq)
      dsimp only
      rw [hcount]
    · rw [if_neg (fun h => hS h.2)]
      dsimp only
      have hloc : localCount p (padicValNat p (Nat.card G)) P χ H = 0 := by
        unfold localCount
        let : IsEmpty {φ : IrreducibleCharacter H //
            defect p φ = padicValNat p (Nat.card G) ∧ InducesToBlock P H φ χ} :=
          ⟨fun φ => hS ((defect_eq_top_iff hp hpos H φ).mp φ.property.1).1⟩
        simp
      change (-1 : ℤ)^C.length * (Nat.card H : ℤ) *
        (localCount p (padicValNat p (Nat.card G)) P χ H : ℤ) = 0
      rw [hloc, Nat.cast_zero, mul_zero]
  · rw [if_neg hC, if_neg (fun h => hC h.1)]

/-- Top defect only sees chains normal in a Sylow subgroup and degrees prime to p. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      (∑ᶠ C : List (Subgroup G),
        if IsPChain p C ∧ (∃ S : Sylow p G,
          ∀ Q ∈ C, Q ≤ (S : Subgroup G) ∧ (Q.subgroupOf (S : Subgroup G)).Normal) then
          let H := chainNormalizer C
          (-1 : ℤ)^C.length * (Nat.card H : ℤ) *
            (Nat.card {φ : IrreducibleCharacter H // ¬ p ∣ φ.degree ∧ InducesToBlock P H φ χ} : ℤ)
        else 0) = 0

/-- Lower defects only see chain normalizers of p-valuation at least the requested defect. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → p ∣ Nat.card G → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d < padicValNat p (Nat.card G) →
        (∑ᶠ C : List (Subgroup G),
          if IsPChain p C ∧ d ≤ padicValNat p (Nat.card (chainNormalizer C)) then
            let H := chainNormalizer C
            (-1 : ℤ)^C.length * (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
          else 0) = 0

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1.H2 := by
  intro htop hlow G _ _ hnonsolv p hp hpG hcore P hmax hpP χ hχ d
  rcases lt_trichotomy d (padicValNat p (Nat.card G)) with hlt | rfl | hgt
  · rw [alternatingCount_restrict_defect]
    exact hlow G hnonsolv p hp hpG hcore P hmax hpP χ hχ d hlt
  · rw [alternatingCount_top_defect hp hpG]
    exact htop G hnonsolv p hp hpG hcore P hmax hpP χ hχ
  · exact alternatingCount_eq_zero_of_valuation_lt hp hgt P χ

end OMA.R_wp_dade_s_conjecture_R1_H2_R1
