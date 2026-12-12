import OMAStatements.S_mo_138368

-- Reduction mo-138368.R1 of Tarski Monster group with prime 5
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_138368_R1

private theorem index_bound {G : Type} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hexp : ∀ g : G, g ^ 5 = 1)
    {B : ℕ} (hB : ∀ (Q : Type) [Group Q] [Finite Q],
      (∃ x y : Q, Subgroup.closure ({x, y} : Set Q) = ⊤) →
      (∀ q : Q, q ^ 5 = 1) → Nat.card Q ≤ B)
    (M : Subgroup G) [M.FiniteIndex] : M.index ≤ B := by
  let q := QuotientGroup.mk' M.normalCore
  have hgenQ : Subgroup.closure ({q a, q b} : Set (G ⧸ M.normalCore)) = ⊤ := by
    simpa only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton] using
      (congrArg (Subgroup.map q) hgen).trans
        (Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _))
  have hexpQ : ∀ y : G ⧸ M.normalCore, y ^ 5 = 1 := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M.normalCore y
    rw [← map_pow, hexp, map_one]
  exact (Subgroup.index_antitone M.normalCore_le).trans
    (hB (G ⧸ M.normalCore) ⟨q a, q b, hgenQ⟩ hexpQ)

private theorem exists_max_index {G : Type} [Group G] {B : ℕ}
    (hB : ∀ M : Subgroup G, M.FiniteIndex → M.index ≤ B) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∀ M : Subgroup G, M.FiniteIndex → M.index ≤ K.index := by
  let indices : Set ℕ := {n | ∃ M : Subgroup G, M.FiniteIndex ∧ M.index = n}
  have hfinite : indices.Finite := (Set.finite_le_nat B).subset (by
    rintro _ ⟨M, hM, rfl⟩
    exact hB M hM)
  have hnonempty : indices.Nonempty := ⟨1, ⊤, inferInstance, Subgroup.index_top⟩
  obtain ⟨_, ⟨K, hK, rfl⟩, hmax⟩ := indices.exists_max_image id hfinite hnonempty
  exact ⟨K, hK, fun M hM => hmax _ ⟨M, hM, rfl⟩⟩

private theorem card_of_cyclic_exp_five {G : Type} [Group G]
    (K : Subgroup G) (hK : K ≠ ⊥) (hcyc : IsCyclic K) (hexp : ∀ g : G, g ^ 5 = 1) :
    Nat.card K = 5 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hcard : Nat.card K = orderOf g := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  have hg1 : g ≠ 1 := by
    intro he
    apply hK
    exact Subgroup.card_eq_one.mp (by simp [hcard, he])
  have hg5 : g ^ 5 = 1 := Subtype.ext (hexp g)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact hcard.trans (orderOf_eq_prime hg5 hg1)

/-- Construct a two-generated infinite group of exponent five in which each subgroup
is cyclic or has finite index. -/
def H1 : Prop :=
  ∃ (G : Type) (group : Group G),
    letI : Group G := group
    Infinite G ∧ (∀ g : G, g ^ 5 = 1) ∧
      (∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤) ∧
      ∀ K : Subgroup G, IsCyclic K ∨ K.FiniteIndex

/-- The two-generator exponent-five case of the restricted Burnside theorem.
Source: https://www.mathnet.ru/eng/im1104 -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G],
    (∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤) →
    (∀ g : G, g ^ 5 = 1) → Nat.card G ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_mo_138368.main := by
  rintro ⟨G, group, hInf, hexp, ⟨a, b, hgen⟩, hsub⟩ ⟨B, hB⟩
  let _ : Group G := group
  obtain ⟨K, hK, hmax⟩ := exists_max_index fun M hM => @index_bound G group a b hgen hexp B hB M hM
  have hinfK : Infinite K := not_finite_iff_infinite.mp fun hfin =>
    (not_finite_iff_infinite.mpr hInf) ((K.finite_iff_finite_and_finiteIndex).mpr ⟨hfin, hK⟩)
  refine ⟨K, inferInstance, hinfK, fun L hLbot hLtop => ?_⟩
  let M := L.map K.subtype
  let e := L.equivMapOfInjective K.subtype K.subtype_injective
  have hcyc : IsCyclic L := by
    rcases hsub M with hM | hM
    · exact e.isCyclic.mpr hM
    · exfalso
      have hrel : M.relIndex K = L.index :=
        congrArg Subgroup.index (Subgroup.comap_map_eq_self_of_injective K.subtype_injective L)
      have hmul : L.index * K.index = M.index := by
        rw [← Subgroup.relIndex_mul_index (L.map_subtype_le (H := K)), hrel]
      have hLfin : Finite (K ⧸ L) := L.index_ne_zero_iff_finite.mp fun hz =>
        hM.index_ne_zero (by simp [← hmul, hz])
      have hlt : 1 < L.index := L.one_lt_index_of_ne_top hLtop
      have hpos : 0 < K.index := Nat.pos_of_ne_zero hK.index_ne_zero
      have hstrict : K.index < M.index := by
        simpa only [one_mul, hmul] using Nat.mul_lt_mul_of_pos_right hlt hpos
      exact (not_lt_of_ge (hmax M hM)) hstrict
  exact card_of_cyclic_exp_five L hLbot hcyc fun g => Subtype.ext (hexp g)

end OMA.R_mo_138368_R1
