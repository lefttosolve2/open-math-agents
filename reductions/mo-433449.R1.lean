import OMAStatements.S_mo_433449

-- Credit: @para1lel
-- Compare with A₇. Once all larger groups are below this benchmark, only
-- finitely many ratios of subgroup-isomorphism counts can improve on it.

namespace OMA.R_mo_433449_R1

open OMA.S_mo_433449

/-- The graph of a subgroup isomorphism determines both subgroups and the map. -/
private theorem exists_graph_injection (G : Type) [Group G] :
    ∃ graph : SubIso G → Set (G × G), Function.Injective graph := by
  let graph (t : SubIso G) : Set (G × G) :=
    {p | ∃ x : t.1, p = ((x : G), (t.2.2 x : G))}
  refine ⟨graph, ?_⟩
  rintro ⟨A, B, f⟩ ⟨C, D, g⟩ h
  have dom (t : SubIso G) (x : G) : x ∈ t.1 ↔ ∃ y : G, (x, y) ∈ graph t := by
    constructor
    · intro hx
      exact ⟨(t.2.2 ⟨x, hx⟩ : G), ⟨⟨x, hx⟩, rfl⟩⟩
    · rintro ⟨y, z, hz⟩
      have hx : x = (z : G) := congrArg Prod.fst hz
      rw [hx]
      exact z.property
  have codom (t : SubIso G) (y : G) : y ∈ t.2.1 ↔ ∃ x : G, (x, y) ∈ graph t := by
    constructor
    · intro hy
      refine ⟨(t.2.2.symm ⟨y, hy⟩ : G), ⟨t.2.2.symm ⟨y, hy⟩, ?_⟩⟩
      simp
    · rintro ⟨x, z, hz⟩
      have hy : y = (t.2.2 z : G) := congrArg Prod.snd hz
      rw [hy]
      exact (t.2.2 z).property
  have hAC : A = C := by
    ext x
    exact (dom ⟨A, B, f⟩ x).trans <| h ▸ (dom ⟨C, D, g⟩ x).symm
  have hBD : B = D := by
    ext y
    exact (codom ⟨A, B, f⟩ y).trans <| h ▸ (codom ⟨C, D, g⟩ y).symm
  subst C
  subst D
  have hfg : f = g := by
    ext x
    have hx : ((x : G), (f x : G)) ∈ graph ⟨A, B, f⟩ := ⟨x, rfl⟩
    rw [h] at hx
    obtain ⟨z, hz⟩ := hx
    have hz' : x = z := Subtype.ext (congrArg Prod.fst hz)
    subst z
    exact congrArg Prod.snd hz
  subst g
  rfl

private theorem homogeneity_lt_one {G : Type} [Group G] [Finite G]
    (t : SubIso G) (ht : ¬ Extends t) : homogeneity G < 1 := by
  obtain ⟨graph, hgraph⟩ := exists_graph_injection G
  letI : Finite (SubIso G) := Finite.of_injective graph hgraph
  letI : Nonempty (SubIso G) := ⟨t⟩
  have hpos : (0 : ℚ) < Nat.card (SubIso G) := by exact_mod_cast Nat.card_pos
  have hlt : (Nat.card {s : SubIso G // Extends s} : ℚ) < Nat.card (SubIso G) := by
    exact_mod_cast Finite.card_subtype_lt ht
  exact (div_lt_iff₀ hpos).2 (by simpa only [one_mul] using hlt)

private theorem card_subIso_le (G : Type) [Group G] [Finite G] :
    Nat.card (SubIso G) ≤ 2 ^ (Nat.card G * Nat.card G) := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨graph, hgraph⟩ := exists_graph_injection G
  have hle := Nat.card_le_card_of_injective graph hgraph
  have hcard : Nat.card (Set (G × G)) = 2 ^ (Nat.card G * Nat.card G) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_prod]
  exact hle.trans_eq hcard

/-- The alternating group on seven letters has a subgroup isomorphism that
does not extend to an automorphism of the ambient group. -/
def H1 : Prop := ∃ t : SubIso (alternatingGroup (Fin 7)), ¬ Extends t

/-- For sufficiently large finite simple groups with homogeneity less than one,
the homogeneity is at most that of the alternating group on seven letters. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G →
    N < Nat.card G → homogeneity G < 1 → homogeneity G ≤ homogeneity (alternatingGroup (Fin 7))

theorem main : H1 → H2 → type_of% @OMA.S_mo_433449.main := by
  classical
  rintro ⟨t, ht⟩ ⟨N, hN⟩
  let A := alternatingGroup (Fin 7)
  have hA : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hAlt : homogeneity A < 1 := homogeneity_lt_one t ht
  let M := max N (Nat.card A)
  let S : Set ℚ := {q | ∃ (G : Type) (group : Group G) (_ : Finite G),
    @IsSimpleGroup G group ∧ Nat.card G ≤ M ∧ @homogeneity G group < 1 ∧
      q = @homogeneity G group}
  have hAmem : homogeneity A ∈ S :=
    ⟨A, inferInstance, inferInstance, hA, le_max_right _ _, hAlt, rfl⟩
  have hfinite : S.Finite := by
    let B := 2 ^ (M * M)
    let ratio (p : Fin (B + 1) × Fin (B + 1)) : ℚ := (p.1.val : ℚ) / p.2.val
    apply (Set.finite_range ratio).subset
    rintro q ⟨G, group, finite, _, hG, _, rfl⟩
    letI : Group G := group
    letI : Finite G := finite
    have hden : Nat.card (SubIso G) ≤ B :=
      (card_subIso_le G).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hG hG))
    obtain ⟨graph, hgraph⟩ := exists_graph_injection G
    letI : Finite (SubIso G) := Finite.of_injective graph hgraph
    have hnum : Nat.card {s : SubIso G // Extends s} ≤ B :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hden
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hnum⟩, ⟨_, Nat.lt_succ_of_le hden⟩⟩, rfl⟩
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image S id hfinite ⟨homogeneity A, hAmem⟩
  obtain ⟨G₀, group, finite, simple, _, hlt, rfl⟩ := hq
  refine ⟨G₀, group, finite, simple, hlt, ?_⟩
  intro G _ hG hs hltG
  by_cases hsmall : Nat.card G ≤ M
  · exact hmax (homogeneity G) ⟨G, inferInstance, hG, hs, hsmall, hltG, rfl⟩
  · exact (hN G hG hs ((le_max_left _ _).trans_lt (lt_of_not_ge hsmall)) hltG).trans
      (hmax (homogeneity A) hAmem)

end OMA.R_mo_433449_R1
