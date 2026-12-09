import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1
import Mathlib

/-!
For EC1 a colour permutation can be absorbed into the four block labels.
In EC2 and EC3 the absorption lemmas yield a monochromatic cycle.
The EC3 argument uses the near-quarter sizes of the two smaller reduced blocks.

The regularity, reduced graph, and host transfer arguments are from
`Erdos556.erdos_556.variants.benevides_skokan_large_even.R3.H4` (@fqlx).
The absorption arguments are from
`Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H2` (@tgg6956g2z-bot)
and `Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3` (@fqlx).

Sources are Benevides and Skokan, The 3-colored Ramsey number of even cycles,
J. Combin. Theory Ser. B 99 (2009), 690–708, and Letzter,
An improvement on Łuczak's connected matchings method.
The regularity and cycle embedding arguments also use work by @bmander
and @green-notes, respectively.
-/

section

/-
Simultaneous regularity for the large even cycle Ramsey number.

A refinement for one graph gains at least ε⁵/4 of its energy and loses at most ε⁵/25
of the other graph's energy. Iterating the sum gives a common equipartition. Since
the three densities sum to one on disjoint nonempty sets, two regular colours
suffice for a common exceptional set and all three colours. In the EC2 alternative,
passing from unweighted cluster deficits to vertex deficits costs a factor of four.
Portions of the energy argument adapt Mathlib's Regularity/Chunk.lean, Increment.lean and
Lemma.lean. Copyright (c) 2021–2022 Yaël Dillies, Bhavik Mehta. Apache License 2.0.
-/

namespace CommonRegularity

section Energy
open Finpartition Finset Fintype Rel Nat SimpleGraph SzemerediRegularity Function
open scoped SzemerediRegularity.Positivity

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
  {hP : P.IsEquipartition} {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ}
  {U V : Finset α} {hU : U ∈ P.parts} {𝒜 : Finset (Finset α)} {s : Finset α}
private theorem lowerSize (h𝒜 : 𝒜 ⊆ (chunk hP G ε hU).parts) (a : s ∈ 𝒜) :
    (#𝒜 : ℝ) * #s * ((card α / stepBound #P.parts : ℕ) / ((card α / stepBound #P.parts : ℕ) + 1)) ≤ #(𝒜.sup id) := by
  rw [mul_div_assoc', div_le_iff₀ coe_m_add_one_pos, mul_right_comm]
  gcongr
  · rw [← (ofSubset _ h𝒜 rfl).sum_card_parts, ofSubset_parts, ← cast_mul, cast_le]
    exact card_nsmul_le_sum _ _ _ fun x b => m_le_card_of_mem_chunk_parts <| h𝒜 b
  · exact mod_cast card_le_m_add_one_of_mem_chunk_parts (h𝒜 a)

private theorem sizeRatio [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts <= card α) (hPε : ↑100 <= ↑4 ^ #P.parts * ε ^ 5) :
    ↑1 - ε ^ 5 / ↑50 ≤ ((card α / stepBound #P.parts : ℕ) / ((card α / stepBound #P.parts : ℕ) + 1 : ℝ)) ^ 2 := by
  have : ((card α / stepBound #P.parts : ℕ) : ℝ) / ((card α / stepBound #P.parts : ℕ) + 1) = 1 - 1 / ((card α / stepBound #P.parts : ℕ) + 1) := by
    rw [one_sub_div coe_m_add_one_pos.ne', add_sub_cancel_right]
  rw [this, sub_sq, one_pow, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_right <| sq_nonneg _)
  rw [sub_le_sub_iff_left, ← le_div_iff₀' (show (0 : ℝ) < 2 by simp), div_div,
    one_div_le coe_m_add_one_pos, one_div_div]
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    norm_num
    apply hundred_div_ε_pow_five_le_m hPα hPε
  sz_positivity

variable (H : SimpleGraph α) [DecidableRel H.Adj]
private theorem densityAverage [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts <= card α) (hPε : ↑100 <= ↑4 ^ #P.parts * ε ^ 5)
    {c : U ∈ P.parts} {d : V ∈ P.parts} {A B : Finset (Finset α)}
    (a : A ⊆ (chunk hP G ε c).parts) (b : B ⊆ (chunk hP G ε d).parts) :
    (H.edgeDensity (A.biUnion id) (B.biUnion id)) - ε ^ 5 / 50 ≤
    (∑ ab ∈ A.product B, (H.edgeDensity ab.1 ab.2 : ℝ)) / (#A * #B) := by
  have : ↑(H.edgeDensity (A.biUnion id) (B.biUnion id)) - ε ^ 5 / ↑50 ≤
      (↑1 - ε ^ 5 / 50) * H.edgeDensity (A.biUnion id) (B.biUnion id) := by
    rw [sub_mul, one_mul, sub_le_sub_iff_left]
    refine mul_le_of_le_one_right (by sz_positivity) ?_
    exact mod_cast H.edgeDensity_le_one _ _
  refine this.trans ?_
  conv_rhs =>
    simp only [SimpleGraph.edgeDensity_def, sum_div, Rat.cast_div, div_div]
  conv_lhs =>
    rw [SimpleGraph.edgeDensity_def, SimpleGraph.interedges, ← sup_eq_biUnion, ← sup_eq_biUnion,
      Rel.card_interedges_finpartition _ (ofSubset _ a rfl) (ofSubset _ b rfl), ofSubset_parts,
      ofSubset_parts]
    simp only [cast_sum, sum_div, mul_sum, Rat.cast_sum, Rat.cast_div,
      mul_div_left_comm ((1 : ℝ) - _)]
  push_cast
  apply sum_le_sum
  simp only [and_imp, Prod.forall, mem_product]
  rintro x y hx hy
  rw [mul_mul_mul_comm, mul_comm (#x : ℝ), mul_comm (#y : ℝ), le_div_iff₀, mul_assoc]
  · refine mul_le_of_le_one_right (cast_nonneg _) ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_assoc]
    refine div_le_one_of_le₀ ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right (sizeRatio hPα hPε) ?_).trans ?_
    · exact_mod_cast _root_.zero_le
    rw [sq, mul_mul_mul_comm, mul_comm (((card α / stepBound #P.parts : ℕ) : ℝ) / _), mul_comm (((card α / stepBound #P.parts : ℕ) : ℝ) / _)]
    gcongr
    · apply lowerSize a hx
    · apply lowerSize b hy
  refine mul_pos (mul_pos ?_ ?_) (mul_pos ?_ ?_) <;> rw [cast_pos, Finset.card_pos]
  exacts [⟨_, hx⟩, nonempty_of_mem_parts _ (a hx), ⟨_, hy⟩, nonempty_of_mem_parts _ (b hy)]

private theorem squareAverage [Nonempty α] (hP)
    (hPα : #P.parts * 16 ^ #P.parts <= card α) (hPε : ↑100 <= ↑4 ^ #P.parts * ε ^ 5)
    (c : U ∈ P.parts) (d : V ∈ P.parts) :
    (H.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / ↑25 ≤
    ((∑ ab ∈ (chunk hP G ε c).parts.product (chunk hP G ε d).parts,
      (H.edgeDensity ab.1 ab.2 : ℝ)) / ↑16 ^ #P.parts) ^ 2 := by
  obtain hGε | hGε := le_total (H.edgeDensity U V : ℝ) (ε ^ 5 / 50)
  · refine (sub_nonpos_of_le <| (sq_le ?_ ?_).trans <| hGε.trans ?_).trans (sq_nonneg _)
    · exact mod_cast H.edgeDensity_nonneg _ _
    · exact mod_cast H.edgeDensity_le_one _ _
    · exact div_le_div_of_nonneg_left (by sz_positivity) (by simp) (by norm_num)
  rw [← sub_nonneg] at hGε
  have : 0 ≤ ε := by sz_positivity
  calc
    _ = H.edgeDensity U V ^ 2 - 1 * ε ^ 5 / 25 + 0 ^ 10 / 2500 := by ring
    _ ≤ H.edgeDensity U V ^ 2 - H.edgeDensity U V * ε ^ 5 / 25 + ε ^ 10 / 2500 := by
      gcongr; exact mod_cast H.edgeDensity_le_one ..
    _ = (H.edgeDensity U V - ε ^ 5 / 50) ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      have a := Subset.refl (chunk hP G ε c).parts
      have b := Subset.refl (chunk hP G ε d).parts
      refine (le_trans ?_ <| densityAverage H hPα hPε a b).trans ?_
      · rw [biUnion_parts, biUnion_parts]
      · rw [card_chunk (m_pos hPα).ne', card_chunk (m_pos hPα).ne', ← cast_mul, ← mul_pow, cast_pow]
        norm_cast

theorem cross_chunk [Nonempty α] (hPα : #P.parts * 16 ^ #P.parts <= card α)
    (hPε : ↑100 <= ↑4 ^ #P.parts * ε ^ 5) (a : U ∈ P.parts) (b : V ∈ P.parts) :
    (H.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / ↑25 ≤
    (∑ ab ∈ (chunk hP G ε a).parts.product (chunk hP G ε b).parts,
      (H.edgeDensity ab.1 ab.2 : ℝ) ^ 2) / ↑16 ^ #P.parts := by
  apply (squareAverage H (G := G) (hP := hP) hPα hPε a b).trans
  have key : (16 : ℝ) ^ #P.parts = #((chunk hP G ε a).parts ×ˢ (chunk hP G ε b).parts) := by
    rw [card_product, cast_mul, card_chunk (m_pos hPα).ne', card_chunk (m_pos hPα).ne', ←
      cast_mul, ← mul_pow]; norm_cast
  simp_rw [key]
  convert! sum_div_card_sq_le_sum_sq_div_card (α := ℝ)

private theorem distinctPairs_increment :
    P.parts.offDiag.attach.biUnion (fun x : {x // x ∈ P.parts.offDiag} =>
        (chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts) ⊆ (increment hP G ε).parts.offDiag := by
  rintro ⟨d, e⟩
  simp only [increment, mem_offDiag, bind_parts, mem_biUnion, Prod.exists,
    mem_product, mem_attach, true_and, Subtype.exists, and_imp,
    mem_offDiag, forall_exists_index, Ne]
  refine fun U V a b c => ⟨⟨_, a.1, b⟩, ⟨_, a.2.1, c⟩, ?_⟩
  rintro rfl
  obtain ⟨i, hi⟩ := nonempty_of_mem_parts _ b
  exact a.2.2 (P.disjoint.elim_finset a.1 a.2.1 i (Finpartition.le _ b hi) <|
    Finpartition.le _ c hi)

private lemma pairwiseDisjoint_distinctPairs :
    (P.parts.offDiag.attach : Set {x // x ∈ P.parts.offDiag}).PairwiseDisjoint
      (fun x : {x // x ∈ P.parts.offDiag} =>
        (chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts) := by
  simp +unfoldPartialApp only [Set.PairwiseDisjoint,
    Function.onFun, Finset.disjoint_left, mem_product]
  rintro ⟨⟨s₁, s₂⟩, hs⟩ _ ⟨⟨t₁, t₂⟩, ht⟩ _ hst ⟨u, v⟩ huv₁ huv₂
  rw [mem_offDiag] at hs ht
  obtain ⟨a, c⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.1
  obtain ⟨b, d⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.2
  exact hst <| Subtype.ext <| Prod.ext
    (P.disjoint.elim_finset hs.1 ht.1 a (Finpartition.le _ huv₁.1 c) <|
      Finpartition.le _ huv₂.1 c) <|
        P.disjoint.elim_finset hs.2.1 ht.2.1 b (Finpartition.le _ huv₁.2 d) <|
          Finpartition.le _ huv₂.2 d

/-- Refining for graph G costs at most ε⁵/25 of the energy of a second graph H. -/
theorem cross_energy [Nonempty α]
    (hPε : 100 <= 4 ^ #P.parts * ε ^ 5) (hPα : #P.parts * 16 ^ #P.parts <= card α)
    (b : ¬P.IsUniform G ε) :
    (P.energy H : ℝ) - ε ^ 5 / 25 ≤ (increment hP G ε).energy H := by
  have c := (nonempty_of_not_uniform b).card_pos
  have d : (0 : ℝ) < #P.parts := by exact_mod_cast c
  have hε' := eps_pow_five_pos hPε
  have e : (#P.parts.offDiag : ℝ) ≤ (#P.parts : ℝ)^2 := by
    exact_mod_cast (show #P.parts.offDiag ≤ #P.parts^2 by rw [offDiag_card, sq]; omega)
  calc
    _ = (∑ x ∈ P.parts.offDiag, (H.edgeDensity x.1 x.2 : ℝ) ^ 2 -
          (#P.parts : ℝ) ^ 2 * (ε ^ 5 / 25)) / #P.parts ^ 2 := by
        rw [coe_energy, sub_div, mul_div_cancel_left₀]; positivity
    _ ≤ (∑ x ∈ P.parts.offDiag.attach, (∑ i ∈ ((chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts),
          H.edgeDensity i.1 i.2 ^ 2 : ℝ) / 16 ^ #P.parts) / #P.parts ^ 2 := by
        gcongr
        calc
          _ ≤ (∑ x ∈ P.parts.offDiag, (H.edgeDensity x.1 x.2 : ℝ)^2) -
                #P.parts.offDiag * (ε^5/25) := by gcongr
          _ = ∑ x ∈ P.parts.offDiag.attach, ((H.edgeDensity x.val.1 x.val.2 : ℝ)^2 -
                ε^5/25) := by
                rw [sum_attach P.parts.offDiag (fun x => (H.edgeDensity x.1 x.2 : ℝ)^2 - ε^5/25),
                  sum_sub_distrib, sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun x _ => cross_chunk H hPα hPε _ _
    _ = (∑ x ∈ P.parts.offDiag.attach, ∑ i ∈ ((chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts),
          H.edgeDensity i.1 i.2 ^ 2 : ℝ) / #(increment hP G ε).parts ^ 2 := by
        rw [card_increment hPα b, coe_stepBound, mul_pow, pow_right_comm,
          div_mul_eq_div_div_swap, ← sum_div]; norm_num
    _ ≤ _ := by
        rw [coe_energy]
        gcongr
        rw [← sum_biUnion pairwiseDisjoint_distinctPairs]
        exact sum_le_sum_of_subset_of_nonneg distinctPairs_increment fun i _ _ => sq_nonneg _

/-- One equipartition works simultaneously for two graphs, with a bound independent of the graphs. -/
theorem simultaneous_equipartition (η : ℝ) (hη : 0 < η) (hη₁ : η <= 1) (l : ℕ) :
    ∃ M : ℕ, ∀ {X : Type*} [Fintype X] [DecidableEq X] (G H : SimpleGraph X)
      [DecidableRel G.Adj] [DecidableRel H.Adj], M ≤ Fintype.card X →
      ∃ P : Finpartition (Finset.univ : Finset X), P.IsEquipartition ∧
        l ≤ #P.parts ∧ #P.parts ≤ M ∧ P.IsUniform G η ∧ P.IsUniform H η := by
  let t := initialBound η l
  obtain ⟨r, C⟩ := exists_nat_gt (10 / η^5)
  let K := stepBound^[r] t
  refine ⟨K * 16^K, ?_⟩
  intro X _ _ G H _ _ x
  have y : t ≤ K := by
    exact (monotone_iterate_of_id_le le_stepBound (Nat.zero_le r) t)
  have n : K ≤ K * 16^K := Nat.le_mul_of_pos_right _ (by positivity)
  have A : 0 < t := initialBound_pos _ _
  have : Nonempty X := Fintype.card_pos_iff.mp (A.trans_le (y.trans (n.trans x)))
  obtain ⟨start, heq, m⟩ := exists_equipartition_card_eq (univ : Finset X) A.ne'
    (by simpa using y.trans (n.trans x))
  let k := fun P : Finpartition (univ : Finset X) => P.IsUniform G η ∧ P.IsUniform H η
  have iter : ∀ i ≤ r, ∃ P : Finpartition (univ : Finset X), P.IsEquipartition ∧
      t ≤ #P.parts ∧ #P.parts ≤ stepBound^[i] t ∧
      (k P ∨ η^5/5 * i ≤ (P.energy G : ℝ) + P.energy H) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨start, heq, m.ge, m.le, Or.inr ?_⟩
      simp only [Nat.cast_zero, mul_zero]
      exact add_nonneg (by exact_mod_cast start.energy_nonneg G) (by exact_mod_cast start.energy_nonneg H)
    | succ i E =>
      intro hi
      obtain ⟨P, g, d, f, q⟩ := E (by omega)
      by_cases done : k P
      · exact ⟨P, g, d, f.trans (monotone_iterate_of_id_le le_stepBound (Nat.le_succ i) t), Or.inl done⟩
      have B := q.resolve_left done
      have j : #P.parts ≤ K := f.trans (monotone_iterate_of_id_le le_stepBound (by omega : i ≤ r) t)
      have a : #P.parts * 16 ^ #P.parts ≤ Fintype.card X :=
        (Nat.mul_le_mul j (Nat.pow_le_pow_right (by decide) j)).trans x
      have b : (100 : ℝ) ≤ 4 ^ #P.parts * η^5 :=
        (hundred_lt_pow_initialBound_mul hη l).le.trans
          (mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) d) (by positivity))
      have e : 7 ≤ #P.parts := (seven_le_initialBound η l).trans d
      have bounds (J : SimpleGraph X) [DecidableRel J.Adj] (v : ¬P.IsUniform J η) :
          t ≤ #(increment g J η).parts ∧ #(increment g J η).parts ≤ stepBound^[i+1] t := by
        rw [card_increment a v, Function.iterate_succ_apply']
        exact ⟨d.trans (le_stepBound _), stepBound_mono f⟩
      have z := pow_pos hη 5
      by_cases hG : P.IsUniform G η
      · have w : ¬P.IsUniform H η := fun h => done ⟨hG,h⟩
        obtain ⟨s,u⟩ := bounds H w
        refine ⟨_, increment_isEquipartition g H η, s, u, Or.inr ?_⟩
        have o := energy_increment g e b a w hη.le hη₁
        have p := cross_energy G (hP := g) b a w
        rw [Nat.cast_succ, mul_add, mul_one]
        linarith
      · obtain ⟨s,u⟩ := bounds G hG
        refine ⟨_, increment_isEquipartition g G η, s, u, Or.inr ?_⟩
        have o := energy_increment g e b a hG hη.le hη₁
        have p := cross_energy H (hP := g) b a hG
        rw [Nat.cast_succ, mul_add, mul_one]
        linarith
  obtain ⟨P, g, s, u, q⟩ := iter r le_rfl
  refine ⟨P, g, (le_initialBound η l).trans s, u.trans n, q.resolve_right ?_⟩
  intro B
  have hg : (P.energy G : ℝ) ≤ 1 := by exact_mod_cast P.energy_le_one G
  have F : (P.energy H : ℝ) ≤ 1 := by exact_mod_cast P.energy_le_one H
  have D := (div_lt_iff₀ (pow_pos hη 5)).mp C
  linarith

end Energy

section Joint
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V)
  [∀ i, DecidableRel (c i).Adj]

theorem density_sum (l : (⊤ : SimpleGraph V).IsEdgeColouring c) {s t : Finset V} (o : s.Nonempty) (p : t.Nonempty)
    (g : Disjoint s t) :
    (c 0).edgeDensity s t + (c 1).edgeDensity s t + (c 2).edgeDensity s t = 1 := by
  let E := fun i => (c i).interedges s t
  have d {i j : Fin 3} (f : i ≠ j) : Disjoint (E i) (E j) := by
    apply Finset.disjoint_left.mpr
    intro e hi n
    exact SimpleGraph.disjoint_left.mp (l.2 _ _ f) _ _
      (((c i).mem_interedges_iff).mp hi).2.2 (((c j).mem_interedges_iff).mp n).2.2
  have q : E 0 ∪ E 1 ∪ E 2 = s ×ˢ t := by
    ext e
    simp only [E, Finset.mem_union, SimpleGraph.mem_interedges_iff, Finset.mem_product]
    constructor
    · rintro ((h | h) | h) <;> exact ⟨h.1, h.2.1⟩
    · rintro ⟨a, b⟩
      have k : (⊤ : SimpleGraph V).Adj e.1 e.2 := g.forall_ne_finset a b
      rw [l.1, SimpleGraph.iSup_adj] at k
      obtain ⟨i, hi⟩ := k
      fin_cases i
      · exact Or.inl (Or.inl ⟨a, b, hi⟩)
      · exact Or.inl (Or.inr ⟨a, b, hi⟩)
      · exact Or.inr ⟨a, b, hi⟩
  have m := congrArg Finset.card q
  have hd₂ : Disjoint (E 0 ∪ E 1) (E 2) := disjoint_sup_left.mpr ⟨d (by decide), d (by decide)⟩
  rw [Finset.card_union_of_disjoint hd₂,
    Finset.card_union_of_disjoint (d (i := 0) (j := 1) (by decide)), Finset.card_product] at m
  simp only [SimpleGraph.edgeDensity_def, ← add_div]
  apply (div_eq_one_iff_eq (mul_ne_zero (by exact_mod_cast o.card_pos.ne')
    (by exact_mod_cast p.card_pos.ne'))).mpr
  exact_mod_cast m

theorem third_uniform (j : (⊤ : SimpleGraph V).IsEdgeColouring c) {s t : Finset V} (h : s.Nonempty) (i : t.Nonempty)
    (d : Disjoint s t) {ε : ℝ}
    (h₀ : (c 0).IsUniform ε s t) (h₁ : (c 1).IsUniform ε s t) :
    (c 2).IsUniform (2 * ε) s t := by
  intro a e b f k l
  have hε := h₀.pos
  have hs₀ : (s.card : ℝ) * ε ≤ a.card := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hε.le]
  have ht₀ : (t.card : ℝ) * ε ≤ b.card := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) hε.le]
  have ha₀ : a.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (by exact_mod_cast h.card_pos) hε).trans_le hs₀)
  have hb₀ : b.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (by exact_mod_cast i.card_pos) hε).trans_le ht₀)
  have total (x y : Finset V) (m : x.Nonempty) (n : y.Nonempty) (g : Disjoint x y) :
      ((c 0).edgeDensity x y : ℝ) + (c 1).edgeDensity x y + (c 2).edgeDensity x y = 1 := by
    exact_mod_cast density_sum c j m n g
  have ht₁ := total s t h i d
  have ht₂ := total a b ha₀ hb₀ (d.mono e f)
  obtain ⟨hl₀, hu₀⟩ := abs_lt.mp (h₀ e f hs₀ ht₀)
  obtain ⟨hl₁, hu₁⟩ := abs_lt.mp (h₁ e f hs₀ ht₀)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Outside one exceptional set of at most 2ε of the ordered pairs of distinct clusters,
all three colours are 2ε-regular and some colour has density at least 1/3. -/
theorem joint_pairs (f : (⊤ : SimpleGraph V).IsEdgeColouring c) {A : Finset V} (P : Finpartition A) {ε : ℝ}
    (h₀ : P.IsUniform (c 0) ε) (h₁ : P.IsUniform (c 1) ε) :
    ∃ b ⊆ P.parts.offDiag, (b.card : ℝ) ≤ (P.parts.offDiag.card : ℝ) * (2 * ε) ∧
      ∀ x ∈ P.parts.offDiag, x ∉ b →
        (∀ i, (c i).IsUniform (2 * ε) x.1 x.2) ∧
        ∃ i, (1 / 3 : ℚ) ≤ (c i).edgeDensity x.1 x.2 := by
  classical
  let b := P.nonUniforms (c 0) ε ∪ P.nonUniforms (c 1) ε
  refine ⟨b, Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..), ?_, ?_⟩
  · have m : P.parts.offDiag.card = P.parts.card * (P.parts.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have n : (b.card : ℝ) ≤ (P.nonUniforms (c 0) ε).card + ((P.nonUniforms (c 1) ε).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (P.nonUniforms (c 0) ε) (P.nonUniforms (c 1) ε)
    rw [Finpartition.IsUniform, ← m] at h₀ h₁
    linarith
  · intro x l d
    obtain ⟨hx₀, hx₁, e⟩ := Finset.mem_offDiag.mp l
    have good (i : Fin 3) (hi : x ∉ P.nonUniforms (c i) ε) : (c i).IsUniform ε x.1 x.2 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨l,h⟩)
    have g₀ := good 0 (fun h => d (Finset.mem_union_left _ h))
    have g₁ := good 1 (fun h => d (Finset.mem_union_right _ h))
    have j := P.nonempty_of_mem_parts hx₀
    have k := P.nonempty_of_mem_parts hx₁
    have g := P.disjoint hx₀ hx₁ e
    constructor
    · intro i
      fin_cases i
      · exact g₀.mono (by linarith [g₀.pos])
      · exact g₁.mono (by linarith [g₁.pos])
      · exact third_uniform c f j k g g₀ g₁
    · by_contra! h
      linarith [density_sum c f j k g, h 0, h 1, h 2]

end Joint

section Lift
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)

/-- A near-monochromatic unweighted block of clusters pulls back to a near-monochromatic
block of vertices. The factor four covers the difference of one between cluster sizes. -/
theorem lift_density (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset (Finset V)} (p : A ⊆ P.parts) (q : B ⊆ P.parts)
    {w : ℕ} (hw : ∀ X ∈ P.parts, w <= #X ∧ #X <= 2 * w)
    {α : ℝ} (hα : 0 <= α)
    (h : ∑ k ∈ A ×ˢ B, (1 - (G.edgeDensity k.1 k.2 : ℝ)) <=
      α / 4 * A.card * B.card) :
    (1 - α) * ((A.sup id).card : ℝ) * (B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  let X := A.sup id
  let Y := B.sup id
  let Q := P.ofSubset p rfl
  let R := P.ofSubset q rfl
  let c := fun x y : V => ¬ G.Adj x y
  have m (a b : Finset V) (o : a ∈ P.parts) (v : b ∈ P.parts) :
      ((Rel.interedges c a b).card : ℝ) ≤ (1 - (G.edgeDensity a b : ℝ)) * (4 * (w:ℝ)^2) := by
    have hsum := Rel.card_interedges_add_card_interedges_compl G.Adj a b
    have l : ((G.interedges a b).card : ℝ) + (Rel.interedges c a b).card =
        (a.card : ℝ) * b.card := by exact_mod_cast hsum
    have t : (a.card : ℝ) * b.card ≠ 0 := mul_ne_zero
      (by exact_mod_cast (P.nonempty_of_mem_parts o).card_pos.ne')
      (by exact_mod_cast (P.nonempty_of_mem_parts v).card_pos.ne')
    have r : (G.edgeDensity a b : ℝ) * (a.card * (b.card : ℝ)) = (G.interedges a b).card := by
      rw [edgeDensity_def]; push_cast; exact div_mul_cancel₀ _ t
    have i : (a.card : ℝ) * b.card ≤ (2 * (w:ℝ)) * (2 * w) := by
      gcongr
      · exact_mod_cast (hw a o).2
      · exact_mod_cast (hw b v).2
    calc
      _ = (1 - (G.edgeDensity a b : ℝ)) * (a.card * (b.card : ℝ)) := by linarith only [r, l]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [i])
        (sub_nonneg.mpr (by exact_mod_cast G.edgeDensity_le_one a b))
  have count : (Rel.interedges c X Y).card =
      ∑ k ∈ A ×ˢ B, (Rel.interedges c k.1 k.2).card := by
    exact Rel.card_interedges_finpartition c Q R
  have lower (C : Finset (Finset V)) (u : C ⊆ P.parts) :
      C.card * w ≤ (C.sup id).card := by
    rw [← (P.ofSubset u rfl).sum_card_parts]
    simpa using (Finset.sum_le_sum (s := C) (f := fun _ => w) (g := Finset.card)
      fun a o => (hw a (u o)).1)
  have size : ((A.card : ℝ) * w) * (B.card * (w : ℝ)) ≤ (X.card : ℝ) * Y.card := by
    gcongr
    · exact_mod_cast lower A p
    · exact_mod_cast lower B q
  have d : ((Rel.interedges c X Y).card : ℝ) ≤ α * X.card * Y.card := by
    rw [count, Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ A ×ˢ B, (1 - (G.edgeDensity k.1 k.2 : ℝ)) * (4 * (w : ℝ)^2) :=
        sum_le_sum fun k j => m _ _ (p (mem_product.mp j).1) (q (mem_product.mp j).2)
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ (α / 4 * A.card * B.card) * (4 * (w : ℝ)^2) := by gcongr
      _ = α * ((A.card * (w : ℝ)) * (B.card * (w : ℝ))) := by ring
      _ ≤ _ := by rw [mul_assoc α]; exact mul_le_mul_of_nonneg_left size hα
  have full : ((Rel.interedges G.Adj X Y).card : ℝ) + (Rel.interedges c X Y).card =
      (X.card : ℝ) * Y.card := by exact_mod_cast Rel.card_interedges_add_card_interedges_compl G.Adj X Y
  have n : (Rel.interedges G.Adj X Y).card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
    rw [Rel.interedges_eq_biUnion, card_biUnion]
    · simp
    · intro x _ y _ j
      rw [Function.onFun, Finset.disjoint_left]
      intro e r hf
      obtain ⟨z,_,rfl⟩ := mem_map.mp r
      obtain ⟨_,_,heq⟩ := mem_map.mp hf
      exact j (congrArg Prod.fst heq).symm
  change (1 - α) * (X.card : ℝ) * Y.card ≤ ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)
  rw [← Nat.cast_sum, ← n]
  linarith only [full, d]

end Lift

end CommonRegularity

end

section

open Finset SimpleGraph

namespace ReducedMulticoloring

variable {V I : Type*} [DecidableEq V]

def graph (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) : SimpleGraph I where
  Adj u v := u ≠ v ∧ (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
    d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, fun j => (h.2.1 j).symm, ?_⟩
    simpa only [SimpleGraph.edgeDensity_comm] using h.2.2⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

noncomputable instance graphDecidable
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) :
    DecidableRel (graph c parts η d k).Adj := Classical.decRel _

theorem edge_of_good_pair
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (g : d <= 1 / 3)
    {u v : I} (f : u ≠ v)
    (a : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (b : ∃ j, (1 / 3 : ℚ) <= (c j).edgeDensity (parts u) (parts v)) :
    ∃ j, (graph c parts η d j).Adj u v := by
  obtain ⟨j,h⟩ := b
  refine ⟨j,f,a,g.trans ?_⟩
  have e : ((1 / 3 : ℚ) : ℝ) ≤
      ((c j).edgeDensity (parts u) (parts v) : ℝ) := by exact_mod_cast h
  norm_num at e
  exact e

theorem missing_degree_sum_eq [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph I) [∀ k, DecidableRel (c k).Adj] :
    (univ.filter (fun e : I × I => e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2)).card =
      ∑ u : I, (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

theorem missing_sum_le_bad [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (l : d <= 1 / 3)
    (g : Finset (I × I))
    (f : ∀ u v, u ≠ v → (u,v) ∉ g →
      (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
      ∃ j, (1 / 3 : ℚ) <= (c j).edgeDensity (parts u) (parts v)) :
    (∑ u : I, (univ.filter (fun v => u ≠ v ∧
      ∀ k, ¬ (graph c parts η d k).Adj u v)).card) ≤ g.card := by
  classical
  rw [← missing_degree_sum_eq]
  apply card_le_card
  intro e m
  obtain ⟨_,h,i⟩ := mem_filter.mp m
  by_contra hbad
  obtain ⟨o,b⟩ := f e.1 e.2 h hbad
  obtain ⟨k,n⟩ := edge_of_good_pair c parts η d l h o b
  exact i k n

/-- If no other color occurs on a jointly regular reduced pair, the host
pair has density at least 1−2d in the remaining color. -/
theorem exclusive_density
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (i : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3)
    {u v : I} (g : u ≠ v) (m : (parts u).Nonempty) (n : (parts v).Nonempty)
    (f : Disjoint (parts u) (parts v))
    (b : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (e : ∀ j, j ≠ k → ¬ (graph c parts η d j).Adj u v) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  have a (j : Fin 3) (l : j ≠ k) :
      ((c j).edgeDensity (parts u) (parts v) : ℝ) < d := by
    by_contra! h
    exact e j l ⟨g,b,h⟩
  have hsum : ((c 0).edgeDensity (parts u) (parts v) : ℝ) +
      (c 1).edgeDensity (parts u) (parts v) +
      (c 2).edgeDensity (parts u) (parts v) = 1 := by
    exact_mod_cast CommonRegularity.density_sum c i m n f
  fin_cases k
  · change 1 - 2 * d ≤ ((c 0).edgeDensity (parts u) (parts v) : ℝ)
    have h₁ := a 1 (by decide)
    have h₂ := a 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 1).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := a 0 (by decide)
    have h₂ := a 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 2).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := a 0 (by decide)
    have h₁ := a 1 (by decide)
    linarith

end ReducedMulticoloring

end

section

open SimpleGraph

namespace MatchingStability

def Exclusive {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3) (u v : V) : Prop :=
  (c k).Adj u v ∧ ∀ j, j ≠ k → ¬ (c j).Adj u v

def ExclusiveBetween {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3)
    (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, Exclusive c k u v

theorem Exclusive.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3} {u v : V}
    (h : Exclusive c k u v) : Exclusive c k v u :=
  ⟨h.1.symm,fun j a h' => h.2 j a h'.symm⟩

theorem ExclusiveBetween.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3}
    {A B : Finset V} (h : ExclusiveBetween c k A B) : ExclusiveBetween c k B A :=
  fun v b u a => (h u a v b).symm

theorem exclusive_permuted_iff {V : Type*} (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (u v : V) :
    Exclusive (fun i => c (σ i)) k u v ↔ Exclusive c (σ k) u v := by
  constructor
  · rintro ⟨h,hnot⟩
    refine ⟨h,fun j a => ?_⟩
    have b : σ.symm j ≠ k := fun d => a (by simpa [d] using (σ.apply_symm_apply j).symm)
    simpa using hnot (σ.symm j) b
  · rintro ⟨h,hnot⟩
    exact ⟨h,fun j a => hnot (σ j) (σ.injective.ne a)⟩

theorem exclusive_zero_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 0 u v ↔ (c 0).Adj u v ∧ ¬ (c 1).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 1 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,a,h2⟩
    refine ⟨h,fun j b => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_one_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 1 u v ↔ (c 1).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,a,h2⟩
    refine ⟨h,fun j b => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_two_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 2 u v ↔ (c 2).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 1).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 1 (by decide)⟩
  · rintro ⟨h,a,b⟩
    refine ⟨h,fun j d => ?_⟩
    fin_cases j <;> simp_all

structure QuantitativeFourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardXY : X.card + Y.card = 2 * (m - 4 * h)
  cardZW : Z.card + W.card = 2 * (m - 4 * h)
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerZ : 10 * h - 1 ≤ Z.card
  orderedZW : Z.card ≤ W.card
  redXZ : ExclusiveBetween c (colors 0) X Z
  redYW : ExclusiveBetween c (colors 0) Y W
  blueXW : ExclusiveBetween c (colors 1) X W
  blueYZ : ExclusiveBetween c (colors 1) Y Z
  greenXY : ExclusiveBetween c (colors 2) X Y
  greenZW : ExclusiveBetween c (colors 2) Z W

structure QuantitativeCliqueCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerW : 2 * m - 58 * h + 10 ≤ W.card
  redXW : ExclusiveBetween c (colors 0) X W
  blueYW : ExclusiveBetween c (colors 1) Y W
  greenW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (colors 2) u v

end MatchingStability

end

section

open Finset
open scoped BigOperators

namespace PartitionExtension

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def outside (W : I → Finset V) : Finset V := univ \ univ.biUnion W

def extend (W : I → Finset V) (j : I) (i : I) : Finset V :=
  if i = j then W i ∪ outside W else W i

theorem mem_extend_iff (W : I → Finset V) (j i : I) (v : V) :
    v ∈ extend W j i ↔ v ∈ W i ∨ i = j ∧ v ∈ outside W := by
  by_cases h : i = j <;> simp [extend,h]

theorem outside_not_mem (W : I → Finset V) (i : I) {v : V}
    (a : v ∈ outside W) : v ∉ W i := by
  intro hi
  exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem outside_disjoint (W : I → Finset V) (i : I) : Disjoint (W i) (outside W) := by
  rw [Finset.disjoint_left]
  exact fun _ hi ho => outside_not_mem W i ho hi

theorem subset_extend (W : I → Finset V) (j i : I) : W i ⊆ extend W j i :=
  fun _ a => (mem_extend_iff W j i _).mpr (Or.inl a)

theorem extend_disjoint (W : I → Finset V) (j : I)
    (a : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    ∀ i k, i ≠ k → Disjoint (extend W j i) (extend W j k) := by
  intro i k b
  rw [Finset.disjoint_left]
  intro v f g
  rcases (mem_extend_iff W j i v).mp f with hi | ⟨c,ho⟩ <;>
    rcases (mem_extend_iff W j k v).mp g with hk | ⟨d,e⟩
  · exact Finset.disjoint_left.mp (a i k b) hi hk
  · exact outside_not_mem W i e hi
  · exact outside_not_mem W k ho hk
  · exact b (c.trans d.symm)

theorem extend_cover (W : I → Finset V) (j : I) :
    univ.biUnion (extend W j) = univ := by
  apply eq_univ_of_forall
  intro v
  by_cases h : ∃ i, v ∈ W i
  · obtain ⟨i,hi⟩ := h
    exact mem_biUnion.mpr ⟨i,mem_univ _,subset_extend W j i hi⟩
  · have ho : v ∈ outside W := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro a
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
      exact h ⟨i,hi⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,
      (mem_extend_iff W j j v).mpr (Or.inr ⟨rfl,ho⟩)⟩

theorem extend_card (W : I → Finset V) (j i : I) :
    (extend W j i).card = (W i).card + if i = j then (outside W).card else 0 := by
  by_cases h : i = j
  · simp only [extend,if_pos h]
    exact card_union_of_disjoint (outside_disjoint W i)
  · simp [extend,h]

theorem outside_card (W : I → Finset V)
    (a : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    (outside W).card = Fintype.card V - ∑ i, (W i).card := by
  have c : (univ.biUnion W).card = ∑ i, (W i).card :=
    card_biUnion (fun i _ k _ b => a i k b)
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,c]

theorem selected_extension_difference_subset (W : I → Finset V) (j : I) (S : Finset I) :
    S.biUnion (extend W j) \ S.biUnion W ⊆ outside W := by
  intro v d
  obtain ⟨b,c⟩ := mem_sdiff.mp d
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp b
  rcases (mem_extend_iff W j i v).mp a with a | ⟨_,ho⟩
  · exact (c (mem_biUnion.mpr ⟨i,hi,a⟩)).elim
  · exact ho

/-- The failure set lies among pairs with at least one newly added endpoint. -/
theorem failures_card_le
    (R : V → V → Prop) [DecidableRel R]
    (A B U W : Finset V) (d N : ℕ)
    (l : (A \ U).card <= d) (m : (B \ W).card <= d)
    (g : A.card <= N) (i : B.card <= N)
    (a : ∀ u ∈ U, ∀ w ∈ W, R u w) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤ 2 * d * N := by
  have f : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      (A \ U).product B ∪ A.product (B \ W) := by
    intro p n
    obtain ⟨c,j⟩ := mem_filter.mp n
    obtain ⟨b,e⟩ := mem_product.mp c
    by_cases hpU : p.1 ∈ U
    · have k : p.2 ∉ W := fun h => j (a p.1 hpU p.2 h)
      exact mem_union_right _ (mem_product.mpr ⟨b,mem_sdiff.mpr ⟨e,k⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨b,hpU⟩,e⟩)
  calc
    _ ≤ ((A \ U).product B ∪ A.product (B \ W)).card := card_le_card f
    _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
    _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp only [Finset.product_eq_sprod,card_product]
    _ ≤ d * N + N * d := Nat.add_le_add (Nat.mul_le_mul l i) (Nat.mul_le_mul g m)
    _ = 2 * d * N := by ring

theorem extended_failures_card_le (W : I → Finset V) (j : I) (S T : Finset I)
    (R : V → V → Prop) [DecidableRel R]
    (a : ∀ u ∈ S.biUnion W, ∀ v ∈ T.biUnion W, R u v) :
    (((S.biUnion (extend W j)).product (T.biUnion (extend W j))).filter
      (fun p => ¬ R p.1 p.2)).card ≤ 2 * (outside W).card * Fintype.card V := by
  exact failures_card_le R _ _ (S.biUnion W) (T.biUnion W) _ _
    (card_le_card (selected_extension_difference_subset W j S))
    (card_le_card (selected_extension_difference_subset W j T))
    (card_le_univ _) (card_le_univ _) a

theorem assignment_of_partition (T : I → Finset V)
    (b : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (a : univ.biUnion T = univ) :
    ∃ f : V → I, ∀ v i, f v = i ↔ v ∈ T i := by
  classical
  have d : ∀ v : V, ∃ i, v ∈ T i := by
    intro v
    have c : v ∈ univ.biUnion T := a.symm ▸ mem_univ v
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp c
    exact ⟨i,hi⟩
  choose f hf using d
  refine ⟨f,fun v i => ⟨?_,?_⟩⟩
  · intro h
    simpa [h] using hf v
  · intro hi
    by_contra hn
    exact Finset.disjoint_left.mp (b (f v) i hn) (hf v) hi

end PartitionExtension

end

section

open SimpleGraph Finset

namespace MatchingStability

def EC1Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})]

def EC2Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(1,{0,1},{2}),(2,{0,1},{3})]

def BlockPartition {V : Type*} [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ Finset.univ.biUnion T = Finset.univ

noncomputable def badExclusiveCount {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (k : Fin 3) (A B : Finset V) : ℕ := by
  classical
  exact ((A.product B).filter (fun p => ¬ Exclusive c k p.1 p.2)).card

def ExclusiveDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (T : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S U, (k,S,U) ∈ J →
    (badExclusiveCount c (σ k) (S.biUnion T) (U.biUnion T) : ℝ) ≤
      β * (S.biUnion T).card * (U.biUnion T).card

def BalancedBlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (α : ℝ) : Prop :=
  ∀ i, (1 - α) * m ≤ ((T i).card : ℝ)

def EC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  (m : ℝ) + 8 * μ * m ≤ (T 0).card ∧
    ∀ j, j = 1 ∨ j = 2 → (m : ℝ) - μ * m / 500 ≤ (T j).card

def StrongEC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  (m : ℝ) + 10 * μ * m ≤ (T 0).card ∧
    (∀ j, j = 1 ∨ j = 2 → (m : ℝ) - μ * m / 1000 ≤ (T j).card) ∧
    2 * μ * m ≤ (T 3).card

def FiniteEC1 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC1Joins

def FiniteEC2 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC2Joins

def StrongFiniteEC3 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ StrongEC3BlockSizes T m μ ∧ ExclusiveDensities c σ T δ EC1Joins

theorem EC1Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC1Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem EC2Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC2Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem extend_is_partition {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin 4 → Finset V) (j : Fin 4)
    (a : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    BlockPartition (PartitionExtension.extend W j) :=
  ⟨PartitionExtension.extend_disjoint W j a,
    PartitionExtension.extend_cover W j⟩

theorem extended_exclusive_densities {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (W : Fin 4 → Finset V) (j : Fin 4) (β ℓ : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hβ : 0 <= β) (hℓ : 0 <= ℓ)
    (d : ∀ i, ℓ <= ((W i).card : ℝ))
    (g : ∀ k S T, (k,S,T) ∈ J → S.Nonempty ∧ T.Nonempty)
    (f : ∀ k S T, (k,S,T) ∈ J →
      ExclusiveBetween c (σ k) (S.biUnion W) (T.biUnion W))
    (a : 2 * (PartitionExtension.outside W).card * (Fintype.card V : ℝ) <= β * ℓ ^ 2) :
    ExclusiveDensities c σ (PartitionExtension.extend W j) β J := by
  classical
  intro k S T m
  have q := PartitionExtension.extended_failures_card_le W j S T
    (Exclusive c (σ k)) (f k S T m)
  have b : (badExclusiveCount c (σ k)
      (S.biUnion (PartitionExtension.extend W j))
      (T.biUnion (PartitionExtension.extend W j)) : ℝ) ≤
      2 * (PartitionExtension.outside W).card * (Fintype.card V : ℝ) := by
    unfold badExclusiveCount
    exact_mod_cast q
  have e : ∀ U : Finset (Fin 4), U.Nonempty →
      ℓ ≤ ((U.biUnion (PartitionExtension.extend W j)).card : ℝ) := by
    intro U p
    obtain ⟨i,hi⟩ := p
    have l : W i ⊆ U.biUnion (PartitionExtension.extend W j) :=
      (PartitionExtension.subset_extend W j i).trans
        (Finset.subset_biUnion_of_mem _ hi)
    exact (d i).trans (Nat.cast_le.mpr (Finset.card_le_card l))
  have n := e S (g k S T m).1
  have o := e T (g k S T m).2
  calc
    _ ≤ β * ℓ ^ 2 := b.trans a
    _ ≤ β * (S.biUnion (PartitionExtension.extend W j)).card *
        (T.biUnion (PartitionExtension.extend W j)).card := by
      have r := mul_le_mul n o hℓ (Nat.cast_nonneg _)
      have hβh := mul_le_mul_of_nonneg_left r hβ
      nlinarith

end MatchingStability

end

section

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem four_blocks_disjoint {V : Type*} [DecidableEq V]
    (A B C D : Finset V) (a : Disjoint A B) (b : Disjoint A C)
    (d : Disjoint A D) (e : Disjoint B C) (f : Disjoint B D)
    (g : Disjoint C D) :
    ∀ i j : Fin 4, i ≠ j → Disjoint (![A,B,C,D] i) (![A,B,C,D] j) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

namespace QuantitativeFourBlockCore

variable {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m h : ℕ}

def ec1Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.X,p.Z,p.Y,p.W]

def ec3Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.W,p.X,p.Y,p.Z]

def ec3Colors (p : QuantitativeFourBlockCore c m h) : Equiv.Perm (Fin 3) :=
  ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)).trans p.colors

theorem ec1Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec1Blocks i) (p.ec1Blocks j) := by
  exact four_blocks_disjoint p.X p.Z p.Y p.W
    (p.disjointSides.mono subset_union_left subset_union_left) p.disjointXY
    (p.disjointSides.mono subset_union_left subset_union_right)
    (p.disjointSides.mono subset_union_right subset_union_left).symm p.disjointZW
    (p.disjointSides.mono subset_union_right subset_union_right)

theorem ec3Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec3Blocks i) (p.ec3Blocks j) := by
  exact four_blocks_disjoint p.W p.X p.Y p.Z
    (p.disjointSides.mono subset_union_left subset_union_right).symm
    (p.disjointSides.mono subset_union_right subset_union_right).symm p.disjointZW.symm
    p.disjointXY (p.disjointSides.mono subset_union_left subset_union_left)
    (p.disjointSides.mono subset_union_right subset_union_left)

theorem ec1Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (a : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.colors k) (S.biUnion p.ec1Blocks) (T.biUnion p.ec1Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at a
  rcases a with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec1Blocks] using p.redXZ
  · simpa [ec1Blocks] using p.redYW
  · simpa [ec1Blocks] using p.blueXW
  · simpa [ec1Blocks] using p.blueYZ.symm
  · simpa [ec1Blocks] using p.greenXY
  · simpa [ec1Blocks] using p.greenZW

theorem ec3Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (a : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.ec3Colors k) (S.biUnion p.ec3Blocks) (T.biUnion p.ec3Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at a
  rcases a with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueXW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueYZ
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenZW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenXY
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redYW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redXZ

theorem ec1Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (a : Fintype.card V = 4 * m) (e : 4 * h <= m) :
    (PartitionExtension.outside p.ec1Blocks).card = 16 * h := by
  rw [PartitionExtension.outside_card _ p.ec1Blocks_disjoint,a]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.X.card + p.Z.card + p.Y.card + p.W.card) = 16 * h
  have b := p.cardXY
  have d := p.cardZW
  omega

theorem ec3Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (a : Fintype.card V = 4 * m) (e : 4 * h <= m) :
    (PartitionExtension.outside p.ec3Blocks).card = 16 * h := by
  rw [PartitionExtension.outside_card _ p.ec3Blocks_disjoint,a]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.W.card + p.X.card + p.Y.card + p.Z.card) = 16 * h
  have b := p.cardXY
  have d := p.cardZW
  omega

end QuantitativeFourBlockCore

end MatchingStability

end

section

namespace MatchingStability

structure RegimeParameters (m h : ℕ) (α μ δ : ℝ) : Prop where
  positiveH : 1 ≤ h
  largeM : 1000 * h ≤ m
  alpha_pos : 0 < α
  alpha_small : α ≤ 1 / 100
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 1000
  delta_pos : 0 < δ
  hAlpha : (h : ℝ) ≤ α * m / 100000
  hMu : (h : ℝ) ≤ μ * m / 10000
  hDelta : (h : ℝ) ≤ δ * μ ^ 2 * m / 100000

namespace RegimeParameters

variable {m h : ℕ} {α μ δ : ℝ}

theorem m_pos (p : RegimeParameters m h α μ δ) : 0 < m := by
  have := p.positiveH
  have := p.largeM
  omega

theorem mu_le_half (p : RegimeParameters m h α μ δ) : μ ≤ 1 / 2 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem tau_gap (p : RegimeParameters m h α μ δ) :
    10 * μ * m ≤ α / 100 * m := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b := mul_le_mul_of_nonneg_right p.mu_small a
  nlinarith

theorem cast_lower (p : RegimeParameters m h α μ δ) (x : ℕ)
    (d : m - 9 * h + 1 <= x) :
    (m : ℝ) - 9 * h + 1 ≤ x := by
  have b := p.largeM
  have a : m + 1 ≤ x + 9 * h := by omega
  have c : (m : ℝ) + 1 ≤ (x : ℝ) + 9 * h := by exact_mod_cast a
  linarith

theorem balanced_lower_of_near_m (p : RegimeParameters m h α μ δ) (x : ℝ)
    (c : (m : ℝ) - 9 * h <= x) :
    (1 - α) * m ≤ x ∧ (m : ℝ) / 2 ≤ x := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg p.alpha_pos.le a
  have hαupper := mul_le_mul_of_nonneg_right p.alpha_small a
  have b := p.hAlpha
  constructor <;> nlinarith

theorem ec1_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b := mul_le_mul_of_nonneg_right p.hAlpha a
  have c := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec2_budget (p : RegimeParameters m h α μ δ) (e : ℝ)
    (b : e <= α / 100 * m + 80 * h) :
    8 * e * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have d := mul_le_mul_of_nonneg_right p.hAlpha a
  have c := mul_le_mul_of_nonneg_right b a
  have f := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec3_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ δ * (μ * m) ^ 2 := by
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b := mul_le_mul_of_nonneg_right p.hDelta a
  have c := mul_nonneg p.delta_pos.le (sq_nonneg (μ * (m : ℝ)))
  nlinarith

end RegimeParameters

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem perfect_matching_of_complete_unmatched_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : G.Subgraph) (e : M.IsMatching)
    (U W : Set V) (h : Disjoint U W)
    (a : U ∪ W = M.vertsᶜ) (b : U.ncard = W.ncard)
    (c : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w) :
    ∃ P : G.Subgraph, P.IsPerfectMatching := by
  classical
  let f : U ≃ W := Fintype.equivOfCardEq (by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using b)
  obtain ⟨N, d, g⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := G) h f (fun u => c u u.property (f u) (f u).property)
  refine ⟨M ⊔ N, e.sup g ?_, ?_⟩
  · rw [e.support_eq_verts, g.support_eq_verts, d, a]
    exact disjoint_compl_right
  · rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, d, a]
    exact M.verts.union_compl_self

theorem matching_restriction_of_perfect_matching
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (M : H.Subgraph) (e : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.vertsᶜ.ncard ≤ (Set.range f)ᶜ.ncard := by
  classical
  let N : G.Subgraph := {
    verts := {v | ∃ w, M.Adj (f v) (f w)}
    Adj := fun v w => M.Adj (f v) (f w)
    adj_sub := fun h => f.map_adj_iff.mp (M.adj_sub h)
    edge_vert := fun {v w} h => ⟨w, h⟩
    symm.symm := fun _ _ h => h.symm }
  have j : N.IsMatching := by
    rintro v ⟨w, c⟩
    refine ⟨w, c, ?_⟩
    intro z i
    exact f.injective (e.1.eq_of_adj_left i c)
  choose b a using (Subgraph.isPerfectMatching_iff.mp e)
  let outside : ↥(N.vertsᶜ) → ↥((Set.range f)ᶜ) := fun v =>
    ⟨b (f v), by
      rintro ⟨w, hw⟩
      apply v.property
      exact ⟨w, hw ▸ (a (f v)).1⟩⟩
  have d : Function.Injective outside := by
    intro v w c
    apply Subtype.ext
    apply f.injective
    have k : b (f v) = b (f w) := congrArg Subtype.val c
    exact e.1.eq_of_adj_right ((a (f v)).1)
      (k.symm ▸ (a (f w)).1)
  refine ⟨N, j, ?_⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective outside d

theorem tutte_violator_congr_outside
    {V : Type*} [Fintype V] {G H : SimpleGraph V} (S : Set V)
    (h : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y ↔ H.Adj x y) :
    G.IsTutteViolator S ↔ H.IsTutteViolator S := by
  have heq : ((⊤ : G.Subgraph).deleteVerts S).coe =
      ((⊤ : H.Subgraph).deleteVerts S).coe := by
    ext x y
    change ((⊤ : G.Subgraph).deleteVerts S).Adj x.val y.val ↔
      ((⊤ : H.Subgraph).deleteVerts S).Adj x.val y.val
    constructor
    · intro a
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mp (Subgraph.deleteVerts_adj.mp a).2.2.2.2⟩
    · intro a
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mpr (Subgraph.deleteVerts_adj.mp a).2.2.2.2⟩
  have c := congrArg (fun K : SimpleGraph ((⊤ : G.Subgraph).deleteVerts S).verts =>
    K.oddComponents.ncard) heq
  unfold SimpleGraph.IsTutteViolator
  exact ⟨fun b => b.trans_eq c,fun b => b.trans_eq c.symm⟩

theorem odd_components_le_one_of_preconnected
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Preconnected) :
    G.oddComponents.ncard ≤ 1 := by
  letI := hG.subsingleton_connectedComponent
  exact Set.ncard_le_one_of_subsingleton _

theorem universal_extension_matching_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m q : ℕ)
    (b : Fintype.card V = 2 * m + q + 2)
    (c : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard <= 2 * m) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).IsMatchingFree := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      by_cases hxy : G.Adj x y
      · simp [H, hxy, hxy.ne]
      · simp [H, hxy] }
  intro P e
  obtain ⟨M, d, a⟩ := matching_restriction_of_perfect_matching f P e
  have h : M.vertsᶜ.ncard ≤ q := by
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at a
    simpa only [Set.compl_range_inl,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] using a
  have i := c M d
  have hsum := Set.ncard_add_ncard_compl M.verts
  simp only [Nat.card_eq_fintype_card] at hsum
  omega

theorem universal_extension_barrier_meets_original
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (hG : G.Connected) (d : Even (Fintype.card V + Fintype.card W))
    (S : Set (V ⊕ W))
    (l : ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).IsTutteViolator S) :
    ∃ v : V, Sum.inl v ∈ S := by
  classical
  by_contra! hnot
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ
  let K := ((⊤ : H.Subgraph).deleteVerts S).coe
  let e : G →g K := {
    toFun := fun v => ⟨Sum.inl v, by exact ⟨by trivial, hnot v⟩⟩
    map_rel' := by
      intro v w h
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v, by trivial, hnot w, by simpa [H, h.ne] using h⟩ }
  obtain ⟨v₀⟩ := hG.nonempty
  have a : ∀ x, K.Reachable (e v₀) x := by
    rintro ⟨x, j⟩
    cases x with
    | inl v =>
      have n : (⟨Sum.inl v,j⟩ : ((⊤ : H.Subgraph).deleteVerts S).verts) = e v := by
        apply Subtype.ext
        rfl
      rw [n]
      exact (hG v₀ v).map e
    | inr w =>
      apply SimpleGraph.Adj.reachable
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v₀, by trivial, j.2, by simp [H]⟩
  have k : K.Preconnected := fun x y => (a x).symm.trans (a y)
  have o := odd_components_le_one_of_preconnected K k
  have p : S.ncard < K.oddComponents.ncard := l
  have i : S.ncard = 0 := by omega
  have b : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp i
  have c : Nat.card ((⊤ : H.Subgraph).deleteVerts S).verts =
      Fintype.card V + Fintype.card W := by
    rw [b, Subgraph.deleteVerts_empty]
    simp [Nat.card_eq_fintype_card]
  have f : Odd K.oddComponents.ncard := by
    have m : K.oddComponents.ncard = 1 := by omega
    simp [m]
  have := (odd_ncard_oddComponents K).mp f
  exact (Nat.not_odd_iff_even.mpr d) (c ▸ this)

theorem exists_essential_vertex
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (C : 2 * m + 2 <= Fintype.card V)
    (n : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard <= 2 * m) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  classical
  let q := Fintype.card V - (2 * m + 2)
  have i : Fintype.card V = 2 * m + q + 2 := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have k : H.IsMatchingFree := universal_extension_matching_free G m q i n
  obtain ⟨S, I⟩ : ∃ S, H.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨P, z⟩ := (SimpleGraph.tutte (G := H)).mpr hn
    exact k P z
  have j : Even (Fintype.card V + Fintype.card (Fin q)) := by
    simp only [Fintype.card_fin]
    exact ⟨m + q + 1, by omega⟩
  obtain ⟨v, o⟩ := universal_extension_barrier_meets_original G hG j S I
  refine ⟨v, ?_⟩
  intro M F e
  by_contra hv
  have r : M.verts.ncard = 2 * m := le_antisymm (n M F) e
  let J := H ⊔ SimpleGraph.fromRel (fun x _ : V ⊕ Fin q => x = Sum.inl v)
  let f : G →g J := {
    toFun := Sum.inl
    map_rel' := by
      intro x y p
      exact Or.inl (by simpa [H, p.ne] using p) }
  let N := M.map f
  have K : N.IsMatching := F.map f Sum.inl_injective
  have t : N.verts = Sum.inl '' M.verts := rfl
  let U : Set (V ⊕ Fin q) := Sum.inl '' (M.vertsᶜ \ {v})
  let W : Set (V ⊕ Fin q) := insert (Sum.inl v) (Set.range Sum.inr)
  have L : Disjoint U W := by
    rw [Set.disjoint_left]
    rintro x ⟨u, D, rfl⟩ hw
    rcases hw with h | ⟨w, hw⟩
    · exact D.2 (Sum.inl_injective h)
    · cases hw
  have d : U ∪ W = N.vertsᶜ := by
    rw [t]
    ext x
    cases x with
    | inl u =>
      by_cases huv : u = v
      · simp [U, W, huv, hv]
      · simp [U, W, huv]
    | inr w => simp [U, W]
  have a : M.vertsᶜ.ncard = q + 2 := by
    have O := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at O
    omega
  have b : U.ncard = q + 1 := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    rw [Set.ncard_sdiff_singleton_of_mem hv, a]
    omega
  have c : W.ncard = q + 1 := by
    rw [Set.ncard_insert_of_notMem (by simp : Sum.inl v ∉ Set.range
      (Sum.inr : Fin q → V ⊕ Fin q))]
    rw [Set.ncard_range_of_injective Sum.inr_injective]
    simp
  have l : ∀ x ∈ U, ∀ y ∈ W, J.Adj x y := by
    rintro x ⟨u, D, rfl⟩ y E
    rcases E with rfl | ⟨w, rfl⟩
    · right
      exact ⟨by simpa using D.2, Or.inr rfl⟩
    · left
      simp [H]
  obtain ⟨P, z⟩ := perfect_matching_of_complete_unmatched_join J N K U W L
    d (b.trans c.symm) l
  have s : J.IsTutteViolator S :=
    (tutte_violator_congr_outside S (G := H) (H := J) (by
      intro x Q y E
      change H.Adj x y ↔ H.Adj x y ∨ (x ≠ y ∧ (x = Sum.inl v ∨ y = Sum.inl v))
      have A : x ≠ Sum.inl v := fun h => Q (h.symm ▸ o)
      have B : y ≠ Sum.inl v := fun h => E (h.symm ▸ o)
      simp [A, B])).mp I
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching z S s

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem matching_closed_subset_card
    {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) (o : M.IsMatching)
    (k : ℕ) (S : Finset V)
    (e : ∀ x ∈ S, x ∈ M.verts)
    (b : ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S)
    (r : 2 * k <= S.card) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = 2 * k ∧
      ∀ x ∈ T, ∀ y, M.Adj x y → y ∈ T := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k D =>
    obtain ⟨u, n⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, a, _⟩ := o (e u n)
    have q : v ∈ S := b u n v a
    have p : u ≠ v := a.ne
    let S' := (S.erase u).erase v
    have c : S' ⊆ S := by
      intro x d
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d)
    have f : ∀ x ∈ S', ∀ y, M.Adj x y → y ∈ S' := by
      intro x d y i
      have z : x ≠ v := Finset.ne_of_mem_erase d
      have w : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase d)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        b x (c d) y i⟩⟩
      · rintro rfl
        exact w (o.eq_of_adj_right i a)
      · rintro rfl
        exact z (o.eq_of_adj_right i a.symm)
    have l : 2 * k ≤ S'.card := by
      have B := Finset.card_erase_of_mem n
      have C := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨p.symm, q⟩ : v ∈ S.erase u)
      change 2 * k ≤ ((S.erase u).erase v).card
      omega
    obtain ⟨T, g, m, j⟩ := D S'
      (fun x d => e x (c d)) f l
    have s : u ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (g h)) rfl
    have t : v ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (g h) rfl
    refine ⟨insert u (insert v T), ?_, ?_, ?_⟩
    · intro x d
      rcases Finset.mem_insert.mp d with rfl | d
      · exact n
      rcases Finset.mem_insert.mp d with rfl | d
      · exact q
      · exact c (g d)
    · simp [Finset.card_insert_of_notMem, s, t, p, m]
      omega
    · intro x d y i
      rcases Finset.mem_insert.mp d with rfl | d
      · have A : y = v := o.eq_of_adj_left i a
        simp [A]
      rcases Finset.mem_insert.mp d with rfl | d
      · have A : y = u := o.eq_of_adj_left i a.symm
        simp [A]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (j x d y i))

theorem exists_submatching_card
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (i : M.IsMatching) (k : ℕ) (l : 2 * k <= M.verts.ncard) :
    ∃ N : G.Subgraph, N ≤ M ∧ N.IsMatching ∧ N.verts.ncard = 2 * k := by
  classical
  obtain ⟨T, e, b, a⟩ := matching_closed_subset_card M i k
    M.verts.toFinset (by simp) (by
      intro x g y c
      simpa using c.snd_mem)
    (by simpa only [Set.ncard_eq_toFinset_card'] using l)
  let N := M.induce (T : Set V)
  have d : N ≤ M := by
    constructor
    · intro x g
      exact Set.mem_toFinset.mp (e g)
    · intro x y h
      exact h.2.2
  have j : N.IsMatching := by
    intro x g
    obtain ⟨y, c, f⟩ := i (d.1 g)
    refine ⟨y, ⟨g, a x g y c, c⟩, ?_⟩
    intro z m
    exact f z m.2.2
  refine ⟨N, d, j, ?_⟩
  simpa [N] using b

end MatchingStability

end

section

/-
Finite bipartite vertex covers and conversion between edge families and
SimpleGraph matchings. The theorem `finite_konig_cover` is copied verbatim
apart from its name from the accepted proof
`proofs/Erdos1088.erdos_1088.lean`, theorem `E1088.konig_cover`.
The matching adapters are new. Credit for the new adapters: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem finite_konig_cover {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (N : α → Finset β) (m : ℕ)
    (w : ∀ M : Finset (α × β), (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1) →
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q) → M.card < m) :
    ∃ A ⊆ L, ∃ B : Finset β, (∀ a ∈ L, a ∉ A → N a ⊆ B) ∧ A.card + B.card < m := by
  classical
  have δ : 0 < m := w ∅ (by simp) (by simp)
  by_cases hβ : Nonempty β
  swap
  · exact ⟨∅, empty_subset _, ∅, fun a _ _ b _ => (hβ ⟨b⟩).elim, by simpa using δ⟩
  obtain ⟨Y⟩ := hβ
  obtain ⟨S, J, k⟩ := exists_max_image L.powerset
    (fun S => (S.card : ℤ) - (S.biUnion N).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at J
  set d : ℤ := (S.card : ℤ) - (S.biUnion N).card with hd
  have T : 0 ≤ d := by
    have := k ∅ (empty_mem_powerset _); simpa using this
  set d' := d.toNat with hd'
  have v : (d' : ℤ) = d := Int.toNat_of_nonneg T
  let t : {a // a ∈ L} → Finset (β ⊕ Fin d') := fun a => (N a.1).disjSum Finset.univ
  have l : ∀ s : Finset {a // a ∈ L}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, P⟩
    · simp
    set E := s.map (Function.Embedding.subtype _) with hs'
    have C : E ⊆ L := by
      intro a c; obtain ⟨x, -, rfl⟩ := mem_map.1 c; exact x.2
    have D : (E.biUnion N).disjSum (Finset.univ : Finset (Fin d')) ⊆ s.biUnion t := by
      intro z X
      rcases z with b | i
      · rw [inl_mem_disjSum, mem_biUnion] at X
        obtain ⟨a, c, γ⟩ := X
        obtain ⟨x, ζ, rfl⟩ := mem_map.1 c
        exact mem_biUnion.2 ⟨x, ζ, inl_mem_disjSum.2 γ⟩
      · exact mem_biUnion.2 ⟨a0, P, inr_mem_disjSum.2 (mem_univ _)⟩
    have Z := card_le_card D
    rw [card_disjSum, card_univ, Fintype.card_fin] at Z
    have h2 := k E (mem_powerset.2 C)
    have h3 : E.card = s.card := card_map _
    have : (s.card : ℤ) ≤ (E.biUnion N).card + d' := by rw [v]; omega
    omega
  obtain ⟨f, e, U⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 l
  set F := (Finset.univ : Finset {a // a ∈ L}).filter fun a => (f a).isLeft with hLl
  set I := (Finset.univ : Finset {a // a ∈ L}).filter fun a => ¬ (f a).isLeft with hLr
  let g : {a // a ∈ L} → β := fun a => Sum.elim id (fun _ => Y) (f a)
  have o : ∀ a ∈ F, f a = Sum.inl (g a) := by
    intro a c
    have := (mem_filter.1 c).2
    simp only [g]
    rcases h : f a with b | i
    · rfl
    · rw [h] at this; simp at this
  set M := F.image fun a => (a.1, g a) with hM
  have j : ∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1 := by
    intro p V
    obtain ⟨a, c, rfl⟩ := mem_image.1 V
    refine ⟨a.2, ?_⟩
    have := U a
    rw [o a c] at this
    exact inl_mem_disjSum.1 this
  have n : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q := by
    intro p V q ε h
    obtain ⟨a, c, rfl⟩ := mem_image.1 V
    obtain ⟨a', O, rfl⟩ := mem_image.1 ε
    rcases h with h | h
    · have : a = a' := Subtype.ext h
      rw [this]
    · have : f a = f a' := by rw [o a c, o a' O]; simp only at h; rw [h]
      rw [e this]
  have G : M.card = F.card :=
    card_image_of_injective _ (fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1)
  have u : I.card ≤ d' := by
    have r : ∀ a ∈ I, f a ∈ (Finset.univ : Finset (Fin d')).map Function.Embedding.inr := by
      intro a c
      have := (mem_filter.1 c).2
      rcases h : f a with b | i
      · rw [h] at this; simp at this
      · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
    have := card_le_card_of_injOn f r (fun x _ y _ h => e h)
    simpa using this
  have H : F.card + I.card = L.card := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  have W := w M j n
  refine ⟨L \ S, sdiff_subset, S.biUnion N, ?_, ?_⟩
  · intro a c Q
    have R : a ∈ S := by
      by_contra h; exact Q (mem_sdiff.2 ⟨c, h⟩)
    exact subset_biUnion_of_mem N R
  · rw [card_sdiff_of_subset J]
    have K := card_le_card J
    have : ((L.card - S.card + (S.biUnion N).card : ℕ) : ℤ) = L.card - d := by
      push_cast [Nat.cast_sub K]; rw [hd]; ring
    have η : (L.card : ℤ) - d < m := by rw [← v]; omega
    omega

theorem matching_of_injective_endpoints
    {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (left right : I → V) (a : Function.Injective left) (b : Function.Injective right)
    (d : ∀ i j, left i ≠ right j) (c : ∀ i, G.Adj (left i) (right i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = Set.range left ∪ Set.range right ∧ M.verts.ncard = 2 * Fintype.card I := by
  classical
  let k := Equiv.ofInjective left a
  let m := Equiv.ofInjective right b
  let e : Set.range left ≃ Set.range right := k.symm.trans m
  have l : Disjoint (Set.range left) (Set.range right) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, h⟩
    exact d i j h.symm
  have g : ∀ x : Set.range left, G.Adj x (e x) := by
    intro x
    have o : left (k.symm x) = x := Equiv.apply_ofInjective_symm a x
    change G.Adj x (right (k.symm x))
    rw [← o]
    exact c _
  obtain ⟨M, f, n⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv l e g
  refine ⟨M, n, f, ?_⟩
  rw [f, Set.ncard_union_eq l, Set.ncard_range_of_injective a,
    Set.ncard_range_of_injective b, Nat.card_eq_fintype_card]
  omega

theorem bipartite_vertex_cover
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (i : Disjoint A B) (s : ℕ)
    (e : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card + Y.card < s ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ X ∨ b ∈ Y := by
  classical
  let c : V → Finset V := fun a => B.filter (G.Adj a)
  have o : ∀ P : Finset (V × V),
      (∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ c p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 ∨ p.2 = q.2 → p = q) → P.card < s := by
    intro P k d
    let left : P → V := fun p => p.val.1
    let right : P → V := fun p => p.val.2
    have j : Function.Injective left := by
      intro p q h
      exact Subtype.ext (d p p.property q q.property (Or.inl h))
    have g : Function.Injective right := by
      intro p q h
      exact Subtype.ext (d p p.property q q.property (Or.inr h))
    have y : ∀ p q, left p ≠ right q := by
      intro p q h
      have t : right q ∈ B := (Finset.mem_filter.mp (k q q.property).2).1
      have r : left p ∈ B := h.symm ▸ t
      exact Finset.disjoint_left.mp i (k p p.property).1
        r
    have z : ∀ p, G.Adj (left p) (right p) := fun p =>
      (Finset.mem_filter.mp (k p p.property).2).2
    obtain ⟨M, v, _, x⟩ := matching_of_injective_endpoints G left right j g y z
    have D := e M v
    simp only [Fintype.card_coe] at x
    omega
  obtain ⟨X, l, Y₀, f, n⟩ := finite_konig_cover A c s o
  refine ⟨X, l, Y₀ ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · have C := Finset.card_le_card (Finset.inter_subset_left (s₁ := Y₀) (s₂ := B))
    omega
  · intro a w b u m
    by_cases hx : a ∈ X
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_inter.mpr
        ⟨f a w hx (Finset.mem_filter.mpr ⟨u, m⟩), u⟩)

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

def HasCM {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard ∧
    ∀ u∈M.verts, ∀ v∈M.verts, G.Reachable u v

theorem HasCM.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : ℕ} (h : HasCM G s) (f : G →g H) (hf : Function.Injective f) : HasCM H s := by
  obtain ⟨M,c,a,b⟩ := h
  refine ⟨M.map f,c.map f hf,?_,?_⟩
  · simpa only [Subgraph.map_verts,Set.ncard_image_of_injective M.verts hf] using a
  · rintro _ ⟨u,d,rfl⟩ _ ⟨v,hv,rfl⟩
    exact (b u d v hv).map f

theorem HasCM.mono {V : Type*} {G H : SimpleGraph V} {s : ℕ}
    (h : HasCM G s) (a : G<= H) : HasCM H s :=
  h.map (Hom.ofLE a) Function.injective_id

theorem HasCM.of_preconnected {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hG : G.Preconnected) (M : G.Subgraph) (b : M.IsMatching)
    (a : 2*s<= M.verts.ncard) : HasCM G s :=
  ⟨M,b,a,fun u _ v _ => hG u v⟩

theorem not_hasCM_iff_of_preconnected {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (hG : G.Preconnected) :
    ¬ HasCM G s ↔ ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2*s := by
  constructor
  · intro h M b
    by_contra a
    exact h (HasCM.of_preconnected hG M b (by omega))
  · rintro h ⟨M,b,a,_⟩
    exact (Nat.not_lt_of_ge a) (h M b)

theorem component_matching_bound {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (h : ¬ HasCM G s) (C : G.ConnectedComponent)
    (M : C.toSimpleGraph.Subgraph) (b : M.IsMatching) : M.verts.ncard < 2*s := by
  by_contra hsize
  have a : HasCM C.toSimpleGraph s :=
    HasCM.of_preconnected C.connected_toSimpleGraph.preconnected M b (by omega)
  exact h (a.map C.toSimpleGraph_hom Subtype.val_injective)

/-- Every finite multicolouring with no connected s-matching extends to one
maximal with that property. Edges may carry more than one colour. -/
theorem exists_maximal_multicolouring {V : Type*} [Finite V]
    (c : Fin 3 → SimpleGraph V) (s : ℕ) (d : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∀ D : Fin 3 → SimpleGraph V, C≤ D → (∀ k, ¬ HasCM (D k) s) → D=C := by
  obtain ⟨C,b,e⟩ := Finite.exists_le_maximal
    (p:=fun C : Fin 3 → SimpleGraph V => ∀ k, ¬ HasCM (C k) s) d
  exact ⟨C,b,e.1,fun D a f => le_antisymm (e.2 f a) a⟩

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

theorem HasCM.of_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (t : Disjoint A B) (o : s <= A.card) (p : s <= B.card)
    (c : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : HasCM G s := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using o)
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B :=
    Function.Embedding.exists_of_card_le_finset (by simpa using p)
  have d : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have e : ∀ i, g i ∈ B := fun i => hg ⟨i, rfl⟩
  have k : ∀ i j, f i ≠ g j := by
    intro i j h
    exact Finset.disjoint_left.mp t (d i) (h.symm ▸ e j)
  obtain ⟨M, q, l, r⟩ := matching_of_injective_endpoints G f g
    f.injective g.injective k (fun i => c (f i) (d i) (g i) (e i))
  refine ⟨M, q, by simpa using r.ge, ?_⟩
  intro u m v n
  rw [l] at m n
  rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (c (f i) (d i) (g i) (e i)).reachable.trans
      (c (f j) (d j) (g i) (e i)).symm.reachable
  · exact (c (f i) (d i) (g j) (e j)).reachable
  · exact (c (f j) (d j) (g i) (e i)).symm.reachable
  · exact (c (f i) (d i) (g i) (e i)).symm.reachable.trans
      (c (f i) (d i) (g j) (e j)).reachable

theorem matching_bound_of_edges_in_one_component
    {V : Type*} {G : SimpleGraph V} (s : ℕ) (d : ¬ HasCM G s)
    (C : G.ConnectedComponent) (e : ∀ u v, G.Adj u v → u ∈ C.supp) :
    ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s := by
  intro M c
  by_contra! hbig
  apply d
  refine ⟨M, c, hbig, ?_⟩
  intro u f v g
  obtain ⟨h, a, _⟩ := c f
  obtain ⟨i, b, _⟩ := c g
  exact C.reachable_of_mem_supp (e u h a.adj_sub) (e v i b.adj_sub)

theorem HasCM.of_complete_join_and_extra_edge
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (O : Disjoint A B) (K : s <= A.card) (Q : s + 1 <= B.card)
    (c : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (x y : V) (D : x ∉ A) (J : x ∉ B) (q : y ∈ B)
    (E : G.Adj x y) : HasCM G (s + 1) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using K)
  have m : s ≤ (B.erase y).card := by
    rw [Finset.card_erase_of_mem q]
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B.erase y :=
    Function.Embedding.exists_of_card_le_finset (by simpa using m)
  have k : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have z : ∀ i, g i ∈ B := fun i => Finset.mem_of_mem_erase (hg ⟨i, rfl⟩)
  have r : ∀ i, g i ≠ y := fun i => Finset.ne_of_mem_erase (hg ⟨i, rfl⟩)
  let left : Option (Fin s) → V
    | none => x
    | some i => f i
  let right : Option (Fin s) → V
    | none => y
    | some i => g i
  have C : Function.Injective left := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have I : x = f j := h
        exact (D (I.symm ▸ k j)).elim
    | some i =>
      cases j with
      | none =>
        have I : f i = x := h
        exact (D (I ▸ k i)).elim
      | some j => exact congrArg some (f.injective h)
  have p : Function.Injective right := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (r j (show y = g j from h).symm).elim
    | some i =>
      cases j with
      | none => exact (r i h).elim
      | some j => exact congrArg some (g.injective h)
  have n : ∀ i, right i ∈ B := by
    intro i
    cases i with
    | none => exact q
    | some i => exact z i
  have w : ∀ i j, left i ≠ right j := by
    intro i j h
    have t : left i ∈ B := h.symm ▸ n j
    cases i with
    | none => exact J t
    | some i => exact Finset.disjoint_left.mp O (k i) t
  have o : ∀ i, G.Adj (left i) (right i) := by
    intro i
    cases i with
    | none => exact E
    | some i => exact c (f i) (k i) (g i) (z i)
  obtain ⟨M, L, H, N⟩ := matching_of_injective_endpoints G left right
    C p w o
  have e : ∀ i, G.Reachable (left i) y := by
    intro i
    cases i with
    | none => exact E.reachable
    | some i => exact (c (f i) (k i) y q).reachable
  have d : ∀ i, G.Reachable (right i) y := by
    intro i
    cases i with
    | none => exact SimpleGraph.Reachable.rfl
    | some i =>
      exact (c (f i) (k i) (g i) (z i)).symm.reachable.trans
        (c (f i) (k i) y q).reachable
  have l : ∀ u ∈ M.verts, G.Reachable u y := by
    intro u F
    rw [H] at F
    rcases F with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact e i
    · exact d i
  refine ⟨M, L, ?_, fun u F v P => (l u F).trans (l v P).symm⟩
  simpa using N.ge

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem HasCM.of_two_matchings
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M N : G.Subgraph) (i : M.IsMatching) (j : N.IsMatching)
    (k : Disjoint M.verts N.verts) (s t : ℕ)
    (c : 2 * s <= M.verts.ncard) (d : 2 * t <= N.verts.ncard)
    (x y : V) (e : ∀ u ∈ M.verts, G.Reachable u x)
    (f : ∀ v ∈ N.verts, G.Reachable v y) (h : G.Reachable x y) :
    HasCM G (s + t) := by
  have b : (M ⊔ N).IsMatching := i.sup j (by
    simpa only [i.support_eq_verts, j.support_eq_verts] using k)
  have g : (M ⊔ N).verts.ncard = M.verts.ncard + N.verts.ncard := by
    rw [Subgraph.verts_sup, Set.ncard_union_eq k]
  have l : ∀ u ∈ (M ⊔ N).verts, G.Reachable u x := by
    intro u a
    rcases a with a | a
    · exact e u a
    · exact (f u a).trans h.symm
  exact ⟨M ⊔ N, b, by omega, fun u a v m => (l u a).trans (l v m).symm⟩

theorem matching_in_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (p : Disjoint A B) (m : s <= A.card) (n : s <= B.card)
    (c : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * s ≤ M.verts.ncard ∧
      M.verts ⊆ (A : Set V) ∪ (B : Set V) ∧
      ∀ u ∈ M.verts, ∀ x ∈ (A : Set V) ∪ (B : Set V), G.Reachable u x := by
  classical
  let H := G.between (A : Set V) (B : Set V)
  obtain ⟨M₀, hM₀, f, _⟩ := HasCM.of_complete_join H A B s p m n
    (fun a k b l => ⟨c a k b l, Or.inl ⟨k, l⟩⟩)
  let M := M₀.map (Hom.ofLE (G.between_le (s := (A : Set V)) (t := (B : Set V))))
  have o : M.IsMatching := hM₀.map_ofLE G.between_le
  have e : M.verts = M₀.verts := by simp [M, Subgraph.map_verts]
  refine ⟨M, o, by simpa only [e] using f, ?_, ?_⟩
  · intro u g
    rw [e] at g
    obtain ⟨v, d, _⟩ := hM₀ g
    rcases d.adj_sub.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro u g x q
    rw [e] at g
    obtain ⟨v, d, _⟩ := hM₀ g
    rcases d.adj_sub.2 with ⟨i, j⟩ | ⟨huB, hvA⟩ <;>
      rcases q with hxA | hxB
    · exact d.adj_sub.1.reachable.trans (c x hxA v j).symm.reachable
    · exact (c u i x hxB).reachable
    · exact (c x hxA u huB).symm.reachable
    · exact d.adj_sub.1.reachable.trans (c v hvA x hxB).reachable

theorem HasCM.of_bridged_complete_joins
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B C D : Finset V) (s t : ℕ)
    (l : Disjoint A B) (m : Disjoint C D)
    (e : Disjoint ((A : Set V) ∪ (B : Set V)) ((C : Set V) ∪ (D : Set V)))
    (q : s <= A.card) (r : s <= B.card) (w : t <= C.card) (z : t <= D.card)
    (f : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (g : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (J : x ∈ (A : Set V) ∪ (B : Set V))
    (K : y ∈ (C : Set V) ∪ (D : Set V)) (p : G.Adj x y) :
    HasCM G (s + t) := by
  obtain ⟨M, E, h, j, n⟩ := matching_in_complete_join G A B s l q r f
  obtain ⟨N, F, i, k, o⟩ := matching_in_complete_join G C D t m w z g
  exact HasCM.of_two_matchings G M N E F (e.mono j k) s t
    h i x y (fun u H => n u H x J) (fun v I => o v I y K) p.reachable

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

/-- An internal matching can be extended through a complete join, with every
matching edge in the same connected component. -/
theorem HasCM.of_internal_matching_and_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X W : Finset V) (s : ℕ)
    (g : Disjoint X W) (F : X.Nonempty) (y : X.card <= s)
    (k : 2 * s <= W.card + X.card)
    (d : ∀ x ∈ X, ∀ w ∈ W, G.Adj x w)
    (M : G.Subgraph) (D : M.IsMatching)
    (q : M.verts ⊆ (W : Set V))
    (l : 2 * (s - X.card) <= M.verts.ncard) :
    HasCM G s := by
  classical
  obtain ⟨N, t, E, b⟩ := exists_submatching_card M D (s - X.card) l
  have i : N.verts ⊆ (W : Set V) := t.1.trans q
  have j : N.verts.toFinset ⊆ W := by
    intro x m
    exact i (Set.mem_toFinset.mp m)
  have o : N.verts.toFinset.card = 2 * (s - X.card) := by
    simpa only [← Set.ncard_eq_toFinset_card'] using b
  let B := W \ N.verts.toFinset
  have e : X.card ≤ B.card := by
    have H : B.card = W.card - N.verts.toFinset.card :=
      Finset.card_sdiff_of_subset j
    omega
  have v : Disjoint X B := g.mono_right Finset.sdiff_subset
  obtain ⟨J, C, f, h, c⟩ :=
    matching_in_complete_join G X B X.card v le_rfl e
      (fun x m w hw => d x m w ((Finset.mem_sdiff.mp hw).1))
  have r : Disjoint N.verts J.verts := by
    rw [Set.disjoint_left]
    intro u n A
    rcases h A with huX | huB
    · exact Finset.disjoint_left.mp g huX (i n)
    · exact (Finset.mem_sdiff.mp huB).2 (Set.mem_toFinset.mpr n)
  obtain ⟨x, m⟩ := F
  have p := HasCM.of_two_matchings G N J E C r (s - X.card) X.card
    (le_of_eq b.symm) f x x
    (fun u z => (d x m u (i z)).symm.reachable)
    (fun u z => c u z x (Or.inl m)) SimpleGraph.Reachable.rfl
  simpa only [Nat.sub_add_cancel y] using p

/-- Endpoints of a maximal matching cover every edge. If no matching has
`ell` edges, this uses at most `2 * (ell - 1)` vertices. -/
theorem exists_small_cover_of_internal_matching_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Finset V) (e : ℕ) (A : 1 <= e)
    (c : ∀ M : G.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * e) :
    ∃ D : Finset V, D ⊆ W ∧ D.card ≤ 2 * (e - 1) ∧
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ D ∨ v ∈ D := by
  classical
  have i : (⊥ : G.Subgraph).IsMatching ∧
      (⊥ : G.Subgraph).verts ⊆ (W : Set V) := by
    constructor
    · intro v t
      exact t.elim
    · exact Set.empty_subset _
  obtain ⟨M, _, b⟩ := Finite.exists_le_maximal
    (p := fun M : G.Subgraph => M.IsMatching ∧ M.verts ⊆ (W : Set V)) i
  have o := b.1.1
  have f := b.1.2
  refine ⟨M.verts.toFinset, ?_, ?_, ?_⟩
  · intro x C
    exact f (Set.mem_toFinset.mp C)
  · have s := c M o f
    rw [Set.ncard_eq_toFinset_card'] at s
    obtain ⟨k, F⟩ := o.even_card
    omega
  · intro u B v t m
    by_contra hn
    push Not at hn
    have l : u ∉ M.verts := by simpa using hn.1
    have w : v ∉ M.verts := by simpa using hn.2
    let E := G.subgraphOfAdj m
    have y : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj m
    have q : Disjoint M.verts E.verts := by
      rw [Set.disjoint_left]
      intro z d h
      have n : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using h
      rcases n with rfl | rfl
      · exact l d
      · exact w d
    have j : (M ⊔ E).IsMatching := o.sup y (by
      simpa only [o.support_eq_verts, y.support_eq_verts] using q)
    have g : (M ⊔ E).verts ⊆ (W : Set V) := by
      intro z n
      rcases n with d | h
      · exact f d
      · have n : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using h
        rcases n with rfl | rfl
        · exact B
        · exact t
    have r : M ⊔ E ≤ M := b.2 ⟨j, g⟩ le_sup_left
    apply l
    exact r.1 (Or.inr (by simp [E, subgraphOfAdj_verts]))

/-- Removing the endpoints of two small internal matchings leaves a clique
in the third colour. The two endpoint sets are chosen independently. -/
theorem strip_clique_cleanup
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (J : Disjoint X W) (L : Disjoint Y W)
    (S : X.Nonempty) (T : Y.Nonempty)
    (K : X.card < s) (N : Y.card < s)
    (k : 2 * s <= W.card + X.card)
    (l : 2 * s <= W.card + Y.card)
    (E : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (j : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (g : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (D : ¬ HasCM R s) (C : ¬ HasCM B s) :
    ∃ p : Finset V, p ⊆ W ∧
      W.card ≤ p.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      G.IsClique (p : Set V) := by
  classical
  have f : ∀ M : R.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - X.card) := by
    intro M I i
    by_contra hn
    exact D (HasCM.of_internal_matching_and_join R X W s J S K.le
      k E M I i (by omega))
  have e : ∀ M : B.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - Y.card) := by
    intro M I i
    by_contra hn
    exact C (HasCM.of_internal_matching_and_join B Y W s L T N.le
      l j M I i (by omega))
  obtain ⟨b, t, z, d⟩ :=
    exists_small_cover_of_internal_matching_bound R W (s - X.card) (by omega) f
  obtain ⟨D_B, q, r, c⟩ :=
    exists_small_cover_of_internal_matching_bound B W (s - Y.card) (by omega) e
  let p := W \ (b ∪ D_B)
  refine ⟨p, Finset.sdiff_subset, ?_, ?_⟩
  · have A : b ∪ D_B ⊆ W := Finset.union_subset t q
    have U : p.card = W.card - (b ∪ D_B).card :=
      Finset.card_sdiff_of_subset A
    have O := Finset.card_union_le b D_B
    have Z := Finset.card_le_card A
    omega
  · intro u O v Q P
    have n : u ∈ W := (Finset.mem_sdiff.mp O).1
    have o : v ∈ W := (Finset.mem_sdiff.mp Q).1
    have F : u ∉ b ∪ D_B := (Finset.mem_sdiff.mp O).2
    have H : v ∉ b ∪ D_B := (Finset.mem_sdiff.mp Q).2
    rcases g u n v o P with hr | hb | hg
    · rcases d u n v o hr with hur | hvr
      · exact (F (Finset.mem_union_left _ hur)).elim
      · exact (H (Finset.mem_union_left _ hvr)).elim
    · rcases c u n v o hb with hub | hvb
      · exact (F (Finset.mem_union_right _ hub)).elim
      · exact (H (Finset.mem_union_right _ hvb)).elim
    · exact hg

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

/-- At the stability scale `s = m + h`, strip cleaning loses at most
`40h - 8` vertices and leaves a clique on at least `2m - 58h + 10` vertices. -/
theorem strip_clique_cleanup_quantitative
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (m h : ℕ) (s : 1 <= h) (t : 1000 * h <= m)
    (p : Disjoint X W) (q : Disjoint Y W)
    (g : m - 9 * h + 1 <= X.card)
    (j : m - 9 * h + 1 <= Y.card)
    (i : X.card <= m + h - 1)
    (k : Y.card <= m + h - 1)
    (f : 2 * (m - 9 * h + 1) <= W.card)
    (o : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (c : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (b : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (n : ¬ HasCM R (m + h)) (l : ¬ HasCM B (m + h)) :
    ∃ d : Finset V, d ⊆ W ∧
      2 * m - 58 * h + 10 ≤ d.card ∧ G.IsClique (d : Set V) := by
  obtain ⟨d, e, r, a⟩ := strip_clique_cleanup R B G X Y W (m + h)
    p q (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) (by omega) (by omega)
    o c b n l
  refine ⟨d, e, ?_, a⟩
  omega

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem three_colour_cover_sdiff
    {V : Type*} (R B G : SimpleGraph V) (u v : V)
    (h : R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) :
    R.Adj u v ∨ B.Adj u v ∨ (G \ (R ⊔ B)).Adj u v := by
  by_cases hr : R.Adj u v
  · exact Or.inl hr
  by_cases hb : B.Adj u v
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ⟨(h.resolve_left hr).resolve_left hb, ?_⟩)
  exact fun h => h.elim hr hb

theorem strip_clique_cleanup_exclusive
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (i : Disjoint X W) (k : Disjoint Y W)
    (n : X.Nonempty) (o : Y.Nonempty)
    (j : X.card < s) (l : Y.card < s)
    (c : 2 * s <= W.card + X.card)
    (d : 2 * s <= W.card + Y.card)
    (g : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (b : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (a : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (f : ¬ HasCM R s) (e : ¬ HasCM B s) :
    ∃ h : Finset V, h ⊆ W ∧
      W.card ≤ h.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      (G \ (R ⊔ B)).IsClique (h : Set V) :=
  strip_clique_cleanup R B (G \ (R ⊔ B)) X Y W s i k n o j l
    c d g b
    (fun u p v q m => three_colour_cover_sdiff R B G u v (a u p v q m))
    f e

theorem strip_clique_cleanup_quantitative_exclusive
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (m h : ℕ) (r : 1 <= h) (s : 1000 * h <= m)
    (o : Disjoint X W) (p : Disjoint Y W)
    (b : m - 9 * h + 1 <= X.card)
    (e : m - 9 * h + 1 <= Y.card)
    (d : X.card <= m + h - 1)
    (f : Y.card <= m + h - 1)
    (a : 2 * (m - 9 * h + 1) <= W.card)
    (l : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (i : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (g : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (k : ¬ HasCM R (m + h)) (j : ¬ HasCM B (m + h)) :
    ∃ n : Finset V, n ⊆ W ∧
      2 * m - 58 * h + 10 ≤ n.card ∧ (G \ (R ⊔ B)).IsClique (n : Set V) :=
  strip_clique_cleanup_quantitative R B (G \ (R ⊔ B)) X Y W m h r s o p
    b e d f a l i
    (fun u t v z q => three_colour_cover_sdiff R B G u v (g u t v z q))
    k j

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability
namespace QuantitativeFourBlockCore

variable {V : Type*} [Fintype V] [DecidableEq V]
  {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}

theorem W_lower_real (p : QuantitativeFourBlockCore c m h) (d : 4 * h <= m) :
    (m : ℝ) - 4 * h ≤ p.W.card := by
  have b := p.cardZW
  have ho := p.orderedZW
  have a : m ≤ p.W.card + 4 * h := by omega
  have e : (m : ℝ) ≤ (p.W.card : ℝ) + 4 * h := by exact_mod_cast a
  linarith

theorem toEC1 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (j : Fintype.card V = 4 * m)
    (q : (1 - α / 100) * m <= (p.Z.card : ℝ)) : FiniteEC1 c m α := by
  have f : 4 * h ≤ m := by have g := a.largeM; omega
  have k := a.balanced_lower_of_near_m (p.X.card : ℝ) (by
    have g := a.cast_lower p.X.card p.lowerX
    linarith)
  have l := a.balanced_lower_of_near_m (p.Y.card : ℝ) (by
    have g := a.cast_lower p.Y.card p.lowerY
    linarith)
  have hw := a.balanced_lower_of_near_m (p.W.card : ℝ) (by
    have g := p.W_lower_real f
    have o : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith)
  have e : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg a.alpha_pos.le e
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small e
  have n : (1 - α) * m ≤ (p.Z.card : ℝ) ∧ (m : ℝ) / 2 ≤ p.Z.card := by
    constructor <;> nlinarith
  have d : ∀ i, (1 - α) * m ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact k.1
    · exact n.1
    · exact l.1
    · exact hw.1
  have b : ∀ i, (m : ℝ) / 2 ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact k.2
    · exact n.2
    · exact l.2
    · exact hw.2
  let T := PartitionExtension.extend p.ec1Blocks 3
  refine ⟨p.colors,T,extend_is_partition _ _ p.ec1Blocks_disjoint,?_,?_⟩
  · intro i
    exact (d i).trans (Nat.cast_le.mpr (card_le_card
      (PartitionExtension.subset_extend p.ec1Blocks 3 i)))
  · apply extended_exclusive_densities c p.colors p.ec1Blocks 3 α ((m : ℝ) / 2)
      EC1Joins a.alpha_pos.le (by positivity) b EC1Joins_nonempty p.ec1Blocks_good
    rw [p.ec1Blocks_outside_card j f,j]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec1_budget]

theorem toStrongEC3 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (t : Fintype.card V = 4 * m)
    (b : α / 100 * m <= (p.Z.card : ℝ))
    (d : (p.Z.card : ℝ) <= (1 - α / 100) * m) :
    StrongFiniteEC3 c m μ δ := by
  have l : 4 * h ≤ m := by have v := a.largeM; omega
  have s := p.ec3Blocks_outside_card t l
  let T := PartitionExtension.extend p.ec3Blocks 0
  have x : (T 0).card = p.W.card + 16 * h := by
    change (PartitionExtension.extend p.ec3Blocks 0 0).card = _
    rw [PartitionExtension.extend_card,s]
    simp [ec3Blocks]
  have o : (T 1).card = p.X.card := by simp [T,PartitionExtension.extend,ec3Blocks]
  have q : (T 2).card = p.Y.card := by simp [T,PartitionExtension.extend,ec3Blocks]
  have g : (T 3).card = p.Z.card := by simp [T,PartitionExtension.extend,ec3Blocks]
  have e : (T 0).card + (T 3).card = 2 * m + 8 * h := by
    have v := p.cardZW
    omega
  have w : ((T 0).card : ℝ) + ((T 3).card : ℝ) = 2 * m + 8 * h := by exact_mod_cast e
  have z := a.cast_lower p.X.card p.lowerX
  have A := a.cast_lower p.Y.card p.lowerY
  have k : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hμm := mul_nonneg a.mu_pos.le k
  have r := mul_le_mul_of_nonneg_right a.mu_le_half k
  have n := a.hMu
  have y := p.W_lower_real l
  have u := a.tau_gap
  have f : ∀ i, μ * m ≤ ((p.ec3Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · change μ * m ≤ (p.W.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.X.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Y.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Z.card : ℝ)
      nlinarith
  refine ⟨p.ec3Colors,T,extend_is_partition _ _ p.ec3Blocks_disjoint,?_,?_⟩
  · have v : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have B : α / 100 * m ≤ ((T 3).card : ℝ) := by simpa only [g] using b
    have C : ((T 3).card : ℝ) ≤ (1 - α / 100) * m := by simpa only [g] using d
    refine ⟨by linarith, ?_, by linarith⟩
    rintro j (rfl | rfl)
    · rw [o]; linarith
    · rw [q]; linarith
  · apply extended_exclusive_densities c p.ec3Colors p.ec3Blocks 0 δ (μ * m)
      EC1Joins a.delta_pos.le hμm f EC1Joins_nonempty p.ec3Blocks_good
    rw [s,t]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec3_budget]

theorem smallZ_exclusive_clique (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ)
    (f : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (t : ∀ k, ¬ HasCM (c k) (m + h))
    (T : (p.Z.card : ℝ) <= α / 100 * m) :
    ∃ j : Finset V, j ⊆ p.W ∧
      (2 - α / 100) * m - 58 * h ≤ (j.card : ℝ) ∧
      ∀ u ∈ j, ∀ v ∈ j, u ≠ v → Exclusive c (p.colors 2) u v := by
  have g := a.largeM
  have E := a.positiveH
  have M : 4 * h ≤ m := by omega
  have Q := p.lowerX
  have S := p.lowerY
  have F := p.upperX
  have G := p.upperY
  have H := a.cast_lower p.X.card p.lowerX
  have I := a.cast_lower p.Y.card p.lowerY
  have e : p.Z.card + p.W.card + 8 * h = 2 * m := by
    have U := p.cardZW
    omega
  have hsum : (p.Z.card : ℝ) + p.W.card + 8 * h = 2 * m := by exact_mod_cast e
  have s : 1000 * (h : ℝ) ≤ m := by exact_mod_cast g
  have D : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have K : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small D
  have l : 2 * (m + h) ≤ p.W.card + p.X.card := by
    have z : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.X.card := by nlinarith
    exact_mod_cast z
  have n : 2 * (m + h) ≤ p.W.card + p.Y.card := by
    have z : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.Y.card := by nlinarith
    exact_mod_cast z
  have b : ∀ u ∈ p.W, ∀ v ∈ p.W, u ≠ v →
      (c (p.colors 0)).Adj u v ∨ (c (p.colors 1)).Adj u v ∨ (c (p.colors 2)).Adj u v := by
    intro u _ v _ q
    obtain ⟨k,L⟩ := f u v q
    obtain ⟨i,hi⟩ : ∃ i, (c (p.colors i)).Adj u v :=
      ⟨p.colors.symm k,by simpa using L⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨j,r,C,d⟩ := strip_clique_cleanup_exclusive
    (c (p.colors 0)) (c (p.colors 1)) (c (p.colors 2)) p.Y p.X p.W (m + h)
    (p.disjointSides.mono subset_union_right subset_union_right)
    (p.disjointSides.mono subset_union_left subset_union_right)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) n l
    (fun y R w hw => (p.redYW y R w hw).1)
    (fun x P w hw => (p.blueXW x P w hw).1)
    b (t (p.colors 0)) (t (p.colors 1))
  have o : p.W.card ≤ j.card + 40 * h := by omega
  have A : (p.W.card : ℝ) ≤ (j.card : ℝ) + 40 * h := by exact_mod_cast o
  refine ⟨j,r,by nlinarith,?_⟩
  intro u N v O q
  have B := d N O q
  apply (exclusive_permuted_iff c p.colors 2 u v).mp
  apply (exclusive_two_iff (fun i => c (p.colors i)) u v).mpr
  exact ⟨B.1,fun z => B.2 (Or.inl z),fun J => B.2 (Or.inr J)⟩

end QuantitativeFourBlockCore

end MatchingStability

end

section

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem finite_ec2_of_weak_clique_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (p : RegimeParameters m h α μ δ) (K : Fintype.card V=4*m)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V)
    (H : Disjoint X Y) (y : Disjoint X W) (z : Disjoint Y W)
    (M : m-9*h+1 <= X.card) (N : m-9*h+1 <= Y.card)
    (P : (2-α/100)*m-58*h <= (W.card : ℝ))
    (A : ExclusiveBetween c (σ 0) X W)
    (s : ExclusiveBetween c (σ 1) Y W)
    (q : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (σ 2) u v) :
    FiniteEC2 c m α := by
  classical
  obtain ⟨W₀,hW₀,hW₀card⟩ := exists_subset_card_eq (Nat.div_le_self W.card 2)
  let W₁ := W\W₀
  have hW₁ : W₁ ⊆ W := sdiff_subset
  have F : W₀.card+W₁.card=W.card := by
    simpa only [W₁,Nat.add_comm] using card_sdiff_add_card_eq_card hW₀
  have w : W.card ≤ 2*W₀.card+1 := by omega
  have f : W₀.card ≤ W₁.card := by omega
  have b : W₀∪W₁=W := union_sdiff_of_subset hW₀
  have n : Disjoint W₀ W₁ := disjoint_sdiff_self_right
  let U : Fin 4 → Finset V := ![W₀,W₁,X,Y]
  let τ : Equiv.Perm (Fin 3) :=
    ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)).trans σ
  have l : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    exact four_blocks_disjoint W₀ W₁ X Y n
      (y.mono_right hW₀).symm (z.mono_right hW₀).symm
      (y.mono_right hW₁).symm (z.mono_right hW₁).symm H
  have O : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have R : (1 : ℝ) ≤ h := by exact_mod_cast p.positiveH
  have hαm := mul_le_mul_of_nonneg_right p.alpha_small O
  have E := p.hAlpha
  have B := p.cast_lower X.card M
  have C := p.cast_lower Y.card N
  have x : (W.card : ℝ) ≤ 2*(W₀.card : ℝ)+1 := by exact_mod_cast w
  have hbalanced₀ : (1-α)*m ≤ (W₀.card : ℝ) := by nlinarith
  have hhalf₀ : (m : ℝ)/2 ≤ W₀.card := by nlinarith
  have d := p.balanced_lower_of_near_m (X.card : ℝ) (by linarith)
  have e := p.balanced_lower_of_near_m (Y.card : ℝ) (by linarith)
  have a : ∀ i, (1-α)*m ≤ ((U i).card : ℝ) ∧ (m : ℝ)/2 ≤ (U i).card := by
    intro i
    fin_cases i
    · exact ⟨hbalanced₀,hhalf₀⟩
    · exact ⟨hbalanced₀.trans (Nat.cast_le.mpr f),
        hhalf₀.trans (Nat.cast_le.mpr f)⟩
    · exact d
    · exact e
  have o : (PartitionExtension.outside U).card+W.card+X.card+Y.card=4*m := by
    have G : (univ.biUnion U).card=∑ i, (U i).card :=
      card_biUnion (fun i _ j _ I => l i j I)
    have D := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion U))
    rw [card_univ,K,G] at D
    change (PartitionExtension.outside U).card+∑ i, (U i).card=4*m at D
    rw [Fin.sum_univ_four] at D
    change (PartitionExtension.outside U).card+
      (W₀.card+W₁.card+X.card+Y.card)=4*m at D
    omega
  have r : ((PartitionExtension.outside U).card : ℝ)+W.card+X.card+Y.card=4*m := by
    exact_mod_cast o
  have g : ((PartitionExtension.outside U).card : ℝ) ≤ α/100*m+80*h := by
    nlinarith
  have t : ∀ k S T, (k,S,T) ∈ EC2Joins →
      ExclusiveBetween c (τ k) (S.biUnion U) (T.biUnion U) := by
    intro k S T J
    simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at J
    rcases J with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have hg : ExclusiveBetween c (σ 2) W₀ W₁ := by
        intro u G v L
        exact q u (hW₀ G) v (hW₁ L) (n.forall_ne_finset G L)
      simpa [U,τ,Equiv.swap_apply_def] using hg
    · simpa [U,τ,Equiv.swap_apply_def,b] using A.symm
    · simpa [U,τ,Equiv.swap_apply_def,b] using s.symm
  refine ⟨τ,PartitionExtension.extend U 2,extend_is_partition U 2 l,?_,?_⟩
  · intro i
    exact (a i).1.trans (Nat.cast_le.mpr
      (card_le_card (PartitionExtension.subset_extend U 2 i)))
  · apply extended_exclusive_densities c τ U 2 α ((m : ℝ)/2) EC2Joins
      p.alpha_pos.le (by positivity) (fun i => (a i).2) EC2Joins_nonempty t
    have Q := p.ec2_budget ((PartitionExtension.outside U).card : ℝ) g
    rw [K,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem QuantitativeCliqueCore.toEC2
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (q : QuantitativeCliqueCore c m h) (a : RegimeParameters m h α μ δ)
    (e : Fintype.card V=4*m) : FiniteEC2 c m α := by
  apply finite_ec2_of_weak_clique_core c a e q.colors q.X q.Y q.W
    q.disjointXY q.disjointXW q.disjointYW q.lowerX q.lowerY
    _ q.redXW q.blueYW q.greenW
  have f := q.lowerW
  have g := a.largeM
  have b : 2*m+10 ≤ q.W.card+58*h := by omega
  have d : 2*(m : ℝ)+10 ≤ q.W.card+58*h := by exact_mod_cast b
  have hαm := mul_nonneg a.alpha_pos.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

end MatchingStability

end

section

namespace MatchingStability

theorem bipartite_component_rectangle
    {A B R C : Type*} (d : A → R) (m : B → R) (e : A → C) (k : B → C)
    (c : ∀ a b, d a = m b ∨ e a = k b)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (hblue₀ : e a₀ = k b₀) (hblue₁ : e a₁ = k b₁)
    (g : e a₀ ≠ e a₁)
    (l : ∃ a a', d a ≠ d a') :
    d a₀ ≠ d a₁ ∧
      (∀ a, (d a = d a₀ ∧ e a = e a₀) ∨
        (d a = d a₁ ∧ e a = e a₁)) ∧
      (∀ b, (m b = d a₁ ∧ k b = e a₀) ∨
        (m b = d a₀ ∧ k b = e a₁)) := by
  classical
  have hr₀₁ : d a₀ = m b₁ := (c a₀ b₁).resolve_right
    (fun h => g (h.trans hblue₁.symm))
  have hr₁₀ : d a₁ = m b₀ := (c a₁ b₀).resolve_right
    (fun h => g (hblue₀.trans h.symm))
  have f : ∀ a, if e a = e a₀ then d a = d a₀ else d a = d a₁ := by
    intro a
    split_ifs with h
    · exact ((c a b₁).resolve_right
        (fun h' => g (h.symm.trans (h'.trans hblue₁.symm)))).trans hr₀₁.symm
    · exact ((c a b₀).resolve_right
        (fun h' => h (h'.trans hblue₀.symm))).trans hr₁₀.symm
  have i : ∀ b, if k b = e a₀ then m b = d a₁ else m b = d a₀ := by
    intro b
    split_ifs with h
    · exact ((c a₁ b).resolve_right
        (fun h' => g (h.symm.trans h'.symm))).symm
    · exact ((c a₀ b).resolve_right (fun h' => h h'.symm)).symm
  have j : d a₀ ≠ d a₁ := by
    intro heq
    obtain ⟨a, a', q⟩ := l
    have r : d a = d a₀ := by
      simpa [heq] using f a
    have o : d a' = d a₀ := by
      simpa [heq] using f a'
    exact q (r.trans o.symm)
  refine ⟨j, ?_, ?_⟩
  · intro a
    by_cases h : e a = e a₀
    · exact Or.inl ⟨by simpa [h] using f a, h⟩
    · have n : d a = d a₁ := by simpa [h] using f a
      have p : e a = k b₁ := (c a b₁).resolve_left
        (fun h' => j (hr₀₁.trans (h'.symm.trans n)))
      exact Or.inr ⟨n, p.trans hblue₁.symm⟩
  · intro b
    by_cases h : k b = e a₀
    · exact Or.inl ⟨by simpa [h] using i b, h⟩
    · have n : m b = d a₀ := by simpa [h] using i b
      have p : e a₁ = k b := (c a₁ b).resolve_left
        (fun h' => j (n.symm.trans h'.symm))
      exact Or.inr ⟨n, p.symm⟩

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

theorem bipartite_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (v : Disjoint A D) (L : A.card = 2 * m) (N : D.card = 2 * m + 1)
    (c : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (I : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2 * (m + 1))
    (F : ¬ HasCM B (m + 1)) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d) ∧
      (∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d) := by
  classical
  obtain ⟨X, l, E, w, J, b⟩ := bipartite_vertex_cover R A D v (m + 1) I
  have H : X.card ≤ m := by omega
  have G : E.card ≤ m := by omega
  have j : m + 1 ≤ (D \ E).card := by
    rw [Finset.card_sdiff_of_subset w]
    omega
  have f : ∀ a ∈ A \ X, ∀ d ∈ D \ E, B.Adj a d := by
    intro a K d e
    have q := Finset.mem_sdiff.mp K
    have n := Finset.mem_sdiff.mp e
    apply (c a q.1 d n.1).resolve_left
    intro h
    rcases b a q.1 d n.1 h with p | he
    · exact q.2 p
    · exact n.2 he
  have s : (A \ X).card ≤ m := by
    by_contra! hbig
    exact F (HasCM.of_complete_join B (A \ X) (D \ E) (m + 1)
      (v.mono Finset.sdiff_subset Finset.sdiff_subset) (by omega) j f)
  have o : X.card = m := by
    have O := Finset.card_sdiff_of_subset l
    have p := Finset.card_le_card l
    omega
  have k : E = ∅ := Finset.card_eq_zero.mp (by omega)
  let Y := A \ X
  have g : Y.card = m := by
    dsimp [Y]
    rw [Finset.card_sdiff_of_subset l]
    omega
  have i : ∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d := by
    intro y C d e
    have r := Finset.mem_sdiff.mp C
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases b y r.1 d e h with p | he
      · exact r.2 p
      · simpa [k] using he
    exact ⟨(c y r.1 d e).resolve_left hnot, hnot⟩
  have t : ∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d := by
    intro x p d e
    have u := l p
    have hnot : ¬ B.Adj x d := by
      intro h
      apply F
      exact HasCM.of_complete_join_and_extra_edge B Y D m
        (v.mono Finset.sdiff_subset Finset.Subset.rfl) g.ge (by omega)
        (fun y C d e => (i y C d e).1) x d
        (by simpa [Y, p] using p) (fun z => Finset.disjoint_left.mp v u z) e h
    exact ⟨(c x u d e).resolve_right hnot, hnot⟩
  refine ⟨X, Y, ?_, ?_, o, g, t, i⟩
  · exact disjoint_sdiff_self_right
  · exact Finset.union_sdiff_of_subset l

theorem bipartite_components_dichotomy
    {V : Type*} (G : SimpleGraph V) (A D : Finset V) (v₀ : V)
    (c : G.IsBipartiteWith (A : Set V) (D : Set V)) :
    (∃ C : G.ConnectedComponent, ∀ u v, G.Adj u v → u ∈ C.supp) ∨
    (∃ a₀ ∈ A, ∃ d₀ ∈ D, ∃ a₁ ∈ A, ∃ d₁ ∈ D,
      G.Adj a₀ d₀ ∧ G.Adj a₁ d₁ ∧
      G.connectedComponentMk a₀ ≠ G.connectedComponentMk a₁) := by
  classical
  by_cases hex : ∃ a ∈ A, ∃ d ∈ D, G.Adj a d
  · obtain ⟨a, l, d, m, g⟩ := hex
    by_cases hall : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y →
        G.connectedComponentMk x = G.connectedComponentMk a
    · refine Or.inl ⟨G.connectedComponentMk a, ?_⟩
      intro u v b
      rcases c.mem_of_adj b with h | h
      · exact hall u h.1 v h.2 b
      · exact (ConnectedComponent.sound b.reachable).trans (hall v h.2 u h.1 b.symm)
    · push Not at hall
      obtain ⟨a', f, k, i, e, j⟩ := hall
      exact Or.inr ⟨a, l, d, m, a', f, k, i, g, e, j.symm⟩
  · refine Or.inl ⟨G.connectedComponentMk v₀, ?_⟩
    intro u v b
    exfalso
    rcases c.mem_of_adj b with h | h
    · exact hex ⟨u, h.1, v, h.2, b⟩
    · exact hex ⟨v, h.2, u, h.1, b.symm⟩

theorem edge_of_component_ne
    {V : Type*} {R B : SimpleGraph V} {u v : V}
    (a : R.Adj u v ∨ B.Adj u v)
    (b : B.connectedComponentMk u ≠ B.connectedComponentMk v) :
    R.Adj u v ∧ ¬ B.Adj u v := by
  have hnot : ¬ B.Adj u v := fun h => b (ConnectedComponent.sound h.reachable)
  exact ⟨a.resolve_right hnot, hnot⟩

theorem bipartite_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (J : Disjoint A D) (Q : A.card = 2 * m) (S : D.card = 2 * m + 1)
    (b : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (M : ¬ HasCM R (m + 1)) (L : ¬ HasCM B (m + 1))
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (k : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (u : ∃ a ∈ A, ∃ a' ∈ A, R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  have O : ∀ a : A, ∀ d : D,
      R.connectedComponentMk a = R.connectedComponentMk d ∨
      B.connectedComponentMk a = B.connectedComponentMk d := by
    intro a d
    rcases b a a.property d d.property with h | h
    · exact Or.inl (ConnectedComponent.sound h.reachable)
    · exact Or.inr (ConnectedComponent.sound h.reachable)
  obtain ⟨G, t, p⟩ := bipartite_component_rectangle
    (fun a : A => R.connectedComponentMk a) (fun d : D => R.connectedComponentMk d)
    (fun a : A => B.connectedComponentMk a) (fun d : D => B.connectedComponentMk d)
    O ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
    (ConnectedComponent.sound hb₀.reachable) (ConnectedComponent.sound hb₁.reachable) k
    (by obtain ⟨a, N, a', K, h⟩ := u; exact ⟨⟨a, N⟩, ⟨a', K⟩, h⟩)
  let X := A.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Y := A \ X
  let W := D.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Z := D \ W
  have j : X ⊆ A := Finset.filter_subset _ _
  have r : Y ⊆ A := Finset.sdiff_subset
  have i : W ⊆ D := Finset.filter_subset _ _
  have s : Z ⊆ D := Finset.sdiff_subset
  have e : ∀ x ∈ X, R.connectedComponentMk x = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk x = B.connectedComponentMk a₀ := by
    intro x n
    rcases t ⟨x, j n⟩ with h | h
    · exact h
    · exact (k ((Finset.mem_filter.mp n).2.symm.trans h.2)).elim
  have f : ∀ y ∈ Y, R.connectedComponentMk y = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk y = B.connectedComponentMk a₁ := by
    intro y o
    rcases t ⟨y, r o⟩ with h | h
    · exact ((Finset.mem_sdiff.mp o).2 (Finset.mem_filter.mpr ⟨r o, h.2⟩)).elim
    · exact h
  have c : ∀ w ∈ W, R.connectedComponentMk w = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk w = B.connectedComponentMk a₀ := by
    intro w hw
    rcases p ⟨w, i hw⟩ with h | h
    · exact h
    · exact (k ((Finset.mem_filter.mp hw).2.symm.trans h.2)).elim
  have g : ∀ z ∈ Z, R.connectedComponentMk z = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk z = B.connectedComponentMk a₁ := by
    intro z l
    rcases p ⟨z, s l⟩ with h | h
    · exact ((Finset.mem_sdiff.mp l).2 (Finset.mem_filter.mpr ⟨s l, h.2⟩)).elim
    · exact h
  have E : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z := by
    intro x n z l
    apply edge_of_component_ne (b x (j n) z (s l))
    rw [(e x n).2, (g z l).2]
    exact k
  have F : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w := by
    intro y o w hw
    apply edge_of_component_ne (b y (r o) w (i hw))
    rw [(f y o).2, (c w hw).2]
    exact k.symm
  have v : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w := by
    intro x n w hw
    apply edge_of_component_ne (b x (j n) w (i hw)).symm
    rw [(e x n).1, (c w hw).1]
    exact G
  have C : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z := by
    intro y o z l
    apply edge_of_component_ne (b y (r o) z (s l)).symm
    rw [(f y o).1, (g z l).1]
    exact G.symm
  have H : X.card + Y.card = 2 * m := by
    have P := Finset.card_sdiff_of_subset j
    have n := Finset.card_le_card j
    change X.card + (A \ X).card = 2 * m
    omega
  have I : Z.card + W.card = 2 * m + 1 := by
    have P := Finset.card_sdiff_of_subset i
    have hw := Finset.card_le_card i
    change (D \ W).card + W.card = 2 * m + 1
    omega
  have q : X.card = m ∧ Y.card = m := by
    by_cases hw : m + 1 ≤ W.card
    · have n : X.card ≤ m := by
        by_contra! hbig
        exact L (HasCM.of_complete_join B X W (m + 1) (J.mono j i)
          (by omega) hw (fun x n w hw => (v x n w hw).1))
      have o : Y.card ≤ m := by
        by_contra! hbig
        exact M (HasCM.of_complete_join R Y W (m + 1) (J.mono r i)
          (by omega) hw (fun y o w hw => (F y o w hw).1))
      omega
    · have l : m + 1 ≤ Z.card := by omega
      have n : X.card ≤ m := by
        by_contra! hbig
        exact M (HasCM.of_complete_join R X Z (m + 1) (J.mono j s)
          (by omega) l (fun x n z l => (E x n z l).1))
      have o : Y.card ≤ m := by
        by_contra! hbig
        exact L (HasCM.of_complete_join B Y Z (m + 1) (J.mono r s)
          (by omega) l (fun y o z l => (C y o z l).1))
      omega
  exact ⟨X, Y, Z, W, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset j,
    disjoint_sdiff_self_left, Finset.sdiff_union_of_subset i,
    q.1, q.2, E, F, v, C⟩

theorem bipartite_two_color_exact
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (o : Disjoint A D) (r : A.card = 2 * m) (q : D.card = 2 * m + 1)
    (k : R.IsBipartiteWith (A : Set V) (D : Set V))
    (j : B.IsBipartiteWith (A : Set V) (D : Set V))
    (f : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (u : ¬ HasCM R (m + 1)) (s : ¬ HasCM B (m + 1)) :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧ Z.card ≤ m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  have l : ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
    rcases bipartite_components_dichotomy R A D v₀ k with hOneR | hTwoR
    · obtain ⟨C, t⟩ := hOneR
      obtain ⟨X, Y, h, e, b, c, i, g⟩ :=
        bipartite_strip_of_ordinary_matching_bound R B A D m o r q f
          (matching_bound_of_edges_in_one_component (m + 1) u C t) s
      refine ⟨Y, X, ∅, D, h.symm, by simpa [Finset.union_comm] using e,
        by simp, by simp, c, b, ?_, i, g, ?_⟩ <;> simp
    · rcases bipartite_components_dichotomy B A D v₀ j with hOneB | hTwoB
      · obtain ⟨C, t⟩ := hOneB
        obtain ⟨X, Y, h, e, b, c, g, i⟩ :=
          bipartite_strip_of_ordinary_matching_bound B R A D m o r q
            (fun a E d o => (f a E d o).symm)
            (matching_bound_of_edges_in_one_component (m + 1) s C t) u
        refine ⟨X, Y, ∅, D, h, e, by simp, by simp,
          b, c, ?_, i, g, ?_⟩ <;> simp
      · obtain ⟨r₀, hr₀, _, _, r₁, hr₁, _, _, _, _, p⟩ := hTwoR
        obtain ⟨a₀, ha₀, d₀, hd₀, a₁, ha₁, d₁, hd₁, hb₀, hb₁, n⟩ := hTwoB
        exact bipartite_rectangle_of_component_witnesses R B A D m o r q f u s
          a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ n ⟨r₀, hr₀, r₁, hr₁, p⟩
  obtain ⟨X, Y, Z, W, h, hXYunion, hZW, hZWunion, b, c,
    hRXZ, hRYW, hBXW, hBYZ⟩ := l
  by_cases hZ : Z.card ≤ m
  · exact ⟨X, Y, Z, W, h, hXYunion, hZW, hZWunion, b, c,
      hZ, hRXZ, hRYW, hBXW, hBYZ⟩
  · have v : W.card ≤ m := by
      have F := Finset.card_union_of_disjoint hZW
      rw [hZWunion, q] at F
      omega
    exact ⟨Y, X, W, Z, h.symm, by simpa [Finset.union_comm] using hXYunion,
      hZW.symm, by simpa [Finset.union_comm] using hZWunion, c, b,
      v, hRYW, hRXZ, hBYZ, hBXW⟩

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

structure FourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardX : X.card = m
  cardY : Y.card = m
  cardZ : Z.card ≤ m
  cardZW : Z.card + W.card = 2 * m + 1
  redXZ : ∀ x ∈ X, ∀ z ∈ Z, (c (colors 0)).Adj x z
  redYW : ∀ y ∈ Y, ∀ w ∈ W, (c (colors 0)).Adj y w
  blueXW : ∀ x ∈ X, ∀ w ∈ W, (c (colors 1)).Adj x w
  blueYZ : ∀ y ∈ Y, ∀ z ∈ Z, (c (colors 1)).Adj y z
  greenZW : ∀ z ∈ Z, ∀ w ∈ W, (c (colors 2)).Adj z w
  greenXY : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, (c (colors 2)).Adj x y
  greenW : m + 2 ≤ W.card → (c (colors 2)).IsClique (W : Set V)

theorem FourBlockCore.card_union
    {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) : ((p.X ∪ p.Y) ∪ (p.Z ∪ p.W)).card = 4 * m + 1 := by
  rw [Finset.card_union_of_disjoint p.disjointSides,
    Finset.card_union_of_disjoint p.disjointXY, Finset.card_union_of_disjoint p.disjointZW,
    p.cardX, p.cardY, p.cardZW]
  omega

theorem FourBlockCore.exists_outside
    {V : Type*} [Fintype V] [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) (a : 4 * m + 1 < Fintype.card V) :
    ∃ v : V, v ∉ (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) := by
  by_contra! h
  have heq : (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  have b := p.card_union
  rw [heq, Finset.card_univ] at b
  omega

def FourBlockCore.map
    {V U : Type*} [DecidableEq V] [DecidableEq U]
    {c : Fin 3 → SimpleGraph V} {d : Fin 3 → SimpleGraph U} {m : ℕ}
    (p : FourBlockCore c m) (f : V ↪ U)
    (e : ∀ k u v, (c k).Adj u v → (d k).Adj (f u) (f v)) : FourBlockCore d m where
  colors := p.colors
  X := p.X.map f
  Y := p.Y.map f
  Z := p.Z.map f
  W := p.W.map f
  disjointXY := (Finset.disjoint_map f).mpr p.disjointXY
  disjointZW := (Finset.disjoint_map f).mpr p.disjointZW
  disjointSides := by
    rw [← Finset.map_union, ← Finset.map_union]
    exact (Finset.disjoint_map f).mpr p.disjointSides
  cardX := by simpa using p.cardX
  cardY := by simpa using p.cardY
  cardZ := by simpa using p.cardZ
  cardZW := by simpa using p.cardZW
  redXZ := by
    intro x j z n
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp j
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp n
    exact e _ _ _ (p.redXZ a g b i)
  redYW := by
    intro y l w hw
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp l
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp hw
    exact e _ _ _ (p.redYW a g b i)
  blueXW := by
    intro x j w hw
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp j
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp hw
    exact e _ _ _ (p.blueXW a g b i)
  blueYZ := by
    intro y l z n
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp l
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp n
    exact e _ _ _ (p.blueYZ a g b i)
  greenZW := by
    intro z n w hw
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp n
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp hw
    exact e _ _ _ (p.greenZW a g b i)
  greenXY := by
    intro r x j y l
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp j
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp l
    exact e _ _ _ (p.greenXY (Finset.map_nonempty.mp r) a g b i)
  greenW := by
    intro q x j y l o
    obtain ⟨a, g, rfl⟩ := Finset.mem_map.mp j
    obtain ⟨b, i, rfl⟩ := Finset.mem_map.mp l
    exact e _ _ _ (p.greenW (by simpa using q) g i (fun h => o (congrArg f h)))

def FourBlockCore.zero
    {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V) (v : V) : FourBlockCore c 0 where
  colors := Equiv.refl _
  X := ∅
  Y := ∅
  Z := ∅
  W := {v}
  disjointXY := by simp
  disjointZW := by simp
  disjointSides := by simp
  cardX := by simp
  cardY := by simp
  cardZ := by simp
  cardZW := by simp
  redXZ := by simp
  redYW := by simp
  blueXW := by simp
  blueYZ := by simp
  greenZW := by simp
  greenXY := by simp
  greenW := by simp

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem odd_components_ncard_eq_of_reachable_eq
    {V : Type*} {G H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  change
    ({c : Quot G.Reachable | Odd ({v : V | Quot.mk G.Reachable v = c} : Set V).ncard} :
      Set (Quot G.Reachable)).ncard =
    ({c : Quot H.Reachable | Odd ({v : V | Quot.mk H.Reachable v = c} : Set V).ncard} :
      Set (Quot H.Reachable)).ncard
  rw [h]

theorem reachable_eq_of_adj_reachable
    {V : Type*} {G H : SimpleGraph V} (b : G <= H)
    (a : ∀ x y, H.Adj x y → G.Reachable x y) :
    G.Reachable = H.Reachable := by
  ext x y
  constructor
  · exact fun h => h.mono b
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih => exact (a u v huv).trans ih

theorem maximal_perfect_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (e : G.IsMatchingFree)
    (i : ∀ H : SimpleGraph V, G < H → ∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ S : Set V, G.IsTutteViolator S ∧ S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts S).coe.IsClique C.supp := by
  classical
  obtain ⟨S, l⟩ : ∃ S, G.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨M, k⟩ := (SimpleGraph.tutte (G := G)).mpr hn
    exact e M k
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  let J : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (x ∈ S ∨ y ∈ S ∨
      ∃ a : x ∉ S, ∃ c : y ∉ S,
        K.Reachable ⟨x, ⟨by trivial, a⟩⟩ ⟨y, ⟨by trivial, c⟩⟩)
    symm.symm := by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with a | c | ⟨a, c, m⟩
      · exact Or.inr (Or.inl a)
      · exact Or.inl c
      · exact Or.inr (Or.inr ⟨c, a, m.symm⟩)
    loopless.irrefl := fun _ h => h.1 rfl }
  have g : G ≤ J := by
    intro x y b
    refine ⟨b.ne, ?_⟩
    by_cases a : x ∈ S
    · exact Or.inl a
    by_cases c : y ∈ S
    · exact Or.inr (Or.inl c)
    exact Or.inr (Or.inr ⟨a, c,
      (show K.Adj ⟨x, ⟨by trivial, a⟩⟩ ⟨y, ⟨by trivial, c⟩⟩ from
        Subgraph.deleteVerts_adj.mpr ⟨by trivial, a, by trivial, c, b⟩).reachable⟩)
  have d : K.Reachable = ((⊤ : J.Subgraph).deleteVerts S).coe.Reachable := by
    apply reachable_eq_of_adj_reachable (G := K)
      (H := ((⊤ : J.Subgraph).deleteVerts S).coe)
      (Subgraph.deleteVerts_mono' (G := G) (G' := J) S g)
    intro x y b
    have n : J.Adj x y := Subgraph.coe_adj_sub _ _ _ b
    rcases n.2 with a | c | ⟨a, c, m⟩
    · exact (x.property.2 a).elim
    · exact (y.property.2 c).elim
    · exact m
  have j : J.IsTutteViolator S := by
    have o := odd_components_ncard_eq_of_reachable_eq d
    change S.ncard < K.oddComponents.ncard at l
    change S.ncard < ((⊤ : J.Subgraph).deleteVerts S).coe.oddComponents.ncard
    exact l.trans_eq o
  have f : J ≤ G := by
    by_contra hn
    obtain ⟨M, k⟩ := i J (lt_of_le_not_ge g hn)
    exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching k S j
  refine ⟨S, l, ?_, ?_⟩
  · intro x a y b
    exact f ⟨b, Or.inl a⟩
  · intro C x a y c b
    exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
      y.property.2, f ⟨fun h => b (Subtype.ext h),
        Or.inr (Or.inr ⟨x.property.2, y.property.2, C.reachable_of_mem_supp a c⟩)⟩⟩

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem universal_extension_adj_original
    {V W : Type*} (G : SimpleGraph V) (x y : V) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.ne]
  · simp [hxy]

theorem universal_extension_perfect_matching_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k q : ℕ)
    (j : Fintype.card V = 2 * k + q) :
    (∃ P : ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).Subgraph, P.IsPerfectMatching) ↔
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := universal_extension_adj_original G _ _ }
  constructor
  · rintro ⟨P, m⟩
    obtain ⟨M, h, a⟩ := matching_restriction_of_perfect_matching f P m
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at a
    have o : M.vertsᶜ.ncard ≤ q := by
      simpa only [Set.compl_range_inl, Set.ncard_range_of_injective Sum.inr_injective,
        Nat.card_eq_fintype_card, Fintype.card_fin] using a
    have hsum := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at hsum
    exact ⟨M, h, by omega⟩
  · rintro ⟨M, h, e⟩
    obtain ⟨M₀, _, hM₀, hM₀card⟩ := exists_submatching_card M h k e
    let N := M₀.map f.toHom
    have l : N.IsMatching := hM₀.map f.toHom f.injective
    have i : N.verts = Sum.inl '' M₀.verts := rfl
    let U : Set (V ⊕ Fin q) := Sum.inl '' M₀.vertsᶜ
    let W : Set (V ⊕ Fin q) := Set.range Sum.inr
    have n : Disjoint U W := by
      rw [Set.disjoint_left]
      rintro x ⟨u, _, rfl⟩ ⟨w, hw⟩
      cases hw
    have d : U ∪ W = N.vertsᶜ := by
      rw [i]
      ext x
      cases x <;> simp [U, W]
    have b : U.ncard = q := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      have hsum := Set.ncard_add_ncard_compl M₀.verts
      simp only [Nat.card_eq_fintype_card] at hsum
      omega
    have c : W.ncard = q := by
      rw [Set.ncard_range_of_injective Sum.inr_injective]
      simp
    apply perfect_matching_of_complete_unmatched_join H N l U W n d
      (b.trans c.symm)
    rintro x ⟨u, _, rfl⟩ y ⟨w, rfl⟩
    simp [H]

theorem star_structure_comap_embedding
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set W) (j : S ⊆ H.universalVerts)
    (a : ∀ C : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent,
      ((⊤ : H.Subgraph).deleteVerts S).coe.IsClique C.supp) :
    f ⁻¹' S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.IsClique C.supp := by
  let A := f ⁻¹' S
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  let L := ((⊤ : H.Subgraph).deleteVerts S).coe
  let e : K ↪g L := {
    toFun := fun x => ⟨f x, by exact ⟨by trivial, x.property.2⟩⟩
    inj' := by
      intro x y h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mp (Subgraph.coe_adj_sub _ _ _ h)⟩
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mpr (Subgraph.coe_adj_sub _ _ _ h)⟩ }
  constructor
  · intro x c y b
    exact f.map_adj_iff.mp (j c (f.injective.ne b))
  · intro C x c y l b
    have k := (C.reachable_of_mem_supp c l).map e.toHom
    let D := L.connectedComponentMk (e x)
    have d : e x ∈ D.supp := rfl
    have i : e y ∈ D.supp := ConnectedComponent.sound k.symm
    exact e.map_adj_iff.mp (a D d i (e.injective.ne b))

theorem maximal_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (v : 2 * k <= Fintype.card V)
    (n : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * k)
    (r : ∀ F : SimpleGraph V, G < F →
      ∃ M : F.Subgraph, M.IsMatching ∧ 2 * k <= M.verts.ncard) :
    ∃ A : Set V, A ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp := by
  classical
  let q := Fintype.card V - 2 * k
  have c : Fintype.card V = 2 * k + q := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have j : H.IsMatchingFree := by
    intro P u
    obtain ⟨M, p, a⟩ := (universal_extension_perfect_matching_iff G k q c).mp ⟨P, u⟩
    exact (n M p).not_ge a
  obtain ⟨J, i, b, m⟩ := SimpleGraph.exists_maximal_isMatchingFree j
  let F := J.comap (Sum.inl : V → V ⊕ Fin q)
  have o : G ≤ F := by
    intro x y l
    exact i ((universal_extension_adj_original G x y).mpr l)
  have t : ((Fᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ) ≤ J := by
    intro x y l
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (universal_extension_adj_original F x y).mp l
      | inr y => exact i (by simp [H])
    | inr x =>
      cases y with
      | inl y => exact i (by simp [H])
      | inr y => exact i (by simpa [H] using l.ne)
  have e : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2 * k := by
    intro M p
    by_contra! a
    obtain ⟨P, u⟩ := (universal_extension_perfect_matching_iff F k q c).mpr ⟨M, p, a⟩
    exact b.mono t P u
  have s : F ≤ G := by
    by_contra hn
    obtain ⟨M, p, a⟩ := r F (lt_of_le_not_ge o hn)
    exact (e M p).not_ge a
  let f : G ↪g J := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      exact ⟨fun h => s h, fun h => o h⟩ }
  obtain ⟨S, _, w, d⟩ := maximal_perfect_matching_free_star J b m
  exact ⟨f ⁻¹' S, star_structure_comap_embedding f S w d⟩

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem matching_card_even
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (a : M.IsMatching) :
    Even M.verts.ncard := by
  classical
  simpa only [← Set.ncard_eq_toFinset_card'] using a.even_card

theorem matching_card_le_of_lt_two_succ
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (b : M.IsMatching)
    (m : ℕ) (a : M.verts.ncard < 2 * (m + 1)) : M.verts.ncard ≤ 2 * m := by
  obtain ⟨k, c⟩ := matching_card_even M b
  omega

theorem exists_essential_vertex_of_no_larger_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (a : 2 * m + 2 <= Fintype.card V) (b : ¬ HasCM G (m + 1)) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  apply exists_essential_vertex G hG m a
  intro M c
  exact matching_card_le_of_lt_two_succ M c m
    ((not_hasCM_iff_of_preconnected (m + 1) hG.preconnected).mp b M c)

theorem matching_induce_with_verts
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (e : M.IsMatching)
    (S : Set V) (b : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧
      N.verts = Subtype.val ⁻¹' M.verts ∧ N.verts.ncard = M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N, ?_, rfl, ?_⟩
  · intro v d
    obtain ⟨w, c, a⟩ := e d
    refine ⟨⟨w, b c.snd_mem⟩, c, ?_⟩
    intro z f
    exact Subtype.ext (a z f)
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v d
    exact ⟨⟨v, b d⟩, rfl⟩

theorem HasCM.exists_component
    {V : Type*} {G : SimpleGraph V} {s : ℕ} (j : 1 <= s) (h : HasCM G s) :
    ∃ C : G.ConnectedComponent, HasCM C.toSimpleGraph s := by
  obtain ⟨M, e, b, c⟩ := h
  obtain ⟨v, i⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.verts.ncard ≠ 0)
  let C := G.connectedComponentMk v
  have d : M.verts ⊆ C.supp := by
    intro u g
    exact ConnectedComponent.sound (c u g v i)
  obtain ⟨N, f, _, a⟩ := matching_induce_with_verts G M e C.supp d
  refine ⟨C, HasCM.of_preconnected C.connected_toSimpleGraph.preconnected N f ?_⟩
  simpa only [a] using b

theorem component_unique_of_large_CM_components
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (c : Fintype.card V <= 4 * m + 3)
    (a : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 <= C.supp.ncard)
    (C D : G.ConnectedComponent) (d : HasCM C.toSimpleGraph m)
    (e : HasCM D.toSimpleGraph m) : C = D := by
  by_contra hne
  have f : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have h := a C d
  have g := a D e
  have hsum := Set.ncard_union_eq f
  have b := Set.ncard_le_card (C.supp ∪ D.supp)
  simp only [Nat.card_eq_fintype_card] at b
  omega

theorem exists_vertex_killing_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (L : 1 <= m)
    (o : Fintype.card V <= 4 * m + 3) (E : ¬ HasCM G (m + 1))
    (c : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 <= C.supp.ncard) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, H⟩ := hCM.exists_component L
  have i : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using c C H
  have q : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    E (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, P⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m i q
  refine ⟨v, ?_⟩
  rintro ⟨M, K, j, k⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have I : N.IsMatching := K.map f Subtype.val_injective
  have n : N.verts = Subtype.val '' M.verts := rfl
  have b : 2 * m ≤ N.verts.ncard := by
    rw [n, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact j
  have l : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [n, Set.mem_image]
    rintro u ⟨Q, F, rfl⟩ w ⟨w', hw', rfl⟩
    exact (k Q F w' hw').map f
  have p : (v : V) ∉ N.verts := by
    rw [n]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, O⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have r : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (l w hw u O)
  obtain ⟨z, t, _, e⟩ := matching_induce_with_verts G N I D.supp r
  have J : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected z t
      (by simpa only [e] using b)
  have A : D = C := component_unique_of_large_CM_components G m o c D C J H
  have B : N.verts ⊆ C.supp := A ▸ r
  obtain ⟨y, s, a, d⟩ := matching_induce_with_verts G N I C.supp B
  have x := P y s (by simpa only [d] using b)
  rw [a] at x
  exact p x

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

def BalancedMissingCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ A D : Finset V, Disjoint A D ∧ A ∪ D = Finset.univ ∧
    A.card = 2 * m ∧ D.card = 2 * m + 1 ∧
    ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d

theorem component_large_of_no_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    (c : Fintype.card V = 4 * m + 1) (e : ¬ BalancedMissingCut G m)
    (C : G.ConnectedComponent) (n : HasCM C.toSimpleGraph m) :
    2 * m + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have i : 2 * m ≤ C.supp.ncard := by
    obtain ⟨M, _, g, _⟩ := n
    have b := Set.ncard_le_card M.verts
    change M.verts.ncard ≤ Nat.card C.supp at b
    simp only [Nat.card_coe_set_eq] at b
    omega
  let T := C.supp.toFinset
  have h : T.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have a : ∀ u ∈ T, ∀ v ∈ Finset.univ \ T, ¬ G.Adj u v := by
    intro u j v k f
    have l := C.mem_supp_of_adj_mem_supp (by simpa [T] using j) f
    exact (Finset.mem_sdiff.mp k).2 (by simpa [T] using l)
  have d : T.card = 2 * m ∨ T.card = 2 * m + 1 := by omega
  apply e
  rcases d with hT | hT
  · refine ⟨T, Finset.univ \ T, disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), hT, ?_, a⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, c, hT]
    omega
  · refine ⟨Finset.univ \ T, T, disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _), ?_, hT, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, c, hT]
      omega
    · intro u j v k f
      exact a v k u j f.symm

theorem three_color_cover_permuted
    {V : Type*} (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (a : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) {u v : V} (d : u ≠ v) :
    (c (σ 0)).Adj u v ∨ (c (σ 1)).Adj u v ∨ (c (σ 2)).Adj u v := by
  obtain ⟨k, e⟩ := a u v d
  obtain ⟨j, b⟩ : ∃ j, (c (σ j)).Adj u v := ⟨σ.symm k, by simpa using e⟩
  fin_cases j
  · exact Or.inl b
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr b)

theorem four_block_core_of_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (f : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (E : ∀ k, ¬ HasCM (c k) (m + 1))
    (i : Fin 3) (χ : BalancedMissingCut (c i) m) :
    Nonempty (FourBlockCore c m) := by
  classical
  obtain ⟨A, D, M, _, N, r, C⟩ := χ
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let H := c (σ 2)
  have P : σ 2 = i := by simp [σ]
  have t : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d := by
    intro a κ d μ
    have L : a ≠ d := fun h => Finset.disjoint_left.mp M κ (h.symm ▸ μ)
    rcases three_color_cover_permuted c σ f L with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (C a κ d μ (by simpa only [P] using h)).elim
  let Δ := R.between (A : Set V) (D : Set V)
  let ω := B.between (A : Set V) (D : Set V)
  have q : Disjoint (A : Set V) (D : Set V) := by
    simpa using M
  have ζ : Δ.IsBipartiteWith (A : Set V) (D : Set V) := R.between_isBipartiteWith q
  have δ : ω.IsBipartiteWith (A : Set V) (D : Set V) := B.between_isBipartiteWith q
  have ε : ¬ HasCM Δ (m + 1) := fun h => E (σ 0) (h.mono R.between_le)
  have γ : ¬ HasCM ω (m + 1) := fun h => E (σ 1) (h.mono B.between_le)
  have O : ∀ a ∈ A, ∀ d ∈ D, Δ.Adj a d ∨ ω.Adj a d := by
    intro a κ d μ
    rcases t a κ d μ with h | h
    · exact Or.inl ⟨h, Or.inl ⟨κ, μ⟩⟩
    · exact Or.inr ⟨h, Or.inl ⟨κ, μ⟩⟩
  obtain ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard, hZcard,
    hRXZ', hRYW', hBXW', hBYZ'⟩ := bipartite_two_color_exact Δ ω A D m M N r
      ζ δ O ε γ
  have e : Disjoint (X ∪ Y) (Z ∪ W) := by rw [hXYunion, hZWunion]; exact M
  have τ : Disjoint X Z := e.mono Finset.subset_union_left Finset.subset_union_left
  have Q : Disjoint X W := e.mono Finset.subset_union_left Finset.subset_union_right
  have φ : Disjoint Y Z := e.mono Finset.subset_union_right Finset.subset_union_left
  have S : Disjoint Y W := e.mono Finset.subset_union_right Finset.subset_union_right
  have β : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z := fun x T z G => (hRXZ' x T z G).1.1
  have J : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w := fun y U w hw => (hRYW' y U w hw).1.1
  have I : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w := fun x T w hw => (hBXW' x T w hw).1.1
  have α : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z := fun y U z G => (hBYZ' y U z G).1.1
  have K : Z.card + W.card = 2 * m + 1 := by
    rw [← Finset.card_union_of_disjoint hZW, hZWunion, r]
  have ρ : m + 1 ≤ W.card := by omega
  have l : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u g b
    rcases g with g | g <;> rcases b with b | b
    · exact Finset.disjoint_left.mp hXY g b
    · exact Finset.disjoint_left.mp Q g b
    · exact Finset.disjoint_left.mp φ b g
    · exact Finset.disjoint_left.mp hZW g b
  have j : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u g b
    rcases g with g | g <;> rcases b with b | b
    · exact Finset.disjoint_left.mp hXY g b
    · exact Finset.disjoint_left.mp τ g b
    · exact Finset.disjoint_left.mp S b g
    · exact Finset.disjoint_left.mp hZW b g
  have s : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro ι u g v ψ F
    have G : 1 ≤ Z.card := Finset.card_pos.mpr ι
    have Λ := HasCM.of_bridged_complete_joins R X Z Y W 1 m τ S l
      (by omega) G hYcard.ge (by omega) β J u v g ψ F
    exact E (σ 0) (by simpa only [Nat.add_comm 1 m] using Λ)
  have n : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro ι u g v ψ F
    have G : 1 ≤ Z.card := Finset.card_pos.mpr ι
    exact E (σ 1) (HasCM.of_bridged_complete_joins B X W Y Z m 1 Q φ j
      hXcard.ge (by omega) (by omega) G I α u v g ψ F)
  have ξ : ∀ z ∈ Z, ∀ w ∈ W, H.Adj z w := by
    intro z G w hw
    have L : z ≠ w := fun h => Finset.disjoint_left.mp hZW G (h.symm ▸ hw)
    rcases three_color_cover_permuted c σ f L with h | h | h
    · exact (s ⟨z, G⟩ z (Or.inr G) w (Or.inr hw) h).elim
    · exact (n ⟨z, G⟩ w (Or.inr hw) z (Or.inr G) h.symm).elim
    · exact h
  have ν : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y := by
    intro ι x T y U
    have L : x ≠ y := fun h => Finset.disjoint_left.mp hXY T (h.symm ▸ U)
    rcases three_color_cover_permuted c σ f L with h | h | h
    · exact (s ι x (Or.inl T) y (Or.inl U) h).elim
    · exact (n ι x (Or.inl T) y (Or.inl U) h).elim
    · exact h
  have Θ : m + 2 ≤ W.card → H.IsClique (W : Set V) := by
    intro Ψ u g v ψ F
    have o : m + 1 ≤ (W.erase u).card := by
      rw [Finset.card_erase_of_mem g]
      omega
    have p : v ∈ W.erase u := Finset.mem_erase.mpr ⟨F.symm, ψ⟩
    have θ : ¬ R.Adj u v := by
      intro h
      exact E (σ 0) (HasCM.of_complete_join_and_extra_edge R Y (W.erase u) m
        (S.mono_right (Finset.erase_subset u W)) hYcard.ge o
        (fun y U w hw => J y U w (Finset.mem_of_mem_erase hw)) u v
        (fun Φ => Finset.disjoint_left.mp S Φ g) (Finset.notMem_erase _ _)
        p h)
    have η : ¬ B.Adj u v := by
      intro h
      exact E (σ 1) (HasCM.of_complete_join_and_extra_edge B X (W.erase u) m
        (Q.mono_right (Finset.erase_subset u W)) hXcard.ge o
        (fun x T w hw => I x T w (Finset.mem_of_mem_erase hw)) u v
        (fun Ξ => Finset.disjoint_left.mp Q Ξ g) (Finset.notMem_erase _ _)
        p h)
    rcases three_color_cover_permuted c σ f F with h | h | h
    · exact (θ h).elim
    · exact (η h).elim
    · exact h
  exact ⟨{
    colors := σ, X := X, Y := Y, Z := Z, W := W,
    disjointXY := hXY, disjointZW := hZW, disjointSides := e,
    cardX := hXcard, cardY := hYcard, cardZ := hZcard, cardZW := K,
    redXZ := β, redYW := J, blueXW := I, blueYZ := α,
    greenZW := ξ, greenXY := ν, greenW := Θ }⟩

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_join_clique_and_extra_edge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (m : ℕ)
    (g : Disjoint A B) (β : A.card <= m) (N : A.card+B.card=2*m+1)
    (n : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (d : G.IsClique (B : Set V))
    (v w : V) (O : v ∉ A) (P : v ∉ B) (hw : w ∈ B) (C : G.Adj v w) :
    HasCM G (m+1) := by
  classical
  have l : A.card ≤ (B.erase w).card := by
    have γ := card_erase_add_one hw
    omega
  obtain ⟨U,I,z⟩ := exists_subset_card_eq l
  have F : U ⊆ B := I.trans (erase_subset w B)
  have K : Disjoint (A : Set V) (U : Set V) := by
    apply Set.disjoint_left.mpr
    intro x o k
    exact Finset.disjoint_left.mp g o (F k)
  let f : (A : Set V) ≃ (U : Set V) := Fintype.equivOfCardEq (by simpa using z.symm)
  obtain ⟨M₁,hM₁v,hM₁⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv K f
    (fun x => n x x.property (f x) (F (f x).property))
  let R := B.erase w \ U
  have e : R ⊆ B := sdiff_subset.trans (erase_subset w B)
  have t : R.card=2*(m-A.card) := by
    have α:=card_erase_add_one hw
    have h2:=card_sdiff_add_card_eq_card I
    change R.card+U.card=(B.erase w).card at h2
    omega
  have u : Even (R : Set V).ncard := by
    rw [show (R : Set V).ncard=R.card by simp,t]
    exact even_two_mul _
  have j : G.IsClique (R : Set V) :=
    fun x c y X W => d (e c) (e X) W
  obtain ⟨M₂,hM₂v,hM₂⟩ := (j.even_iff_exists_isMatching (Set.toFinite _)).mp u
  have r : Disjoint M₁.verts M₂.verts := by
    rw [hM₁v,hM₂v]
    apply Set.disjoint_left.mpr
    intro x c J
    rcases c with o | k
    · exact Finset.disjoint_left.mp g o (e J)
    · exact (mem_sdiff.mp J).2 k
  have H : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts,hM₂.support_eq_verts]
    exact r
  let M := M₁ ⊔ M₂
  have Z : M.IsMatching := hM₁.sup hM₂ H
  have s : M.verts = (A : Set V) ∪ (B.erase w : Set V) := by
    rw [show M.verts=M₁.verts∪M₂.verts from rfl,hM₁v,hM₂v]
    ext x
    simp only [Set.mem_union,mem_coe,R,mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.imp_right (fun c=> I c)
      · exact Or.inr h.1
    · rintro (ha | hb)
      · exact Or.inl (Or.inl ha)
      · by_cases k : x∈U
        · exact Or.inl (Or.inr k)
        · exact Or.inr ⟨hb,k⟩
  have q : M.verts.ncard=2*m := by
    rw [s,← coe_union]
    simp only [Set.ncard_coe_finset]
    rw [card_union_of_disjoint (g.mono_right (erase_subset w B))]
    have h:=card_erase_add_one hw
    omega
  have Q : v ∉ M.verts := by
    rw [s]
    rintro (h | h)
    · exact O h
    · exact P (mem_of_mem_erase h)
  have S : w ∉ M.verts := by
    rw [s]
    rintro (h | h)
    · exact Finset.disjoint_left.mp g h hw
    · exact notMem_erase w B h
  let E := G.subgraphOfAdj C
  have Y : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj C
  have D : Disjoint M.verts E.verts := by
    rw [show E.verts=({v,w} : Set V) from rfl]
    apply Set.disjoint_left.mpr
    intro x c T
    rcases T with h | h
    · exact Q (h ▸ c)
    · exact S (h ▸ c)
  have L : Disjoint M.support E.support := by
    rw [Z.support_eq_verts,Y.support_eq_verts]
    exact D
  have p : E.verts.ncard=2 := by
    change ({v,w} : Set V).ncard=2
    simp [C.ne]
  have i : ∀ x ∈ (M⊔E).verts, G.Reachable x w := by
    intro x c
    change x∈M.verts ∨ x∈E.verts at c
    rcases c with c | c
    · rw [s] at c
      rcases c with o | hxB
      · exact (n x o w hw).reachable
      · exact (d (mem_of_mem_erase hxB) hw (ne_of_mem_erase hxB)).reachable
    · change x=v ∨ x=w at c
      rcases c with rfl | rfl
      · exact C.reachable
      · exact Reachable.rfl
  refine ⟨M⊔E,Z.sup Y L,?_,fun x c y X=>(i x c).trans (i y X).symm⟩
  rw [Subgraph.verts_sup,Set.ncard_union_eq D,q,p]
  omega

/-- One outside vertex augments the odd four-block core to a connected
matching with one additional edge, in some color. -/
theorem FourBlockCore.augment
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (p : FourBlockCore c m)
    (b : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (v : V) (f : v ∉ (p.X∪p.Y)∪(p.Z∪p.W)) :
    ∃ k, HasCM (c k) (m+1) := by
  classical
  have g : m+1 ≤ p.W.card := by have q:=p.cardZ; have h2:=p.cardZW; omega
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < p.W.card)
  have j : v ∉ p.X := fun h=> f (mem_union_left _ (mem_union_left _ h))
  have l : v ∉ p.Y := fun h=> f (mem_union_left _ (mem_union_right _ h))
  have d : v ∉ p.Z := fun h=> f (mem_union_right _ (mem_union_left _ h))
  have a : v ∉ p.W := fun h=> f (mem_union_right _ (mem_union_right _ h))
  have n : v ≠ w := fun h=> a (h.symm ▸ hw)
  obtain ⟨k,e⟩ := b v w n
  obtain ⟨i,rfl⟩ := p.colors.surjective k
  fin_cases i
  · refine ⟨p.colors 0,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 0)) p.Y p.W m
      (p.disjointSides.mono subset_union_right subset_union_right) p.cardY.ge g
      p.redYW v w l a hw e
  · refine ⟨p.colors 1,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 1)) p.X p.W m
      (p.disjointSides.mono subset_union_left subset_union_right) p.cardX.ge g
      p.blueXW v w j a hw e
  · refine ⟨p.colors 2,?_⟩
    by_cases hWlarge : m+2 ≤ p.W.card
    · exact HasCM.of_join_clique_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW p.cardZ p.cardZW p.greenZW (p.greenW hWlarge) v w d a hw e
    · have o : m ≤ p.Z.card := by have h:=p.cardZW; omega
      exact HasCM.of_complete_join_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW o g p.greenZW v w d a hw e

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

universe u

theorem finite_connected_matching_classification (m : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V),
      Fintype.card V = 4 * m + 1 →
      (∀ a b, a ≠ b → ∃ k, (c k).Adj a b) →
      (∀ k, ¬ HasCM (c k) (m + 1)) → Nonempty (FourBlockCore c m) := by
  induction m with
  | zero =>
    intro V _ _ c l _ _
    have j : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp j
    exact ⟨FourBlockCore.zero c v⟩
  | succ n O =>
    intro V _ _ c l e A
    classical
    by_cases hcut : ∃ i, BalancedMissingCut (c i) (n + 1)
    · obtain ⟨i, hi⟩ := hcut
      exact four_block_core_of_balanced_cut c (n + 1) e A i hi
    · have q : ∀ i, ¬ BalancedMissingCut (c i) (n + 1) := fun i hi => hcut ⟨i, hi⟩
      have s : ∀ i, ∀ C : (c i).ConnectedComponent, HasCM C.toSimpleGraph (n + 1) →
          2 * (n + 1) + 2 ≤ C.supp.ncard := by
        intro i C L
        exact component_large_of_no_balanced_cut (c i) (n + 1) l (q i) C L
      have j : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp j
      have g : ∀ i, ∃ v : V, ¬ HasCM ((c i).induce ({v}ᶜ : Set V)) (n + 1) := by
        intro i
        exact exists_vertex_killing_CM (c i) v₀ (n + 1) (by omega) (by omega) (A i) (s i)
      choose v N using g
      let D : Finset V := Finset.univ.image v
      have B : D.card ≤ 3 := by
        exact (Finset.card_image_le).trans (by simp)
      let S : Set V := (D : Set V)ᶜ
      have E : 4 * n + 2 ≤ Fintype.card S := by
        have hsum := Set.ncard_add_ncard_compl (D : Set V)
        have P : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
        change D.card + S.ncard = Fintype.card V at hsum
        omega
      let G : Fin 3 → SimpleGraph S := fun i => (c i).induce S
      have d : ∀ a b : S, a ≠ b → ∃ k, (G k).Adj a b := by
        intro a b w
        exact e a b (Subtype.val_injective.ne w)
      have t : ∀ i, ¬ HasCM (G i) (n + 1) := by
        intro i h
        have J : S ⊆ ({v i}ᶜ : Set V) := by
          intro x F I
          have z : v i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact F (I.symm ▸ z)
        exact N i (h.map ((c i).induceHomOfLE J).toHom ((c i).induceHomOfLE J).injective)
      obtain ⟨T, _, r⟩ := Finset.exists_subset_card_eq
        (show 4 * n + 1 ≤ (Finset.univ : Finset S).card by simpa using (by omega : 4 * n + 1 ≤ Fintype.card S))
      let H : Fin 3 → SimpleGraph T := fun i => (G i).induce (T : Set S)
      have o : Fintype.card T = 4 * n + 1 := by simpa using r
      have f : ∀ a b : T, a ≠ b → ∃ k, (H k).Adj a b := by
        intro a b w
        exact d a b (Subtype.val_injective.ne w)
      have y : ∀ k, ¬ HasCM (H k) (n + 1) := fun k h =>
        t k (h.map (Embedding.induce _).toHom Subtype.val_injective)
      obtain ⟨p⟩ := O H o f y
      let K : FourBlockCore G n := p.map (Function.Embedding.subtype _) (fun _ _ _ h => h)
      obtain ⟨x, F⟩ := K.exists_outside (by omega)
      obtain ⟨k, M⟩ := FourBlockCore.augment G n K d x F
      exact (t k M).elim

theorem complete_three_color_hasCM
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (d : Fintype.card V = 4 * m + 1)
    (b : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  by_contra! hno
  have a : ∀ k, ¬ HasCM (c k) (m + 1) := by
    rintro k ⟨M, h, g, e⟩
    exact hno k ⟨M, h, by omega, e⟩
  obtain ⟨p⟩ := finite_connected_matching_classification m c d b a
  have f : Disjoint p.Y p.W :=
    p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right
  have i : m ≤ p.W.card := by have l := p.cardZ; have j := p.cardZW; omega
  exact hno (p.colors 0) (HasCM.of_complete_join (c (p.colors 0)) p.Y p.W m
    f p.cardY.ge i p.redYW)

theorem complete_three_color_hasCM_of_card_le
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (j : 4 * m + 1 <= Fintype.card V)
    (h : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  obtain ⟨T, _, f⟩ := Finset.exists_subset_card_eq
    (show 4 * m + 1 ≤ (Finset.univ : Finset V).card by simpa using j)
  let d : Fin 3 → SimpleGraph T := fun i => (c i).induce (T : Set V)
  have g : Fintype.card T = 4 * m + 1 := by simpa using f
  have e : ∀ a b : T, a ≠ b → ∃ k, (d k).Adj a b := by
    intro a b l
    exact h a b (Subtype.val_injective.ne l)
  obtain ⟨k, n⟩ := complete_three_color_hasCM d m g e
  exact ⟨k, n.map (Embedding.induce _).toHom Subtype.val_injective⟩

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

universe u

/-- Two disjoint large vertex sets with no graph edge between them. -/
def LargeMissingCut {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ 2 * r ≤ A.card ∧ 2 * r ≤ B.card ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem exists_vertex_killing_CM_of_unique_component
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (L : 1 <= m)
    (E : ¬ HasCM G (m + 1))
    (k : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 <= C.supp.ncard)
    (e : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      HasCM D.toSimpleGraph m → C = D) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, H⟩ := hCM.exists_component L
  have i : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using k C H
  have q : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    E (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, P⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m i q
  refine ⟨v, ?_⟩
  rintro ⟨M, K, j, l⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have I : N.IsMatching := K.map f Subtype.val_injective
  have o : N.verts = Subtype.val '' M.verts := rfl
  have b : 2 * m ≤ N.verts.ncard := by
    rw [o, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact j
  have n : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [o, Set.mem_image]
    rintro u ⟨Q, F, rfl⟩ w ⟨w', hw', rfl⟩
    exact (l Q F w' hw').map f
  have p : (v : V) ∉ N.verts := by
    rw [o]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, O⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have r : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (n w hw u O)
  obtain ⟨z, t, _, d⟩ := matching_induce_with_verts G N I D.supp r
  have J : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected z t
      (by simpa only [d] using b)
  have A : D = C := e D C J H
  have B : N.verts ⊆ C.supp := A ▸ r
  obtain ⟨y, s, a, c⟩ := matching_induce_with_verts G N I C.supp B
  have x := P y s (by simpa only [c] using b)
  rw [a] at x
  exact p x

theorem LargeMissingCut.map
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (h : LargeMissingCut G r) (f : G ↪g H) : LargeMissingCut H r := by
  classical
  obtain ⟨A, B, c, l, m, j⟩ := h
  refine ⟨A.map f.toEmbedding, B.map f.toEmbedding, ?_, by simpa using l,
    by simpa using m, ?_⟩
  · simpa using c
  · intro a n b o e
    obtain ⟨a', d, rfl⟩ := Finset.mem_map.mp n
    obtain ⟨k, i, rfl⟩ := Finset.mem_map.mp o
    exact j a' d k i (f.map_rel_iff.mp e)

theorem component_size_of_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (C : G.ConnectedComponent) (c : HasCM C.toSimpleGraph t) :
    2 * t ≤ C.supp.ncard := by
  obtain ⟨M, _, b, _⟩ := c
  have a := Set.ncard_le_card M.verts
  change M.verts.ncard ≤ Nat.card C.supp at a
  simp only [Nat.card_coe_set_eq] at a
  omega

theorem component_unique_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (m : r <= t)
    (d : ¬ LargeMissingCut G r)
    (C D : G.ConnectedComponent) (i : HasCM C.toSimpleGraph t)
    (j : HasCM D.toSimpleGraph t) : C = D := by
  classical
  by_contra hne
  have c : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have e := component_size_of_CM G t C i
  have f := component_size_of_CM G t D j
  apply d
  refine ⟨C.supp.toFinset, D.supp.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa using c
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ C.supp.ncard)
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ D.supp.ncard)
  · intro a k b l g
    have h := C.mem_supp_of_adj_mem_supp (by simpa using k) g
    exact Set.disjoint_left.mp c h (by simpa using l)

theorem component_large_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (l : r <= t)
    (h : 2 * r + 2 * (t + 1) <= Fintype.card V + 1)
    (c : ¬ LargeMissingCut G r)
    (C : G.ConnectedComponent) (i : HasCM C.toSimpleGraph t) :
    2 * t + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have e := component_size_of_CM G t C i
  let A := C.supp.toFinset
  have d : A.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  apply c
  refine ⟨A, Finset.univ \ A, disjoint_sdiff_self_right, by omega, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro a j b k f
    have g := C.mem_supp_of_adj_mem_supp (by simpa [A] using j) f
    exact (Finset.mem_sdiff.mp k).2 (by simpa [A] using g)

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

universe u

theorem delete_to_lower_CM_threshold (r : ℕ) (K : 1 <= r) (s : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      r ≤ s → 2 * r + 2 * s ≤ Fintype.card V + 1 →
      ¬ HasCM G s → ¬ LargeMissingCut G r →
      ∃ D : Finset V, D.card ≤ s - r ∧
        ¬ HasCM (G.induce ((D : Set V)ᶜ)) r := by
  induction s with
  | zero =>
    intro V _ _ G B
    omega
  | succ t I =>
    intro V _ _ G B l o a
    classical
    by_cases hrt : r ≤ t
    · have p : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp p
      have i : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          2 * t + 2 ≤ C.supp.ncard :=
        component_large_of_no_large_missing_cut G r t hrt l a
      have c : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          HasCM D.toSimpleGraph t → C = D :=
        component_unique_of_no_large_missing_cut G r t hrt a
      obtain ⟨v, F⟩ := exists_vertex_killing_CM_of_unique_component G v₀ t
        (by omega) o i c
      let S : Set V := ({v} : Set V)ᶜ
      let H := G.induce S
      have w : Fintype.card S + 1 = Fintype.card V := by
        have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
        have L : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
        change 1 + S.ncard = Fintype.card V at hsum
        omega
      have e : 2 * r + 2 * t ≤ Fintype.card S + 1 := by omega
      have b : ¬ LargeMissingCut H r := fun h =>
        a (h.map (Embedding.induce S))
      obtain ⟨D', n, j⟩ := I H hrt e F b
      let D : Finset V := insert v (D'.map (Function.Embedding.subtype S))
      have m : v ∉ D'.map (Function.Embedding.subtype S) := by
        rintro h
        obtain ⟨x, _, q⟩ := Finset.mem_map.mp h
        exact x.property q
      have d : D.card ≤ t + 1 - r := by
        have J : D.card = D'.card + 1 := by
          simp only [D, Finset.card_insert_of_notMem m, Finset.card_map]
        omega
      refine ⟨D, d, ?_⟩
      intro A
      have k : ∀ x : ↥((D : Set V)ᶜ), (x : V) ≠ v := by
        intro x q
        exact x.property (by simp [D, q])
      let g : ↥((D : Set V)ᶜ) → S := fun x => ⟨x, k x⟩
      have hg : ∀ x : ↥((D : Set V)ᶜ), g x ∉ D' := by
        intro x q
        apply x.property
        apply Finset.mem_insert_of_mem
        exact Finset.mem_map.mpr ⟨g x, q, rfl⟩
      let f : (G.induce ((D : Set V)ᶜ)) →g (H.induce ((D' : Set S)ᶜ)) := {
        toFun := fun x => ⟨g x, hg x⟩
        map_rel' := fun h => h }
      have hf : Function.Injective f := by
        intro x y E
        apply Subtype.ext
        exact congrArg (fun z : ↥((D' : Set S)ᶜ) => z.val.val) E
      exact j (A.map f hf)
    · have heq : r = t + 1 := by omega
      refine ⟨∅, by simp, ?_⟩
      intro h
      exact o (heq ▸ h.map (Embedding.induce _).toHom Subtype.val_injective)

theorem large_missing_cut_of_complete_three_color
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (r s : ℕ) (A : 1 <= r) (o : r <= s)
    (p : 3 * s + r + 1 <= Fintype.card V)
    (f : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (n : ∀ k, ¬ HasCM (c k) s) :
    ∃ k, LargeMissingCut (c k) r := by
  classical
  by_contra! hnoCut
  have g : 2 * r + 2 * s ≤ Fintype.card V + 1 := by omega
  have j : ∀ k, ∃ D : Finset V, D.card ≤ s - r ∧
      ¬ HasCM ((c k).induce ((D : Set V)ᶜ)) r := by
    intro k
    exact delete_to_lower_CM_threshold r A s (c k) o g (n k) (hnoCut k)
  choose D a h using j
  let E := (D 0 ∪ D 1) ∪ D 2
  have l : E.card ≤ 3 * (s - r) := by
    have y := Finset.card_union_le (D 0) (D 1)
    have w := Finset.card_union_le (D 0 ∪ D 1) (D 2)
    have C := a 0
    have F := a 1
    have h2 := a 2
    change (D 0 ∪ D 1 ∪ D 2).card ≤ 3 * (s - r)
    omega
  have m : ∀ k, D k ⊆ E := by
    intro k
    fin_cases k
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  let T : Set V := (E : Set V)ᶜ
  let d : Fin 3 → SimpleGraph T := fun k => (c k).induce T
  have e : 4 * r + 1 ≤ Fintype.card T := by
    have hsum := Set.ncard_add_ncard_compl (E : Set V)
    have G : T.ncard = Fintype.card T := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
    change E.card + T.ncard = Fintype.card V at hsum
    omega
  have b : ∀ u v : T, u ≠ v → ∃ k, (d k).Adj u v := by
    intro u v q
    exact f u v (Subtype.val_injective.ne q)
  obtain ⟨k, z⟩ := complete_three_color_hasCM_of_card_le d r e b
  have i : T ⊆ ((D k : Set V)ᶜ) := by
    intro x B t
    exact B (m k t)
  exact h k (z.map ((c k).induceHomOfLE i).toHom
    ((c k).induceHomOfLE i).injective)

theorem quantitative_large_missing_cut
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (e : 1 <= h) (f : 1000 * h <= m)
    (d : Fintype.card V = 4 * m)
    (a : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (b : ∀ k, ¬ HasCM (c k) (m + h)) :
    ∃ k, LargeMissingCut (c k) (m - 4 * h) := by
  apply large_missing_cut_of_complete_three_color c (m - 4 * h) (m + h)
    (by omega) (by omega) (by omega) a b

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

def ExclusiveJoin {V : Type*} (R B : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y

theorem ExclusiveJoin.symm {V : Type*} {R B : SimpleGraph V} {X Y : Finset V}
    (h : ExclusiveJoin R B X Y) : ExclusiveJoin R B Y X := by
  intro y c x b
  exact ⟨(h x b y c).1.symm,fun a => (h x b y c).2 a.symm⟩

structure TwoColourRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r : ℕ) where
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X∪Y) (Z∪W)
  cardXY : X.card+Y.card=2*r
  cardZW : Z.card+W.card=2*r
  nonemptyX : X.Nonempty
  nonemptyY : Y.Nonempty
  nonemptyZ : Z.Nonempty
  nonemptyW : W.Nonempty
  redXZ : ExclusiveJoin R B X Z
  redYW : ExclusiveJoin R B Y W
  blueXW : ExclusiveJoin B R X W
  blueYZ : ExclusiveJoin B R Y Z

def TwoColourRectangle.transpose
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Z
  Y := p.W
  Z := p.X
  W := p.Y
  disjointXY := p.disjointZW
  disjointZW := p.disjointXY
  disjointSides := p.disjointSides.symm
  cardXY := p.cardZW
  cardZW := p.cardXY
  nonemptyX := p.nonemptyZ
  nonemptyY := p.nonemptyW
  nonemptyZ := p.nonemptyX
  nonemptyW := p.nonemptyY
  redXZ := p.redXZ.symm
  redYW := p.redYW.symm
  blueXW := p.blueYZ.symm
  blueYZ := p.blueXW.symm

def TwoColourRectangle.switch
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Y
  Y := p.X
  Z := p.W
  W := p.Z
  disjointXY := p.disjointXY.symm
  disjointZW := p.disjointZW.symm
  disjointSides := by simpa only [union_comm] using p.disjointSides
  cardXY := by rw [add_comm]; exact p.cardXY
  cardZW := by rw [add_comm]; exact p.cardZW
  nonemptyX := p.nonemptyY
  nonemptyY := p.nonemptyX
  nonemptyZ := p.nonemptyW
  nonemptyW := p.nonemptyZ
  redXZ := p.redYW
  redYW := p.redXZ
  blueXW := p.blueYZ
  blueYZ := p.blueXW

structure QuantitativeRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) extends TwoColourRectangle R B r where
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  orderedZW : Z.card ≤ W.card

structure QuantitativeStrip {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) where
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  lowerW : 2*(2*r+1-s) ≤ W.card
  redXW : ExclusiveJoin R B X W
  blueYW : ExclusiveJoin B R Y W

def QuantitativeStrip.swapColours
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (p : QuantitativeStrip B R r s) : QuantitativeStrip R B r s where
  X := p.Y
  Y := p.X
  W := p.W
  disjointXY := p.disjointXY.symm
  disjointXW := p.disjointYW
  disjointYW := p.disjointXW
  lowerX := p.lowerY
  upperX := p.upperY
  lowerY := p.lowerX
  upperY := p.upperX
  lowerW := p.lowerW
  redXW := p.blueYW
  blueYW := p.redXW

theorem TwoColourRectangle.quantitative
    {V : Type*} [Fintype V] [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (o : 1 <= s) (p : TwoColourRectangle R B r)
    (n : ¬ HasCM R s) (m : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) := by
  have j : Disjoint p.X p.Z := p.disjointSides.mono subset_union_left subset_union_left
  have i : Disjoint p.X p.W := p.disjointSides.mono subset_union_left subset_union_right
  have l : Disjoint p.Y p.Z := p.disjointSides.mono subset_union_right subset_union_left
  have k : Disjoint p.Y p.W := p.disjointSides.mono subset_union_right subset_union_right
  have c : ∃ q : TwoColourRectangle R B r, q.X.card ≤ s-1 ∧ q.Y.card ≤ s-1 := by
    by_cases d : p.X.card ≤ s-1
    · by_cases e : p.Y.card ≤ s-1
      · exact ⟨p,d,e⟩
      · have b : s ≤ p.Y.card := by omega
        have f : p.Z.card ≤ s-1 := by
          by_contra! hn
          exact m (HasCM.of_complete_join B p.Y p.Z s l b (by omega)
            (fun y e z f => (p.blueYZ y e z f).1))
        have hw : p.W.card ≤ s-1 := by
          by_contra! hn
          exact n (HasCM.of_complete_join R p.Y p.W s k b (by omega)
            (fun y e w hw => (p.redYW y e w hw).1))
        exact ⟨p.transpose,f,hw⟩
    · have a : s ≤ p.X.card := by omega
      have f : p.Z.card ≤ s-1 := by
        by_contra! hn
        exact n (HasCM.of_complete_join R p.X p.Z s j a (by omega)
          (fun x d z f => (p.redXZ x d z f).1))
      have hw : p.W.card ≤ s-1 := by
        by_contra! hn
        exact m (HasCM.of_complete_join B p.X p.W s i a (by omega)
          (fun x d w hw => (p.blueXW x d w hw).1))
      exact ⟨p.transpose,f,hw⟩
  obtain ⟨q,d,e⟩ := c
  have hsum := q.cardXY
  have g : 2*r+1-s ≤ q.X.card := by omega
  have h : 2*r+1-s ≤ q.Y.card := by omega
  by_cases horder : q.Z.card ≤ q.W.card
  · exact ⟨{
      toTwoColourRectangle := q
      lowerX := g
      upperX := d
      lowerY := h
      upperY := e
      orderedZW := horder }⟩
  · exact ⟨{
      toTwoColourRectangle := q.switch
      lowerX := h
      upperX := e
      lowerY := g
      upperY := d
      orderedZW := le_of_not_ge horder }⟩

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_bipartite_family_and_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (P : Finset (V×V))
    (I : Disjoint X Y) (B : Disjoint X D) (C : Disjoint Y D)
    (S : Y.Nonempty)
    (n : ∀ e ∈ P, e.1 ∈ X ∧ e.2 ∈ D ∧ G.Adj e.1 e.2)
    (c : ∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q)
    (b : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d)
    (O : Y.card+P.card <= D.card) :
    HasCM G (Y.card+P.card) := by
  classical
  let T := P.image Prod.snd
  have z : T ⊆ D := by
    intro v i
    obtain ⟨p,L,rfl⟩ := mem_image.mp i
    exact (n p L).2.1
  have l : T.card = P.card := by
    apply card_image_of_injOn
    intro p L q U K
    exact c p L q U (Or.inr K)
  have g : Y.card ≤ (D\T).card := by
    rw [card_sdiff_of_subset z,l]
    omega
  obtain ⟨M,Q,j,r,F⟩ := matching_in_complete_join G Y (D\T) Y.card
    (C.mono_right sdiff_subset) le_rfl g
    (fun y o d J => b y o d (mem_sdiff.mp J).1)
  let left : P → V := fun p => p.val.1
  let right : P → V := fun p => p.val.2
  have w : Function.Injective left := by
    intro p q h
    exact Subtype.ext (c p p.property q q.property (Or.inl h))
  have m : Function.Injective right := by
    intro p q h
    exact Subtype.ext (c p p.property q q.property (Or.inr h))
  have u : ∀ p q, left p ≠ right q := by
    intro p q K
    apply Finset.disjoint_left.mp B (n p p.property).1
    change left p ∈ D
    rw [K]
    exact (n q q.property).2.1
  obtain ⟨N,R,x,k⟩ := matching_of_injective_endpoints G left right
    w m u (fun p => (n p p.property).2.2)
  have t : N.verts ⊆ (X : Set V) ∪ (T : Set V) := by
    intro v i
    rw [x] at i
    rcases i with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl (n p p.property).1
    · exact Or.inr (mem_image.mpr ⟨p,p.property,rfl⟩)
  have f : Disjoint ((Y : Set V) ∪ ((D\T : Finset V) : Set V))
      ((X : Set V) ∪ (T : Set V)) := by
    rw [Set.disjoint_left]
    intro v i hw
    rcases i with o | J
    · rcases hw with hx | ht
      · exact Finset.disjoint_left.mp I hx o
      · exact Finset.disjoint_left.mp C o (z ht)
    · have E := mem_sdiff.mp J
      rcases hw with hx | ht
      · exact Finset.disjoint_left.mp B hx E.1
      · exact E.2 ht
  obtain ⟨y,o⟩ := S
  have H : ∀ v ∈ N.verts, G.Reachable v y := by
    intro v i
    rw [x] at i
    rcases i with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact (n p p.property).2.2.reachable.trans
        (b y o (right p) (n p p.property).2.1).symm.reachable
    · exact (b y o (right p) (n p p.property).2.1).symm.reachable
  exact HasCM.of_two_matchings G M N Q R (f.mono r t)
    Y.card P.card j (by simpa only [Fintype.card_coe] using k.ge)
    y y (fun v i => F v i y (Or.inl o)) H Reachable.rfl

/-- A large complete join forces a small vertex cover for all extra blue
edges from a disjoint left class. The threshold is exactly `s-|Y|`. -/
theorem cover_extra_edges_beside_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (s : ℕ)
    (o : Disjoint X Y) (n : Disjoint X D) (r : Disjoint Y D)
    (F : Y.Nonempty) (i : Y.card < s) (J : s <= D.card)
    (f : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d) (u : ¬ HasCM G s) :
    ∃ A ⊆ X, ∃ B ⊆ D, A.card+B.card < s-Y.card ∧
      ∀ x ∈ X, ∀ d ∈ D, G.Adj x d → x ∈ A ∨ d ∈ B := by
  classical
  let a : V → Finset V := fun x => D.filter (G.Adj x)
  have b : ∀ P : Finset (V×V),
      (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ a p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q) → P.card < s-Y.card := by
    intro P C g
    by_contra! hlarge
    obtain ⟨Q,e,k⟩ := exists_subset_card_eq hlarge
    have E : ∀ p ∈ Q, p.1 ∈ X ∧ p.2 ∈ D ∧ G.Adj p.1 p.2 := by
      intro p v
      have l := C p (e v)
      exact ⟨l.1,(mem_filter.mp l.2).1,(mem_filter.mp l.2).2⟩
    have hsum : Y.card+Q.card=s := by omega
    have j := HasCM.of_bipartite_family_and_complete_join G X Y D Q
      o n r F E
      (fun p v q H h => g p (e v) q (e H) h)
      f (by omega)
    rw [hsum] at j
    exact u j
  obtain ⟨A,m,B₀,c,t⟩ := finite_konig_cover X a (s-Y.card) b
  refine ⟨A,m,B₀∩D,inter_subset_right,?_,?_⟩
  · have l := card_le_card (inter_subset_left (s₁ := B₀) (s₂ := D))
    omega
  · intro x I d z w
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (mem_inter.mpr
        ⟨c x I ha (mem_filter.mpr ⟨z,w⟩),z⟩)

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem quantitative_strip_of_oriented_cover
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D X E : Finset V) (r s : ℕ)
    (ζ : 1 <= r) (γ : r < s) (α : 3*s <= 4*r+2)
    (L : Disjoint A D) (δ : A.card=2*r) (ε : D.card=2*r)
    (k : X ⊆ A) (v : E ⊆ D)
    (e : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (c : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d → a ∈ X ∨ d ∈ E)
    (n : X.card+E.card < s) (M : 2*r+1-s <= X.card)
    (β : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  let Y := A\X
  let D₀ := D\E
  have Z := card_le_card k
  have S := card_le_card v
  have J : Y.card=A.card-X.card := card_sdiff_of_subset k
  have hD₀card : D₀.card=D.card-E.card := card_sdiff_of_subset v
  have o : 2*r+1-s ≤ Y.card := by omega
  have l : Y.card < s := by omega
  have p : Y.Nonempty := card_pos.mp (by omega)
  have hD₀large : s ≤ D₀.card := by omega
  have G : Disjoint X Y := disjoint_sdiff_self_right
  have hXD₀ : Disjoint X D₀ := L.mono k sdiff_subset
  have hYD₀ : Disjoint Y D₀ := L.mono sdiff_subset sdiff_subset
  have f : ExclusiveJoin B R Y D₀ := by
    intro y H d N
    have u := mem_sdiff.mp H
    have g := mem_sdiff.mp N
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases c y u.1 d g.1 h with O | he
      · exact u.2 O
      · exact g.2 he
    exact ⟨(e y u.1 d g.1).resolve_left hnot,hnot⟩
  obtain ⟨P,z,Q,hQD₀,m,b⟩ :=
    cover_extra_edges_beside_complete_join B X Y D₀ s G hXD₀ hYD₀
      p l hD₀large (fun y H d L => (f y H d L).1) β
  let X' := X\P
  let W := D₀\Q
  have T := card_le_card z
  have U := card_le_card hQD₀
  have F : X'.card=X.card-P.card := card_sdiff_of_subset z
  have I : W.card=D₀.card-Q.card := card_sdiff_of_subset hQD₀
  have j : 2*r+1-s ≤ X'.card := by omega
  have i : 2*(2*r+1-s) ≤ W.card := by omega
  have C : ExclusiveJoin R B X' W := by
    intro x O w hw
    have t := mem_sdiff.mp O
    have q := mem_sdiff.mp hw
    have hnot : ¬ B.Adj x w := by
      intro h
      rcases b x t.1 w q.1 h with hp | hq
      · exact t.2 hp
      · exact q.2 hq
    exact ⟨(e x (k t.1) w (mem_sdiff.mp q.1).1).resolve_right hnot,hnot⟩
  exact ⟨{
    X := X'
    Y := Y
    W := W
    disjointXY := G.mono_left sdiff_subset
    disjointXW := hXD₀.mono sdiff_subset sdiff_subset
    disjointYW := hYD₀.mono_right sdiff_subset
    lowerX := j
    upperX := by omega
    lowerY := o
    upperY := by omega
    lowerW := i
    redXW := C
    blueYW := fun y H w hw => f y H w (mem_sdiff.mp hw).1 }⟩

/-- If all red matchings are small, two applications of König's theorem
produce the quantitative red/blue strip. -/
theorem quantitative_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (z : 1 <= r) (q : r < s) (k : 3*s <= 4*r+2)
    (t : Disjoint A D) (v : A.card=2*r) (w : D.card=2*r)
    (c : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (C : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2*s)
    (u : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨X,j,E,i,m,b⟩ := bipartite_vertex_cover R A D t s C
  by_cases hlarge : 2*r+1-s ≤ X.card
  · exact quantitative_strip_of_oriented_cover R B A D X E r s z q k t v w
      j i c b m hlarge u
  · have e : 2*r+1-s ≤ E.card := by
      by_contra hn
      have y := card_le_card j
      have x := card_le_card i
      have n := card_sdiff_of_subset j
      have o := card_sdiff_of_subset i
      apply u
      apply HasCM.of_complete_join B (A\X) (D\E) s
        (t.mono sdiff_subset sdiff_subset) (by omega) (by omega)
      intro a p d f
      have l := mem_sdiff.mp p
      have g := mem_sdiff.mp f
      apply (c a l.1 d g.1).resolve_left
      intro h
      rcases b a l.1 d g.1 h with hx | he
      · exact l.2 hx
      · exact g.2 he
    apply quantitative_strip_of_oriented_cover R B D A E X r s z q k
      t.symm w v i j
    · intro d f a p
      exact (c a p d f).imp Adj.symm Adj.symm
    · intro d f a p h
      exact (b a p d f h.symm).symm
    · omega
    · exact e
    · exact u

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem two_colour_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r : ℕ)
    (J : Disjoint A D) (L : A.card=2*r) (M : D.card=2*r)
    (b : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (c : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (q : ∃ a ∈ A, ∃ a' ∈ A,
      R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    Nonempty (TwoColourRectangle R B r) := by
  classical
  have I : ∀ a : A, ∀ d : D,
      R.connectedComponentMk a = R.connectedComponentMk d ∨
      B.connectedComponentMk a = B.connectedComponentMk d := by
    intro a d
    rcases b a a.property d d.property with h | h
    · exact Or.inl (ConnectedComponent.sound h.reachable)
    · exact Or.inr (ConnectedComponent.sound h.reachable)
  obtain ⟨u, m, j⟩ := bipartite_component_rectangle
    (fun a : A => R.connectedComponentMk a) (fun d : D => R.connectedComponentMk d)
    (fun a : A => B.connectedComponentMk a) (fun d : D => B.connectedComponentMk d)
    I ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
    (ConnectedComponent.sound hb₀.reachable) (ConnectedComponent.sound hb₁.reachable) c
    (by obtain ⟨a, H, a', G, h⟩ := q; exact ⟨⟨a, H⟩, ⟨a', G⟩, h⟩)
  let X := A.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Y := A \ X
  let W := D.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Z := D \ W
  have l : X ⊆ A := Finset.filter_subset _ _
  have o : Y ⊆ A := Finset.sdiff_subset
  have k : W ⊆ D := Finset.filter_subset _ _
  have p : Z ⊆ D := Finset.sdiff_subset
  have f : ∀ x ∈ X, R.connectedComponentMk x = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk x = B.connectedComponentMk a₀ := by
    intro x n
    rcases m ⟨x, l n⟩ with h | h
    · exact h
    · exact (c ((Finset.mem_filter.mp n).2.symm.trans h.2)).elim
  have g : ∀ y ∈ Y, R.connectedComponentMk y = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk y = B.connectedComponentMk a₁ := by
    intro y s
    rcases m ⟨y, o s⟩ with h | h
    · exact ((Finset.mem_sdiff.mp s).2 (Finset.mem_filter.mpr ⟨o s, h.2⟩)).elim
    · exact h
  have e : ∀ w ∈ W, R.connectedComponentMk w = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk w = B.connectedComponentMk a₀ := by
    intro w hw
    rcases j ⟨w, k hw⟩ with h | h
    · exact h
    · exact (c ((Finset.mem_filter.mp hw).2.symm.trans h.2)).elim
  have i : ∀ z ∈ Z, R.connectedComponentMk z = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk z = B.connectedComponentMk a₁ := by
    intro z t
    rcases j ⟨z, p t⟩ with h | h
    · exact ((Finset.mem_sdiff.mp t).2 (Finset.mem_filter.mpr ⟨p t, h.2⟩)).elim
    · exact h
  have E : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z := by
    intro x n z t
    apply edge_of_component_ne (b x (l n) z (p t))
    rw [(f x n).2, (i z t).2]
    exact c
  have F : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w := by
    intro y s w hw
    apply edge_of_component_ne (b y (o s) w (k hw))
    rw [(g y s).2, (e w hw).2]
    exact c.symm
  have v : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w := by
    intro x n w hw
    apply edge_of_component_ne (b x (l n) w (k hw)).symm
    rw [(f x n).1, (e w hw).1]
    exact u
  have C : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z := by
    intro y s z t
    apply edge_of_component_ne (b y (o s) z (p t)).symm
    rw [(g y s).1, (i z t).1]
    exact u.symm
  exact ⟨{
    X := X
    Y := Y
    Z := Z
    W := W
    disjointXY := disjoint_sdiff_self_right
    disjointZW := disjoint_sdiff_self_left
    disjointSides := by
      change Disjoint (X∪(A\X)) ((D\W)∪W)
      rw [union_sdiff_of_subset l,sdiff_union_of_subset k]
      exact J
    cardXY := by
      have K := card_sdiff_of_subset l
      have n := card_le_card l
      change X.card+(A\X).card=2*r
      omega
    cardZW := by
      have K := card_sdiff_of_subset k
      have hw := card_le_card k
      change (D\W).card+W.card=2*r
      omega
    nonemptyX := ⟨a₀,mem_filter.mpr ⟨ha₀,rfl⟩⟩
    nonemptyY := ⟨a₁,mem_sdiff.mpr ⟨ha₁,fun n => c (mem_filter.mp n).2.symm⟩⟩
    nonemptyZ := ⟨d₁,mem_sdiff.mpr ⟨hd₁,fun hw => c
      ((mem_filter.mp hw).2.symm.trans (ConnectedComponent.sound hb₁.reachable).symm)⟩⟩
    nonemptyW := ⟨d₀,mem_filter.mpr ⟨hd₀,(ConnectedComponent.sound hb₀.reachable).symm⟩⟩
    redXZ := E
    redYW := F
    blueXW := v
    blueYZ := C }⟩

/-- Two-colour stability on a complete balanced bipartite graph.  The
matching threshold is slightly larger than half a side; all conclusions
retain exclusive colours, even when the input is a multicolouring. -/
theorem quantitative_bipartite_classification
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (v : 1 <= r) (j : r < s) (c : 3*s <= 4*r+2)
    (h : Disjoint A D) (k : A.card=2*r) (n : D.card=2*r)
    (f : R.IsBipartiteWith (A : Set V) (D : Set V))
    (e : B.IsBipartiteWith (A : Set V) (D : Set V))
    (b : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (o : ¬ HasCM R s) (l : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) ∨
      Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨v₀,_⟩ := card_pos.mp (by omega : 0 < D.card)
  rcases bipartite_components_dichotomy R A D v₀ f with hOneR | hTwoR
  · obtain ⟨C,m⟩ := hOneR
    exact Or.inr (quantitative_strip_of_ordinary_matching_bound R B A D r s v j c
      h k n b (matching_bound_of_edges_in_one_component s o C m) l)
  · rcases bipartite_components_dichotomy B A D v₀ e with hOneB | hTwoB
    · obtain ⟨C,m⟩ := hOneB
      obtain ⟨p⟩ := quantitative_strip_of_ordinary_matching_bound B R A D r s v j c
        h k n (fun a q d h => (b a q d h).symm)
        (matching_bound_of_edges_in_one_component s l C m) o
      exact Or.inr ⟨p.swapColours⟩
    · obtain ⟨a₀,ha₀,d₀,hd₀,a₁,ha₁,d₁,hd₁,hb₀,hb₁,g⟩ := hTwoB
      obtain ⟨a,q,d,w,a',t,x,u,_,_,i⟩ := hTwoR
      obtain ⟨p⟩ := two_colour_rectangle_of_component_witnesses R B A D r h k n b
        a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ g ⟨a,q,a',t,i⟩
      exact Or.inl (p.quantitative (by omega) o l)

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem rectangle_third_colour
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (s : ℕ)
    (k : Disjoint X Y) (l : Disjoint Z W)
    (b : Disjoint (X ∪ Y) (Z ∪ W))
    (r : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (t : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (p : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (q : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (L : s <= min X.card Z.card + min Y.card W.card)
    (K : s <= min X.card W.card + min Y.card Z.card)
    (i : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (I : ¬ HasCM R s) (H : ¬ HasCM B s) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  have C : Disjoint X Z := b.mono Finset.subset_union_left Finset.subset_union_left
  have A : Disjoint X W := b.mono Finset.subset_union_left Finset.subset_union_right
  have E : Disjoint Y Z := b.mono Finset.subset_union_right Finset.subset_union_left
  have D : Disjoint Y W := b.mono Finset.subset_union_right Finset.subset_union_right
  have d : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u e a
    rcases e with e | e <;> rcases a with a | a
    · exact Finset.disjoint_left.mp k e a
    · exact Finset.disjoint_left.mp A e a
    · exact Finset.disjoint_left.mp E a e
    · exact Finset.disjoint_left.mp l e a
  have c : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u e a
    rcases e with e | e <;> rcases a with a | a
    · exact Finset.disjoint_left.mp k e a
    · exact Finset.disjoint_left.mp C e a
    · exact Finset.disjoint_left.mp D a e
    · exact Finset.disjoint_left.mp l a e
  have g : ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro u e v P o
    obtain ⟨M,N,m,j⟩ := HasCM.of_bridged_complete_joins R X Z Y W
      (min X.card Z.card) (min Y.card W.card) C D d
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      r t u v e P o
    exact I ⟨M,N,by omega,j⟩
  have f : ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro u e v P o
    obtain ⟨M,N,m,j⟩ := HasCM.of_bridged_complete_joins B X W Y Z
      (min X.card W.card) (min Y.card Z.card) A E c
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      p q u v e P o
    exact H ⟨M,N,by omega,j⟩
  constructor
  · intro x Q y S
    have J := g x (Or.inl Q) y (Or.inl S)
    have F := f x (Or.inl Q) y (Or.inl S)
    have n : x ≠ y := fun O => Finset.disjoint_left.mp k Q (O.symm ▸ S)
    exact ⟨((i x y n).resolve_left J).resolve_left F,J,F⟩
  · intro z T w hw
    have J := g z (Or.inr T) w (Or.inr hw)
    have F : ¬ B.Adj z w := fun h => f w (Or.inr hw) z (Or.inr T) h.symm
    have n : z ≠ w := fun O => Finset.disjoint_left.mp l T (O.symm ▸ hw)
    exact ⟨((i z w n).resolve_left J).resolve_left F,J,F⟩

theorem rectangle_third_colour_quantitative
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (m h : ℕ) (r : 1 <= h) (s : 1000 * h <= m)
    (p : Disjoint X Y) (q : Disjoint Z W)
    (a : Disjoint (X ∪ Y) (Z ∪ W))
    (i : m - 9 * h + 1 <= X.card)
    (j : m - 9 * h + 1 <= Y.card)
    (k : Z.card + W.card = 2 * (m - 4 * h))
    (c : Z.card <= W.card) (l : 10 * h - 1 <= Z.card)
    (f : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (g : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (d : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (e : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (b : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (o : ¬ HasCM R (m + h)) (n : ¬ HasCM B (m + h)) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  apply rectangle_third_colour R B G X Y Z W (m + h) p q a
    f g d e ?_ ?_ b o n <;> omega

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

theorem exclusive_join_of_between_missing
    {V : Type*} (R B G : SimpleGraph V) (A D X Y : Finset V)
    (b : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d)
    (e : ExclusiveJoin (R.between (A : Set V) (D : Set V))
      (B.between (A : Set V) (D : Set V)) X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y ∧ ¬ G.Adj x y := by
  intro x i y j
  obtain ⟨⟨hR, c⟩, hB⟩ := e x i y j
  refine ⟨hR, fun h => hB ⟨h, c⟩, ?_⟩
  rcases c with ⟨f, g⟩ | ⟨hxD, hyA⟩
  · exact b x f y g
  · exact fun h => b y hyA x hxD h.symm

theorem quantitative_clique_core_of_strip
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V) (m h : ℕ)
    (D : 1 <= h) (E : 1000 * h <= m)
    (z : Disjoint X Y) (r : Disjoint X W) (s : Disjoint Y W)
    (a : m - 9 * h + 1 <= X.card)
    (d : m - 9 * h + 1 <= Y.card)
    (b : X.card <= m + h - 1)
    (e : Y.card <= m + h - 1)
    (g : 2 * (m - 9 * h + 1) <= W.card)
    (p : ExclusiveBetween c (σ 0) X W)
    (j : ExclusiveBetween c (σ 1) Y W)
    (o : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (t : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeCliqueCore c m h) := by
  obtain ⟨C, n, f, l⟩ := strip_clique_cleanup_quantitative_exclusive
    (c (σ 0)) (c (σ 1)) (c (σ 2)) X Y W m h D E r s
    a d b e g
    (fun x A w hw => (p x A w hw).1)
    (fun y B w hw => (j y B w hw).1)
    (fun u _ v _ q => three_color_cover_permuted c σ o q)
    (t (σ 0)) (t (σ 1))
  exact ⟨{
    colors := σ
    X := X
    Y := Y
    W := C
    disjointXY := z
    disjointXW := r.mono_right n
    disjointYW := s.mono_right n
    lowerX := a
    upperX := b
    lowerY := d
    upperY := e
    lowerW := f
    redXW := fun x A w hw => p x A w (n hw)
    blueYW := fun y B w hw => j y B w (n hw)
    greenW := by
      intro u F v G q
      have i := l F G q
      apply (exclusive_permuted_iff c σ 2 u v).mp
      apply (exclusive_two_iff (fun k => c (σ k)) u v).mpr
      exact ⟨i.1, fun h => i.2 (Or.inl h), fun h => i.2 (Or.inr h)⟩ }⟩

theorem quantitative_complete_three_color_classification
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (ξ : 1 <= h) (ρ : 1000 * h <= m)
    (ε : Fintype.card V = 4 * m)
    (n : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (r : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeFourBlockCore c m h) ∨
      Nonempty (QuantitativeCliqueCore c m h) := by
  classical
  obtain ⟨i, U, T, τ, N, M, F⟩ :=
    quantitative_large_missing_cut c m h ξ ρ ε n r
  obtain ⟨A, κ, J⟩ := Finset.exists_subset_card_eq N
  obtain ⟨D, μ, K⟩ := Finset.exists_subset_card_eq M
  have α : Disjoint A D := τ.mono κ μ
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let G := c (σ 2)
  let ι := R.between (A : Set V) (D : Set V)
  let θ := B.between (A : Set V) (D : Set V)
  have L : σ 2 = i := by simp [σ]
  have j : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d := by
    intro a ζ d η
    simpa only [G, L] using F a (κ ζ) d (μ η)
  have q : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v :=
    fun _ _ δ => three_color_cover_permuted c σ n δ
  have t : ∀ a ∈ A, ∀ d ∈ D, ι.Adj a d ∨ θ.Adj a d := by
    intro a ζ d η
    have δ : a ≠ d := fun χ => Finset.disjoint_left.mp α ζ (χ.symm ▸ η)
    rcases q a d δ with hr | hb | hg
    · exact Or.inl ⟨hr, Or.inl ⟨ζ, η⟩⟩
    · exact Or.inr ⟨hb, Or.inl ⟨ζ, η⟩⟩
    · exact (j a ζ d η hg).elim
  have s : Disjoint (A : Set V) (D : Set V) := by simpa using α
  have γ : ¬ HasCM ι (m + h) := fun h => r (σ 0) (h.mono R.between_le)
  have β : ¬ HasCM θ (m + h) := fun h => r (σ 1) (h.mono B.between_le)
  have l : 2 * (m - 4 * h) + 1 - (m + h) = m - 9 * h + 1 := by omega
  have e : ∀ X Y, ExclusiveJoin ι θ X Y →
      ExclusiveBetween c (σ 0) X Y := by
    intro X Y φ x O y P
    apply (exclusive_permuted_iff c σ 0 x y).mp
    apply (exclusive_zero_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing R B G A D X Y j φ x O y P
  have b : ∀ X Y, ExclusiveJoin θ ι X Y →
      ExclusiveBetween c (σ 1) X Y := by
    intro X Y φ x O y P
    apply (exclusive_permuted_iff c σ 1 x y).mp
    apply (exclusive_one_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing B R G A D X Y j φ x O y P
  rcases quantitative_bipartite_classification ι θ A D (m - 4 * h) (m + h)
      (by omega) (by omega) (by omega) α J K
      (R.between_isBipartiteWith s) (B.between_isBipartiteWith s)
      t γ β with hrect | hstrip
  · obtain ⟨p⟩ := hrect
    have f : m - 9 * h + 1 ≤ p.X.card := by simpa only [l] using p.lowerX
    have g : m - 9 * h + 1 ≤ p.Y.card := by simpa only [l] using p.lowerY
    have S := e p.X p.Z p.redXZ
    have I := e p.Y p.W p.redYW
    have H := b p.X p.W p.blueXW
    have Q := b p.Y p.Z p.blueYZ
    by_cases hZlarge : 10 * h - 1 ≤ p.Z.card
    · obtain ⟨C, E⟩ := rectangle_third_colour_quantitative R B G
        p.X p.Y p.Z p.W m h ξ ρ p.disjointXY p.disjointZW p.disjointSides
        f g p.cardZW p.orderedZW hZlarge
        (fun x O z ν => (S x O z ν).1)
        (fun y P w hw => (I y P w hw).1)
        (fun x O w hw => (H x O w hw).1)
        (fun y P z ν => (Q y P z ν).1)
        q (r (σ 0)) (r (σ 1))
      exact Or.inl ⟨{
        colors := σ
        X := p.X
        Y := p.Y
        Z := p.Z
        W := p.W
        disjointXY := p.disjointXY
        disjointZW := p.disjointZW
        disjointSides := p.disjointSides
        cardXY := p.cardXY
        cardZW := p.cardZW
        lowerX := f
        upperX := p.upperX
        lowerY := g
        upperY := p.upperY
        lowerZ := hZlarge
        orderedZW := p.orderedZW
        redXZ := S
        redYW := I
        blueXW := H
        blueYZ := Q
        greenXY := by
          intro x O y P
          apply (exclusive_permuted_iff c σ 2 x y).mp
          exact (exclusive_two_iff (fun k => c (σ k)) x y).mpr (C x O y P)
        greenZW := by
          intro z ν w hw
          apply (exclusive_permuted_iff c σ 2 z w).mp
          exact (exclusive_two_iff (fun k => c (σ k)) z w).mpr (E z ν w hw) }⟩
    · have o : 2 * (m - 9 * h + 1) ≤ p.W.card := by
        have hsum := p.cardZW
        omega
      exact Or.inr (quantitative_clique_core_of_strip c σ p.Y p.X p.W m h ξ ρ
        p.disjointXY.symm
        (p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right)
        (p.disjointSides.mono Finset.subset_union_left Finset.subset_union_right)
        g f p.upperY p.upperX o I H n r)
  · obtain ⟨p⟩ := hstrip
    have f : m - 9 * h + 1 ≤ p.X.card := by simpa only [l] using p.lowerX
    have g : m - 9 * h + 1 ≤ p.Y.card := by simpa only [l] using p.lowerY
    have o : 2 * (m - 9 * h + 1) ≤ p.W.card := by simpa only [l] using p.lowerW
    exact Or.inr (quantitative_clique_core_of_strip c σ p.X p.Y p.W m h ξ ρ
      p.disjointXY p.disjointXW p.disjointYW f g p.upperX p.upperY
      o (e p.X p.W p.redXW) (b p.Y p.W p.blueYW) n r)

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem QuantitativeFourBlockCore.toEC2_of_smallZ
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (p : QuantitativeFourBlockCore c m h) (a : RegimeParameters m h α μ δ)
    (j : Fintype.card V = 4 * m)
    (e : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (g : ∀ k, ¬ HasCM (c k) (m + h))
    (l : (p.Z.card : ℝ) <= α / 100 * m) : FiniteEC2 c m α := by
  obtain ⟨i,b,f,d⟩ := p.smallZ_exclusive_clique a e g l
  exact finite_ec2_of_weak_clique_core c a j p.colors p.Y p.X i
    p.disjointXY.symm
    ((p.disjointSides.mono subset_union_right subset_union_right).mono_right b)
    ((p.disjointSides.mono subset_union_left subset_union_right).mono_right b)
    p.lowerY p.lowerX f
    (fun y o w hw => p.redYW y o w (b hw))
    (fun x n w hw => p.blueXW x n w (b hw)) d

theorem quantitative_finite_stability_of_noCM
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (a : RegimeParameters m h α μ δ) (d : Fintype.card V = 4 * m)
    (b : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (e : ∀ k, ¬ HasCM (c k) (m + h)) :
    FiniteEC1 c m α ∨ FiniteEC2 c m α ∨ StrongFiniteEC3 c m μ δ := by
  classical
  rcases quantitative_complete_three_color_classification c m h a.positiveH a.largeM d
      b e with hp | hq
  · obtain ⟨p⟩ := hp
    by_cases hZlarge : (1 - α / 100) * m ≤ (p.Z.card : ℝ)
    · exact Or.inl (p.toEC1 a d hZlarge)
    · by_cases hZsmall : (p.Z.card : ℝ) ≤ α / 100 * m
      · exact Or.inr (Or.inl (p.toEC2_of_smallZ a d b e hZsmall))
      · exact Or.inr (Or.inr (p.toStrongEC3 a d (le_of_not_ge hZsmall)
          (le_of_not_ge hZlarge)))
  · obtain ⟨q⟩ := hq
    exact Or.inr (Or.inl (q.toEC2 a d))

end MatchingStability

end

section

namespace StabilityNumerics

theorem matching_threshold_embeds
    (N t : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ <= 1 / 100)
    (q : 16 <= θ * t) (u : 4 * (t : ℝ) <= θ * N) :
    let s := t / 4 + Nat.ceil (θ * t)
    let w := N / t
    1 ≤ s ∧ (N : ℝ) / 2 ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
  dsimp only
  have a : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    norm_num [this] at q
  have r : (0 : ℝ) < t := by exact_mod_cast a
  have f : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have c : 1 ≤ t / 4 + Nat.ceil (θ * t) := by
    have : (1 : ℝ) ≤ Nat.ceil (θ * t) := by linarith
    have : 1 ≤ Nat.ceil (θ * t) := by exact_mod_cast this
    omega
  refine ⟨c,?_⟩
  have i : (t : ℝ) ≤ 4 * ((t / 4 : ℕ) : ℝ) + 3 := by
    have j := Nat.div_add_mod t 4
    have o := Nat.mod_lt t (by omega : 0 < 4)
    exact_mod_cast (show t ≤ 4 * (t / 4) + 3 by omega)
  have p : (1 / 2 + θ) * (t : ℝ) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hw : (1 - θ / 4) * (N : ℝ) ≤
      ((N / t : ℕ) : ℝ) * t := by
    have j := Nat.div_add_mod N t
    rw [Nat.mul_comm] at j
    have o := Nat.mod_lt N a
    have e : (N : ℝ) ≤ ((N / t : ℕ) : ℝ) * t + t := by
      exact_mod_cast (show N ≤ (N / t) * t + t by omega)
    nlinarith
  have hδ : 0 ≤ 1 - θ / 4 := by linarith
  have b : (1 / 2 : ℝ) ≤ (1 - θ / 4) ^ 2 * (1 / 2 + θ) := by
    have d := mul_le_mul_of_nonneg_right hθsmall hθ.le
    nlinarith [sq_nonneg θ, mul_nonneg hθ.le (sq_nonneg θ)]
  have k := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (N / t) : (0 : ℝ) ≤ _)
  have l := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 2 + θ by linarith)
  have g : (1 / 2 + θ) * ((1 - θ / 4) * (N : ℝ)) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) * ((N / t : ℕ) : ℝ) := by
    nlinarith [k,l]
  have m := mul_le_mul_of_nonneg_left g hδ
  have n := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg N : (0 : ℝ) ≤ _)
  nlinarith [m,n]

theorem rounded_core_parameters
    (t m : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ <= 1 / 100)
    (p : 16 <= θ * t) (k : 4 * m <= t)
    (f : (t : ℝ) <= 4 * m + θ * t) :
    let s := t / 4 + Nat.ceil (θ * t)
    let h := s - m
    s = m + h ∧ 1 ≤ h ∧ (t : ℝ) / 5 ≤ m ∧ (h : ℝ) ≤ 10 * θ * m := by
  dsimp only
  have g : m ≤ t / 4 := by omega
  have d : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have b : (Nat.ceil (θ * t) : ℝ) < θ * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have e : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have l : m ≤ t / 4 + Nat.ceil (θ * t) := by omega
  have j : t / 4 + Nat.ceil (θ * t) =
      m + (t / 4 + Nat.ceil (θ * t) - m) := by omega
  have n : ((t / 4 : ℕ) : ℝ) + Nat.ceil (θ * t) =
      (m : ℝ) + ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) := by
    exact_mod_cast j
  have i : 4 * ((t / 4 : ℕ) : ℝ) ≤ t := by
    exact_mod_cast Nat.mul_div_le t 4
  have a : (t : ℝ) / 5 ≤ m := by
    have hmul := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg t : (0 : ℝ) ≤ _)
    nlinarith
  have o : ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) ≤ 2 * θ * t := by
    nlinarith
  refine ⟨j,by omega,a,?_⟩
  have c := mul_le_mul_of_nonneg_left a hθ.le
  nlinarith

end StabilityNumerics

end

section

namespace MatchingStability

structure TransferParameters (α μ δ θ d : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_small : α ≤ 1
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 100000
  delta_pos : 0 < δ
  theta_pos : 0 < θ
  theta_small : θ ≤ 1 / 10000
  theta_mu : 1000000 * θ ≤ μ
  theta_alpha : 100000000 * θ ≤ α
  theta_delta : 100000000 * θ ≤ δ * μ ^ 2
  density_alpha : 1000 * θ ≤ α * μ ^ 2
  density_delta : 1000 * θ ≤ δ * μ ^ 2
  d_pos : 0 < d
  d_alpha : d ≤ α / 100
  d_delta : d ≤ δ / 100

theorem exists_transfer_parameters (α μ δ : ℝ)
    (hα : 0 < α) (hα₁ : α <= 1) (hμ : 0 < μ)
    (hμsmall : μ <= α / 100000) (hδ : 0 < δ) :
    ∃ θ d : ℝ, TransferParameters α μ δ θ d := by
  let θ := min (1 / 1000000 : ℝ)
    (min (μ / 1000000) (min (α * μ ^ 2 / 100000000) (δ * μ ^ 2 / 100000000)))
  let d := min α δ / 100
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ht₀ : θ ≤ 1 / 1000000 := min_le_left _ _
  have htμ : θ ≤ μ / 1000000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htα : θ ≤ α * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : θ ≤ δ * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ₁ : μ ≤ 1 := by linarith
  have hμsq : μ ^ 2 ≤ 1 := by nlinarith
  have hαprod := mul_le_mul_of_nonneg_left hμsq hα.le
  have a : 0 < d := div_pos (lt_min hα hδ) (by norm_num)
  have hdα : d ≤ α / 100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdδ : d ≤ δ / 100 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨θ,d,hα,hα₁,hμ,hμsmall,hδ,hθ,?_,?_,?_,?_,?_,?_,a,hdα,hdδ⟩ <;> nlinarith

namespace TransferParameters

variable {α μ δ θ d : ℝ} (p : TransferParameters α μ δ θ d)

include p

theorem mu_le_one : μ ≤ 1 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem d_le_third : d ≤ 1 / 3 := by
  have := p.d_alpha
  have := p.alpha_small
  linarith

theorem regime {m h : ℕ} (c : 1 <= h) (d : 1000 * h <= m)
    (b : (h : ℝ) <= 10 * θ * m) :
    RegimeParameters m h (α / 100) μ (δ / 100) := by
  have hα := p.alpha_pos
  have hδ := p.delta_pos
  have a : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have htα := mul_le_mul_of_nonneg_right p.theta_alpha a
  have htμ := mul_le_mul_of_nonneg_right p.theta_mu a
  have htδ := mul_le_mul_of_nonneg_right p.theta_delta a
  have hθm := mul_nonneg p.theta_pos.le a
  refine ⟨c,d,by positivity,?_,p.mu_pos,?_,by positivity,?_,?_,?_⟩
  · have := p.alpha_small
    linarith
  · have := p.mu_small
    linarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem balanced_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (a : BalancedBlockSizes T m (α / 100)) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  intro i
  have hsum : μ ≤ 1 - α / 100 := by
    have := p.mu_small
    have := p.alpha_small
    linarith
  exact (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg m)).trans (a i)

theorem strong_ec3_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (a : StrongEC3BlockSizes T m μ) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  have hμ : μ ≤ 1 / 2 := by linarith [p.mu_small, p.alpha_small]
  have b : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have d := mul_le_mul_of_nonneg_right hμ b
  have c := mul_nonneg p.mu_pos.le b
  intro i
  fin_cases i
  · change μ * m ≤ (T 0).card
    have := a.1
    change (m : ℝ) + 10 * μ * m ≤ (T 0).card at this
    linarith
  · change μ * m ≤ (T 1).card
    linarith [a.2.1 1 (Or.inl rfl)]
  · change μ * m ≤ (T 2).card
    linarith [a.2.1 2 (Or.inr rfl)]
  · exact (by linarith : μ * m ≤ 2 * μ * m).trans a.2.2

end TransferParameters

end MatchingStability

end

section

open Finset SimpleGraph

namespace MatchingStability

def HostDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S T, (k,S,T) ∈ J →
    (1 - β) * ((S.biUnion U).card : ℝ) * (T.biUnion U).card ≤
      ∑ x ∈ S.biUnion U, (((T.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ)

def HostEC1 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC1Joins

def HostEC2 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC2Joins

def HostEC3 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins

structure HostReducedData (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α μ δ θ d : ℝ) where
  t : ℕ
  t_pos : 1 ≤ t
  w : ℕ
  w_pos : 1 ≤ w
  epsilon : ℝ
  parts : Fin t → Finset (Fin (4 * M))
  parts_disjoint : Pairwise (fun i j => Disjoint (parts i) (parts j))
  parts_cover : univ.biUnion parts = univ
  parts_size : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1
  parts_nonempty : ∀ i, (parts i).Nonempty
  weight_bound : w * t ≤ 4 * M
  host_rounding : 4 * (t : ℝ) ≤ θ * (4 * M)
  irregular : Finset (Fin t × Fin t)
  irregular_card : (irregular.card : ℝ) ≤ θ * (t : ℝ) ^ 2
  regular : ∀ u v, u ≠ v → (u,v) ∉ irregular →
    ∀ k, (c k).IsUniform (2 * epsilon) (parts u) (parts v)
  m : ℕ
  m_lower : (t : ℝ) / 5 ≤ m
  core_embedding : Fin (4 * m) ↪ Fin t
  core_colors : Fin 3 → SimpleGraph (Fin (4 * m))
  core_loss : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t
  preserves : ∀ k a b,
    (ReducedMulticoloring.graph c parts (2 * epsilon) d k).Adj
      (core_embedding a) (core_embedding b) → (core_colors k).Adj a b
  alternatives : FiniteEC1 core_colors m (α / 100) ∨
    FiniteEC2 core_colors m (α / 100) ∨ StrongFiniteEC3 core_colors m μ (δ / 100)

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

/-- Restrict a matching to a vertex set containing all its vertices, without
changing the number of covered vertices. -/
theorem matching_induce_of_verts_subset
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (e : M.IsMatching)
    (S : Set V) (b : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧ N.verts.ncard=M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N,?_,?_⟩
  · intro v d
    obtain ⟨w,c,a⟩ := e d
    refine ⟨⟨w,b (M.edge_vert c.symm)⟩,c,?_⟩
    intro z f
    apply Subtype.ext
    exact a z f
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v d
    exact ⟨⟨v,b d⟩,rfl⟩

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem reachable_mem_of_closed
    {V : Type*} (G : SimpleGraph V) (S : Set V)
    (a : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    {u v : V} (h : G.Reachable u v) (b : u ∈ S) : v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact b
  | @cons u w v huw p ih => exact ih (a u w b huw)

theorem reachable_outside_modification
    {V : Type*} (G H : SimpleGraph V) (S : Set V)
    (c : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (b : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    {u v : V} (h : H.Reachable u v) (d : u ∉ S) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons u w v huw p ih =>
    have hG : G.Adj u w := (b u w huw).resolve_right (fun hw => d hw.1)
    have hw : w ∉ S := fun hw => d (c w u hw hG.symm)
    exact hG.reachable.trans (ih hw)

/-- Adding arbitrary edges inside a closed set of fewer than `2s` vertices
cannot create a connected `s`-matching. -/
theorem no_hasCM_of_small_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (l : ¬ HasCM G s) (i : S.ncard < 2*s)
    (b : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (a : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S)) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,p,f,d⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,j,m⟩ := hin
    have c : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y q o
      rcases a x y o with h | h
      · exact b x y q h
      · exact h.2
    have k : M.verts ⊆ S := fun v n =>
      reachable_mem_of_closed H S c (d u j v n) m
    have r := Set.ncard_le_ncard k
    omega
  · have e : ∀ u ∈ M.verts, u ∉ S := by simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} g => (a u v (M.adj_sub g)).resolve_right
        (fun h => e u (M.edge_vert g) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply l
    refine ⟨N,p,f,?_⟩
    exact fun u j v n =>
      reachable_outside_modification G H S b a (d u j v n) (e u j)

def fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm.symm := by
    intro u v h
    rcases h with h | ⟨a,b,c⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨a.symm,c,b⟩
  loopless.irrefl := by
    intro v h
    rcases h with h | h
    · exact G.irrefl h
    · exact h.1 rfl

theorem le_fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G ≤ fillInside G S := fun _ _ h => Or.inl h

/-- In a maximal graph without a connected `s`-matching, two different
components cannot both have fewer than `s` vertices. -/
theorem small_components_unique
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (j : ¬ HasCM G s)
    (f : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G)
    (C D : G.ConnectedComponent)
    (n : C.supp.ncard < s) (o : D.supp.ncard < s) : C = D := by
  classical
  by_contra hCD
  let S := C.supp ∪ D.supp
  have m : S.ncard < 2*s := by
    have q := Set.ncard_union_le C.supp D.supp
    change (C.supp ∪ D.supp).ncard < 2*s
    omega
  have b : ∀ u v, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v c g
    rcases c with c | c
    · exact Or.inl ((C.mem_supp_congr_adj g).mp c)
    · exact Or.inr ((D.mem_supp_congr_adj g).mp c)
  have e : ¬ HasCM (fillInside G S) s :=
    no_hasCM_of_small_closed_modification G (fillInside G S) s S j m b
      (fun _ _ h => h.elim Or.inl (fun h => Or.inr h.2))
  have l := f (fillInside G S) (le_fillInside G S) e
  obtain ⟨u,c⟩ := C.nonempty_supp
  obtain ⟨v,k⟩ := D.nonempty_supp
  have i : u ≠ v := by
    intro p
    subst v
    exact hCD (c.symm.trans k)
  have d : (fillInside G S).Adj u v := Or.inr ⟨i,Or.inl c,Or.inr k⟩
  rw [l] at d
  exact hCD (c.symm.trans ((ConnectedComponent.sound d.reachable).trans k))

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

/-- A modification inside a closed vertex set preserves the connected
matching bound if its induced graph preserves the ordinary matching bound. -/
theorem no_hasCM_of_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (o : ¬ HasCM G s)
    (c : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (b : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    (e : ∀ M : (H.induce S).Subgraph,
      M.IsMatching → M.verts.ncard < 2*s) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,t,k,g⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,m,p⟩ := hin
    have d : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y z r
      rcases b x y r with h | h
      · exact c x y z h
      · exact h.2
    have n : M.verts ⊆ S := fun v q =>
      reachable_mem_of_closed H S d (g u m v q) p
    obtain ⟨N,w,j⟩ := matching_induce_of_verts_subset H M t S n
    have f := e N w
    rw [j] at f
    omega
  · have i : ∀ u ∈ M.verts, u ∉ S := by
      simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} l => (b u v (M.adj_sub l)).resolve_right
        (fun h => i u (M.edge_vert l) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply o
    refine ⟨N,t,k,?_⟩
    exact fun u m v q =>
      reachable_outside_modification G H S c b
        (g u m v q) (i u m)

/-- The graph induced by a component of a maximal connected-matching-free
graph is maximal with the corresponding ordinary matching bound. -/
theorem component_maximal_matching_free
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (k : ¬ HasCM G s)
    (e : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C)
    (j : C.toSimpleGraph <= F)
    (b : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2*s) :
    F = C.toSimpleGraph := by
  classical
  let H := G ⊔ F.spanningCoe
  have g : G ≤ H := le_sup_left
  have a : H.induce C.supp = F := by
    ext x y
    change (G.Adj x.val y.val ∨ F.spanningCoe.Adj x.val y.val) ↔ F.Adj x y
    constructor
    · rintro (h | h)
      · exact j h
      · exact (SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mp h
    · intro h
      exact Or.inr ((SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mpr h)
  have d : ¬ HasCM H s := by
    apply no_hasCM_of_closed_modification G H s C.supp k
    · exact fun u v l c => (C.mem_supp_congr_adj c).mp l
    · intro u v c
      rcases c with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Subgraph.mem_of_adj_spanningCoe F h,
          Subgraph.mem_of_adj_spanningCoe F h.symm⟩
    · rw [a]
      exact b
  have i := e H g d
  rw [i] at a
  exact a.symm

theorem component_matching_saturated
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (c : ¬ HasCM G s)
    (b : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C) (a : C.toSimpleGraph < F) :
    ∃ M : F.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard := by
  by_contra! hn
  exact a.ne (component_maximal_matching_free G s c b C F a.le hn).symm

/-- Every component has universal head vertices and clique tail components,
including components too small to contain the forbidden matching. -/
theorem component_matching_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (c : ¬ HasCM G s)
    (a : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) :
    ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
      ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp := by
  classical
  by_cases hsize : 2*s ≤ Fintype.card C
  · exact maximal_matching_free_star C.toSimpleGraph s hsize
      (component_matching_bound s c C)
      (component_matching_saturated G s c a C)
  · have d : C.toSimpleGraph = ⊤ := by
      symm
      apply component_maximal_matching_free G s c a C ⊤ le_top
      intro M _
      have b := Set.ncard_le_card M.verts
      simp only [Nat.card_eq_fintype_card] at b
      omega
    refine ⟨Set.univ,?_,?_⟩
    · intro x _ y e
      simpa only [d,SimpleGraph.top_adj] using e
    · intro D x _ y _ _
      exact (x.property.2 (Set.mem_univ _)).elim

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

noncomputable def starLeafLabel {V : Type*} (G : SimpleGraph V) (A : Set V)
    (v : V) : Option V := by
  classical
  exact if hv : v ∈ A then none else
    some ((((⊤ : G.Subgraph).deleteVerts A).coe.connectedComponentMk
      ⟨v,⟨by trivial,hv⟩⟩).out.val)

theorem star_leaf_form
    {V : Type*} (G : SimpleGraph V) (A : Set V)
    (j : A ⊆ G.universalVerts)
    (b : ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
      ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp) :
    ∀ u v, G.Adj u v ↔ u ≠ v ∧
      (u ∈ A ∨ v ∈ A ∨ starLeafLabel G A u = starLeafLabel G A v) := by
  classical
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  intro u v
  constructor
  · intro h
    refine ⟨h.ne,?_⟩
    by_cases d : u ∈ A
    · exact Or.inl d
    by_cases e : v ∈ A
    · exact Or.inr (Or.inl e)
    right
    right
    let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,d⟩⟩
    let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,e⟩⟩
    have f : K.Adj x y :=
      Subgraph.deleteVerts_adj.mpr ⟨by trivial,d,by trivial,e,h⟩
    have k := ConnectedComponent.sound f.reachable
    simpa only [starLeafLabel,dif_neg d,dif_neg e] using
      congrArg (fun C : K.ConnectedComponent => some C.out.val) k
  · rintro ⟨c,a | a | hleaf⟩
    · exact j a c
    · exact (j a c.symm).symm
    · by_cases d : u ∈ A
      · exact j d c
      by_cases e : v ∈ A
      · exact (j e c.symm).symm
      let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,d⟩⟩
      let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,e⟩⟩
      have i : (K.connectedComponentMk x).out.val =
          (K.connectedComponentMk y).out.val := by
        apply Option.some.inj
        simpa only [starLeafLabel,dif_neg d,dif_neg e] using hleaf
      have g : (K.connectedComponentMk x).out = (K.connectedComponentMk y).out :=
        Subtype.ext i
      have k : K.connectedComponentMk x = K.connectedComponentMk y := by
        calc
          K.connectedComponentMk x = K.connectedComponentMk (K.connectedComponentMk x).out :=
            (K.connectedComponentMk x).out_eq.symm
          _ = K.connectedComponentMk (K.connectedComponentMk y).out := congrArg _ g
          _ = K.connectedComponentMk y := (K.connectedComponentMk y).out_eq
      have f : K.Adj x y := b (K.connectedComponentMk x) rfl k.symm
        (fun l => c (congrArg Subtype.val l))
      exact Subgraph.coe_adj_sub _ _ _ f

end MatchingStability

end

section

open SimpleGraph Set

namespace MatchingStability

theorem component_star_representation
    {V : Type*} (G : SimpleGraph V)
    (k : ∀ C : G.ConnectedComponent,
      ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
        ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
          ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp) :
    ∃ head : V → Prop, ∃ e : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ e u = e v) := by
  classical
  choose A p f using k
  let head : V → Prop := fun u =>
    (⟨u,rfl⟩ : G.connectedComponentMk u) ∈ A (G.connectedComponentMk u)
  let e : V → Option V := fun u =>
    (starLeafLabel (G.connectedComponentMk u).toSimpleGraph
      (A (G.connectedComponentMk u)) ⟨u,rfl⟩).map Subtype.val
  have c (C : G.ConnectedComponent) (u : V) (g : u ∈ C.supp) :
      head u ↔ (⟨u,g⟩ : C) ∈ A C := by
    change G.connectedComponentMk u = C at g
    subst C
    rfl
  have d (C : G.ConnectedComponent) (u : V) (g : u ∈ C.supp) :
      e u = (starLeafLabel C.toSimpleGraph (A C) ⟨u,g⟩).map Subtype.val := by
    change G.connectedComponentMk u = C at g
    subst C
    rfl
  have b (C : G.ConnectedComponent) (u v : V)
      (g : u ∈ C.supp) (m : v ∈ C.supp) :
      G.Adj u v ↔ u ≠ v ∧ (head u ∨ head v ∨ e u = e v) := by
    have j : e u = e v ↔
        starLeafLabel C.toSimpleGraph (A C) ⟨u,g⟩ =
          starLeafLabel C.toSimpleGraph (A C) ⟨v,m⟩ := by
      rw [d C u g,d C v m]
      exact (Option.map_injective Subtype.val_injective).eq_iff
    have h := star_leaf_form C.toSimpleGraph (A C) (p C) (f C)
      ⟨u,g⟩ ⟨v,m⟩
    simpa only [c C u g,c C v m,j,
      ne_eq,Subtype.mk.injEq,C.toSimpleGraph_adj g m] using h
  refine ⟨head,e,?_⟩
  intro u v
  constructor
  · intro l
    have n := ConnectedComponent.sound l.reachable
    exact ⟨l.ne,n,
      ((b (G.connectedComponentMk u) u v rfl n.symm).mp l).2⟩
  · rintro ⟨o,n,i⟩
    exact (b (G.connectedComponentMk u) u v rfl n.symm).mpr ⟨o,i⟩

/-- A finite saturated graph without a connected s-matching has the exact
head-and-tail adjacency form needed by the completion argument. -/
theorem maximal_no_connected_matching_representation
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (c : ¬ HasCM G s)
    (a : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G) :
    ∃ head : V → Prop, ∃ leaf : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ leaf u = leaf v) :=
  component_star_representation G (component_matching_star G s c a)

end MatchingStability

end

section

open SimpleGraph Set Finset
open scoped BigOperators

namespace MatchingStability

/-- A saturated graph with no connected `s`-matching on at most `b*s`
vertices has at most `b+1` components. At most one can be smaller than `s`. -/
theorem component_count_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s b : ℕ) (n : 1 <= s)
    (i : Fintype.card V <= b*s) (h : ¬ HasCM G s)
    (d : ∀ H : SimpleGraph V, G <= H → ¬ HasCM H s → H = G) :
    Nat.card G.ConnectedComponent ≤ b+1 := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  let L : Finset G.ConnectedComponent := univ.filter (fun C => s ≤ C.supp.ncard)
  let T : Finset G.ConnectedComponent := univ.filter (fun C => C.supp.ncard < s)
  have m : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro C f D j
    exact small_components_unique G s h d C D
      (mem_filter.mp f).2 (mem_filter.mp j).2
  have k : (L : Set G.ConnectedComponent).PairwiseDisjoint
      (fun C => C.supp.toFinset) := by
    intro C _ D _ g
    exact Set.disjoint_toFinset.mpr (G.pairwise_disjoint_supp_connectedComponent g)
  have hsum : (∑ C ∈ L, C.supp.ncard) ≤ Fintype.card V := by
    simp_rw [Set.ncard_eq_toFinset_card']
    rw [← Finset.card_biUnion k]
    exact card_le_univ _
  have hmul : L.card*s ≤ Fintype.card V := by
    calc
      L.card*s = ∑ _C ∈ L, s := by simp
      _ ≤ ∑ C ∈ L, C.supp.ncard := sum_le_sum (fun C f => (mem_filter.mp f).2)
      _ ≤ Fintype.card V := hsum
  have l : L.card ≤ b := by nlinarith
  have c : L ∪ T = Finset.univ := by
    apply Finset.ext
    intro C
    simp only [L,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact le_or_gt s C.supp.ncard
  have e : Fintype.card G.ConnectedComponent ≤ L.card+T.card := by
    rw [← card_univ,← c]
    exact card_union_le ..
  rw [Nat.card_eq_fintype_card]
  omega

/-- Maximality of a multicolouring gives maximality in every single colour. -/
theorem maximal_colour_of_multicolouring
    {V : Type*} (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (g : ∀ k, ¬ HasCM (c k) s)
    (e : ∀ D : Fin 3 → SimpleGraph V, c <= D →
      (∀ k, ¬ HasCM (D k) s) → D=c)
    (k : Fin 3) (H : SimpleGraph V) (f : c k <= H) (i : ¬ HasCM H s) : H=c k := by
  classical
  let D := Function.update c k H
  have d : c ≤ D := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using f
    · simp [D,Function.update_of_ne hj]
  have h : ∀ j, ¬ HasCM (D j) s := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using i
    · simpa [D,Function.update_of_ne hj] using g j
  have l := congrFun (e D d h) k
  simpa [D] using l

end MatchingStability

end

section

open SimpleGraph

namespace MatchingStability

/-- Saturating a connected-matching-free multicolouring on at most `b*s`
vertices gives at most `b+1` component labels in each colour. Tail labels can
always be chosen in the common finite type `Option V`. -/
theorem exists_saturated_star_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s b : ℕ)
    (m : 1 <= s) (f : Fintype.card V <= b*s)
    (l : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin (b+1),
      ∃ head : Fin 3 → V → Prop,
      ∃ a : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ a k u = a k v) := by
  classical
  obtain ⟨C,j,i,h⟩ := exists_maximal_multicolouring c s l
  have d (k : Fin 3) :
      ∀ H : SimpleGraph V, C k ≤ H → ¬ HasCM H s → H = C k :=
    maximal_colour_of_multicolouring C s i h k
  have g (k : Fin 3) : Nonempty ((C k).ConnectedComponent ↪ Fin (b+1)) := by
    letI := Fintype.ofFinite (C k).ConnectedComponent
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      component_count_le (C k) s b m f (i k) (d k)
  let emb (k : Fin 3) : (C k).ConnectedComponent ↪ Fin (b+1) :=
    Classical.choice (g k)
  choose head a e using
    fun k => maximal_no_connected_matching_representation (C k) s (i k) (d k)
  refine ⟨C,j,i,(fun k v => emb k ((C k).connectedComponentMk v)),head,a,?_⟩
  intro k u v
  simpa only [(emb k).injective.eq_iff] using e k u v

/-- The `b=4` interface used for three-colour even-cycle stability. -/
theorem exists_five_component_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (d : 1 <= s) (a : Fintype.card V <= 4*s)
    (b : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin 5,
      ∃ head : Fin 3 → V → Prop,
      ∃ leaf : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ leaf k u = leaf k v) :=
  exists_saturated_star_multicolouring c s 4 d a b

end MatchingStability

end

section

namespace LetzterCuts

open Finset
open scoped BigOperators

def flipAt {A : Type*} [DecidableEq A] (a : A) : Equiv.Perm (A → Bool) where
  toFun f x := if x=a then !(f x) else f x
  invFun f x := if x=a then !(f x) else f x
  left_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]
  right_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]

def hit {A : Type*} (a b : A) (f : A → Bool) : ℕ :=
  if f a = true ∧ f b = false then 1 else 0

theorem four_hits {A : Type*} [DecidableEq A]
    (a b : A) (c : a ≠ b) (f : A → Bool) :
    hit a b f + hit a b (flipAt a f) + hit a b (flipAt b f) +
      hit a b (flipAt a (flipAt b f)) = 1 := by
  cases hfa : f a <;> cases hfb : f b <;>
    simp [hit,flipAt,c,Ne.symm c,hfa,hfb]

theorem four_mul_sum_hit {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) (d : a ≠ b) :
    4 * (∑ f : A → Bool, hit a b f) = Fintype.card (A → Bool) := by
  have e := Equiv.sum_comp (flipAt a) (hit a b)
  have g := Equiv.sum_comp (flipAt b) (hit a b)
  have c := Equiv.sum_comp ((flipAt b).trans (flipAt a)) (hit a b)
  change (∑ f : A → Bool, hit a b (flipAt a (flipAt b f))) = _ at c
  calc
    4 * (∑ f : A → Bool, hit a b f) =
        ∑ f : A → Bool, (hit a b f + hit a b (flipAt a f) +
          hit a b (flipAt b f) + hit a b (flipAt a (flipAt b f))) := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,e,g,c]
      omega
    _ = ∑ _f : A → Bool, 1 := by
      apply sum_congr rfl
      intro f _
      exact four_hits a b d f
    _ = Fintype.card (A → Bool) := by simp

/-- From any indexed collection of unequal ordered pairs, retain at least a
quarter so that no left label equals any right label in the retained family. -/
theorem exists_quarter_cut
    {I A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (a b : I → A) (l : ∀ i ∈ S, a i ≠ b i) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, a i ≠ b j := by
  classical
  let c (f : A → Bool) := S.filter (fun i => f (a i)=true ∧ f (b i)=false)
  have e (f : A → Bool) : (c f).card = ∑ i ∈ S, hit (a i) (b i) f := by
    simp only [c,card_eq_sum_ones,sum_filter,hit]
  have total : 4 * (∑ f : A → Bool, (c f).card) =
      S.card * Fintype.card (A → Bool) := by
    calc
      4 * (∑ f : A → Bool, (c f).card) =
          ∑ i ∈ S, 4 * (∑ f : A → Bool, hit (a i) (b i) f) := by
        simp_rw [e]
        rw [sum_comm,mul_sum]
      _ = ∑ _i ∈ S, Fintype.card (A → Bool) := by
        apply sum_congr rfl
        intro i hi
        exact four_mul_sum_hit (a i) (b i) (l i hi)
      _ = S.card * Fintype.card (A → Bool) := by simp
  obtain ⟨f,_,h⟩ := exists_max_image (univ : Finset (A → Bool))
    (fun f => (c f).card) univ_nonempty
  have hsum : (∑ g : A → Bool, (c g).card) ≤
      Fintype.card (A → Bool) * (c f).card := by
    calc
      _ ≤ ∑ _g : A → Bool, (c f).card := sum_le_sum (fun g hg => h g hg)
      _ = _ := by simp
  have m : 0 < Fintype.card (A → Bool) := Fintype.card_pos
  have d : S.card ≤ 4*(c f).card := by nlinarith
  refine ⟨c f,filter_subset ..,d,?_⟩
  intro i hi j n heq
  have k := (mem_filter.mp hi).2.1
  have o := (mem_filter.mp n).2.2
  rw [heq] at k
  simp_all

end LetzterCuts

end

section

namespace LetzterCuts

open Finset SimpleGraph

theorem one_colour_cut
    {I V B A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (left right : I → V) (G : SimpleGraph V)
    (comp : V → B) (head : V → Prop) (a : V → A)
    (b : ∀ u v, G.Adj u v ↔ u ≠ v ∧ comp u = comp v ∧
      (head u ∨ head v ∨ a u = a v))
    (lc rc : B) (f : ∀ i ∈ S, comp (left i) = lc)
    (d : ∀ i ∈ S, comp (right i) = rc)
    (m : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (g : ∀ i ∈ S, ¬ G.Adj (left i) (right i)) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (left i) (right j) := by
  classical
  by_cases hc : lc = rc
  · have c (i) (hi : i∈S) (j) (o : j∈S) : comp (left i)=comp (right j) :=
      (f i hi).trans (hc.trans (d j o).symm)
    have l (i) (hi : i∈S) : ¬ head (left i) := fun h =>
      g i hi ((b ..).mpr ⟨m i hi i hi,c i hi i hi,Or.inl h⟩)
    have k (i) (hi : i∈S) : ¬ head (right i) := fun h =>
      g i hi ((b ..).mpr ⟨m i hi i hi,c i hi i hi,Or.inr (Or.inl h)⟩)
    have diff (i) (hi : i∈S) : a (left i) ≠ a (right i) := fun h =>
      g i hi ((b ..).mpr ⟨m i hi i hi,c i hi i hi,Or.inr (Or.inr h)⟩)
    obtain ⟨T,q,n,p⟩ := exists_quarter_cut S (a ∘ left) (a ∘ right) diff
    refine ⟨T,q,n,?_⟩
    intro i hi j o e
    rcases ((b ..).mp e).2.2 with h | h | h
    · exact l i (q hi) h
    · exact k j (q o) h
    · exact p i hi j o h
  · refine ⟨S,subset_rfl,by omega,?_⟩
    intro i hi j o e
    exact hc ((f i hi).symm.trans (((b ..).mp e).2.1.trans (d j o)))

theorem nonedge_family_bound
    {I V B A : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (e : Fin 3 → V → A)
    (x : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
      (head k u ∨ head k v ∨ e k u = e k v))
    (d : ℕ) (b : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d)
    (S : Finset I) (left right : I → V)
    (r : Set.InjOn right S)
    (C : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (D : ∀ k i, i∈S → ¬ (c k).Adj (left i) (right i)) :
    S.card ≤ 64 * (Fintype.card B)^6 * d := by
  classical
  by_contra hbad
  have z : 64 * (Fintype.card B)^6 * d < S.card := by omega
  let P := (Fin 3 → B) × (Fin 3 → B)
  let τ : I → P := fun i => (fun k => comp k (left i), fun k => comp k (right i))
  have F : Fintype.card P = (Fintype.card B)^6 := by
    simp only [P,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    ring
  obtain ⟨p,_,l⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=S) (t:=univ) (f:=τ) (n:=64*d) (fun _ _ => mem_univ _) (by
      calc
        (univ : Finset P).card * (64*d) = 64 * (Fintype.card B)^6 * d := by
          rw [card_univ,F]
          ring
        _ < S.card := z)
  let S₀ := S.filter (fun i => τ i = p)
  change 64*d < S₀.card at l
  have hS₀ : S₀ ⊆ S := filter_subset ..
  have m (k : Fin 3) (T : Finset I) (y : T⊆S₀) :
      ∃ U ⊆ T, T.card ≤ 4*U.card ∧
        ∀ i∈U, ∀ j∈U, ¬ (c k).Adj (left i) (right j) := by
    apply one_colour_cut T left right (c k) (comp k) (head k) (e k)
      (x k) (p.1 k) (p.2 k)
    · intro i hi
      exact congrArg (fun q : P => q.1 k) ((mem_filter.mp (y hi)).2)
    · intro i hi
      exact congrArg (fun q : P => q.2 k) ((mem_filter.mp (y hi)).2)
    · intro i hi j w
      exact C i (hS₀ (y hi)) j (hS₀ (y w))
    · intro i hi
      exact D k i (hS₀ (y hi))
  obtain ⟨S₁,hS₁,hsize₁,hn₀⟩ := m 0 S₀ subset_rfl
  obtain ⟨S₂,hS₂,hsize₂,hn₁⟩ := m 1 S₁ hS₁
  obtain ⟨S₃,hS₃,hsize₃,hn₂⟩ := m 2 S₂ (hS₂.trans hS₁)
  have hS₃S : S₃ ⊆ S := hS₃.trans (hS₂.trans (hS₁.trans hS₀))
  have E : d < S₃.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0< S₃.card by omega)
  have h : S₃.image right ⊆ univ.filter
      (fun v => left i ≠ v ∧ ∀ k, ¬ (c k).Adj (left i) v) := by
    intro v G
    obtain ⟨j,w,rfl⟩ := mem_image.mp G
    refine mem_filter.mpr ⟨mem_univ _,C i (hS₃S hi) j (hS₃S w),?_⟩
    intro k
    fin_cases k
    · exact hn₀ i (hS₂ (hS₃ hi)) j (hS₂ (hS₃ w))
    · exact hn₁ i (hS₃ hi) j (hS₃ w)
    · exact hn₂ i hi j w
  have o : (S₃.image right).card = S₃.card :=
    card_image_of_injOn (r.mono hS₃S)
  have g := (card_le_card h).trans (b (left i))
  rw [o] at g
  omega

end LetzterCuts

end

section

open Finset SimpleGraph
open scoped BigOperators

namespace LetzterCuts

/-- The star representation and bounded missing degree allow completion by
deleting only a bounded number of vertices. The remaining graph is genuinely
complete; no missing edge is assigned an arbitrary colour. -/
theorem delete_vertices_to_complete
    {V B A : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (o : Fin 3 → V → A)
    (C : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u=comp k v ∧
      (head k u ∨ head k v ∨ o k u=o k v))
    (d : ℕ) (m : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d) :
    ∃ Z : Finset V, Z.card ≤ 128*(Fintype.card B)^6*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (c k).Adj u v := by
  classical
  let b : V×V → Finset V := fun e => {e.1,e.2}
  let good : Finset (V×V) → Prop := fun E =>
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2) ∧
    (E : Set (V×V)).PairwiseDisjoint b
  have s : good ∅ := by simp [good]
  obtain ⟨E,_,y⟩ := Finite.exists_le_maximal (p:=good) s
  have g : good E := y.1
  let Z := E.biUnion b
  have n {e : V×V} (i : e∈E) : b e ⊆ Z :=
    fun _ h => mem_biUnion.mpr ⟨e,i,h⟩
  have x : Set.InjOn Prod.snd (E : Set (V×V)) := by
    intro e i f hf l
    by_contra hne
    have O := g.2 i hf hne
    have H : e.2 ∈ b e := by simp [b]
    have z : e.2 ∈ b f := by simp [b,l]
    exact Finset.disjoint_left.mp O H z
  have r : ∀ e∈E, ∀ f∈E, e.1 ≠ f.2 := by
    intro e i f hf l
    by_cases heq : e=f
    · subst f
      exact (g.1 e i).1 l
    · have G : e.1 ∈ b e := by simp [b]
      have z : e.1 ∈ b f := by simp [b,l]
      exact Finset.disjoint_left.mp (g.2 i hf heq) G z
  have q : E.card ≤ 64*(Fintype.card B)^6*d :=
    nonedge_family_bound c comp head o C d m E Prod.fst Prod.snd
      x r (fun k e i => (g.1 e i).2 k)
  have N : Z.card ≤ 2*E.card := by
    calc
      Z.card ≤ ∑ e∈E, (b e).card := card_biUnion_le
      _ ≤ ∑ _e∈E, 2 := sum_le_sum (fun e _ => by
        have h := card_insert_le e.1 ({e.2} : Finset V)
        simpa [b] using h)
      _ = 2*E.card := by simp [Nat.mul_comm]
  refine ⟨Z,?_,?_⟩
  · calc
      Z.card ≤ 2*E.card := N
      _ ≤ 2*(64*(Fintype.card B)^6*d) := Nat.mul_le_mul_left 2 q
      _ = 128*(Fintype.card B)^6*d := by ring
  intro u v M P J
  by_contra hnon
  push Not at hnon
  have D : (u,v) ∉ E := by
    intro i
    exact M (n i (by simp [b]))
  have j (e : V×V) (i : e∈E) : Disjoint (b (u,v)) (b e) := by
    apply Finset.disjoint_left.mpr
    intro w hw L
    have F := n i L
    have K : w=u ∨ w=v := by simpa [b] using hw
    rcases K with rfl | rfl
    · exact M F
    · exact P F
  have t : good (insert (u,v) E) := by
    constructor
    · intro e i
      rcases mem_insert.mp i with rfl | i
      · exact ⟨J,hnon⟩
      · exact g.1 e i
    · intro e i f hf l
      rcases mem_insert.mp i with rfl | i
      · rcases mem_insert.mp hf with rfl | hf
        · exact (l rfl).elim
        · exact j f hf
      · rcases mem_insert.mp hf with rfl | hf
        · exact (j e i).symm
        · exact g.2 i hf l
  have I : insert (u,v) E ⊆ E := y.2 t (subset_insert ..)
  exact D (I (mem_insert_self ..))

end LetzterCuts

end

section

open Finset SimpleGraph

namespace MatchingStability

/-- Quantitative completion for three-colour connected matchings. Saturate
each colour without creating the forbidden matching, then delete the endpoints
of a maximal family of remaining nonedges. -/
theorem complete_extension_after_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (r : 1 <= s) (g : Fintype.card V <= 4*s)
    (m : ∀ k, ¬ HasCM (c k) s)
    (e : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d) :
    ∃ (C : Fin 3 → SimpleGraph V) (Z : Finset V),
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧ Z.card ≤ 2000000*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨C,h,n,comp,head,i,f⟩ :=
    exists_five_component_multicolouring c s r g m
  have b (u : V) :
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (C k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (e u)
    apply card_le_card
    intro v t
    obtain ⟨_,l,q⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_univ _,l,fun k p => q k (h k p)⟩
  obtain ⟨Z,o,a⟩ := LetzterCuts.delete_vertices_to_complete
    C comp head i f d b
  have j : Z.card ≤ 2000000*d := by
    simpa using o
  exact ⟨C,Z,h,n,j,a⟩

end MatchingStability

end

section

open Finset SimpleGraph

namespace MatchingStability

theorem exists_low_missing_degree_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (d : ℕ)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d * d) :
    ∃ S : Finset V, Fintype.card V ≤ S.card + d ∧
      ∀ u ∈ S,
        (S.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d := by
  classical
  let deg (u : V) :=
    (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card
  let b := univ.filter (fun u => d < deg u)
  have f : b.card * (d + 1) ≤ ∑ u : V, deg u := by
    calc
      _ = ∑ _u ∈ b, (d + 1) := by simp
      _ ≤ ∑ u ∈ b, deg u := by
        exact sum_le_sum fun u i => (mem_filter.mp i).2
      _ ≤ ∑ u : V, deg u := sum_le_sum_of_subset (filter_subset _ _)
  have j : b.card ≤ d := by
    by_contra! h
    have g : (d + 1) * (d + 1) ≤ d * d :=
      (Nat.mul_le_mul_right (d + 1) h).trans (f.trans hsum)
    nlinarith only [g]
  let S := univ \ b
  refine ⟨S,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ b)
    simp only [card_univ] at h
    change Fintype.card V ≤ (univ \ b).card + d
    omega
  · intro u i
    have e : deg u ≤ d := by
      have l := (mem_sdiff.mp i).2
      by_contra! h
      exact l (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply le_trans ?_ e
    exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- A nearly complete multicoloring has a complete multicolored core. The
embedding records the original vertices and the extension keeps all original
edges. Its loss is linear in the square-root missing-pair bound. -/
theorem exists_complete_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (B : 1 <= s) (l : Fintype.card V <= 4 * s)
    (y : ∀ k, ¬ HasCM (c k) s)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d * d) :
    ∃ (q : ℕ) (f : Fin q ↪ V) (C : Fin 3 → SimpleGraph (Fin q)),
      Fintype.card V ≤ q + 2000001 * d ∧ q ≤ Fintype.card V ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) s) ∧
      ∀ u v, u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨S,o,g⟩ := exists_low_missing_degree_subset c d hsum
  let r : Fin 3 → SimpleGraph S := fun k => (c k).induce (S : Set V)
  have i : Fintype.card S ≤ 4 * s := by
    have h := card_le_univ S
    simpa only [Fintype.card_coe] using h.trans l
  have n (k : Fin 3) : ¬ HasCM (r k) s := by
    intro h
    exact y k (h.map ⟨Subtype.val,fun w => w⟩ Subtype.val_injective)
  have j (u : S) :
      (univ.filter (fun v : S => u ≠ v ∧ ∀ k, ¬ (r k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (g u u.property)
    apply card_le_card_of_injOn (fun v : S => (v : V))
    · intro v z
      obtain ⟨_,x,z⟩ := mem_filter.mp z
      exact mem_filter.mpr ⟨v.property,fun h => x (Subtype.ext h),z⟩
    · intro u _ v _ h
      exact Subtype.ext h
  obtain ⟨D,Z,t,A,E,b⟩ := complete_extension_after_deletion
    r s d B i n j
  let T : Finset S := univ \ Z
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin T.card ↪ V :=
    ⟨fun u => ((e u : T) : S).val,
      fun u v h => e.injective (Subtype.ext (Subtype.ext h))⟩
  let C : Fin 3 → SimpleGraph (Fin T.card) :=
    fun k => (D k).comap (fun u => (e u : S))
  have p : T.card + Z.card = S.card := by
    simpa only [card_univ,Fintype.card_coe] using
      card_sdiff_add_card_eq_card (subset_univ Z)
  have a : Function.Injective (fun u : Fin T.card => (e u : S)) :=
    fun u v h => e.injective (Subtype.ext h)
  refine ⟨T.card,f,C,by omega,?_,?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective f f.injective
  · intro k u v m
    exact t k m
  · intro k h
    exact A k (h.map ⟨fun u => (e u : S),fun w => w⟩ a)
  · intro u v m
    apply b (e u : S) (e v : S)
    · exact (mem_sdiff.mp (e u).property).2
    · exact (mem_sdiff.mp (e v).property).2
    · exact fun h => m (a h)

end MatchingStability

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem nearly_complete_core_classification
    (t d : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ <= 1 / 10000)
    (S : 16 <= θ * t) (I : (2000001 * d + 3 : ℝ) <= θ * t)
    (c : Fin 3 → SimpleGraph (Fin t)) [∀ k, DecidableRel (c k).Adj]
    (K : ∀ k, ¬ HasCM (c k) (t / 4 + Nat.ceil (θ * t)))
    (hsum : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card <= d * d) :
    ∃ (m h : ℕ) (f : Fin (4 * m) ↪ Fin t)
      (C : Fin 3 → SimpleGraph (Fin (4 * m))),
      1 ≤ h ∧ 1000 * h ≤ m ∧ (t : ℝ) / 5 ≤ m ∧
      (t : ℝ) ≤ 4 * m + θ * t ∧ (h : ℝ) ≤ 10 * θ * m ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) (m + h)) ∧
      (∀ u v, u ≠ v → ∃ k, (C k).Adj u v) ∧
      (Nonempty (QuantitativeFourBlockCore C m h) ∨
        Nonempty (QuantitativeCliqueCore C m h)) := by
  classical
  let s := t / 4 + Nat.ceil (θ * t)
  have E : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have r : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have R : 1 ≤ s := by dsimp [s]; omega
  have w : Fintype.card (Fin t) ≤ 4 * s := by
    simp only [Fintype.card_fin]
    dsimp [s]
    omega
  obtain ⟨q,f,D,Q,A,G,P,e⟩ :=
    exists_complete_core c s d R w K hsum
  simp only [Fintype.card_fin] at Q A
  let m := q / 4
  let h := s - m
  have p : 4 * m ≤ q := Nat.mul_div_le q 4
  have J : 4 * m ≤ t := p.trans A
  have z : q ≤ 4 * m + 3 := by dsimp [m]; omega
  have i : (t : ℝ) ≤ 4 * m + θ * t := by
    have y : t ≤ 4 * m + 2000001 * d + 3 := by omega
    have N : (t : ℝ) ≤ 4 * m + 2000001 * d + 3 := by exact_mod_cast y
    linarith
  obtain ⟨B,H,j,b⟩ := StabilityNumerics.rounded_core_parameters
    t m θ hθ (by linarith) S J i
  change s = m + h at B
  change 1 ≤ h at H
  change (h : ℝ) ≤ 10 * θ * m at b
  have O : 1000 * h ≤ m := by
    have L := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
    have M : 1000 * (h : ℝ) ≤ m := by nlinarith
    exact_mod_cast M
  let g : Fin (4 * m) ↪ Fin q := ⟨Fin.castLE p, Fin.castLE_injective p⟩
  let C : Fin 3 → SimpleGraph (Fin (4 * m)) := fun k => (D k).comap g
  have o (k : Fin 3) : ¬ HasCM (C k) (m + h) := by
    intro F
    have n : HasCM (D k) (m + h) := F.map ⟨g,fun B => B⟩ g.injective
    rw [← B] at n
    exact P k n
  have a : ∀ u v : Fin (4 * m), u ≠ v → ∃ k, (C k).Adj u v := by
    intro u v x
    exact e (g u) (g v) (fun h => x (g.injective h))
  have l := quantitative_complete_three_color_classification C m h H O
    (Fintype.card_fin _) a o
  refine ⟨m,h,g.trans f,C,H,O,j,i,b,?_,o,a,l⟩
  intro k u v x
  exact G k (g u) (g v) x

end MatchingStability

end

section

namespace MatchingStability

theorem reduced_degree_rounding_loss
    (θ : ℝ) (t : ℕ) (hθ : 0 < θ)
    (a : 8 * (2000001 + 3 : ℝ) <= θ * t) :
    (2000001 * (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) + 3) ≤ θ * t := by
  have c : 0 ≤ θ * t / (8 * 2000001) :=
    div_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg t)) (by norm_num)
  have b := Nat.ceil_lt_add_one c
  norm_num at b a ⊢
  nlinarith

theorem reduced_degree_rounding_lower (θ : ℝ) (t : ℕ) :
    θ * t / (8 * 2000001) ≤ (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) :=
  Nat.le_ceil _

theorem reduced_exception_count_le_square
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 <= θ)
    (hε : 2 * ε <= (θ / (8 * 2000001)) ^ 2)
    (f : (b : ℝ) <= 2 * ε * (t : ℝ) ^ 2) :
    b ≤ Nat.ceil (θ * t / (8 * 2000001)) *
      Nat.ceil (θ * t / (8 * 2000001)) := by
  let D := Nat.ceil (θ * t / (8 * 2000001))
  have g : 0 ≤ θ * t / (8 * 2000001) := by positivity
  have e : θ * t / (8 * 2000001) ≤ (D : ℝ) := Nat.le_ceil _
  have d : (θ * t / (8 * 2000001)) ^ 2 ≤ (D : ℝ) ^ 2 :=
    (sq_le_sq₀ g (Nat.cast_nonneg D)).mpr e
  have hmul := mul_le_mul_of_nonneg_right hε (sq_nonneg (t : ℝ))
  have heq : (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 =
      (θ * t / (8 * 2000001)) ^ 2 := by ring
  have a : (b : ℝ) ≤ (D : ℝ) * D := by
    calc
      (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2 := f
      _ ≤ (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 := hmul
      _ = (θ * t / (8 * 2000001)) ^ 2 := heq
      _ ≤ (D : ℝ) ^ 2 := d
      _ = (D : ℝ) * D := by ring
  have c : b ≤ D * D := by exact_mod_cast a
  simpa [D] using c

theorem reduced_degree_rounding
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 < θ)
    (a : 8 * (2000001 + 3 : ℝ) <= θ * t)
    (hε : 2 * ε <= (θ / (8 * 2000001)) ^ 2)
    (c : (b : ℝ) <= 2 * ε * (t : ℝ) ^ 2) :
    let D := Nat.ceil (θ * t / (8 * 2000001))
    (2000001 * D + 3 : ℝ) ≤ θ * t ∧
      θ * t / (8 * 2000001) ≤ (D : ℝ) ∧ b ≤ D * D := by
  exact ⟨reduced_degree_rounding_loss θ t hθ a,
    reduced_degree_rounding_lower θ t,
    reduced_exception_count_le_square θ ε t b hθ.le hε c⟩

end MatchingStability

end

section

open Finset SimpleGraph

namespace CommonRegularity

theorem indexed_simultaneous_equipartition
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε <= 1) (l : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∃ t : ℕ, 1 ≤ t ∧ l ≤ t ∧ t ≤ M ∧
      ∃ parts : Fin t → Finset (Fin N),
        Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
        univ.biUnion parts = univ ∧
        (∀ i, N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1) ∧
        (∀ i, (parts i).Nonempty) ∧
        ∃ m ⊆ (univ : Finset (Fin t)).offDiag,
          (m.card : ℝ) ≤ 2*ε*(t : ℝ)^2 ∧
          ∀ u v, u ≠ v → (u,v) ∉ m →
            (∀ k, (c k).IsUniform (2*ε) (parts u) (parts v)) ∧
            ∃ k, (1/3 : ℚ) ≤ (c k).edgeDensity (parts u) (parts v) := by
  classical
  obtain ⟨M₀,hM₀⟩ := simultaneous_equipartition ε hε hε₁ (max l 1)
  refine ⟨max M₀ 1,?_⟩
  intro N O c _ H
  obtain ⟨P,D,E,F,h₀,h₁⟩ := hM₀ (c 0) (c 1) (by
    simp only [Fintype.card_fin]
    omega)
  let t := P.parts.card
  let e : Fin t ≃ P.parts := P.parts.equivFin.symm
  let parts : Fin t → Finset (Fin N) := fun i => (e i).val
  have d (i) : parts i ∈ P.parts := (e i).property
  have g : Function.Injective parts := by
    intro i j h
    exact e.injective (Subtype.ext h)
  have q : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j C
    exact P.disjoint (d i) (d j) (fun h => C (g h))
  have o : univ.biUnion parts = univ := by
    apply eq_univ_iff_forall.mpr
    intro v
    obtain ⟨U,G,L⟩ := P.exists_mem (mem_univ v)
    obtain ⟨i,hi⟩ := e.surjective ⟨U,G⟩
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    have B : parts i = U := congrArg Subtype.val hi
    simpa only [B] using L
  have s (i) : N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1 := by
    constructor
    · simpa only [card_univ,Fintype.card_fin] using D.average_le_card_part (d i)
    · simpa only [card_univ,Fintype.card_fin] using D.card_part_le_average_add_one (d i)
  obtain ⟨m,y,n,r⟩ := joint_pairs c H P h₀ h₁
  let f := (univ : Finset (Fin t)).offDiag.filter
    (fun e => (parts e.1,parts e.2) ∈ m)
  have p : f.card ≤ m.card := by
    apply card_le_card_of_injOn (fun e : Fin t × Fin t => (parts e.1,parts e.2))
    · exact fun e B => (mem_filter.mp B).2
    · intro a _ b _ w
      exact Prod.ext (g (congrArg Prod.fst w)) (g (congrArg Prod.snd w))
  have z : (P.parts.offDiag.card : ℝ) ≤ (t : ℝ)^2 := by
    have J : P.parts.offDiag.card ≤ t*t := by
      rw [offDiag_card]
      exact Nat.sub_le _ _
    rw [sq]
    exact_mod_cast J
  refine ⟨t,(le_max_right l 1).trans E,(le_max_left l 1).trans E,
    F.trans (le_max_left M₀ 1),parts,q,o,s,
    (fun i => P.nonempty_of_mem_parts (d i)),f,filter_subset _ _,?_,?_⟩
  · calc
      (f.card : ℝ) ≤ m.card := Nat.cast_le.mpr p
      _ ≤ P.parts.offDiag.card*(2*ε) := n
      _ ≤ (t : ℝ)^2*(2*ε) := mul_le_mul_of_nonneg_right z (by positivity)
      _ = 2*ε*(t : ℝ)^2 := by ring
  · intro u v A x
    have K : (parts u,parts v) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨d u,d v,fun h => A (g h)⟩
    apply r _ K
    intro I
    exact x (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,A⟩,I⟩)

end CommonRegularity

end

section

open SimpleGraph Finset

namespace MatchingEmbedding

/- ### Uniformity and typical-degree helpers -/

private lemma card_bad_lt {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) {U V a : Finset (Fin N)}
    (l : G.IsUniform η U V) (t : d <= (G.edgeDensity U V : ℝ))
    (r : 0 < U.card) (s : 0 < V.card) (o : a ⊆ V)
    (b : (V.card : ℝ) * η <= (a.card : ℝ)) :
    ((U.filter (fun u => ((G.neighborFinset u ∩ a).card : ℝ) ≤ (d - η) * (a.card : ℝ))).card : ℝ) <
      (U.card : ℝ) * η := by
  set B := U.filter (fun u => ((G.neighborFinset u ∩ a).card : ℝ) ≤ (d - η) * (a.card : ℝ))
  by_contra! hle
  have m : 0 < B.card := by
    have n : (0 : ℝ) < (U.card : ℝ) * η := by positivity
    exact_mod_cast n.trans_le hle
  have i : 0 < a.card := by
    have n : (0 : ℝ) < (V.card : ℝ) * η := by positivity
    exact_mod_cast n.trans_le b
  have h := l (Finset.filter_subset _ _) o hle b
  have p : d - η < (G.edgeDensity B a : ℝ) := by
    rw [abs_sub_lt_iff] at h
    linarith
  have k : G.interedges B a ⊆
      B.biUnion (fun u => (G.neighborFinset u ∩ a).image (fun v => (u, v))) := by
    intro ⟨u, v⟩ f
    rw [SimpleGraph.mk_mem_interedges_iff] at f
    exact mem_biUnion.mpr ⟨u, f.1,
      Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr f.2.2, f.2.1⟩, rfl⟩⟩
  have c : (G.interedges B a).card ≤ ∑ u ∈ B, (G.neighborFinset u ∩ a).card := by
    calc (G.interedges B a).card
        ≤ (B.biUnion (fun u => (G.neighborFinset u ∩ a).image (fun v => (u, v)))).card :=
          card_le_card k
      _ ≤ ∑ u ∈ B, ((G.neighborFinset u ∩ a).image (fun v => (u, v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ B, (G.neighborFinset u ∩ a).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have g : ((G.interedges B a).card : ℝ) ≤ (B.card : ℝ) * ((d - η) * (a.card : ℝ)) := by
    calc ((G.interedges B a).card : ℝ)
        ≤ ((∑ u ∈ B, (G.neighborFinset u ∩ a).card : ℕ) : ℝ) := Nat.cast_le.mpr c
      _ = ∑ u ∈ B, ((G.neighborFinset u ∩ a).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _u ∈ B, (d - η) * (a.card : ℝ) := by
          refine Finset.sum_le_sum fun u q => ?_
          exact (mem_filter.mp q).2
      _ = (B.card : ℝ) * ((d - η) * (a.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have e : (0 : ℝ) < (B.card : ℝ) * (a.card : ℝ) := by positivity
  have j : (G.edgeDensity B a : ℝ) ≤ d - η := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    rw [div_le_iff₀ e]
    linarith
  linarith

private lemma exists_good_two {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) {U P avoid V₁ T₁ V₂ T₂ : Finset (Fin N)}
    (f : P ⊆ U) (g : 0 < U.card)
    (huni₁ : G.IsUniform η U V₁) (hd₁ : d <= (G.edgeDensity U V₁ : ℝ))
    (hV₁ : 0 < V₁.card) (hT₁ : T₁ ⊆ V₁) (hT₁c : (V₁.card : ℝ) * η <= (T₁.card : ℝ))
    (huni₂ : G.IsUniform η U V₂) (hd₂ : d <= (G.edgeDensity U V₂ : ℝ))
    (hV₂ : 0 < V₂.card) (hT₂ : T₂ ⊆ V₂) (hT₂c : (V₂.card : ℝ) * η <= (T₂.card : ℝ))
    (l : (avoid.card : ℝ) + 2 * (U.card : ℝ) * η <= (P.card : ℝ)) :
    ∃ u ∈ P, u ∉ avoid ∧
      (d - η) * (T₁.card : ℝ) < ((G.neighborFinset u ∩ T₁).card : ℝ) ∧
      (d - η) * (T₂.card : ℝ) < ((G.neighborFinset u ∩ T₂).card : ℝ) := by
  set B₁ := U.filter (fun u => ((G.neighborFinset u ∩ T₁).card : ℝ) ≤ (d - η) * (T₁.card : ℝ))
  set B₂ := U.filter (fun u => ((G.neighborFinset u ∩ T₂).card : ℝ) ≤ (d - η) * (T₂.card : ℝ))
  have hB₁ : (B₁.card : ℝ) < (U.card : ℝ) * η := card_bad_lt G hη huni₁ hd₁ g hV₁ hT₁ hT₁c
  have hB₂ : (B₂.card : ℝ) < (U.card : ℝ) * η := card_bad_lt G hη huni₂ hd₂ g hV₂ hT₂ hT₂c
  set rem := P \ (avoid ∪ B₁ ∪ B₂)
  have a : 0 < rem.card := by
    have k : P.card ≤ rem.card + (avoid ∪ B₁ ∪ B₂).card := by
      calc P.card ≤ (rem ∪ (avoid ∪ B₁ ∪ B₂)).card := card_le_card (fun x j => by
            by_cases h : x ∈ avoid ∪ B₁ ∪ B₂
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨j, h⟩))
        _ ≤ rem.card + (avoid ∪ B₁ ∪ B₂).card := card_union_le _ _
    have h2 : (avoid ∪ B₁ ∪ B₂).card ≤ avoid.card + B₁.card + B₂.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have e : P.card ≤ rem.card + avoid.card + B₁.card + B₂.card := by omega
    have h3 : ((P.card : ℝ)) ≤ (rem.card : ℝ) + (avoid.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) := by
      exact_mod_cast e
    have i : (0 : ℝ) < (rem.card : ℝ) := by linarith
    exact_mod_cast i
  obtain ⟨u, b⟩ := Finset.card_pos.mp a
  rw [mem_sdiff, mem_union, mem_union] at b
  have c : u ∈ U := f b.1
  have hnotB₁ : u ∉ B₁ := fun h => b.2 (Or.inl (Or.inr h))
  have hnotB₂ : u ∉ B₂ := fun h => b.2 (Or.inr h)
  refine ⟨u, b.1, fun h => b.2 (Or.inl (Or.inl h)), ?_, ?_⟩
  · by_contra! hle
    exact hnotB₁ (mem_filter.mpr ⟨c, hle⟩)
  · by_contra! hle
    exact hnotB₂ (mem_filter.mpr ⟨c, hle⟩)

private lemma no_empty_pair_of_uniform {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (m : η < d) {U V A' o : Finset (Fin N)}
    (c : G.IsUniform η U V) (t : d <= (G.edgeDensity U V : ℝ))
    (e : A' ⊆ U) (f : o ⊆ V) {p q : ℕ}
    (k : (U.card : ℝ) * η <= (p : ℝ)) (l : (V.card : ℝ) * η <= (q : ℝ)) :
    ∀ X ⊆ A', ∀ Y ⊆ o, p ≤ X.card → q ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  intro X r Y s h j
  have g : (U.card : ℝ) * η ≤ (X.card : ℝ) := k.trans (Nat.cast_le.mpr h)
  have i : (V.card : ℝ) * η ≤ (Y.card : ℝ) := l.trans (Nat.cast_le.mpr j)
  have b := c (r.trans e) (s.trans f) g i
  have a : (0 : ℝ) < (G.edgeDensity X Y : ℝ) := by
    rw [abs_sub_lt_iff] at b
    linarith
  have n : (G.interedges X Y).Nonempty := by
    rw [SimpleGraph.edgeDensity_def] at a
    push_cast at a
    by_contra! hem
    simp [hem] at a
  obtain ⟨⟨x, y⟩, hxy⟩ := n
  rw [SimpleGraph.mk_mem_interedges_iff] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

private lemma split_cluster {N : ℕ} (S : Finset (Fin N)) (q : ℕ) (r : 2 * q <= S.card) :
    ∃ Res Cap Body : Finset (Fin N),
      Res ⊆ S ∧ Cap ⊆ S ∧ Body ⊆ S ∧
      Disjoint Res Cap ∧ Disjoint Res Body ∧ Disjoint Cap Body ∧
      Res.card = q ∧ Cap.card = q ∧ Body.card = S.card - 2 * q := by
  classical
  set L := S.toList
  have h : L.Nodup := S.nodup_toList
  have c : L.length = S.card := S.length_toList
  set L1 := L.take q
  set j := (L.drop q).take q
  set k := L.drop (2 * q)
  have b : L1 ++ j ++ k = L := by
    have p : j ++ k = L.drop q := by
      simp only [j, k]
      rw [show 2 * q = q + q by omega, ← List.drop_drop]
      exact List.take_append_drop q (L.drop q)
    rw [List.append_assoc, p]
    exact List.take_append_drop q L
  have a : (L1 ++ j ++ k).Nodup := b.symm ▸ h
  have d : (L1 ++ j).Nodup := (List.nodup_append.mp a).1
  have l : L1.Nodup := (List.nodup_append.mp d).1
  have m : j.Nodup := (List.nodup_append.mp d).2.1
  have n : k.Nodup := (List.nodup_append.mp a).2.1
  refine ⟨L1.toFinset, j.toFinset, k.toFinset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i
    rw [List.mem_toFinset] at i
    exact S.mem_toList.mp (by show x ∈ L; rw [← b]; exact List.mem_append_left _ (List.mem_append_left _ i))
  · intro x i
    rw [List.mem_toFinset] at i
    exact S.mem_toList.mp (by show x ∈ L; rw [← b]; exact List.mem_append_left _ (List.mem_append_right _ i))
  · intro x i
    rw [List.mem_toFinset] at i
    exact S.mem_toList.mp (by show x ∈ L; rw [← b]; exact List.mem_append_right _ i)
  · rw [Finset.disjoint_left]
    intro x e f
    rw [List.mem_toFinset] at e f
    exact (List.nodup_append.mp d).2.2 x e x f rfl
  · rw [Finset.disjoint_left]
    intro x e g
    rw [List.mem_toFinset] at e g
    exact (List.nodup_append.mp a).2.2 x (List.mem_append_left _ e) x g rfl
  · rw [Finset.disjoint_left]
    intro x f g
    rw [List.mem_toFinset] at f g
    exact (List.nodup_append.mp a).2.2 x (List.mem_append_right _ f) x g rfl
  · rw [List.toFinset_card_of_nodup l, List.length_take, c]
    omega
  · rw [List.toFinset_card_of_nodup m, List.length_take, List.length_drop, c]
    omega
  · rw [List.toFinset_card_of_nodup n, List.length_drop, c]

private noncomputable def bipartAdj {N : ℕ} (G : SimpleGraph (Fin N))
    (A' o : Finset (Fin N)) (x y : Fin N) : Prop :=
  ((x ∈ A' ∧ y ∈ o) ∨ (x ∈ o ∧ y ∈ A')) ∧ G.Adj x y

private lemma bipartAdj_symm {N : ℕ} {G : SimpleGraph (Fin N)} {A' b : Finset (Fin N)}
    {x y : Fin N} (h : bipartAdj G A' b x y) : bipartAdj G A' b y x :=
  ⟨by rcases h.1 with ⟨e, f⟩ | ⟨e, f⟩ <;> [exact Or.inr ⟨f, e⟩; exact Or.inl ⟨f, e⟩],
    h.2.symm⟩

open Classical in
private noncomputable def dfsStep {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' b : Finset (Fin N)) (c d : ℕ)
    (P : List (Fin N)) (D W : Finset (Fin N)) :
    List (Fin N) × Finset (Fin N) × Finset (Fin N) :=
  if _ : c ≤ (D ∩ A').card ∨ d ≤ (D ∩ b).card then (P, D, W)
  else match P with
  | [] => ([], D, W)
  | v :: a =>
    if hex : ∃ w ∈ W, bipartAdj G A' b v w then
      dfsStep G A' b c d (hex.choose :: v :: a) D (W.erase hex.choose)
    else
      dfsStep G A' b c d a (insert v D) W
termination_by 2 * W.card + P.length
decreasing_by
  · have g : (W.erase hex.choose).card < W.card := Finset.card_erase_lt_of_mem hex.choose_spec.1
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega

open Classical in
private lemma dfsStep_spec {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' B' : Finset (Fin N)) (z : Disjoint A' B') (cA cB : ℕ)
    (a₀ : Fin N) (ha₀ : a₀ ∈ A') (hdeg₀ : cB <= (G.neighborFinset a₀ ∩ B').card) :
    ∀ n : ℕ, ∀ (P : List (Fin N)) (D W : Finset (Fin N)),
      2 * W.card + P.length = n →
      P ≠ [] →
      P.getLast? = some a₀ →
      P.Nodup →
      P.IsChain (bipartAdj G A' B') →
      P.toFinset ⊆ A' ∪ B' →
      D ⊆ A' ∪ B' →
      W ⊆ A' ∪ B' →
      A' ∪ B' ⊆ P.toFinset ∪ D ∪ W →
      Disjoint D W →
      Disjoint D P.toFinset →
      Disjoint W P.toFinset →
      (∀ d ∈ D, ∀ w ∈ W, ¬ bipartAdj G A' B' d w) →
      (D ∩ A').card ≤ cA →
      (D ∩ B').card ≤ cB →
      let res := dfsStep G A' B' cA cB P D W
      res.1 ≠ [] ∧
      res.1.getLast? = some a₀ ∧
      res.1.Nodup ∧
      res.1.IsChain (bipartAdj G A' B') ∧
      res.1.toFinset ⊆ A' ∪ B' ∧
      res.2.1 ⊆ A' ∪ B' ∧
      res.2.2 ⊆ A' ∪ B' ∧
      A' ∪ B' ⊆ res.1.toFinset ∪ res.2.1 ∪ res.2.2 ∧
      (∀ d ∈ res.2.1, ∀ w ∈ res.2.2, ¬ bipartAdj G A' B' d w) ∧
      (res.2.1 ∩ A').card ≤ cA ∧
      (res.2.1 ∩ B').card ≤ cB ∧
      (cA ≤ (res.2.1 ∩ A').card ∨ cB ≤ (res.2.1 ∩ B').card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n V =>
    intro P D W U s a c e g l i m
      hDW hDP hWP hnoEdge hDA hDB
    unfold dfsStep
    by_cases hstop : cA ≤ (D ∩ A').card ∨ cB ≤ (D ∩ B').card
    · simp only [dif_pos hstop]
      exact ⟨s, a, c, e, g, l, i, m, hnoEdge, hDA, hDB, hstop⟩
    · simp only [dif_neg hstop]
      rcases P with _ | ⟨v, rest⟩
      · exact (s rfl).elim
      · by_cases hex : ∃ w ∈ W, bipartAdj G A' B' v w
        · simp only [dif_pos hex]
          set w := hex.choose
          have q : w ∈ W := hex.choose_spec.1
          have T : bipartAdj G A' B' v w := hex.choose_spec.2
          have F : w ∈ A' ∪ B' := i q
          have Q : w ∉ (v :: rest).toFinset := Finset.disjoint_left.mp hWP q
          have O : w ∉ D := Finset.disjoint_right.mp hDW q
          have A : 2 * (W.erase w).card + (w :: v :: rest).length < n := by
            have X := Finset.card_erase_lt_of_mem q
            simp only [List.length_cons] at U ⊢
            omega
          refine V _ A (w :: v :: rest) D (W.erase w) rfl (by simp) ?_ ?_ ?_ ?_ l ?_ ?_ ?_ ?_ ?_ ?_ hDA hDB
          · simpa using a
          · exact List.nodup_cons.mpr ⟨by simpa [List.mem_toFinset] using Q, c⟩
          · exact List.IsChain.cons_cons (bipartAdj_symm T) e
          · intro x j
            rw [List.toFinset_cons, Finset.mem_insert] at j
            rcases j with rfl | j
            · exact F
            · exact g j
          · exact (Finset.erase_subset w W).trans i
          · intro x j
            rcases mem_union.mp (m j) with hPD | hW
            · rcases mem_union.mp hPD with hP | hD
              · rw [List.toFinset_cons, mem_union, mem_union, Finset.mem_insert]
                exact Or.inl (Or.inl (Or.inr hP))
              · exact mem_union_left _ (mem_union_right _ hD)
            · by_cases hxw : x = w
              · subst hxw
                rw [List.toFinset_cons, mem_union, mem_union, Finset.mem_insert]
                exact Or.inl (Or.inl (Or.inl rfl))
              · exact mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hW⟩)
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset w W) hDW
          · rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨O, hDP⟩
          · rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨Finset.notMem_erase w W, Finset.disjoint_of_subset_left (Finset.erase_subset w W) hWP⟩
          · intro d k x j
            exact hnoEdge d k x (Finset.mem_of_mem_erase j)
        · simp only [dif_neg hex]
          have C : v ∈ (v :: rest).toFinset := by simp
          have E : v ∈ A' ∪ B' := g C
          have u : v ∉ D := Finset.disjoint_right.mp hDP C
          have M : v ∉ W := Finset.disjoint_right.mp hWP C
          have L : v ∉ rest.toFinset := by
            intro h
            have : v ∈ rest := List.mem_toFinset.mp h
            exact (List.nodup_cons.mp c).1 this
          have f : rest ≠ [] := by
            intro K
            subst K
            simp only [List.getLast?_singleton, Option.some.injEq] at a
            subst a
            have B : G.neighborFinset v ∩ B' ⊆ D ∩ B' := by
              intro b o
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at o
              have J : b ∈ A' ∪ B' := mem_union_right _ o.2
              rcases mem_union.mp (m J) with hPD | hW
              · rcases mem_union.mp hPD with hP | hD
                · rw [List.mem_toFinset, List.mem_singleton] at hP
                  subst hP
                  exact (Finset.disjoint_left.mp z ha₀ o.2).elim
                · exact Finset.mem_inter.mpr ⟨hD, o.2⟩
              · exact (hex ⟨b, hW, Or.inl ⟨ha₀, o.2⟩, o.1⟩).elim
            have S : cB ≤ (D ∩ B').card := hdeg₀.trans (card_le_card B)
            exact hstop (Or.inr S)
          have A : 2 * W.card + rest.length < n := by
            simp only [List.length_cons] at U
            omega
          have H : ((insert v D) ∩ A').card ≤ cA := by
            by_cases hvA : v ∈ A'
            · have : insert v D ∩ A' = insert v (D ∩ A') := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨y, h2⟩ => y.elim Or.inl (fun k => Or.inr ⟨k, h2⟩),
                       fun h => h.elim (fun p => ⟨Or.inl p, p ▸ hvA⟩) (fun ⟨k, R⟩ => ⟨Or.inr k, R⟩)⟩
              rw [this, Finset.card_insert_of_notMem (fun h => u (Finset.mem_inter.mp h).1)]
              have : (D ∩ A').card < cA := not_le.mp (fun h => hstop (Or.inl h))
              omega
            · have : insert v D ∩ A' = D ∩ A' := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨y, h2⟩ => ⟨y.elim (fun p => (hvA (p ▸ h2)).elim) id, h2⟩,
                       fun ⟨k, R⟩ => ⟨Or.inr k, R⟩⟩
              rw [this]
              exact (not_le.mp (fun h => hstop (Or.inl h))).le
          have I : ((insert v D) ∩ B').card ≤ cB := by
            by_cases hvB : v ∈ B'
            · have : insert v D ∩ B' = insert v (D ∩ B') := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨y, h2⟩ => y.elim Or.inl (fun k => Or.inr ⟨k, h2⟩),
                       fun h => h.elim (fun p => ⟨Or.inl p, p ▸ hvB⟩) (fun ⟨k, o⟩ => ⟨Or.inr k, o⟩)⟩
              rw [this, Finset.card_insert_of_notMem (fun h => u (Finset.mem_inter.mp h).1)]
              have : (D ∩ B').card < cB := not_le.mp (fun h => hstop (Or.inr h))
              omega
            · have : insert v D ∩ B' = D ∩ B' := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨y, h2⟩ => ⟨y.elim (fun p => (hvB (p ▸ h2)).elim) id, h2⟩,
                       fun ⟨k, o⟩ => ⟨Or.inr k, o⟩⟩
              rw [this]
              exact (not_le.mp (fun h => hstop (Or.inr h))).le
          refine V _ A rest (insert v D) W rfl f ?_ (List.nodup_cons.mp c).2
            e.tail ?_ ?_ i ?_ ?_ ?_ ?_ ?_ H I
          · rcases rest with _ | ⟨r, Y⟩
            · exact (f rfl).elim
            · simpa using a
          · exact fun x j => g (by simp [List.mem_toFinset] at j ⊢; right; exact j)
          · rw [Finset.insert_subset_iff]
            exact ⟨E, l⟩
          · intro x j
            rcases mem_union.mp (m j) with hPD | hW
            · rcases mem_union.mp hPD with hP | hD
              · simp only [List.toFinset_cons, Finset.mem_insert] at hP
                rcases hP with rfl | hxR
                · exact mem_union_left _ (mem_union_right _ (Finset.mem_insert_self _ _))
                · exact mem_union_left _ (mem_union_left _ hxR)
              · exact mem_union_left _ (mem_union_right _ (Finset.mem_insert_of_mem hD))
            · exact mem_union_right _ hW
          · exact Finset.disjoint_insert_left.mpr ⟨M, hDW⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨L, Finset.disjoint_of_subset_right
              (by intro x j; simp [List.mem_toFinset] at j ⊢; right; exact j) hDP⟩
          · exact Finset.disjoint_of_subset_right
              (by intro x j; simp [List.mem_toFinset] at j ⊢; right; exact j) hWP
          · intro d k w hw t
            rcases Finset.mem_insert.mp k with rfl | k
            · exact hex ⟨w, hw, t⟩
            · exact hnoEdge d k w hw t

private lemma alternating_chain_props {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∀ (Q : List (Fin N)) (A' B' : Finset (Fin N)),
      Disjoint A' B' → Q ≠ [] →
      (∀ h : Q ≠ [], Q.head h ∈ A') →
      Q.IsChain (bipartAdj G A' B') → Q.Nodup →
      (Q.toFinset ∩ A').card ≤ (Q.length + 1) / 2 ∧
      (Q.toFinset ∩ B').card ≤ Q.length / 2 ∧
      (∀ i (hi : i < Q.length), (Even i → Q[i] ∈ A') ∧ (Odd i → Q[i] ∈ B')) := by
  intro Q
  induction Q with
  | nil => intro _ _ _ A; exact (A rfl).elim
  | cons a t E =>
    intro A' B' j _ n d e
    have g : a ∈ A' := n (by simp)
    have l : a ∉ B' := Finset.disjoint_left.mp j g
    rcases t with _ | ⟨b, r⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [g]
      · simp [l]
      · intro i hi
        have z : i = 0 := by simpa using hi
        subst z
        exact ⟨fun _ => g, fun c => by simp at c⟩
    · have u : bipartAdj G A' B' a b := List.IsChain.rel_head d
      have v : b ∈ B' := by
        rcases u.1 with ⟨_, D⟩ | ⟨ha, _⟩
        · exact D
        · exact (l ha).elim
      have f : (b :: r).IsChain (bipartAdj G B' A') := by
        refine d.tail.imp fun {x y} q => ?_
        rcases q.1 with ⟨B, C⟩ | ⟨B, C⟩
        · exact ⟨Or.inr ⟨B, C⟩, q.2⟩
        · exact ⟨Or.inl ⟨B, C⟩, q.2⟩
      have hrec := E B' A' j.symm (by simp) (fun _ => v) f (List.nodup_cons.mp e).2
      have s : a ∉ (b :: r).toFinset := by
        simpa [List.mem_toFinset] using (List.nodup_cons.mp e).1
      have o : (a :: b :: r).toFinset ∩ A' = insert a ((b :: r).toFinset ∩ A') := by
        ext x; simp [g]
      have p : (a :: b :: r).toFinset ∩ B' = (b :: r).toFinset ∩ B' := by
        ext x; simp [l]
      refine ⟨?_, ?_, ?_⟩
      · rw [o, Finset.card_insert_of_notMem (fun h => s (Finset.mem_inter.mp h).1)]
        have := hrec.2.1
        simp only [List.length_cons] at this ⊢
        omega
      · rw [p]
        have := hrec.1
        simp only [List.length_cons] at this ⊢
        omega
      · intro i hi
        rcases i with _ | i
        · exact ⟨fun _ => g, fun c => by simp at c⟩
        · have w : i < (b :: r).length := by simpa using hi
          have k := hrec.2.2 i w
          refine ⟨fun m => ?_, fun c => ?_⟩
          · rcases Nat.even_or_odd i with h | h
            · exact absurd h (Nat.even_add_one.mp m)
            · exact k.2 h
          · rcases Nat.even_or_odd i with h | h
            · exact k.1 h
            · exact absurd h (Nat.odd_add_one.mp c)

private lemma dfs_long_path {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' B' : Finset (Fin N)) (o : Disjoint A' B') {cA cB : ℕ}
    (ε : 0 < cA) (ζ : 0 < cB)
    (c : ∀ X ⊆ A', ∀ Y ⊆ B', cA <= X.card → cB <= Y.card → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (a₀ : Fin N) (ha₀ : a₀ ∈ A') (hdeg₀ : cB <= (G.neighborFinset a₀ ∩ B').card) :
    ∃ Q : List (Fin N),
      Q ≠ [] ∧ Q.head? = some a₀ ∧ Q.Nodup ∧ Q.IsChain (bipartAdj G A' B') ∧
      Q.toFinset ⊆ A' ∪ B' ∧
      2 * (min A'.card B'.card - 2 * max cA cB) + 1 ≤ Q.length ∧
      (∀ i (hi : i < Q.length), (Even i → Q[i] ∈ A') ∧ (Odd i → Q[i] ∈ B')) := by
  have ha₀_sub : a₀ ∈ A' ∪ B' := mem_union_left _ ha₀
  set W₀ := (A' ∪ B').erase a₀
  have w := dfsStep_spec G A' B' o cA cB a₀ ha₀ hdeg₀
    (2 * W₀.card + [a₀].length) [a₀] ∅ W₀ rfl (by simp) (by simp) (by simp) (by simp)
    (by simp [ha₀_sub]) (by simp) (Finset.erase_subset _ _)
    (fun x s => by
      by_cases h : x = a₀
      · subst h; simp
      · exact mem_union_right _ (Finset.mem_erase.mpr ⟨h, s⟩))
    (by simp) (by simp) (by simp [W₀]) (by simp) (by simp) (by simp)
  set res := dfsStep G A' B' cA cB [a₀] ∅ W₀
  set P := res.1
  set D := res.2.1
  set W := res.2.2
  obtain ⟨C, r, l, k, u, S, U, t, g, O, R, z⟩ := w
  set Q := P.reverse
  have m : Q ≠ [] := by simpa [Q] using C
  have j : Q.head? = some a₀ := by
    rw [List.head?_reverse]
    exact r
  have f : Q.Nodup := List.nodup_reverse.mpr l
  have e : Q.IsChain (bipartAdj G A' B') := by
    rw [List.isChain_reverse]
    exact k.imp (fun {_ _} h => bipartAdj_symm h)
  have v : Q.toFinset ⊆ A' ∪ B' := by
    intro x s
    exact u (by simpa [Q] using s)
  have d := alternating_chain_props G Q A' B' o m (fun h => by
    have := List.head?_eq_some_head h
    rw [j] at this
    exact (Option.some.inj this).symm ▸ ha₀) e f
  have T : 0 < Q.length := List.length_pos_of_ne_nil m
  have H : 2 * (min A'.card B'.card - 2 * max cA cB) + 1 ≤ Q.length := by
    rcases z with hDA_ge | hDB_ge
    · have δ : (W ∩ B').card < cB := by
        by_contra! hWB_ge
        obtain ⟨x, s, y, K, n⟩ := c (D ∩ A') Finset.inter_subset_right
          (W ∩ B') Finset.inter_subset_right hDA_ge hWB_ge
        exact g x (Finset.mem_inter.mp s).1 y (Finset.mem_inter.mp K).1
          ⟨Or.inl ⟨(Finset.mem_inter.mp s).2, (Finset.mem_inter.mp K).2⟩, n⟩
      have q : B' ⊆ (Q.toFinset ∩ B') ∪ (D ∩ B') ∪ (W ∩ B') := by
        intro b M
        have F : b ∈ A' ∪ B' := mem_union_right _ M
        rcases mem_union.mp (t F) with hPD | hW
        · rcases mem_union.mp hPD with hP | hD
          · exact mem_union_left _ (mem_union_left _
              (Finset.mem_inter.mpr ⟨by simpa [Q] using hP, M⟩))
          · exact mem_union_left _ (mem_union_right _ (Finset.mem_inter.mpr ⟨hD, M⟩))
        · exact mem_union_right _ (Finset.mem_inter.mpr ⟨hW, M⟩)
      have B : B'.card ≤ (Q.toFinset ∩ B').card + (D ∩ B').card + (W ∩ B').card :=
        (card_le_card q).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have β := d.2.1
      have Z : (D ∩ B').card ≤ cB := R
      have J := min_le_right A'.card B'.card
      have I := le_max_right cA cB
      omega
    · have γ : (W ∩ A').card < cA := by
        by_contra! hWA_ge
        obtain ⟨x, s, y, K, n⟩ := c (W ∩ A') Finset.inter_subset_right
          (D ∩ B') Finset.inter_subset_right hWA_ge hDB_ge
        exact g y (Finset.mem_inter.mp K).1 x (Finset.mem_inter.mp s).1
          ⟨Or.inr ⟨(Finset.mem_inter.mp K).2, (Finset.mem_inter.mp s).2⟩, n.symm⟩
      have p : A' ⊆ (Q.toFinset ∩ A') ∪ (D ∩ A') ∪ (W ∩ A') := by
        intro a L
        have E : a ∈ A' ∪ B' := mem_union_left _ L
        rcases mem_union.mp (t E) with hPD | hW
        · rcases mem_union.mp hPD with hP | hD
          · exact mem_union_left _ (mem_union_left _
              (Finset.mem_inter.mpr ⟨by simpa [Q] using hP, L⟩))
          · exact mem_union_left _ (mem_union_right _ (Finset.mem_inter.mpr ⟨hD, L⟩))
        · exact mem_union_right _ (Finset.mem_inter.mpr ⟨hW, L⟩)
      have A : A'.card ≤ (Q.toFinset ∩ A').card + (D ∩ A').card + (W ∩ A').card :=
        (card_le_card p).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have α := d.1
      have V : (D ∩ A').card ≤ cA := O
      have J := min_le_left A'.card B'.card
      have I := le_max_left cA cB
      omega
  exact ⟨Q, m, j, f, e, v, H, d.2.2⟩

private lemma extract_matching_pairs {t : ℕ} {R : SimpleGraph (Fin t)} (M : R.Subgraph)
    (P : M.IsMatching) :
    ∀ (k : ℕ) (S : Finset (Fin t)),
      (∀ x ∈ S, x ∈ M.verts) →
      (∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S) →
      2 * k ≤ S.card →
      ∃ edges : List (Fin t × Fin t),
        edges.length = k ∧
        (∀ p ∈ edges, M.Adj p.1 p.2) ∧
        (∀ p ∈ edges, p.1 ∈ S ∧ p.2 ∈ S) ∧
        (edges.flatMap (fun p => [p.1, p.2])).Nodup := by
  intro k
  induction k with
  | zero =>
    intro S _ _ _
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | succ k Q =>
    intro S d b G
    have A : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, m⟩ := A
    obtain ⟨v, c, n⟩ := P (d u m)
    have E : v ∈ S := b u m v c
    have D : u ≠ v := R.ne_of_adj (M.adj_sub c)
    set S' := (S.erase u).erase v
    have g : ∀ x ∈ S', x ∈ M.verts := fun x F =>
      d x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase F))
    have f : ∀ x ∈ S', ∀ y, M.Adj x y → y ∈ S' := by
      intro x F y z
      have I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase F)
      have K : x ≠ v := Finset.ne_of_mem_erase F
      have J : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase F)
      have L := b x I y z
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, L⟩⟩
      · intro O; subst O
        exact J (P.eq_of_adj_right z c)
      · intro N; subst N
        exact K (n x z.symm)
    have i : 2 * k ≤ S'.card := by
      have T : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem m
      have w : v ∈ S.erase u := Finset.mem_erase.mpr ⟨D.symm, E⟩
      have h2 : S'.card = (S.erase u).card - 1 := Finset.card_erase_of_mem w
      omega
    obtain ⟨edges, C, B, a, l⟩ := Q S' g f i
    have r : u ∉ edges.flatMap (fun p => [p.1, p.2]) := by
      rw [List.mem_flatMap]
      rintro ⟨q, H, j⟩
      have e := a q H
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at j
      rcases j with rfl | rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase e.1) rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase e.2) rfl
    have s : v ∉ edges.flatMap (fun p => [p.1, p.2]) := by
      rw [List.mem_flatMap]
      rintro ⟨q, H, j⟩
      have e := a q H
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at j
      rcases j with rfl | rfl
      · exact Finset.ne_of_mem_erase e.1 rfl
      · exact Finset.ne_of_mem_erase e.2 rfl
    refine ⟨(u, v) :: edges, by simp [C], ?_, ?_, ?_⟩
    · intro p o
      rcases List.mem_cons.mp o with rfl | o
      · exact c
      · exact B p o
    · intro p o
      rcases List.mem_cons.mp o with rfl | o
      · exact ⟨m, E⟩
      · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (a p o).1),
               Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (a p o).2)⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, s, l⟩
      simp only [List.mem_cons]
      rintro (rfl | h)
      · exact D rfl
      · exact r h

private lemma walk_boundary_edge {t : ℕ} {R : SimpleGraph (Fin t)}
    {V : Finset (Fin t)} {a b : Fin t} (e : a ∈ V) (f : b ∉ V)
    (d : R.Reachable a b) :
    ∃ x y : Fin t, R.Adj x y ∧ x ∈ V ∧ y ∉ V := by
  obtain ⟨w⟩ := d
  induction w with
  | nil => exact (f e).elim
  | @cons u v c huv _ ih =>
    by_cases hv : v ∈ V
    · exact ih hv f
    · exact ⟨u, v, huv, e, hv⟩

private def spliceAt {α : Type*} [DecidableEq α] (x : α)
    (ins W : List (α × α × Bool)) : List (α × α × Bool) :=
  match W with
  | [] => ins
  | e :: a => if e.1 = x then ins ++ e :: a else e :: spliceAt x ins a

private lemma isChain_append {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain r) (h₂ : l₂.IsChain r)
    (c : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, r a b) :
    (l₁ ++ l₂).IsChain r := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x g f =>
    rcases g with _ | ⟨y, i⟩
    · simp only [List.nil_append, List.singleton_append]
      rcases l₂ with _ | ⟨b, h⟩
      · exact h₁
      · exact List.IsChain.cons_cons (c x (by simp) b (by simp)) h₂
    · simp only [List.cons_append]
      exact List.IsChain.cons_cons (List.IsChain.rel_head h₁)
        (f h₁.tail (fun a d b e => c a (by simpa using d) b e))

private lemma spliceAt_props {α : Type*} [DecidableEq α] (x : α)
    (ins W : List (α × α × Bool))
    (n : W ≠ []) (C : ∃ e ∈ W, e.1 = x)
    (d : W.IsChain (fun a b => a.2.1 = b.1))
    (hins_ne : ins ≠ [])
    (j : (ins.head hins_ne).1 = x)
    (k : (ins.getLast hins_ne).2.1 = x)
    (h : ins.IsChain (fun a b => a.2.1 = b.1)) :
    let s := spliceAt x ins W
    s ≠ [] ∧
    (∀ h' : s ≠ [], (s.head h').1 = (W.head n).1) ∧
    (∀ h' : s ≠ [], s.getLast h' = W.getLast n) ∧
    s.length = W.length + ins.length ∧
    s.IsChain (fun a b => a.2.1 = b.1) ∧
    (∀ e, e ∈ s ↔ e ∈ ins ∨ e ∈ W) ∧
    List.Perm (s.filter (·.2.2)) (ins.filter (·.2.2) ++ W.filter (·.2.2)) := by
  induction W with
  | nil => exact (n rfl).elim
  | cons e l G =>
    unfold spliceAt
    by_cases he : e.1 = x
    · rw [if_pos he]
      have v : ins ++ e :: l ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
      refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h'
        rw [List.head_append_of_ne_nil hins_ne]
        simpa [he] using j
      · intro h'
        exact List.getLast_append_of_ne_nil _ (by simp)
      · simp; omega
      · refine isChain_append h d ?_
        intro a E b F
        have A : a = ins.getLast hins_ne := (by
          rw [List.getLast?_eq_some_getLast hins_ne] at E
          simpa using E : ins.getLast hins_ne = a).symm
        have B : b = e := (by simpa using F : e = b).symm
        subst A; subst B
        simpa [he] using k
      · intro z; simp
      · rw [List.filter_append]
    · rw [if_neg he]
      have f : ∃ y ∈ l, y.1 = x := by
        rcases C with ⟨y, o, w⟩
        rcases List.mem_cons.mp o with rfl | o
        · exact (he w).elim
        · exact ⟨y, o, w⟩
      have c : l ≠ [] := by
        rintro rfl; obtain ⟨y, o, _⟩ := f; exact (List.not_mem_nil o).elim
      obtain ⟨g, p, q, t, m, u, i⟩ :=
        G c f d.tail
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; simp
      · intro h'
        rw [List.getLast_cons g, q g, List.getLast_cons c]
      · simp [t]; omega
      · refine List.IsChain.cons_of_ne_nil g m ?_
        rw [p g]
        rcases l with _ | ⟨r, H⟩
        · exact (c rfl).elim
        · simp only [List.head_cons]
          exact List.isChain_iff_getElem.mp d 0 (by simp)
      · intro z
        simp only [List.mem_cons, u]
        tauto
      · by_cases hp : e.2.2 = true
        · simp only [List.filter_cons, hp, ↓reduceIte]
          exact (i.cons e).trans (List.perm_middle.symm)
        · have D : e.2.2 = false := Bool.eq_false_iff.mpr hp
          simp only [List.filter_cons, D, Bool.false_eq_true, ↓reduceIte]
          exact i

private lemma nodup_flatMap_pair_unique {α : Type*} :
    ∀ (L : List (α × α)) (p q : α × α),
      (L.flatMap (fun r => [r.1, r.2])).Nodup →
      p ∈ L → q ∈ L → (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) → q = p := by
  intro L
  induction L with
  | nil => intro p q _ f; exact (List.not_mem_nil f).elim
  | cons a t i =>
    intro p q b f g heq
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at b
    rcases List.mem_cons.mp f with hpa | d
    · rcases List.mem_cons.mp g with hqa | c
      · exact hqa.trans hpa.symm
      · exfalso
        have e : q.1 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨q, c, by simp⟩
        have h2 : q.2 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨q, c, by simp⟩
        rw [hpa] at heq
        rcases heq with h | h | h | h
        · exact b.1 (List.mem_cons.mpr (Or.inr (h ▸ e)))
        · exact b.2.1 (h ▸ e)
        · exact b.1 (List.mem_cons.mpr (Or.inr (h ▸ h2)))
        · exact b.2.1 (h ▸ h2)
    · rcases List.mem_cons.mp g with hqa | c
      · exfalso
        have e : p.1 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨p, d, by simp⟩
        have h2 : p.2 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨p, d, by simp⟩
        rw [hqa] at heq
        rcases heq with h | h | h | h
        · exact b.1 (List.mem_cons.mpr (Or.inr (h.symm ▸ e)))
        · exact b.1 (List.mem_cons.mpr (Or.inr (h.symm ▸ h2)))
        · exact b.2.1 (h.symm ▸ e)
        · exact b.2.1 (h.symm ▸ h2)
      · exact i p q b.2.2 d c heq

private lemma filter_length_insert_two {α : Type*} [DecidableEq α]
    (L : List (α × α)) (x : L.Nodup) (V : Finset α) (y c : α)
    (p : α × α) (n : p ∈ L) (e : (p.1 = y ∧ p.2 = c) ∨ (p.1 = c ∧ p.2 = y))
    (b : ∀ q ∈ L, (q.1 = y ∨ q.1 = c) → q = p)
    (w : y ∉ V) (o : c ∉ V) :
    (L.filter (fun q => decide (q.1 ∈ insert y (insert c V)))).length =
      (L.filter (fun q => decide (q.1 ∈ V))).length + 1 := by
  induction L with
  | nil => exact (List.not_mem_nil n).elim
  | cons a t A =>
    have m : a ∉ t := (List.nodup_cons.mp x).1
    have z : t.Nodup := (List.nodup_cons.mp x).2
    rcases List.mem_cons.mp n with hpa | hp
    · have i : decide (p.1 ∈ V) = false := by
        rw [decide_eq_false_iff_not]
        rcases e with ⟨k, _⟩ | ⟨k, _⟩
        · exact k ▸ w
        · exact k ▸ o
      have g : decide (p.1 ∈ insert y (insert c V)) = true := by
        rw [decide_eq_true_eq]
        rcases e with ⟨k, _⟩ | ⟨k, _⟩
        · exact k ▸ Finset.mem_insert_self _ _
        · exact k ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcongr : t.filter (fun q => decide (q.1 ∈ insert y (insert c V))) =
          t.filter (fun q => decide (q.1 ∈ V)) := by
        refine List.filter_congr fun q j => ?_
        have u : q ≠ p := fun h => m (hpa ▸ h ▸ j)
        have v : ¬ (q.1 = y ∨ q.1 = c) := fun h => u (b q (List.mem_cons_of_mem _ j) h)
        have d : q.1 ∈ insert y (insert c V) ↔ q.1 ∈ V := by simp only [Finset.mem_insert]; tauto
        simp only [d]
      rw [← hpa]
      simp only [List.filter_cons, i, g, Bool.false_eq_true, ↓reduceIte, hcongr, List.length_cons]
    · have f : a ≠ p := fun h => m (h ▸ hp)
      have s : ¬ (a.1 = y ∨ a.1 = c) := fun h => f (b a List.mem_cons_self h)
      have d : a.1 ∈ insert y (insert c V) ↔ a.1 ∈ V := by simp only [Finset.mem_insert]; tauto
      have l : decide (a.1 ∈ insert y (insert c V)) = decide (a.1 ∈ V) := by simp only [d]
      have r := A z hp (fun q j h => b q (List.mem_cons_of_mem _ j) h)
      simp only [List.filter_cons, l]
      cases h : decide (a.1 ∈ V)
      · simp only [Bool.false_eq_true, ↓reduceIte, r]
      · simp only [↓reduceIte, List.length_cons, r]

private lemma build_closed_walk {t : ℕ} {R : SimpleGraph (Fin t)}
    (g : List (Fin t × Fin t)) (α : g ≠ [])
    (k : ∀ p ∈ g, R.Adj p.1 p.2)
    (c : (g.flatMap (fun p => [p.1, p.2])).Nodup)
    (K : ∀ p ∈ g, ∀ q ∈ g, R.Reachable p.1 q.1) :
    ∃ W : List (Fin t × Fin t × Bool),
      W ≠ [] ∧
      (∀ e ∈ W, R.Adj e.1 e.2.1) ∧
      W.IsChain (fun a b => a.2.1 = b.1) ∧
      (∀ h : W ≠ [], (W.getLast h).2.1 = (W.head h).1) ∧
      (∀ h : W ≠ [], (W.getLast h).2.2 = false) ∧
      Even W.length ∧ 2 ≤ W.length ∧ W.length ≤ 2 * t ∧
      g.length ≤ W.length / 2 ∧
      (g.length = 1 → W.length = 2) ∧
      W.countP (·.2.2) = g.length ∧
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup := by
  classical
  rcases g with _ | ⟨⟨u₁, v₁⟩, rest_ch⟩
  · exact (α rfl).elim
  have i : (u₁, v₁) ∈ (u₁, v₁) :: rest_ch := List.mem_cons_self
  have w : R.Adj u₁ v₁ := k _ i
  have ψ : u₁ ≠ v₁ := R.ne_of_adj w
  set W₀ : List (Fin t × Fin t × Bool) := [(u₁, v₁, true), (v₁, u₁, false)]
  set V₀ : Finset (Fin t) := {u₁, v₁}
  have hV₀_card : V₀.card = 2 := Finset.card_pair ψ
  have Ð : 2 ≤ t := by
    have m : V₀.card ≤ t := by simpa using card_le_univ V₀
    omega
  by_cases hrest : rest_ch = []
  · subst hrest
    refine ⟨W₀, by simp [W₀], ?_, List.IsChain.cons_cons rfl (List.IsChain.singleton _),
      by simp [W₀], by simp [W₀], ⟨1, rfl⟩, by simp [W₀], by simp [W₀]; omega,
      by simp [W₀], fun _ => by simp [W₀], by simp [W₀], by simp [W₀, ψ]⟩
    intro e O
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at O
    rcases O with rfl | rfl
    · exact w
    · exact w.symm
  set ch := (u₁, v₁) :: rest_ch
  have δ : ch.Nodup := by
    have : ∀ (L : List (Fin t × Fin t)), (L.flatMap (fun p => [p.1, p.2])).Nodup → L.Nodup := by
      intro L h
      induction L with
      | nil => simp
      | cons a Ñ É =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at h
        refine List.nodup_cons.mpr ⟨fun Ï => ?_, É h.2.2⟩
        exact h.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, Ï, List.mem_cons_self⟩))
    exact this ch c
  have Å : ∀ n : ℕ, ∀ (W : List (Fin t × Fin t × Bool)) (V : Finset (Fin t)),
      t - V.card = n →
      W ≠ [] →
      (∀ e ∈ W, R.Adj e.1 e.2.1) →
      W.IsChain (fun a b => a.2.1 = b.1) →
      (∀ h : W ≠ [], (W.getLast h).2.1 = (W.head h).1) →
      (∀ h : W ≠ [], (W.getLast h).2.2 = false) →
      u₁ ∈ V →
      (∀ e ∈ W, e.1 ∈ V ∧ e.2.1 ∈ V) →
      (∀ v ∈ V, ∃ e ∈ W, e.1 = v) →
      W.length = 2 * (V.card - 1) → 2 ≤ V.card →
      (∀ p ∈ ch, (p.1 ∈ V ∧ p.2 ∈ V) ∨ (p.1 ∉ V ∧ p.2 ∉ V)) →
      W.countP (·.2.2) = (ch.filter (fun p => decide (p.1 ∈ V))).length →
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∃ N : List (Fin t × Fin t × Bool),
        N ≠ [] ∧
        (∀ e ∈ N, R.Adj e.1 e.2.1) ∧
        N.IsChain (fun a b => a.2.1 = b.1) ∧
        (∀ h : N ≠ [], (N.getLast h).2.1 = (N.head h).1) ∧
        (∀ h : N ≠ [], (N.getLast h).2.2 = false) ∧
        Even N.length ∧ 2 ≤ N.length ∧ N.length ≤ 2 * t ∧
        ch.length ≤ N.length / 2 ∧
        (ch.length = 1 → N.length = 2) ∧
        N.countP (·.2.2) = ch.length ∧
        ((N.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n É =>
      intro W V Ò H γ E Q G φ μ Â ρ Î B F I
      by_cases hall : ∀ p ∈ ch, p.1 ∈ V ∧ p.2 ∈ V
      · have T : ch.filter (fun p => decide (p.1 ∈ V)) = ch :=
          List.filter_eq_self.mpr fun p ι => decide_eq_true (hall p ι).1
        have Z : ∀ z ∈ ch.flatMap (fun p => [p.1, p.2]), z ∈ V := by
          intro z È
          rw [List.mem_flatMap] at È
          obtain ⟨p, ι, Ξ⟩ := È
          rcases List.mem_cons.mp Ξ with rfl | Ξ
          · exact (hall p ι).1
          · rw [List.mem_singleton] at Ξ; subst Ξ; exact (hall p ι).2
        have Í : 2 * ch.length ≤ V.card := by
          have m : (ch.flatMap (fun p => [p.1, p.2])).toFinset ⊆ V := fun z È =>
            Z z (List.mem_toFinset.mp È)
          have h2 := card_le_card m
          rw [List.toFinset_card_of_nodup c] at h2
          have h3 : (ch.flatMap (fun p => [p.1, p.2])).length = 2 * ch.length := by
            clear m h2 Z T hall
            induction ch with
            | nil => simp
            | cons a Ñ Ì => simp [Ì]; omega
          omega
        have Ê : V.card ≤ t := by simpa using card_le_univ V
        refine ⟨W, H, γ, E, Q, G, ?_, by omega, by omega, by omega,
          fun Φ => by exfalso; simp [ch] at Φ; exact hrest Φ, ?_, I⟩
        · exact ⟨V.card - 1, by omega⟩
        · rw [F, T]
      · push Not at hall
        obtain ⟨p, τ, Θ⟩ := hall
        have X : p.1 ∉ V ∧ p.2 ∉ V := by
          rcases B p τ with h | h
          · exact (Θ h.1 h.2).elim
          · exact h
        obtain ⟨x, y, C, Δ, θ⟩ :=
          walk_boundary_edge φ X.1 (K (u₁, v₁) i p τ)
        obtain ⟨ex, Ω, Ψ⟩ := Â x Δ
        by_cases hy_ch : ∃ q ∈ ch, q.1 = y ∨ q.2 = y
        · obtain ⟨q, l, Ç⟩ := hy_ch
          set y' := if q.1 = y then q.2 else q.1
          have f : (q.1 = y ∧ q.2 = y') ∨ (q.1 = y' ∧ q.2 = y) := by
            by_cases h : q.1 = y
            · exact Or.inl ⟨h, by simp [y', h]⟩
            · exact Or.inr ⟨by simp [y', h], Ç.resolve_left h⟩
          have Y : R.Adj y y' := by
            rcases f with ⟨m, h2⟩ | ⟨m, h2⟩
            · rw [← m, ← h2]; exact k q l
            · rw [← m, ← h2]; exact (k q l).symm
          have Á : y ≠ y' := R.ne_of_adj Y
          have κ : y' ∉ V := by
            rcases B q l with h | h
            · exfalso
              rcases Ç with m | m
              · exact θ (m ▸ h.1)
              · exact θ (m ▸ h.2)
            · rcases f with ⟨_, h2⟩ | ⟨m, _⟩
              · exact h2 ▸ h.2
              · exact m ▸ h.1
          set ins : List (Fin t × Fin t × Bool) :=
            [(x, y, false), (y, y', true), (y', y, false), (y, x, false)]
          have M : ins ≠ [] := by simp [ins]
          have o : ins.IsChain (fun a b => a.2.1 = b.1) := by
            simp only [ins]
            exact List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl
              (List.IsChain.cons_cons rfl (List.IsChain.singleton _)))
          obtain ⟨σ, U, hlast', ε, J, j, A⟩ :=
            spliceAt_props x ins W H ⟨ex, Ω, Ψ⟩ E M rfl rfl o
          set N := spliceAt x ins W
          set β := insert y (insert y' V)
          have D : β.card = V.card + 2 := by
            have Λ : y ∉ insert y' V := by
              simp [Á, θ]
            rw [Finset.card_insert_of_notMem Λ, Finset.card_insert_of_notMem κ]
          have Ê : V.card ≤ t := by simpa using card_le_univ V
          have Æ : β.card ≤ t := by simpa using card_le_univ β
          have Ä : t - β.card < n := by omega
          refine É _ Ä N β rfl σ ?_ J ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_
          · intro e O
            rcases (j e).mp O with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl | rfl | rfl
              · exact C
              · exact Y
              · exact Y.symm
              · exact C.symm
            · exact γ e he_W
          · intro h'
            rw [hlast' h', U h', Q H]
          · intro h'
            rw [hlast' h', G H]
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem φ)
          · intro e O
            rcases (j e).mp O with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl | rfl | rfl
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Δ),
                       Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _,
                       Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                       Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _,
                       Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Δ)⟩
            · have := μ e he_W
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this.1),
                     Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this.2)⟩
          · intro v ω
            simp only [β, Finset.mem_insert] at ω
            rcases ω with hvy | hvy' | ω
            · exact ⟨(y, y', true), (j _).mpr (Or.inl (by simp [ins])), hvy.symm⟩
            · exact ⟨(y', y, false), (j _).mpr (Or.inl (by simp [ins])), hvy'.symm⟩
            · obtain ⟨e, S, Ã⟩ := Â v ω
              exact ⟨e, (j _).mpr (Or.inr S), Ã⟩
          · rw [ε, D, ρ]; simp [ins]; omega
          · intro r ν
            rcases B r ν with ⟨ζ, η⟩ | ⟨ζ, η⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ζ),
                            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem η)⟩
            · by_cases hr_eq : r = q
              · subst hr_eq
                rcases f with ⟨m, h2⟩ | ⟨m, h2⟩
                · exact Or.inl ⟨m ▸ Finset.mem_insert_self _ _,
                                h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
                · exact Or.inl ⟨m ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                                h2 ▸ Finset.mem_insert_self _ _⟩
              · refine Or.inr ⟨?_, ?_⟩
                · simp only [β, Finset.mem_insert, not_or]
                  refine ⟨fun h => hr_eq (nodup_flatMap_pair_unique ch q r c l ν ?_),
                          fun h => hr_eq (nodup_flatMap_pair_unique ch q r c l ν ?_), ζ⟩
                  · rcases f with ⟨m, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl (h.trans m.symm); exact Or.inr (Or.inl (h.trans h2.symm))]
                  · rcases f with ⟨_, h2⟩ | ⟨m, _⟩ <;> [exact Or.inr (Or.inl (h.trans h2.symm)); exact Or.inl (h.trans m.symm)]
                · simp only [β, Finset.mem_insert, not_or]
                  refine ⟨fun h => hr_eq (nodup_flatMap_pair_unique ch q r c l ν ?_),
                          fun h => hr_eq (nodup_flatMap_pair_unique ch q r c l ν ?_), η⟩
                  · rcases f with ⟨m, _⟩ | ⟨_, h2⟩ <;> [exact Or.inr (Or.inr (Or.inl (h.trans m.symm))); exact Or.inr (Or.inr (Or.inr (h.trans h2.symm)))]
                  · rcases f with ⟨_, h2⟩ | ⟨m, _⟩ <;> [exact Or.inr (Or.inr (Or.inr (h.trans h2.symm))); exact Or.inr (Or.inr (Or.inl (h.trans m.symm)))]
          · rw [List.countP_eq_length_filter] at F ⊢
            have d := A.length_eq
            have u : ins.filter (·.2.2) = [(y, y', true)] := by simp [ins]
            rw [u, List.length_append] at d
            simp only [List.length_singleton] at d
            have χ : ∀ r ∈ ch, (r.1 = y ∨ r.1 = y') → r = q := by
              intro r ν h
              refine nodup_flatMap_pair_unique ch q r c l ν ?_
              rcases h with h | h
              · rcases f with ⟨m, _⟩ | ⟨_, h2⟩
                · exact Or.inl (h.trans m.symm)
                · exact Or.inr (Or.inl (h.trans h2.symm))
              · rcases f with ⟨_, h2⟩ | ⟨m, _⟩
                · exact Or.inr (Or.inl (h.trans h2.symm))
                · exact Or.inl (h.trans m.symm)
            rw [d, F, filter_length_insert_two ch δ V y y' q l f χ θ κ]
            omega
          · have s : List.Perm ((N.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1]))
                (y :: y' :: (W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])) := by
              have m := A.flatMap (fun e _ => List.Perm.refl [e.1, e.2.1])
              simpa [ins] using m
            rw [s.nodup_iff, List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, I⟩
            · intro h
              rcases List.mem_cons.mp h with hy0 | h
              · exact Á hy0
              · rw [List.mem_flatMap] at h
                rcases h with ⟨e, O, ξ⟩
                have S : e ∈ W := (List.mem_filter.mp O).1
                rcases List.mem_cons.mp ξ with ξ | ξ
                · exact θ (ξ ▸ (μ e S).1)
                · rw [List.mem_singleton] at ξ
                  exact θ (ξ ▸ (μ e S).2)
            · rw [List.mem_flatMap]
              rintro ⟨e, O, P⟩
              have S : e ∈ W := (List.mem_filter.mp O).1
              rcases List.mem_cons.mp P with P | P
              · exact κ (P ▸ (μ e S).1)
              · rw [List.mem_singleton] at P
                exact κ (P ▸ (μ e S).2)
        · push Not at hy_ch
          set ins : List (Fin t × Fin t × Bool) := [(x, y, false), (y, x, false)]
          have M : ins ≠ [] := by simp [ins]
          have o : ins.IsChain (fun a b => a.2.1 = b.1) := by
            simp only [ins]
            exact List.IsChain.cons_cons rfl (List.IsChain.singleton _)
          obtain ⟨σ, U, hlast', ε, J, j, A⟩ :=
            spliceAt_props x ins W H ⟨ex, Ω, Ψ⟩ E M rfl rfl o
          set N := spliceAt x ins W
          set β := insert y V
          have D : β.card = V.card + 1 := Finset.card_insert_of_notMem θ
          have Æ : β.card ≤ t := by simpa using card_le_univ β
          have Ä : t - β.card < n := by omega
          refine É _ Ä N β rfl σ ?_ J ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_
          · intro e O
            rcases (j e).mp O with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl
              · exact C
              · exact C.symm
            · exact γ e he_W
          · intro h'; rw [hlast' h', U h', Q H]
          · intro h'; rw [hlast' h', G H]
          · exact Finset.mem_insert_of_mem φ
          · intro e O
            rcases (j e).mp O with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl
              · exact ⟨Finset.mem_insert_of_mem Δ, Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem Δ⟩
            · have := μ e he_W
              exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
          · intro v ω
            rcases Finset.mem_insert.mp ω with hvy | ω
            · exact ⟨(y, x, false), (j _).mpr (Or.inl (by simp [ins])), hvy.symm⟩
            · obtain ⟨e, S, Ã⟩ := Â v ω
              exact ⟨e, (j _).mpr (Or.inr S), Ã⟩
          · rw [ε, D, ρ]; simp [ins]; omega
          · intro r ν
            rcases B r ν with ⟨ζ, η⟩ | ⟨ζ, η⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem ζ, Finset.mem_insert_of_mem η⟩
            · exact Or.inr ⟨fun h => by
                  rcases Finset.mem_insert.mp h with h | h
                  · exact (hy_ch r ν).1 h
                  · exact ζ h,
                fun h => by
                  rcases Finset.mem_insert.mp h with h | h
                  · exact (hy_ch r ν).2 h
                  · exact η h⟩
          · rw [List.countP_eq_length_filter] at F ⊢
            have d := A.length_eq
            have u : ins.filter (·.2.2) = [] := by simp [ins]
            rw [u, List.nil_append] at d
            have hcongr : ch.filter (fun r => decide (r.1 ∈ β)) = ch.filter (fun r => decide (r.1 ∈ V)) := by
              refine List.filter_congr fun r ν => ?_
              have Ë : r.1 ≠ y := fun h => (hy_ch r ν).1 h
              simp [β, Ë]
            rw [d, F, hcongr]
          · have s : List.Perm ((N.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1]))
                ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])) := by
              have m := A.flatMap (fun e _ => List.Perm.refl [e.1, e.2.1])
              simpa [ins] using m
            exact s.nodup_iff.mpr I
  have hchInv₀ : ∀ p ∈ ch, (p.1 ∈ V₀ ∧ p.2 ∈ V₀) ∨ (p.1 ∉ V₀ ∧ p.2 ∉ V₀) := by
    intro p ι
    by_cases hp1 : p = (u₁, v₁)
    · subst hp1; exact Or.inl ⟨by simp [V₀], by simp [V₀]⟩
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [V₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p c i ι (Or.inl h)),
               fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p c i ι (Or.inr (Or.inl h)))⟩
      · simp only [V₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p c i ι (Or.inr (Or.inr (Or.inl h)))),
               fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p c i ι (Or.inr (Or.inr (Or.inr h))))⟩
  have hWcnt₀ : W₀.countP (·.2.2) = (ch.filter (fun p => decide (p.1 ∈ V₀))).length := by
    have T : ch.filter (fun p => decide (p.1 ∈ V₀)) = [(u₁, v₁)] := by
      simp only [ch, List.filter_cons, decide_eq_true (by simp [V₀] : u₁ ∈ V₀),
        ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro p ι
      have À : p ≠ (u₁, v₁) := by
        intro h; subst h
        simp only [ch, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at c
        exact c.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(u₁, v₁), ι, List.mem_cons_self⟩))
      have X : p.1 ∉ V₀ := by
        rcases hchInv₀ p (List.mem_cons_of_mem _ ι) with h | h
        · exfalso
          exact À (nodup_flatMap_pair_unique ch (u₁, v₁) p c i (List.mem_cons_of_mem _ ι)
            (Or.inl (by
              rcases Finset.mem_insert.mp h.1 with m | m
              · exact m
              · rw [Finset.mem_singleton] at m
                exfalso; exact À (nodup_flatMap_pair_unique ch (u₁, v₁) p c i
                  (List.mem_cons_of_mem _ ι) (Or.inr (Or.inl m))))))
        · exact h.1
      simp [X]
    simp [W₀, T]
  refine Å (t - V₀.card) W₀ V₀ rfl (by simp [W₀]) ?_ ?_ (by simp [W₀]) (by simp [W₀])
    (by simp [V₀]) ?_ ?_ (by simp [W₀, hV₀_card]) (by omega) hchInv₀ hWcnt₀ ?_
  · intro e O
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at O
    rcases O with rfl | rfl
    · exact w
    · exact w.symm
  · exact List.IsChain.cons_cons rfl (List.IsChain.singleton _)
  · intro e O
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at O
    rcases O with rfl | rfl <;> simp [V₀]
  · intro v ω
    simp only [V₀, Finset.mem_insert, Finset.mem_singleton] at ω
    rcases ω with hvu | hvv
    · rw [hvu]; exact ⟨(u₁, v₁, true), by simp [W₀], rfl⟩
    · rw [hvv]; exact ⟨(v₁, u₁, false), by simp [W₀], rfl⟩
  · simp [W₀, ψ]

private def assignList {α : Type*} (B : ℕ) (W : List (α × α × Bool)) (D : ℕ) : List ℕ :=
  match W with
  | [] => []
  | e :: a =>
    if e.2.2 then min B D :: assignList B a (D - min B D)
    else 0 :: assignList B a D

private lemma assignList_length {α : Type*} (B : ℕ) :
    ∀ (W : List (α × α × Bool)) (D : ℕ), (assignList B W D).length = W.length := by
  intro W
  induction W with
  | nil => intro D; simp [assignList]
  | cons e a b =>
    intro D
    unfold assignList
    by_cases hf : e.2.2 = true <;> simp [hf, b]

private lemma assignList_props {α : Type*} (B : ℕ) :
    ∀ (W : List (α × α × Bool)) (D : ℕ),
      D ≤ W.countP (·.2.2) * B →
      (assignList B W D).length = W.length ∧
      (assignList B W D).sum = D ∧
      (∀ i (hi : i < W.length), (assignList B W D)[i]'(assignList_length B W D ▸ hi) ≤ B) ∧
      (∀ i (hi : i < W.length), W[i].2.2 = false →
        (assignList B W D)[i]'(assignList_length B W D ▸ hi) = 0) := by
  intro W
  induction W with
  | nil =>
    intro D g
    simp [assignList] at g ⊢
    omega
  | cons e a k =>
    intro D g
    by_cases hf : e.2.2 = true
    · have j : D - min B D ≤ a.countP (·.2.2) * B := by
        have c : (e :: a).countP (·.2.2) = a.countP (·.2.2) + 1 := by
          simp [List.countP_cons, hf]
        rw [c, Nat.add_one_mul] at g
        by_cases hBD : B ≤ D
        · rw [min_eq_left hBD]; omega
        · rw [min_eq_right (Nat.le_of_not_le hBD)]; simp
      obtain ⟨h, hsum, d, b⟩ := k (D - min B D) j
      refine ⟨assignList_length B (e :: a) D, ?_, ?_, ?_⟩
      · simp only [assignList, if_pos hf, List.sum_cons, hsum]; omega
      · intro i hi
        rcases i with _ | i
        · simp only [assignList, if_pos hf, List.getElem_cons_zero]; exact min_le_left B D
        · simp only [assignList, if_pos hf, List.getElem_cons_succ]
          exact d i (by simpa using hi)
      · intro i hi f
        rcases i with _ | i
        · simp [hf] at f
        · simp only [assignList, if_pos hf, List.getElem_cons_succ]
          exact b i (by simpa using hi) (by simpa using f)
    · have hf' : e.2.2 = false := Bool.eq_false_iff.mpr hf
      have c : (e :: a).countP (·.2.2) = a.countP (·.2.2) := by
        simp [List.countP_cons, hf']
      rw [c] at g
      obtain ⟨h, hsum, d, b⟩ := k D g
      refine ⟨assignList_length B (e :: a) D, ?_, ?_, ?_⟩
      · simp only [assignList, if_neg hf, List.sum_cons, zero_add, hsum]
      · intro i hi
        rcases i with _ | i
        · simp only [assignList, if_neg hf, List.getElem_cons_zero]; omega
        · simp only [assignList, if_neg hf, List.getElem_cons_succ]
          exact d i (by simpa using hi)
      · intro i hi f
        rcases i with _ | i
        · simp only [assignList, if_neg hf, List.getElem_cons_zero]
        · simp only [assignList, if_neg hf, List.getElem_cons_succ]
          exact b i (by simpa using hi) (by simpa using f)

private lemma sum_range_eq_list_sum : ∀ (l : List ℕ) (f : ℕ → ℕ),
    (∀ i (hi : i < l.length), f i = l[i]) →
    ∑ i ∈ Finset.range l.length, f i = l.sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t b =>
    intro f hf
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    congr 1
    · exact hf 0 (Nat.zero_lt_succ _)
    · exact b (fun i => f (i + 1)) (fun i hi => by
        rw [hf (i + 1) (Nat.succ_lt_succ hi), List.getElem_cons_succ])

private lemma cycleGraph_of_cycleList {N n : ℕ} (G : SimpleGraph (Fin N)) (D : 4 <= n)
    (cyc : List (Fin N)) (d : cyc.length = n) (o : cyc.Nodup)
    (q : ∀ i (hi : i + 1 < cyc.length), G.Adj cyc[i] cyc[i + 1])
    (r : ∀ h : 0 < cyc.length, G.Adj cyc[cyc.length - 1] cyc[0]) :
    (cycleGraph n).IsContained G := by
  have A : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin N := fun i => cyc[i.val]'(d ▸ i.isLt)
  have u : Function.Injective f := by
    intro i j z
    exact Fin.ext (congrArg (@Fin.val cyc.length)
      (List.nodup_iff_injective_getElem.mp o (a₁ := ⟨i.val, d ▸ i.isLt⟩) (a₂ := ⟨j.val, d ▸ j.isLt⟩) z))
  let t : (cycleGraph n) →g G := ⟨f, by
    intro a b w
    have m : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp w
    have c : ∀ x y : Fin n, (y - x).val = 1 → G.Adj (f x) (f y) := by
      intro x y l
      have e : y.val = (x.val + 1) % n := by
        rw [Fin.coe_sub] at l
        by_cases hle : x.val ≤ y.val
        · have C : y.val - x.val = 1 := by
            rw [show (n - x.val + y.val) % n = (n + (y.val - x.val)) % n by congr 1; omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at l
            exact l
          have : x.val + 1 < n := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have C : n - x.val + y.val = 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at l; exact l
          have k : x.val = n - 1 := by omega
          have s : y.val = 0 := by omega
          rw [k, show n - 1 + 1 = n by omega, Nat.mod_self, s]
      rcases eq_or_ne (x.val + 1) n with hlast | hlt
      · have s : y.val = 0 := by rw [e, hlast, Nat.mod_self]
        have p : x.val = cyc.length - 1 := by omega
        simpa [f, p, s] using r (d ▸ A)
      · have v : x.val + 1 < cyc.length := by omega
        have B : y.val = x.val + 1 := by rw [e, Nat.mod_eq_of_lt (by omega)]
        simpa [f, B] using q x.val v
    rcases m with h | h
    · exact (c b a h).symm
    · exact c a b h⟩
  exact ⟨⟨t, fun i j h => u h⟩⟩

private lemma assemble_cycle {N n L : ℕ} (G : SimpleGraph (Fin N)) (W : 4 <= n) (M : 0 < L)
    (z : ℕ → Fin N) (c : ℕ → List (Fin N))
    (E : ∀ i < L, c i ≠ [])
    (u : ∀ i < L, ∀ h : c i ≠ [], (c i).head h = z i)
    (f : ∀ i < L, (c i).Nodup)
    (e : ∀ i < L, (c i).IsChain G.Adj)
    (x : ∀ i < L, ∀ h : c i ≠ [], G.Adj ((c i).getLast h) (z ((i + 1) % L)))
    (J : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → Disjoint (c i₁).toFinset (c i₂).toFinset)
    (hsum : ∑ i ∈ Finset.range L, (c i).length = n) :
    (cycleGraph n).IsContained G := by
  have C : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      let d := (List.range k).flatMap c
      d ≠ [] ∧
      (∀ h : d ≠ [], d.head h = z 0) ∧
      (∀ h : d ≠ [], ∀ hk : c (k - 1) ≠ [], d.getLast h = (c (k - 1)).getLast hk) ∧
      d.Nodup ∧
      d.IsChain G.Adj ∧
      d.toFinset = (Finset.range k).biUnion (fun i => (c i).toFinset) ∧
      d.length = ∑ i ∈ Finset.range k, (c i).length := by
    intro k V m
    induction k with
    | zero => omega
    | succ k Y =>
      rcases eq_or_lt_of_le V with hkeq1 | hkgt1
      · have U : k = 0 := by omega
        subst U
        have I : c 0 ≠ [] := E 0 M
        refine ⟨by simpa using I, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; simpa using u 0 M I
        · intro _ _; simp
        · simpa using f 0 M
        · simpa using e 0 M
        · simp
        · simp
      · have O : 1 ≤ k := by omega
        obtain ⟨hpne, F, H, B, y, A, K⟩ := Y O (by omega)
        have hkne : c k ≠ [] := E k m
        have v : c (k - 1) ≠ [] := E (k - 1) (by omega)
        have t : (List.range (k + 1)).flatMap c = (List.range k).flatMap c ++ c k := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [t]
        set d := (List.range k).flatMap c
        have hne' : d ++ c k ≠ [] := List.append_ne_nil_of_right_ne_nil _ hkne
        have s : Disjoint d.toFinset (c k).toFinset := by
          rw [A, Finset.disjoint_biUnion_left]
          intro i hi
          exact J i (by rw [mem_range] at hi; omega) k m (by rw [mem_range] at hi; omega)
        refine ⟨hne', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h'
          rw [List.head_append_of_ne_nil hpne, F hpne]
        · intro h' _
          simpa using List.getLast_append_of_ne_nil h' hkne
        · rw [List.nodup_append]
          refine ⟨B, f k m, fun a P b Q heq => ?_⟩
          subst heq
          exact Finset.disjoint_left.mp s (List.mem_toFinset.mpr P) (List.mem_toFinset.mpr Q)
        · refine isChain_append y (e k m) ?_
          intro a P b Q
          have R : a = d.getLast hpne := (by
            rw [List.getLast?_eq_some_getLast hpne] at P; simpa using P : d.getLast hpne = a).symm
          have S : b = (c k).head hkne := (by
            rw [List.head?_eq_some_head hkne] at Q; simpa using Q : (c k).head hkne = b).symm
          subst R; subst S
          rw [H hpne v, u k m hkne]
          have w : (k - 1 + 1) % L = k := by
            rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt m]
          simpa [w] using x (k - 1) (by omega) v
        · rw [List.toFinset_append, A, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        · rw [List.length_append, K, Finset.sum_range_succ]
  obtain ⟨T, q, r, j, g, _, D⟩ := C L M le_rfl
  set cyc := (List.range L).flatMap c
  have p : c (L - 1) ≠ [] := E (L - 1) (by omega)
  refine cycleGraph_of_cycleList G W cyc (D.trans hsum) j ?_ ?_
  · intro i hi
    exact List.isChain_iff_getElem.mp g i hi
  · intro X
    have hne' : cyc ≠ [] := List.ne_nil_of_length_pos X
    have o : cyc[cyc.length - 1] = cyc.getLast hne' := (List.getLast_eq_getElem hne').symm
    have l : cyc[0] = cyc.head hne' := (List.head_eq_getElem hne').symm
    rw [o, l, r hne' p, q hne']
    have w : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    simpa [w] using x (L - 1) (by omega) p

/- ### Bridge segment for a blown-up matching step -/

private lemma true_indices_disjoint {α : Type*} [DecidableEq α] :
    ∀ (W : List (α × α × Bool)),
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < W.length) (hi₂ : i₂ < W.length),
        i₁ < i₂ → W[i₁].2.2 = true → W[i₂].2.2 = true →
        Disjoint ({W[i₁].1, W[i₁].2.1} : Finset α) ({W[i₂].1, W[i₂].2.1} : Finset α) := by
  intro W
  induction W with
  | nil => intro _ i₁ _ hi₁; simp at hi₁
  | cons e b m =>
    intro a i₁ i₂ hi₁ hi₂ l j h2
    have c : ((b.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1])).Nodup := by
      by_cases he : e.2.2 = true
      · simp only [List.filter_cons, he, ↓reduceIte, List.flatMap_cons, List.cons_append,
          List.nil_append, List.nodup_cons] at a
        exact a.2.2
      · have k : e.2.2 = false := Bool.eq_false_iff.mpr he
        simp only [List.filter_cons, k, Bool.false_eq_true, ↓reduceIte] at a
        exact a
    rcases i₁ with _ | j₁ <;> rcases i₂ with _ | j₂
    · omega
    · simp only [List.getElem_cons_zero] at j
      simp only [List.filter_cons, j, ↓reduceIte, List.flatMap_cons, List.cons_append,
        List.nil_append, List.nodup_cons] at a
      have hj₂ : j₂ < b.length := by simpa using hi₂
      have d : b[j₂]'hj₂ ∈ b.filter (·.2.2) :=
        List.mem_filter.mpr ⟨List.getElem_mem hj₂, by simpa using h2⟩
      have f : (b[j₂]'hj₂).1 ∈ (b.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1]) :=
        List.mem_flatMap.mpr ⟨b[j₂]'hj₂, d, by simp⟩
      have g : (b[j₂]'hj₂).2.1 ∈ (b.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1]) :=
        List.mem_flatMap.mpr ⟨b[j₂]'hj₂, d, by simp⟩
      rw [Finset.disjoint_left]
      intro z h i
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_insert,
        Finset.mem_singleton] at h i
      rcases h with rfl | rfl <;> rcases i with heq | heq
      · exact a.1 (List.mem_cons_of_mem _ (heq ▸ f))
      · exact a.1 (List.mem_cons_of_mem _ (heq ▸ g))
      · exact a.2.1 (heq ▸ f)
      · exact a.2.1 (heq ▸ g)
    · omega
    · exact m c j₁ j₂ (by simpa using hi₁) (by simpa using hi₂) (by omega)
        (by simpa using j) (by simpa using h2)

private lemma bridge_segment {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) (μ : η < d)
    {U V I CapU BodyU BodyV : Finset (Fin N)}
    (Θ : I ⊆ U) (γ : CapU ⊆ U) (o : BodyU ⊆ U) (r : BodyV ⊆ V)
    (q : Disjoint U V)
    (É : Disjoint I CapU) (È : Disjoint I BodyU) (Æ : Disjoint CapU BodyU)
    (Á : G.IsUniform η U V) (Î : d <= (G.edgeDensity U V : ℝ))
    (F : 0 < U.card) (ι : 0 < V.card)
    (c : ℕ) (Ω : (U.card : ℝ) * η <= (c : ℝ)) (À : (V.card : ℝ) * η <= (c : ℝ))
    (κ : (c : ℝ) <= (d - η) * (BodyU.card : ℝ))
    (Ψ : (U.card : ℝ) * η <= (CapU.card : ℝ))
    (m : (U.card : ℝ) * η <= (BodyU.card : ℝ))
    (φ : (V.card : ℝ) * η <= (BodyV.card : ℝ))
    {O zv : Fin N} (Φ : O ∈ I)
    (Â : (d - η) * (BodyV.card : ℝ) < ((G.neighborFinset O ∩ BodyV).card : ℝ))
    (ν : (d - η) * (CapU.card : ℝ) < ((G.neighborFinset zv ∩ CapU).card : ℝ))
    (D : (U.card : ℝ) * η <= (d - η) * (CapU.card : ℝ))
    (ψ : 3 * ((max U.card V.card : ℝ) * η + 1) <= (d - η) * (BodyV.card : ℝ))
    (ℓ : ℕ) (hℓ1 : 1 <= ℓ) (hℓ_len : ℓ <= min (BodyV.card - c) BodyU.card - 2 * c) :
    ∃ j : List (Fin N),
      j ≠ [] ∧
      j.length = 2 * ℓ + 1 ∧
      (∀ h : j ≠ [], j.head h = O) ∧
      (∀ h : j ≠ [], G.Adj (j.getLast h) zv) ∧
      j.Nodup ∧
      j.IsChain G.Adj ∧
      j.toFinset ⊆ insert O (BodyU ∪ BodyV ∪ CapU) := by
  set g := G.neighborFinset zv ∩ CapU
  have E : g ⊆ U := Finset.inter_subset_right.trans γ
  have n : (U.card : ℝ) * η ≤ (g.card : ℝ) := D.trans ν.le
  have p : G.IsUniform η V U := Á.symm
  have M : d ≤ (G.edgeDensity V U : ℝ) := by rwa [SimpleGraph.edgeDensity_comm]
  set B_bad := V.filter (fun y => ((G.neighborFinset y ∩ g).card : ℝ) ≤ (d - η) * (g.card : ℝ))
  have σ : (B_bad.card : ℝ) < (V.card : ℝ) * η :=
    card_bad_lt G hη p M ι F E n
  set Body'V := BodyV \ B_bad
  have f : Body'V ⊆ V := Finset.sdiff_subset.trans r
  have ξ : BodyV.card - c ≤ Body'V.card := by
    have Å : B_bad.card ≤ c := by
      have β : (B_bad.card : ℝ) < (c : ℝ) := σ.trans_le À
      exact_mod_cast β.le
    have h2 : BodyV.card ≤ Body'V.card + B_bad.card := by
      calc BodyV.card ≤ (Body'V ∪ B_bad).card := card_le_card (fun x ρ => by
            by_cases h : x ∈ B_bad
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨ρ, h⟩))
        _ ≤ Body'V.card + B_bad.card := card_union_le _ _
    omega
  set P := G.neighborFinset O ∩ Body'V
  have τ : P ⊆ V := Finset.inter_subset_right.trans f
  have δ : ((∅ : Finset (Fin N)).card : ℝ) + 2 * (V.card : ℝ) * η ≤ (P.card : ℝ) := by
    have β : (G.neighborFinset O ∩ BodyV).card ≤ P.card + B_bad.card := by
      calc (G.neighborFinset O ∩ BodyV).card
          ≤ (P ∪ B_bad).card := card_le_card (fun x ρ => by
              rw [Finset.mem_inter] at ρ
              by_cases h : x ∈ B_bad
              · exact mem_union_right _ h
              · exact mem_union_left _ (Finset.mem_inter.mpr ⟨ρ.1, mem_sdiff.mpr ⟨ρ.2, h⟩⟩))
        _ ≤ P.card + B_bad.card := card_union_le _ _
    have Í : ((G.neighborFinset O ∩ BodyV).card : ℝ) ≤ (P.card : ℝ) + (B_bad.card : ℝ) := by
      exact_mod_cast β
    have Ì : (V.card : ℝ) ≤ (max U.card V.card : ℝ) := by exact_mod_cast le_max_right U.card V.card
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    nlinarith
  obtain ⟨y₁, hy₁P, _, hy₁_BodyU, _⟩ := exists_good_two G hη τ ι p M
    F o m p M F o m δ
  have hy₁_Body'V : y₁ ∈ Body'V := (Finset.mem_inter.mp hy₁P).2
  have hzy₁ : G.Adj O y₁ := (G.mem_neighborFinset O y₁).mp (Finset.mem_inter.mp hy₁P).1
  have hy₁_deg : c ≤ (G.neighborFinset y₁ ∩ BodyU).card := by
    exact_mod_cast (κ.trans_lt hy₁_BodyU).le
  have L : 0 < c := by
    have β : (0 : ℝ) < (U.card : ℝ) * η := by positivity
    exact_mod_cast β.trans_le Ω
  have T : Disjoint Body'V BodyU :=
    q.symm.mono f o
  have W : ∀ X ⊆ Body'V, ∀ Y ⊆ BodyU, c ≤ X.card → c ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y :=
    no_empty_pair_of_uniform G μ p M f o À Ω
  obtain ⟨Q, χ, K, θ, ζ, Δ, Ç, ω⟩ :=
    dfs_long_path G Body'V BodyU T L L W y₁ hy₁_Body'V hy₁_deg
  have Z : 2 * ℓ - 1 ≤ Q.length := by
    have β : min (BodyV.card - c) BodyU.card ≤ min Body'V.card BodyU.card := by omega
    omega
  set Q' := Q.take (2 * ℓ - 1)
  have J : Q'.length = 2 * ℓ - 1 := List.length_take_of_le Z
  have k : Q' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ε : Q'.head k = y₁ := by
    rw [List.head_eq_getElem k]
    simp only [Q', List.getElem_take]
    rw [← List.head_eq_getElem χ, ← Option.some.injEq]
    rw [List.head?_eq_some_head χ] at K
    exact K
  have S : Q'.Nodup := θ.take
  have R : Q'.IsChain G.Adj := by
    have β : Q'.IsChain (bipartAdj G Body'V BodyU) := ζ.take (2 * ℓ - 1)
    exact β.imp (fun {_ _} h => h.2)
  have s : Q'.toFinset ⊆ BodyU ∪ BodyV := by
    intro x ρ
    have Ξ : x ∈ Q := List.mem_of_mem_take (List.mem_toFinset.mp ρ)
    rcases mem_union.mp (Δ (List.mem_toFinset.mpr Ξ)) with hV | hU
    · exact mem_union_right _ (Finset.sdiff_subset hV)
    · exact mem_union_left _ hU
  set y_last := Q'.getLast k
  have C : y_last = Q[2 * ℓ - 2]'(by omega) := by
    change Q'.getLast k = Q[2 * ℓ - 2]'(by omega)
    rw [List.getLast_eq_getElem k]
    simp only [Q', J]
    exact List.getElem_take
  have i : y_last ∈ Body'V := by
    rw [C]
    exact (ω (2 * ℓ - 2) (by omega)).1 ⟨ℓ - 1, by omega⟩
  have t : y_last ∉ B_bad := (mem_sdiff.mp i).2
  have H : y_last ∈ V := f i
  have u : (d - η) * (g.card : ℝ) < ((G.neighborFinset y_last ∩ g).card : ℝ) := by
    by_contra! hle
    exact t (mem_filter.mpr ⟨H, hle⟩)
  have v : 0 < (G.neighborFinset y_last ∩ g).card := by
    have Λ : (0 : ℝ) < (g.card : ℝ) := by
      have : (0 : ℝ) < (U.card : ℝ) * η := by positivity
      exact this.trans_le n
    have β : (0 : ℝ) < (d - η) * (g.card : ℝ) := mul_pos (sub_pos.mpr μ) Λ
    exact_mod_cast β.trans u
  obtain ⟨x_last, l⟩ := Finset.card_pos.mp v
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at l
  have e : x_last ∈ CapU := (Finset.mem_inter.mp l.2).2
  have A : G.Adj x_last zv :=
    ((G.mem_neighborFinset zv x_last).mp (Finset.mem_inter.mp l.2).1).symm
  set j := O :: (Q' ++ [x_last])
  have z : j ≠ [] := by simp [j]
  have w : O ∉ BodyU ∪ BodyV := by
    intro h
    rcases mem_union.mp h with hU | hV
    · exact Finset.disjoint_left.mp È Φ hU
    · exact Finset.disjoint_left.mp q (Θ Φ) (r hV)
  have B : x_last ∉ BodyU ∪ BodyV := by
    intro h
    rcases mem_union.mp h with hU | hV
    · exact Finset.disjoint_left.mp Æ e hU
    · exact Finset.disjoint_left.mp q (γ e) (r hV)
  have α : O ≠ x_last := fun h =>
    Finset.disjoint_left.mp É Φ (h ▸ e)
  refine ⟨j, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [j, J]; omega
  · intro _; simp [j]
  · intro _
    have β : j.getLast z = (Q' ++ [x_last]).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [β, List.getLast_append_singleton]
    exact A
  · rw [show j = O :: (Q' ++ [x_last]) from rfl, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => w (s (List.mem_toFinset.mpr h)), α⟩
    · rw [List.nodup_append]
      refine ⟨S, List.nodup_singleton _, fun a Ã b Ä heq => ?_⟩
      rw [List.mem_singleton] at Ä
      subst Ä; subst heq
      exact B (s (List.mem_toFinset.mpr Ã))
  · refine List.IsChain.cons_of_ne_nil (by simp) ?_ ?_
    · refine isChain_append R (List.isChain_singleton _) ?_
      intro a Ã b Ä
      have Ê : a = y_last := (by
        rw [List.getLast?_eq_some_getLast k] at Ã; simpa using Ã : y_last = a).symm
      have Ë : b = x_last := (by simpa using Ä : x_last = b).symm
      subst Ê; subst Ë
      exact l.1
    · rw [List.head_append_of_ne_nil k, ε]
      exact hzy₁
  · intro x ρ
    simp only [j, List.toFinset_cons, List.toFinset_append, List.toFinset_nil,
      Finset.mem_insert, mem_union, Finset.notMem_empty, or_false] at ρ
    rcases ρ with rfl | Ξ | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_union_left _ (by
        have := s Ξ
        rcases mem_union.mp this with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ h))
    · exact Finset.mem_insert_of_mem (mem_union_right _ e)

set_option maxHeartbeats 800000 in
private lemma embed_tour_vertices {N t : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η)
    (parts : Fin t → Finset (Fin N)) (R : SimpleGraph (Fin t))
    (b : ∀ i : Fin t, 0 < (parts i).card)
    (Í : ∀ u v : Fin t, R.Adj u v → G.IsUniform η (parts u) (parts v) ∧ d <= (G.edgeDensity (parts u) (parts v) : ℝ))
    (e ζ U : Fin t → Finset (Fin N))
    (c : ∀ i, e i ⊆ parts i) (D : ∀ i, ζ i ⊆ parts i) (F : ∀ i, U i ⊆ parts i)
    (J : ∀ i j, (parts j).card * η <= (e i).card)
    (H : ∀ i j, (parts j).card * η <= (ζ i).card)
    (V : ∀ i j, (parts j).card * η <= (U i).card)
    (L : ℕ) (w w' : ℕ → Fin t)
    (B : ∀ i < L, R.Adj (w i) (w' i))
    (β : ∀ i, i + 1 < L → w' i = w (i + 1))
    (ψ : w' (L - 1) = w 0)
    (len : ℕ → ℕ)
    (Õ : len (L - 1) = 0)
    (Ø : 2 <= L)
    (ν : L = 2 → 0 < len 0)
    (I : ∀ i, (L : ℝ) + 2 * ((parts i).card : ℝ) * η <= (e i).card)
    (o : ∀ i j, (parts j).card * η <= (d - η) * (e i).card ∧
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η <= (d - η) * (e i).card)
    (Z : ∀ i j, (L : ℝ) + 2 * ((parts j).card : ℝ) * η <= (d - η) * ((d - η) * (e i).card)) :
    ∃ z : ℕ → Fin N,
      (∀ i < L, z i ∈ e (w i)) ∧
      (∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → z i₁ ≠ z i₂) ∧
      (∀ i (hi : i + 1 < L),
        if 0 < len i then (d - η) * ((U (w' i)).card : ℝ) < ((G.neighborFinset (z i) ∩ U (w' i)).card : ℝ)
        else if i + 1 < L - 1 then (d - η) * ((e (w' i)).card : ℝ) < ((G.neighborFinset (z i) ∩ e (w' i)).card : ℝ)
        else (d - η) * ((G.neighborFinset (z 0) ∩ e (w (L - 1))).card : ℝ) <
          ((G.neighborFinset (z i) ∩ (G.neighborFinset (z 0) ∩ e (w (L - 1)))).card : ℝ)) ∧
      (∀ i (hi : 0 < i) (ã : i < L),
        if 0 < len (i - 1) then (d - η) * ((ζ (w (i - 1))).card : ℝ) < ((G.neighborFinset (z i) ∩ ζ (w (i - 1))).card : ℝ)
        else G.Adj (z (i - 1)) (z i)) ∧
      G.Adj (z (L - 1)) (z 0) := by
  classical
  let r : Fin N → Finset (Fin N) := fun À => G.neighborFinset À ∩ e (w (L - 1))
  let a : Fin N → (i : ℕ) → i + 1 < L → Finset (Fin N) := fun À i _ =>
    if 0 < len i then U (w' i)
    else if i + 1 < L - 1 then e (w' i)
    else r À
  have α : ∀ À i (hi : i + 1 < L), a À i hi ⊆ parts (w' i) := by
    intro À i hi
    simp only [a]
    split_ifs with Á h2
    · exact F _
    · exact c _
    · have heq : w (L - 1) = w' i := by
        have Ξ : i + 1 = L - 1 := by omega
        rw [← Ξ, ← β i hi]
      rw [← heq]
      exact Finset.inter_subset_right.trans (c _)
  have Å : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      ∃ z : ℕ → Fin N,
        (∀ i < k, z i ∈ e (w i)) ∧
        (∀ i₁ < k, ∀ i₂ < k, i₁ ≠ i₂ → z i₁ ≠ z i₂) ∧
        (d - η) * ((e (w (L - 1))).card : ℝ) < ((G.neighborFinset (z 0) ∩ e (w (L - 1))).card : ℝ) ∧
        (∀ i (hi : i < k) (μ : i + 1 < L),
          (d - η) * ((a (z 0) i μ).card : ℝ) <
            ((G.neighborFinset (z i) ∩ a (z 0) i μ).card : ℝ)) ∧
        (∀ i (hi : 0 < i) (θ : i < k),
          if 0 < len (i - 1) then
            (d - η) * ((ζ (w (i - 1))).card : ℝ) < ((G.neighborFinset (z i) ∩ ζ (w (i - 1))).card : ℝ)
          else G.Adj (z (i - 1)) (z i)) ∧
        (k = L → G.Adj (z (L - 1)) (z 0)) := by
    intro k Þ Ð
    induction k with
    | zero => omega
    | succ k æ =>
      rcases eq_or_lt_of_le Þ with hkeq1 | hkgt1
      · have Ý : k = 0 := by omega
        subst Ý
        have â : 0 + 1 < L := by omega
        let T1 := if 0 < len 0 then U (w' 0) else e (w' 0)
        have φ : T1 ⊆ parts (w' 0) := by
          dsimp [T1]; split_ifs <;> [exact F _; exact c _]
        have Φ : (parts (w' 0)).card * η ≤ (T1.card : ℝ) := by
          dsimp [T1]; split_ifs <;> [exact V _ _; exact J _ _]
        have Â := Í (w 0) (w' 0) (B 0 (by omega))
        have Î : R.Adj (w 0) (w (L - 1)) := by
          have := B (L - 1) (by omega)
          rw [ψ] at this
          exact this.symm
        have Ã := Í (w 0) (w (L - 1)) Î
        have Ú : ((∅ : Finset (Fin N)).card : ℝ) + 2 * ((parts (w 0)).card : ℝ) * η ≤ (e (w 0)).card := by
          simp only [Finset.card_empty, Nat.cast_zero, zero_add]
          exact le_trans (by linarith) (I (w 0))
        obtain ⟨À, Δ, _, Ω, s⟩ := exists_good_two G hη (c (w 0))
          (b _) Â.1 Â.2 (b _) φ Φ
          Ã.1 Ã.2 (b _) (c _) (J _ _) Ú
        refine ⟨fun _ => À, ?_, ?_, s, ?_, ?_, ?_⟩
        · intro i hi; rw [show i = 0 by omega]; exact Δ
        · intro i₁ hi₁ i₂ hi₂ Æ; omega
        · intro i hi μ
          have Ü : i = 0 := by omega
          subst Ü
          have K : a À 0 μ = T1 := by
            dsimp [a, T1]
            by_cases h0 : 0 < len 0
            · simp [h0]
            · have Ù : L ≠ 2 := fun h2 => h0 (ν h2)
              have Ö : 0 + 1 < L - 1 := by omega
              simp [h0, Ö]
          simpa [K] using Ω
        · intro i hi θ; omega
        · intro Ξ; omega
      · obtain ⟨z, γ, δ, s, C, M, _⟩ := æ (by omega) (by omega)
        set avoid := (Finset.range k).image z
        have g : avoid.card ≤ L :=
          (Finset.card_image_le.trans (Finset.card_range k).le).trans (by omega)
        have ξ : (parts (w (L - 1))).card * η ≤ ((r (z 0)).card : ℝ) :=
          (o (w (L - 1)) (w (L - 1))).1.trans s.le
        have κ : ∀ i (hi : i + 1 < L), (parts (w' i)).card * η ≤ ((a (z 0) i hi).card : ℝ) := by
          intro i hi
          dsimp [a]
          split_ifs with Á h2
          · exact V _ _
          · exact J _ _
          · have heq : w (L - 1) = w' i := by
              have Ξ : i + 1 = L - 1 := by omega
              rw [← Ξ, ← β i hi]
            rw [← heq]
            exact ξ
        have Ä : w' (k - 1) = w k := by
          simpa [show k - 1 + 1 = k by omega] using β (k - 1) (by omega)
        have τ : R.Adj (w k) (w (k - 1)) := by
          have := B (k - 1) (by omega)
          rw [Ä] at this
          exact this.symm
        have f := Í (w k) (w (k - 1)) τ
        have T : r (z 0) ⊆ parts (w (L - 1)) := Finset.inter_subset_right.trans (c _)
        have Ç : ∃ zk : Fin N,
            zk ∈ e (w k) ∧ zk ∉ avoid ∧
            (if 0 < len (k - 1) then
              (d - η) * ((ζ (w (k - 1))).card : ℝ) < ((G.neighborFinset zk ∩ ζ (w (k - 1))).card : ℝ)
            else G.Adj (z (k - 1)) zk) ∧
            (∀ hk1L : k + 1 < L,
              (d - η) * ((a (z 0) k hk1L).card : ℝ) <
                ((G.neighborFinset zk ∩ a (z 0) k hk1L).card : ℝ)) ∧
            (k = L - 1 → G.Adj zk (z 0)) := by
          by_cases hlen_prev : 0 < len (k - 1)
          · by_cases hk1L : k + 1 < L
            · have m := Í (w k) (w' k) (B k Ð)
              have Ì : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ (e (w k)).card := by
                have χ : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr g
                linarith only [χ, I (w k)]
              obtain ⟨zk, O, p, S, q⟩ := exists_good_two G hη (c (w k))
                (b _) f.1 f.2 (b _) (D _) (H _ _)
                m.1 m.2 (b _) (α (z 0) k hk1L) (κ k hk1L) Ì
              refine ⟨zk, O, p, by simp [hlen_prev, S], fun _ => q, fun h => by omega⟩
            · have A : k = L - 1 := by omega
              have Y : r (z 0) ⊆ parts (w k) := by rw [A]; exact T
              have Ì : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ ((r (z 0)).card : ℝ) := by
                have χ : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr g
                have Ψ := (o (w (L - 1)) (w k)).2
                rw [A] at Ψ ⊢
                linarith only [χ, Ψ, s]
              obtain ⟨zk, O, p, S, _⟩ := exists_good_two G hη Y
                (b _) f.1 f.2 (b _) (D _) (H _ _)
                f.1 f.2 (b _) (D _) (H _ _) Ì
              have n : zk ∈ e (w k) := by rw [A]; exact (Finset.mem_inter.mp O).2
              have ε : G.Adj zk (z 0) :=
                ((G.mem_neighborFinset (z 0) zk).mp (Finset.mem_inter.mp O).1).symm
              exact ⟨zk, n, p, by simp [hlen_prev, S], fun h => (hk1L h).elim, fun _ => ε⟩
          · have y : k - 1 + 1 < L := by omega
            have l := C (k - 1) (by omega) y
            by_cases hk1L : k + 1 < L
            · have E : k - 1 + 1 < L - 1 := by omega
              have K : a (z 0) (k - 1) y = e (w k) := by
                simp only [a, hlen_prev, ↓reduceIte, E, Ä]
              rw [K] at l
              set P := G.neighborFinset (z (k - 1)) ∩ e (w k)
              have Y : P ⊆ parts (w k) := Finset.inter_subset_right.trans (c _)
              have Ì : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ (P.card : ℝ) := by
                have χ : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr g
                have Ψ := (o (w k) (w k)).2
                linarith only [χ, Ψ, l]
              have m := Í (w k) (w' k) (B k Ð)
              obtain ⟨zk, O, p, q, _⟩ := exists_good_two G hη Y
                (b _) m.1 m.2 (b _) (α (z 0) k hk1L) (κ k hk1L)
                m.1 m.2 (b _) (α (z 0) k hk1L) (κ k hk1L) Ì
              have n : zk ∈ e (w k) := (Finset.mem_inter.mp O).2
              have Q : G.Adj (z (k - 1)) zk := (G.mem_neighborFinset (z (k - 1)) zk).mp (Finset.mem_inter.mp O).1
              exact ⟨zk, n, p, by simp [hlen_prev, Q], fun _ => q, fun h => by omega⟩
            · have A : k = L - 1 := by omega
              have E : ¬ (k - 1 + 1 < L - 1) := by omega
              have K : a (z 0) (k - 1) y = r (z 0) := by
                simp only [a, hlen_prev, ↓reduceIte, E]
              rw [K] at l
              set P := G.neighborFinset (z (k - 1)) ∩ r (z 0)
              have Ô : avoid.card < P.card := by
                have Á : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr g
                have h2 : (L : ℝ) < (d - η) * ((d - η) * ((e (w (L - 1))).card : ℝ)) := by
                  have ß := Z (w (L - 1)) (w k)
                  have ä : (0 : ℝ) < 2 * ((parts (w k)).card : ℝ) * η := by
                    have := b (w k)
                    positivity
                  linarith only [ß, ä]
                have h3 : (d - η) * ((d - η) * ((e (w (L - 1))).card : ℝ)) <
                    (d - η) * ((r (z 0)).card : ℝ) := by
                  have Û : 0 < d - η := by
                    have Ñ := (o (w (L - 1)) (w (L - 1))).1
                    have È : (0 : ℝ) < (parts (w (L - 1))).card * η := by
                      have := b (w (L - 1)); positivity
                    have É : (0 : ℝ) ≤ (e (w (L - 1))).card := Nat.cast_nonneg _
                    nlinarith only [Ñ, È, É]
                  exact mul_lt_mul_of_pos_left s Û
                exact_mod_cast (Á.trans_lt (h2.trans h3)).trans l
              have Ò : (P \ avoid).Nonempty := Finset.card_pos.mp (by
                have : P.card ≤ (P \ avoid).card + avoid.card := by
                  calc P.card ≤ ((P \ avoid) ∪ avoid).card := card_le_card (fun x å => by
                        by_cases h : x ∈ avoid
                        · exact mem_union_right _ h
                        · exact mem_union_left _ (mem_sdiff.mpr ⟨å, h⟩))
                    _ ≤ (P \ avoid).card + avoid.card := card_union_le _ _
                omega)
              obtain ⟨zk, Ë⟩ := Ò
              rw [mem_sdiff] at Ë
              have ι := Finset.mem_inter.mp Ë.1
              have W := Finset.mem_inter.mp ι.2
              have n : zk ∈ e (w k) := by rw [A]; exact W.2
              have Q : G.Adj (z (k - 1)) zk := (G.mem_neighborFinset (z (k - 1)) zk).mp ι.1
              have ε : G.Adj zk (z 0) := ((G.mem_neighborFinset (z 0) zk).mp W.1).symm
              exact ⟨zk, n, Ë.2, by simp [hlen_prev, Q], fun h => (hk1L h).elim, fun _ => ε⟩
        obtain ⟨zk, n, p, ρ, q, σ⟩ := Ç
        let X : ℕ → Fin N := fun i => if i = k then zk else z i
        have ω : X 0 = z 0 := if_neg (by omega : (0 : ℕ) ≠ k)
        refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases θ : i = k
          · subst θ; dsimp only [X]; rw [if_pos rfl]; exact n
          · dsimp only [X]; rw [if_neg θ]; exact γ i (by omega)
        · intro i₁ hi₁ i₂ hi₂ Æ
          by_cases Á : i₁ = k <;> by_cases h2 : i₂ = k
          · exact (Æ (Á.trans h2.symm)).elim
          · subst Á; dsimp only [X]; rw [if_pos rfl, if_neg h2]
            intro heq
            exact p (Finset.mem_image.mpr ⟨i₂, mem_range.mpr (by omega), heq.symm⟩)
          · subst h2; dsimp only [X]; rw [if_neg Á, if_pos rfl]
            intro heq
            exact p (Finset.mem_image.mpr ⟨i₁, mem_range.mpr (by omega), heq⟩)
          · dsimp only [X]; rw [if_neg Á, if_neg h2]
            exact δ i₁ (by omega) i₂ (by omega) Æ
        · rw [ω]; exact s
        · intro i hi μ
          rw [ω]
          by_cases θ : i = k
          · subst θ
            have Λ : X i = zk := by dsimp [X]; exact if_pos rfl
            rw [Λ]; exact q μ
          · have Ê : X i = z i := by dsimp [X]; exact if_neg θ
            rw [Ê]; exact C i (by omega) μ
        · intro i hi θ
          by_cases hkeq : i = k
          · subst hkeq
            have Λ : X i = zk := by dsimp [X]; exact if_pos rfl
            have Ó : X (i - 1) = z (i - 1) := by dsimp [X]; exact if_neg (by omega : i - 1 ≠ i)
            rw [Λ, Ó]; exact ρ
          · have Ï : i - 1 ≠ k := by omega
            have Ê : X i = z i := by dsimp [X]; exact if_neg hkeq
            have à : X (i - 1) = z (i - 1) := by dsimp [X]; exact if_neg Ï
            rw [Ê, à]; exact M i hi (by omega)
        · intro á
          have A : k = L - 1 := by omega
          subst A
          rw [ω]
          simp only [X, if_pos rfl]; exact σ rfl
  obtain ⟨z, γ, δ, s, C, M, Θ⟩ := Å L (by omega) le_rfl
  refine ⟨z, γ, δ, ?_, M, Θ rfl⟩
  intro i hi
  have h := C i (by omega) hi
  dsimp [a, r] at h
  split_ifs at h ⊢ <;> exact h

end MatchingEmbedding

open MatchingEmbedding

set_option maxHeartbeats 800000 in
theorem connected_matching_cycle_embedding :
  ∀ (d δ : ℝ), 0 < d → 0 < δ → δ < 1 →
    ∃ η > (0 : ℝ), ∀ (t : ℕ), ∃ m₀ : ℕ,
      ∀ (N n m k : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (parts : Fin t → Finset (Fin N)) (R : SimpleGraph (Fin t)) (M : R.Subgraph),
        Even n → 4 ≤ n → 1 ≤ k → m₀ ≤ m → (n : ℝ) ≤ (1 - δ) * (2 * (k : ℝ) * (m : ℝ)) →
        Pairwise (fun i j => Disjoint (parts i) (parts j)) →
        (∀ i : Fin t, m ≤ (parts i).card ∧ (parts i).card ≤ m + 1) →
        (∀ u v : Fin t, R.Adj u v →
          G.IsUniform η (parts u) (parts v) ∧ (d : ℝ) ≤ (G.edgeDensity (parts u) (parts v) : ℝ)) →
        M.IsMatching → 2 * k ≤ M.verts.ncard →
        (∀ u ∈ M.verts, ∀ v ∈ M.verts, R.Reachable u v) →
        (cycleGraph n).IsContained G := by
  intro d δ Ļ hδ0 hδ1
  let d' : ℝ := min d 1
  have Ê : 0 < d' := lt_min Ļ zero_lt_one
  have ù : d' ≤ 1 := min_le_right d 1
  have ŋ : d' ≤ d := min_le_left d 1
  let η : ℝ := min (d' / 4) (min (δ / 16) (d' ^ 2 * δ / 256))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_d' : η ≤ d' / 4 := min_le_left _ _
  have hη_δ : η ≤ δ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_sq : η ≤ d' ^ 2 * δ / 256 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, fun t => ?_⟩
  let m₀ : ℕ := Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) + 32
  refine ⟨m₀, fun N n m k G _ parts R M Ĕ Ŀ Ľ Ō hm₀ ξ A Ĺ ő į ì => ?_⟩
  classical
  have Č : 32 ≤ m := le_trans (by omega : 32 ≤ m₀) Ō
  have Ã : 0 < m := by omega
  have l : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Ã
  have O : ∀ i : Fin t, 0 < (parts i).card := fun i =>
    lt_of_lt_of_le Ã (A i).1
  have ï : 2 * k ≤ M.verts.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨edges, Z, F, _, Θ⟩ :=
    extract_matching_pairs M ő k M.verts.toFinset
      (fun x ō => Set.mem_toFinset.mp ō)
      (fun x ō y Ŋ => Set.mem_toFinset.mpr (M.edge_vert Ŋ.symm))
      ï
  have À : ∃ u v : Fin t, R.Adj u v := by
    have ψ : edges ≠ [] := by intro h; simp [h] at Z; omega
    obtain ⟨⟨u, v⟩, rest, h⟩ := List.exists_cons_of_ne_nil ψ
    exact ⟨u, v, M.adj_sub (F (u, v) (by simp [h]))⟩
  have œ : d ≤ 1 := by
    obtain ⟨u, v, Ě⟩ := À
    have C := (Ĺ u v Ě).2
    have h2 : (G.edgeDensity (parts u) (parts v) : ℝ) ≤ 1 := by
      exact_mod_cast SimpleGraph.edgeDensity_le_one G (parts u) (parts v)
    linarith
  have ē : η < d := by linarith
  have f : 3 / 4 * d' ≤ d - η := by linarith
  have hη_d1 : η ≤ d' / 256 := by
    have C : d' ^ 2 * δ / 256 ≤ d' * 1 / 256 := by nlinarith
    linarith
  have hη_δd : η ≤ d' * δ / 256 := by
    have C : d' ^ 2 * δ / 256 ≤ d' * δ / 256 := by nlinarith
    linarith
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have ĝ :
      256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) +
        32 / δ + 32 / (d' * δ) ≤ (m : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have h : m₀ ≤ m := Ō
    dsimp only [m₀] at h
    exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) h)
  have Ğ : (0 : ℝ) ≤ (t : ℝ) / (1 - δ) := by positivity
  have Ď : (0 : ℝ) ≤ 256 * (t : ℝ) / (d' ^ 2 * δ) := by positivity
  have hδNonneg : (0 : ℝ) ≤ 32 / δ := by positivity
  have hdδNonneg : (0 : ℝ) ≤ 32 / (d' * δ) := by positivity
  have è : (t : ℝ) / (1 - δ) ≤ (m : ℝ) := by linarith
  have χ : 256 * (t : ℝ) / (d' ^ 2 * δ) ≤ (m : ℝ) := by linarith
  have hm_δ : 32 / δ ≤ (m : ℝ) := by linarith
  have hm_dδ : 32 / (d' * δ) ≤ (m : ℝ) := by linarith
  have Õ : ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ (n : ℝ) ≤ (1 - δ) * (2 * (r : ℝ) * (m : ℝ)) ∧
      (2 ≤ r → (1 - δ) * (2 * ((r - 1 : ℕ) : ℝ) * (m : ℝ)) < (n : ℝ)) := by
    let S : Finset ℕ := (Finset.Icc (1 : ℕ) k).filter (fun j => (n : ℝ) ≤ (1 - δ) * (2 * (j : ℝ) * (m : ℝ)))
    have ľ : k ∈ S := mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Ľ, le_rfl⟩, hm₀⟩
    have Ċ : S.Nonempty := ⟨k, ľ⟩
    let r := S.min' Ċ
    have Ń : r ∈ S := Finset.min'_mem S Ċ
    have â := mem_filter.mp Ń
    have á := Finset.mem_Icc.mp â.1
    refine ⟨r, á.1, á.2, â.2, fun ī => ?_⟩
    by_contra! ρ
    have þ : r - 1 ∈ S := mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ρ⟩
    have := Finset.min'_le S (r - 1) þ
    omega
  obtain ⟨r, ł, ń, ŗ, ü⟩ := Õ
  set E := edges.take r
  have Â : E.length = r := by rw [List.length_take, Z]; exact min_eq_left ń
  have É : E ≠ [] := List.ne_nil_of_length_pos (by omega)
  have Á : ∀ p ∈ E, R.Adj p.1 p.2 := fun p Ī =>
    M.adj_sub (F p (List.mem_of_mem_take Ī))
  have μ : (E.flatMap (fun p => [p.1, p.2])).Nodup := by
    have C : E.flatMap (fun p => [p.1, p.2]) <+: edges.flatMap (fun p => [p.1, p.2]) :=
      (List.take_prefix r edges).flatMap (fun p => [p.1, p.2])
    exact Θ.sublist C.sublist
  have ν : ∀ p ∈ E, ∀ q ∈ E, R.Reachable p.1 q.1 := fun p Ī q Ř =>
    ì p.1 (M.edge_vert (F p (List.mem_of_mem_take Ī)))
      q.1 (M.edge_vert (F q (List.mem_of_mem_take Ř)))
  obtain ⟨W, κ, đ, ð, Ć, ò, ą, ĺ, Ý, ê, Ü, ñ, È⟩ :=
    build_closed_walk E É Á μ ν
  rw [Â] at ê Ü ñ
  set L := W.length
  have Ģ : L ≤ n := by
    rcases eq_or_lt_of_le ł with rfl | ī
    · have : L = 2 := Ü rfl
      omega
    · have Ŕ := ü ī
      have ğ : 2 * (1 - δ) * (m : ℝ) < (n : ℝ) := by
        have C : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
        nlinarith
      have Ň : (t : ℝ) ≤ (1 - δ) * (m : ℝ) := by linarith [(div_le_iff₀ h1mδ).mp è]
      have Ő : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast Ý
      have å : (L : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast å.le
  obtain ⟨P, ĩ⟩ := Ĕ
  obtain ⟨Ψ, ġ⟩ := ą
  set D := P - Ψ
  have ŀ : n = L + 2 * D := by omega
  set B := Nat.floor ((1 - δ) * (m : ℝ))
  have ď : D ≤ r * B := by
    have ķ : (1 - δ) * (m : ℝ) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have C : (D : ℝ) + (r : ℝ) ≤ (P : ℝ) := by
      have : Ψ ≥ r := by omega
      exact_mod_cast (by omega : D + r ≤ P)
    have h2 : (P : ℝ) ≤ (1 - δ) * (r : ℝ) * (m : ℝ) := by
      have Ŏ : (n : ℝ) = 2 * (P : ℝ) := by exact_mod_cast (by omega : n = 2 * P)
      linarith
    have h3 : (1 - δ) * (r : ℝ) * (m : ℝ) < (r : ℝ) * ((B : ℝ) + 1) := by
      have Ņ : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      nlinarith
    have Ĳ : (D : ℝ) < (r : ℝ) * (B : ℝ) := by linarith
    have ĳ : D < r * B := by exact_mod_cast Ĳ
    exact ĳ.le
  set Ò := assignList B W D
  obtain ⟨τ, φ, Ö, α⟩ := assignList_props B W D (ñ ▸ ď)
  have Q : Ò.length = L := τ
  let len : ℕ → ℕ := fun i => if h : i < L then Ò[i]'(τ ▸ h) else 0
  have ß : len (L - 1) = 0 := by
    simp only [len, dif_pos (by omega : L - 1 < L)]
    refine α (L - 1) (by omega) ?_
    have C := ò κ
    rwa [List.getLast_eq_getElem κ] at C
  have ä : L = 2 → 0 < len 0 := by
    intro Ġ
    have ħ : len 1 = 0 := by simpa [Ġ] using ß
    have Ĝ : Ψ = 1 := by omega
    have Į : 0 < D := by omega
    have ņ : len 0 + len 1 = D := by
      have Φ := sum_range_eq_list_sum Ò len (fun i hi => by
        have ĕ : i < L := Q ▸ hi
        simp [len, ĕ])
      rw [Q, Ġ, φ] at Φ
      simpa [Finset.sum_range_succ] using Φ
    omega
  set q := Nat.ceil (δ / 8 * (m : ℝ))
  have ω : δ / 8 * (m : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have Ø : (q : ℝ) < δ / 8 * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have ε : 2 * q ≤ m := by
    have C : (2 * q : ℝ) < δ / 4 * (m : ℝ) + 2 := by linarith only [Ø]
    have h2 : δ / 4 * (m : ℝ) + 2 ≤ 1 / 4 * (m : ℝ) + 2 := by nlinarith only [hδ1, l]
    have h3 : (1 / 4 * (m : ℝ) + 2 : ℝ) ≤ (m : ℝ) := by
      have : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Č
      linarith only [this]
    exact_mod_cast (C.trans_le (h2.trans h3)).le
  have Î : ∀ i : Fin t, ∃ β θ b : Finset (Fin N),
      β ⊆ parts i ∧ θ ⊆ parts i ∧ b ⊆ parts i ∧
      Disjoint β θ ∧ Disjoint β b ∧ Disjoint θ b ∧
      β.card = q ∧ θ.card = q ∧ b.card = (parts i).card - 2 * q :=
    fun i => split_cluster (parts i) q (ε.trans (A i).1)
  choose β θ b X I e ģ Đ ĸ J ι K using Î
  set c := Nat.ceil ((m + 1 : ℝ) * η)
  have Ē : (m + 1 : ℝ) * η ≤ (c : ℝ) := Nat.le_ceil _
  have ö : (c : ℝ) < (m + 1 : ℝ) * η + 1 := Nat.ceil_lt_add_one (by positivity)
  have o : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Ã
    linarith only [this]
  have g : ∀ i : Fin t, ((parts i).card : ℝ) ≤ (m : ℝ) + 1 := fun i => by
    exact_mod_cast (A i).2
  have Ξ : ∀ i : Fin t, ((parts i).card : ℝ) * η ≤ (c : ℝ) := fun i =>
    (mul_le_mul_of_nonneg_right (g i) hη.le).trans Ē
  have h_m1η_q : (m + 1 : ℝ) * η ≤ (q : ℝ) := by
    have C : (m + 1 : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) := mul_le_mul o hη_δ hη.le (by positivity)
    linarith only [C, ω]
  have î : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((β i).card : ℝ) := fun i j => by
    rw [J i]
    exact (mul_le_mul_of_nonneg_right (g j) hη.le).trans h_m1η_q
  have Å : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((θ i).card : ℝ) := fun i j => by
    rw [ι i]
    exact (mul_le_mul_of_nonneg_right (g j) hη.le).trans h_m1η_q
  have Λ : ∀ i : Fin t, (m : ℝ) / 2 ≤ ((b i).card : ℝ) := fun i => by
    have ó : m - 2 * q ≤ (b i).card := by rw [K i]; exact Nat.sub_le_sub_right (A i).1 _
    have ô : (m : ℝ) - 2 * (q : ℝ) ≤ ((b i).card : ℝ) := by
      have : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub ε]; push_cast; rfl
      rw [← this]; exact_mod_cast ó
    have İ : 2 * (q : ℝ) ≤ δ / 4 * (m : ℝ) + 2 := by linarith only [Ø]
    have Ą : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Č
    nlinarith only [ô, İ, Ą, hδ1, hδ0]
  have V : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((b i).card : ℝ) := fun i j => by
    have C : ((parts j).card : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) :=
      mul_le_mul ((g j).trans o) hη_δ hη.le (by positivity)
    have h2 : 2 * (m : ℝ) * (δ / 16) ≤ (m : ℝ) / 2 := by nlinarith only [hδ1, l]
    exact C.trans (h2.trans (Λ i))
  have Y : ∀ i j₁ j₂ : Fin t,
      3 * ((max (parts j₁).card (parts j₂).card : ℝ) * η + 1) ≤ (d - η) * ((b i).card : ℝ) := by
    intro i j₁ j₂
    have Ĩ : (max (parts j₁).card (parts j₂).card : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast max_le (A j₁).2 (A j₂).2
    have C : 3 * ((max (parts j₁).card (parts j₂).card : ℝ) * η + 1) ≤ 3 * (2 * (m : ℝ) * (d' / 256) + 1) := by
      have : (max (parts j₁).card (parts j₂).card : ℝ) * η ≤ 2 * (m : ℝ) * (d' / 256) :=
        mul_le_mul (Ĩ.trans o) hη_d1 hη.le (by positivity)
      linarith only [this]
    have h2 : (32 : ℝ) ≤ d' * (m : ℝ) := by
      have ļ := (div_le_iff₀ (by positivity : 0 < d' * δ)).mp hm_dδ
      have ρ : d' * δ * (m : ℝ) ≤ d' * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Ê.le hδ1.le) l.le
      linarith only [ļ, ρ, show (m : ℝ) * (d' * δ) = d' * δ * (m : ℝ) by ring]
    have h3 : 3 * (2 * (m : ℝ) * (d' / 256) + 1) ≤ 3 / 8 * (d' * (m : ℝ)) := by
      have heq : 3 * (2 * (m : ℝ) * (d' / 256) + 1) = 3 / 128 * (d' * (m : ℝ)) + 3 := by ring
      rw [heq]
      linarith only [h2]
    have Ĳ : 3 / 8 * (d' * (m : ℝ)) ≤ (d - η) * ((b i).card : ℝ) := by
      have Œ := Λ i
      nlinarith only [Œ, f, Ê, l]
    exact C.trans (h3.trans Ĳ)
  have õ : ∀ i : Fin t, (c : ℝ) ≤ (d - η) * ((b i).card : ℝ) := fun i => by
    have C : (c : ℝ) ≤ 3 * ((max (parts i).card (parts i).card : ℝ) * η + 1) := by
      have Ę : (m : ℝ) ≤ (parts i).card := by exact_mod_cast (A i).1
      have ğ : (m + 1 : ℝ) * η ≤ 2 * ((parts i).card : ℝ) * η := by
        nlinarith only [o, Ę, hη]
      simp only [max_self]
      linarith only [ö, ğ]
    exact C.trans (Y i i i)
  have Ĥ : d' ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ ù Ê.le ù
  have Ô : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ (d - η) * ((θ i).card : ℝ) := by
    intro i j
    rw [ι i]
    have C : ((parts j).card : ℝ) * η ≤ 2 * (m : ℝ) * (d' * δ / 256) :=
      mul_le_mul ((g j).trans o) hη_δd hη.le (by positivity)
    have h2 : 2 * (m : ℝ) * (d' * δ / 256) ≤ (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      have Þ : 0 ≤ d' * δ * (m : ℝ) := by positivity
      linarith only [Þ, show 2 * (m : ℝ) * (d' * δ / 256) = (1 / 128) * (d' * δ * (m : ℝ)) by ring,
        show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = (3 / 32) * (d' * δ * (m : ℝ)) by ring]
    have h3 : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
      mul_le_mul f ω (by positivity) (by linarith only [f, Ê])
    exact C.trans (h2.trans h3)
  have Ó : ∀ i : Fin t, (L : ℝ) + 2 * ((parts i).card : ℝ) * η ≤ ((β i).card : ℝ) := by
    intro i
    rw [J i]
    have Æ : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast Ý
    have U : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have C := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp χ
      linarith only [C, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η' : 2 * ((parts i).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have ρ := (g i).trans o
      have C := mul_le_mul ρ hη_sq hη.le (by positivity)
      linarith only [C, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have ı : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤ δ / 8 * (m : ℝ) := by
      have hδm0 : 0 ≤ δ * (m : ℝ) := by positivity
      have ę : d' ^ 2 * (δ * (m : ℝ)) ≤ 1 * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_right Ĥ hδm0
      linarith only [ę, hδm0, show d' ^ 2 * δ * (m : ℝ) = d' ^ 2 * (δ * (m : ℝ)) by ring]
    linarith only [Æ, U, h2η', ı, ω]
  have Ç : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ (d - η) * ((β i).card : ℝ) ∧
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * ((β i).card : ℝ) := by
    intro i j
    rw [J i]
    have Æ : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast Ý
    have U : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have C := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp χ
      linarith only [C, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η : 2 * ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have ρ := (g j).trans o
      have C := mul_le_mul ρ hη_sq hη.le (by positivity)
      linarith only [C, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have h1η : ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have ρ := (g j).trans o
      have C := mul_le_mul ρ hη_sq hη.le (by positivity)
      linarith only [C, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have Û : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
      mul_le_mul f ω (by positivity) (by linarith only [f, Ê])
    have Ì : d' ^ 2 * δ * (m : ℝ) ≤ d' * δ * (m : ℝ) := by
      have hδm0 : 0 ≤ δ * (m : ℝ) := by positivity
      have ę : d' ^ 2 ≤ d' := by rw [sq]; exact mul_le_of_le_one_left Ê.le ù
      have C := mul_le_mul_of_nonneg_right ę hδm0
      linarith only [C, show d' ^ 2 * (δ * (m : ℝ)) = d' ^ 2 * δ * (m : ℝ) by ring,
        show d' * (δ * (m : ℝ)) = d' * δ * (m : ℝ) by ring]
    have Þ : 0 ≤ d' * δ * (m : ℝ) := by positivity
    have Ĵ : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤
        (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      linarith only [Ì, Þ, show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = 3 / 32 * (d' * δ * (m : ℝ)) by ring]
    have ŏ : d' ^ 2 * δ * (m : ℝ) / 128 ≤ (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      linarith only [Ì, Þ, show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = 3 / 32 * (d' * δ * (m : ℝ)) by ring]
    exact ⟨h1η.trans (ŏ.trans Û), by linarith only [Æ, U, h2η, Ĵ, Û]⟩
  have Ω : ∀ i j : Fin t,
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * ((d - η) * ((β i).card : ℝ)) := by
    intro i j
    rw [J i]
    have Æ : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast Ý
    have U : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have C := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp χ
      linarith only [C, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η : 2 * ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have ρ := (g j).trans o
      have C := mul_le_mul ρ hη_sq hη.le (by positivity)
      linarith only [C, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have Û : (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) ≤ (d - η) * ((d - η) * (q : ℝ)) := by
      have Ł : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
        mul_le_mul f ω (by positivity) (by linarith only [f, Ê])
      exact mul_le_mul f Ł (by positivity) (by linarith only [f, Ê])
    have Ĵ : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤
        (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) := by
      have à : 0 ≤ d' ^ 2 * δ * (m : ℝ) := by positivity
      linarith only [à, show (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) = 9 / 128 * (d' ^ 2 * δ * (m : ℝ)) by ring]
    linarith only [Æ, U, h2η, Ĵ, Û]
  let w : ℕ → Fin t := fun i => if h : i < L then W[i].1 else (W.head κ).1
  let w' : ℕ → Fin t := fun i => if h : i < L then W[i].2.1 else (W.head κ).1
  have Ä : ∀ i (hi : i < L), R.Adj (w i) (w' i) := fun i hi => by
    simp only [w, w', dif_pos hi]
    exact đ W[i] (List.getElem_mem hi)
  have ĉ : ∀ i (hi : i + 1 < L), w' i = w (i + 1) := fun i hi => by
    simp only [w', w, dif_pos (by omega : i < L), dif_pos hi]
    exact List.isChain_iff_getElem.mp ð i hi
  have ā : w' (L - 1) = w 0 := by
    simp only [w', w, dif_pos (by omega : L - 1 < L), dif_pos (by omega : 0 < L)]
    have C := Ć κ
    rwa [List.getLast_eq_getElem κ, List.head_eq_getElem κ] at C
  obtain ⟨z, ã, ζ, Ă, Ï, ă⟩ :=
    embed_tour_vertices G hη parts R O Ĺ β θ b
      X I e î Å V
      L w w' Ä ĉ ā len ß ĺ ä Ó Ç Ω
  have hℓ_bound : ∀ i (hi : i < L), len i ≤ min ((b (w' i)).card - c) (b (w i)).card - 2 * c := by
    intro i hi
    have Ħ : len i ≤ B := by
      simp only [len, dif_pos hi]
      exact Ö i hi
    have ë : (B : ℝ) ≤ (1 - δ) * (m : ℝ) := Nat.floor_le (by positivity)
    have ø : (c : ℝ) < 2 * (m : ℝ) * (δ / 16) + 1 := by
      have : (m + 1 : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) := mul_le_mul o hη_δ hη.le (by positivity)
      linarith only [this, ö]
    have ý : (q : ℝ) < δ / 8 * (m : ℝ) + 1 := Ø
    have ĵ : (m : ℝ) - 2 * (q : ℝ) ≤ ((b (w i)).card : ℝ) := by
      have ó : m - 2 * q ≤ (b (w i)).card := by
        rw [K (w i)]; exact Nat.sub_le_sub_right (A (w i)).1 _
      have ô : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub ε]; push_cast; rfl
      rw [← ô]; exact_mod_cast ó
    have Ķ : (m : ℝ) - 2 * (q : ℝ) ≤ ((b (w' i)).card : ℝ) := by
      have ó : m - 2 * q ≤ (b (w' i)).card := by
        rw [K (w' i)]; exact Nat.sub_le_sub_right (A (w' i)).1 _
      have ô : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub ε]; push_cast; rfl
      rw [← ô]; exact_mod_cast ó
    have Ą : (32 : ℝ) ≤ δ * (m : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hm_δ
      linarith only [this]
    have C : (len i : ℝ) ≤ (1 - δ) * (m : ℝ) := (Nat.cast_le.mpr Ħ).trans ë
    have h2 : (1 - δ) * (m : ℝ) ≤ ((b (w' i)).card : ℝ) - 3 * (c : ℝ) := by
      nlinarith only [Ķ, ø, ý, Ą, hδ0, hδ1, l]
    have h3 : (1 - δ) * (m : ℝ) ≤ ((b (w i)).card : ℝ) - 3 * (c : ℝ) := by
      nlinarith only [ĵ, ø, ý, Ą, hδ0, hδ1, l]
    have ŕ : len i ≤ (b (w' i)).card - 3 * c := by
      have : (len i : ℝ) + 3 * (c : ℝ) ≤ ((b (w' i)).card : ℝ) := by linarith only [C, h2]
      have : len i + 3 * c ≤ (b (w' i)).card := by exact_mod_cast this
      omega
    have Ŗ : len i ≤ (b (w i)).card - 3 * c := by
      have : (len i : ℝ) + 3 * (c : ℝ) ≤ ((b (w i)).card : ℝ) := by linarith only [C, h3]
      have : len i + 3 * c ≤ (b (w i)).card := by exact_mod_cast this
      omega
    omega
  have T : ∀ i : ℕ, i < L →
      ∃ γ : List (Fin N),
        γ ≠ [] ∧
        γ.length = 2 * len i + 1 ∧
        (∀ h : γ ≠ [], γ.head h = z i) ∧
        (∀ h : γ ≠ [], G.Adj (γ.getLast h) (z ((i + 1) % L))) ∧
        γ.Nodup ∧
        γ.IsChain G.Adj ∧
        (0 < len i → γ.toFinset ⊆ insert (z i) (b (w i) ∪ b (w' i) ∪ θ (w i))) ∧
        (len i = 0 → γ = [z i]) := by
    intro i hi
    by_cases hli : 0 < len i
    · have ç : i + 1 < L := by
        by_contra! hge
        have : i = L - 1 := by omega
        subst this
        omega
      have Í : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt ç
      have Ð := Ă i ç
      simp only [hli, ↓reduceIte] at Ð
      have Ñ := Ï (i + 1) (by omega) ç
      simp only [show i + 1 - 1 = i by omega, hli, ↓reduceIte] at Ñ
      have í := Ĺ (w i) (w' i) (Ä i hi)
      obtain ⟨γ, ψ, ć, ú, û, é, æ, Ĉ⟩ :=
        bridge_segment G hη ē (X (w i)) (I (w i)) (e (w i)) (e (w' i))
          (ξ (R.ne_of_adj (Ä i hi))) (ģ (w i)) (Đ (w i)) (ĸ (w i))
          í.1 í.2 (O (w i)) (O (w' i)) c
          (Ξ (w i)) (Ξ (w' i))
          (õ (w i)) (Å (w i) (w i)) (V (w i) (w i)) (V (w' i) (w' i))
          (ã i hi) Ð Ñ (Ô (w i) (w i)) (Y (w' i) (w i) (w' i))
          (len i) hli (hℓ_bound i hi)
      refine ⟨γ, ψ, ć, ú, ?_, é, æ, fun _ => Ĉ, fun h => by omega⟩
      rw [Í]
      exact û
    · have ċ : len i = 0 := by omega
      refine ⟨[z i], by simp, by simp [ċ], fun _ => rfl, ?_, List.nodup_singleton _, List.isChain_singleton _, fun h => by omega, fun _ => rfl⟩
      intro _
      simp only [List.getLast_singleton]
      by_cases ç : i + 1 < L
      · have Í : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt ç
        rw [Í]
        have Ī := Ï (i + 1) (by omega) ç
        simpa [show i + 1 - 1 = i by omega, ċ] using Ī
      · have ĥ : i = L - 1 := by omega
        subst ĥ
        have Í : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
        rw [Í]
        exact ă
  let s : ℕ → List (Fin N) := fun i =>
    if h : i < L then (T i h).choose else []
  have a : ∀ i (hi : i < L),
      s i ≠ [] ∧
      (s i).length = 2 * len i + 1 ∧
      (∀ h : s i ≠ [], (s i).head h = z i) ∧
      (∀ h : s i ≠ [], G.Adj ((s i).getLast h) (z ((i + 1) % L))) ∧
      (s i).Nodup ∧
      (s i).IsChain G.Adj ∧
      (0 < len i → (s i).toFinset ⊆ insert (z i) (b (w i) ∪ b (w' i) ∪ θ (w i))) ∧
      (len i = 0 → s i = [z i]) := by
    intro i hi
    simp only [s, dif_pos hi]
    exact (T i hi).choose_spec
  have σ : ∀ i (hi : i < L), 0 < len i → W[i].2.2 = true := by
    intro i hi à
    by_contra hfalse
    have hf : W[i].2.2 = false := Bool.eq_false_iff.mpr hfalse
    have ś := α i hi hf
    simp only [len, dif_pos hi] at à
    rw [ś] at à
    omega
  have Δ : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → 0 < len i₁ → 0 < len i₂ →
      Disjoint ({w i₁, w' i₁} : Finset (Fin t)) ({w i₂, w' i₂} : Finset (Fin t)) := by
    intro i₁ hi₁ i₂ hi₂ ψ hpos₁ hpos₂
    have Ĭ := σ i₁ hi₁ hpos₁
    have ĭ := σ i₂ hi₂ hpos₂
    simp only [w, w', dif_pos hi₁, dif_pos hi₂]
    rcases lt_or_gt_of_ne ψ with hlt | hlt
    · exact true_indices_disjoint W È i₁ i₂ hi₁ hi₂ hlt Ĭ ĭ
    · exact (true_indices_disjoint W È i₂ i₁ hi₂ hi₁ hlt ĭ Ĭ).symm
  have H : ∀ i₁ < L, ∀ i₂ < L,
      z i₁ ∉ b (w i₂) ∪ b (w' i₂) ∪ θ (w i₂) := by
    intro i₁ hi₁ i₂ hi₂ č
    have Ú : z i₁ ∈ β (w i₁) := ã i₁ hi₁
    have ě := X (w i₁) Ú
    simp only [mem_union] at č
    rcases č with (hB1 | hB2) | hC
    · by_cases heq : w i₁ = w i₂
      · rw [heq] at Ú
        exact Finset.disjoint_left.mp (Đ (w i₂)) Ú hB1
      · exact Finset.disjoint_left.mp (ξ heq) ě (e _ hB1)
    · by_cases heq : w i₁ = w' i₂
      · rw [heq] at Ú
        exact Finset.disjoint_left.mp (Đ (w' i₂)) Ú hB2
      · exact Finset.disjoint_left.mp (ξ heq) ě (e _ hB2)
    · by_cases heq : w i₁ = w i₂
      · rw [heq] at Ú
        exact Finset.disjoint_left.mp (ģ (w i₂)) Ú hC
      · exact Finset.disjoint_left.mp (ξ heq) ě (I _ hC)
  have Ë : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ →
      Disjoint (s i₁).toFinset (s i₂).toFinset := by
    intro i₁ hi₁ i₂ hi₂ ψ
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    by_cases C : 0 < len i₁ <;> by_cases h2 : 0 < len i₂
    · have ÿ := (a i₁ hi₁).2.2.2.2.2.2.1 C hx₁
      have Ā := (a i₂ hi₂).2.2.2.2.2.2.1 h2 hx₂
      rcases Finset.mem_insert.mp ÿ with rfl | hx1' <;>
        rcases Finset.mem_insert.mp Ā with hzx | hx2'
      · exact ζ i₁ hi₁ i₂ hi₂ ψ hzx
      · exact H i₁ hi₁ i₂ hi₂ hx2'
      · exact H i₂ hi₂ i₁ hi₁ (hzx ▸ hx1')
      · have Ļ := Δ i₁ hi₁ i₂ hi₂ ψ C h2
        have hx_in₁ : ∃ u ∈ ({w i₁, w' i₁} : Finset (Fin t)), x ∈ parts u := by
          simp only [mem_union] at hx1'
          rcases hx1' with (h | h) | h
          · exact ⟨w i₁, by simp, e _ h⟩
          · exact ⟨w' i₁, by simp, e _ h⟩
          · exact ⟨w i₁, by simp, I _ h⟩
        have hx_in₂ : ∃ v ∈ ({w i₂, w' i₂} : Finset (Fin t)), x ∈ parts v := by
          simp only [mem_union] at hx2'
          rcases hx2' with (h | h) | h
          · exact ⟨w i₂, by simp, e _ h⟩
          · exact ⟨w' i₂, by simp, e _ h⟩
          · exact ⟨w i₂, by simp, I _ h⟩
        obtain ⟨u, ř, ň⟩ := hx_in₁
        obtain ⟨v, Ś, ŉ⟩ := hx_in₂
        have Ě : u ≠ v := fun h => Finset.disjoint_left.mp Ļ ř (h ▸ Ś)
        exact Finset.disjoint_left.mp (ξ Ě) ň ŉ
    · have ė : len i₂ = 0 := by omega
      have ÿ := (a i₁ hi₁).2.2.2.2.2.2.1 C hx₁
      have Ā := (a i₂ hi₂).2.2.2.2.2.2.2 ė
      rw [Ā] at hx₂
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hx₂
      subst hx₂
      rcases Finset.mem_insert.mp ÿ with hzx | hx1'
      · exact ζ i₂ hi₂ i₁ hi₁ ψ.symm hzx
      · exact H i₂ hi₂ i₁ hi₁ hx1'
    · have Ė : len i₁ = 0 := by omega
      have ÿ := (a i₁ hi₁).2.2.2.2.2.2.2 Ė
      have Ā := (a i₂ hi₂).2.2.2.2.2.2.1 h2 hx₂
      rw [ÿ] at hx₁
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hx₁
      subst hx₁
      rcases Finset.mem_insert.mp Ā with hzx | hx2'
      · exact ζ i₁ hi₁ i₂ hi₂ ψ hzx
      · exact H i₁ hi₁ i₂ hi₂ hx2'
    · have Ė : len i₁ = 0 := by omega
      have ė : len i₂ = 0 := by omega
      rw [List.mem_toFinset, (a i₁ hi₁).2.2.2.2.2.2.2 Ė, List.mem_singleton] at hx₁
      rw [List.mem_toFinset, (a i₂ hi₂).2.2.2.2.2.2.2 ė, List.mem_singleton] at hx₂
      exact ζ i₁ hi₁ i₂ hi₂ ψ (hx₁.symm.trans hx₂)
  have Ù : ∑ i ∈ Finset.range L, (s i).length = n := by
    have C : ∑ i ∈ Finset.range L, (s i).length = ∑ i ∈ Finset.range L, (2 * len i + 1) :=
      Finset.sum_congr rfl fun i hi => (a i (mem_range.mp hi)).2.1
    rw [C, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have h2 : ∑ i ∈ Finset.range L, len i = D := by
      have h3 : ∑ i ∈ Finset.range L, len i = Ò.sum := by
        rw [← Q]
        exact sum_range_eq_list_sum Ò len (fun i hi => by
          have ĕ : i < L := Q ▸ hi
          simp [len, ĕ])
      exact h3.trans φ
    omega
  exact assemble_cycle G Ŀ (by omega) z s
    (fun i hi => (a i hi).1)
    (fun i hi => (a i hi).2.2.1)
    (fun i hi => (a i hi).2.2.2.2.1)
    (fun i hi => (a i hi).2.2.2.2.2.1)
    (fun i hi => (a i hi).2.2.2.1)
    Ë
    Ù

end

section

open Finset SimpleGraph

namespace MatchingStability

theorem eventual_reduced_host_dichotomy
    (α μ δ θ d : ℝ) (p : TransferParameters α μ δ θ d) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * M)),
      ∀ [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c →
      (∃ k, cycleGraph (2 * M) ⊑ c k) ∨
        Nonempty (HostReducedData M c α μ δ θ d) := by
  classical
  have hθ := p.theta_pos
  have hθsmall := p.theta_small
  obtain ⟨η,hη,N⟩ := connected_matching_cycle_embedding d (θ / 4) p.d_pos
    (by positivity) (by linarith)
  choose m₀ hm₀ using N
  let ε : ℝ := min (η / 2)
    (min ((θ / (8 * 2000001)) ^ 2 / 2) (min (θ / 2) 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : 2 * ε ≤ η := by
    have O : ε ≤ η / 2 := min_le_left _ _
    linarith
  have hεsquare : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2 := by
    have O : ε ≤ (θ / (8 * 2000001)) ^ 2 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεθ : 2 * ε ≤ θ := by
    have O : ε ≤ θ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεone : ε ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let l := Nat.ceil (8 * (2000001 + 3 : ℝ) / θ)
  obtain ⟨B,ψ⟩ := CommonRegularity.indexed_simultaneous_equipartition ε hε hεone l
  let w₀ := max 1 ((range (B + 1)).sup m₀)
  let M₀ := max 2 (max B (max (B * w₀) (Nat.ceil ((B : ℝ) / θ))))
  refine ⟨M₀,?_⟩
  intro M γ c _ Θ
  have κ : 2 ≤ M := (le_max_left _ _).trans γ
  have Δ : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans γ)
  have ζ : B * w₀ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans γ))
  have K : Nat.ceil ((B : ℝ) / θ) ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans γ))
  obtain ⟨t,X,ν,τ,parts,T,L,n,x,q,_,j,A⟩ :=
    ψ (4 * M) (by omega) c Θ
  let w := 4 * M / t
  have e : 0 < t := by omega
  have Q : 8 * (2000001 + 3 : ℝ) ≤ θ * t := by
    have Λ : 8 * (2000001 + 3 : ℝ) / θ ≤ (l : ℝ) := Nat.le_ceil _
    have β : (l : ℝ) ≤ t := by exact_mod_cast ν
    have O := (div_le_iff₀ hθ).mp (Λ.trans β)
    nlinarith
  have a : 16 ≤ θ * t := by linarith
  have o : 4 * (t : ℝ) ≤ θ * (4 * M) := by
    have ξ : (B : ℝ) / θ ≤ M :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr K)
    have O := (div_le_iff₀ hθ).mp ξ
    have χ : (t : ℝ) ≤ B := by exact_mod_cast τ
    nlinarith
  have hw₀ : 1 ≤ w₀ := le_max_left _ _
  have hm₀t : m₀ t ≤ w₀ :=
    (le_sup (f := m₀) (mem_range.mpr (by omega))).trans (le_max_right _ _)
  have g : w₀ ≤ w := by
    apply (Nat.le_div_iff_mul_le e).mpr
    have W : w₀ * t ≤ B * w₀ := by nlinarith
    exact W.trans (by omega)
  have Y : 1 ≤ w := hw₀.trans g
  have φ : w * t ≤ 4 * M := Nat.div_mul_le_self _ _
  let R := ReducedMulticoloring.graph c parts (2 * ε) d
  have r : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (R k).Adj u v)).card ≤ q.card :=
    ReducedMulticoloring.missing_sum_le_bad c parts (2 * ε) d p.d_le_third q A
  let D := Nat.ceil (θ * t / (8 * 2000001))
  obtain ⟨H,_,b⟩ := reduced_degree_rounding θ ε t q.card hθ Q hεsquare j
  change (2000001 * D + 3 : ℝ) ≤ θ * t at H
  change q.card ≤ D * D at b
  let s := t / 4 + Nat.ceil (θ * t)
  have U := StabilityNumerics.matching_threshold_embeds (4 * M) t θ hθ
    (by linarith) a (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using o)
  have Φ : 1 ≤ s := U.1
  have G : ((2 * M : ℕ) : ℝ) ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
    have O := U.2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at O ⊢
    convert O using 1 <;> ring
  by_cases hcycle : ∃ k, cycleGraph (2 * M) ⊑ c k
  · exact Or.inl hcycle
  have σ (k : Fin 3) : ¬ HasCM (R k) s := by
    rintro ⟨F,ω,J,z⟩
    apply hcycle
    refine ⟨k,hm₀ t (4 * M) (2 * M) w s (c k) parts (R k) F
      ⟨M,by omega⟩ (by omega) Φ (hm₀t.trans g) G T n ?_ ω J z⟩
    intro u v S
    exact ⟨(S.2.1 k).mono hεη,S.2.2⟩
  obtain ⟨m,h,f,C,O,Ξ,I,ι,E,V,Z,y,_⟩ :=
    nearly_complete_core_classification t D θ hθ hθsmall a H R σ
      (r.trans b)
  have ρ : 4 * m ≤ t := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have i : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t := by
    rw [Nat.cast_sub ρ]
    push_cast
    linarith
  have P : (q.card : ℝ) ≤ θ * (t : ℝ) ^ 2 :=
    j.trans (mul_le_mul_of_nonneg_right hεθ (sq_nonneg _))
  have halt := quantitative_finite_stability_of_noCM C (p.regime O Ξ E)
    (Fintype.card_fin _) y Z
  exact Or.inr ⟨{
    t := t
    t_pos := X
    w := w
    w_pos := Y
    epsilon := ε
    parts := parts
    parts_disjoint := T
    parts_cover := L
    parts_size := n
    parts_nonempty := x
    weight_bound := φ
    host_rounding := o
    irregular := q
    irregular_card := P
    regular := fun u v S j => (A u v S j).1
    m := m
    m_lower := I
    core_embedding := f
    core_colors := C
    core_loss := i
    preserves := V
    alternatives := halt }⟩

end MatchingStability

end

section

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem sum_deficit_of_exceptional_set
    {I : Type*} [DecidableEq I] (S a : Finset I) (f : I → ℝ) (d : ℝ)
    (e : a ⊆ S) (j : 0 <= d)
    (hf : ∀ i ∈ S, 0 <= f i)
    (g : ∀ i ∈ S, i ∉ a → 1-2*d <= f i) :
    ∑ i ∈ S, (1-f i) ≤ 2*d*S.card+a.card := by
  have b : ∑ i ∈ S\a, (1-f i) ≤ 2*d*((S\a).card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ S\a, (2*d) := sum_le_sum (by
        intro i hi
        have h := g i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
        linarith)
      _ = _ := by simp [mul_comm]
  have c : ∑ i ∈ a, (1-f i) ≤ (a.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ a, (1 : ℝ) := sum_le_sum (by
        intro i hi
        have h := hf i (e hi)
        linarith)
      _ = _ := by simp
  rw [← sum_sdiff e]
  calc
    _ ≤ 2*d*((S\a).card : ℝ)+a.card := add_le_add b c
    _ ≤ 2*d*S.card+a.card := by
      gcongr
      exact sdiff_subset

/-- The error is at most `2d` on every good pair and at most one on every
exceptional pair. Both pairs and errors are counted with their orientation. -/
theorem sum_deficit_of_bad_pairs
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (B : Finset J) (c : Finset (I×J))
    (f : I → J → ℝ) (d : ℝ) (g : c ⊆ A×ˢB) (k : 0 <= d)
    (hf : ∀ i ∈ A, ∀ j ∈ B, 0 <= f i j)
    (e : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ c → 1-2*d <= f i j) :
    ∑ b ∈ A×ˢB, (1-f b.1 b.2) ≤ 2*d*A.card*B.card+c.card := by
  have h := sum_deficit_of_exceptional_set (A×ˢB) c (fun b => f b.1 b.2) d
    g k
    (fun b a => hf b.1 (mem_product.mp a).1 b.2 (mem_product.mp a).2)
    (fun b a => e b.1 (mem_product.mp a).1 b.2 (mem_product.mp a).2)
  simpa only [card_product,Nat.cast_mul,mul_assoc] using h

theorem lift_density_of_bad_pairs
    {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Finset V)) (b : Finset (Finset V×Finset V))
    (f : A ⊆ P.parts) (g : B ⊆ P.parts)
    (w : ℕ) (hw : ∀ X ∈ P.parts, w <= X.card ∧ X.card <= 2*w)
    (d α : ℝ) (h : 0 <= d) (hα : 0 <= α)
    (e : b ⊆ A×ˢB)
    (c : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∉ b →
      1-2*d <= (G.edgeDensity X Y : ℝ))
    (a : 2*d*A.card*B.card+b.card <= α/4*A.card*B.card) :
    (1-α)*((A.sup id).card : ℝ)*(B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  apply lift_density P G f g hw hα
  apply le_trans (sum_deficit_of_bad_pairs A B b
    (fun X Y => (G.edgeDensity X Y : ℝ)) d e h ?_ c) a
  intro X _ Y _
  exact_mod_cast G.edgeDensity_nonneg X Y

end CommonRegularity

end

section

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem lift_density_indexed_of_bad_pairs
    {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (parts : I → Finset V)
    (g : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (t : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w <= (parts i).card ∧ (parts i).card <= 2*w)
    (A B : Finset I) (e : Finset (I×I))
    (d α : ℝ) (F : 0 <= d) (hα : 0 <= α)
    (s : e ⊆ A×ˢB)
    (q : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ e →
      1-2*d <= (G.edgeDensity (parts i) (parts j) : ℝ))
    (f : 2*d*A.card*B.card+e.card <= α/4*A.card*B.card) :
    (1-α)*((A.biUnion parts).card : ℝ)*(B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter (G.Adj x)).card : ℝ) := by
  classical
  have o : Function.Injective parts := by
    intro i j H
    by_contra k
    obtain ⟨v,C⟩ := t i
    apply Finset.disjoint_left.mp (g k) C
    rw [←H]
    exact C
  let P : Finpartition (univ.biUnion parts) := {
    parts := univ.image parts
    supIndep := by
      apply Finset.supIndep_iff_pairwiseDisjoint.mpr
      intro X r Y y p
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      obtain ⟨j,_,rfl⟩ := mem_image.mp y
      exact g (fun h => p (congrArg parts h))
    sup_parts := by simp only [sup_image,Function.id_comp,sup_eq_biUnion]
    bot_notMem := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact (t i).ne_empty hi }
  have D : A.image parts ⊆ P.parts :=
    image_subset_image (subset_univ A)
  have E : B.image parts ⊆ P.parts :=
    image_subset_image (subset_univ B)
  have m : (A.image parts).card=A.card := card_image_of_injective A o
  have n : (B.image parts).card=B.card := card_image_of_injective B o
  let a := e.image (fun u => (parts u.1,parts u.2))
  have b : a ⊆ (A.image parts)×ˢ(B.image parts) := by
    intro K p
    obtain ⟨u,k,rfl⟩ := mem_image.mp p
    have z := mem_product.mp (s k)
    exact mem_product.mpr ⟨mem_image.mpr ⟨u.1,z.1,rfl⟩,
      mem_image.mpr ⟨u.2,z.2,rfl⟩⟩
  have c : a.card ≤ e.card := card_image_le
  have l := lift_density_of_bad_pairs P G (A.image parts) (B.image parts) a
    D E w (by
      intro X r
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact hw i) d α F hα b (by
      intro X r Y y hnot
      obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      obtain ⟨j,J,rfl⟩ := mem_image.mp y
      apply q i hi j J
      exact fun k => hnot (mem_image.mpr ⟨(i,j),k,rfl⟩)) (by
      rw [m,n]
      exact (add_le_add le_rfl (Nat.cast_le.mpr c)).trans f)
  simpa only [sup_image,Function.id_comp,sup_eq_biUnion] using l

end CommonRegularity

end

section

open Finset SimpleGraph

namespace MatchingStability

def TransportedExclusive {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) (u v : I) : Prop :=
  ∃ a b, f a = u ∧ f b = v ∧ Exclusive C k a b

noncomputable instance transportedExclusiveDecidable {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) :
    DecidableRel (TransportedExclusive f C k) := Classical.decRel _

theorem transported_failures_card
    {J I : Type*} [DecidableEq J] [DecidableEq I]
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J) (k : Fin 3) (A B : Finset J) :
    (((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2)).card =
      badExclusiveCount C k A B := by
  classical
  let F : J × J → I × I := fun p => (f p.1,f p.2)
  have t : Function.Injective F := by
    intro a b e
    exact Prod.ext (f.injective (congrArg Prod.fst e))
      (f.injective (congrArg Prod.snd e))
  have u : ((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2) =
      ((A.product B).filter (fun p => ¬ Exclusive C k p.1 p.2)).image F := by
    ext p
    constructor
    · intro v
      obtain ⟨c,d⟩ := mem_filter.mp v
      obtain ⟨i,j⟩ := mem_product.mp c
      obtain ⟨a,n,l⟩ := mem_image.mp i
      obtain ⟨b,r,m⟩ := mem_image.mp j
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨n,r⟩,?_⟩,?_⟩
      · exact fun h => d ⟨a,b,l,m,h⟩
      · exact Prod.ext l m
    · intro g
      obtain ⟨q,w,rfl⟩ := mem_image.mp g
      obtain ⟨c,d⟩ := mem_filter.mp w
      obtain ⟨i,j⟩ := mem_product.mp c
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem f i,mem_image_of_mem f j⟩,?_⟩
      rintro ⟨a,b,n,r,e⟩
      have o : a = q.1 := f.injective n
      have s : b = q.2 := f.injective r
      exact d (o ▸ s ▸ e)
  rw [u,card_image_of_injective _ t]
  rfl

theorem failures_extension_card_le
    {I : Type*} [DecidableEq I]
    (R : I → I → Prop) [DecidableRel R]
    (A B U W : Finset I) (e n : ℕ)
    (j : (A \ U).card <= e) (k : (B \ W).card <= e)
    (g : A.card <= n) (h : B.card <= n) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤
      ((U.product W).filter (fun p => ¬ R p.1 p.2)).card + 2 * e * n := by
  have f : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      ((U.product W).filter (fun p => ¬ R p.1 p.2)) ∪
      ((A \ U).product B ∪ A.product (B \ W)) := by
    intro p l
    obtain ⟨c,i⟩ := mem_filter.mp l
    obtain ⟨b,d⟩ := mem_product.mp c
    by_cases hpU : p.1 ∈ U
    · by_cases hpW : p.2 ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hpU,hpW⟩,i⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨b,mem_sdiff.mpr ⟨d,hpW⟩⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨b,hpU⟩,d⟩))
  have a : ((A \ U).product B ∪ A.product (B \ W)).card ≤ 2 * e * n := by
    calc
      _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
      _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp
      _ ≤ e * n + n * e := Nat.add_le_add (Nat.mul_le_mul j h) (Nat.mul_le_mul g k)
      _ = 2 * e * n := by ring
  exact (card_le_card f).trans ((card_union_le _ _).trans (Nat.add_le_add_left a _))

theorem transported_exclusive_host_density
    {V J I : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (r : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ)
    (n : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (o : ∀ i, (parts i).Nonempty)
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (m : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) {u v : I}
    (e : TransportedExclusive f C k u v)
    (p : ∀ j, (c j).IsUniform η (parts u) (parts v)) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  obtain ⟨a,b,rfl,rfl,e⟩ := e
  have q : a ≠ b := (C k).ne_of_adj e.1
  have g : f a ≠ f b := fun h => q (f.injective h)
  apply ReducedMulticoloring.exclusive_density c r parts η d k g (o _) (o _)
    (n g) p
  intro j s l
  exact e.2 j s (m j a b l)

theorem extended_host_density
    {V J I : Type*} [DecidableEq V] [DecidableEq J] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (O : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (P : 0 <= d)
    (n : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (D : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w <= (parts i).card ∧ (parts i).card <= 2 * w)
    (irregular : Finset (I × I))
    (F : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (s : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) (A₀ B₀ : Finset J) (A B : Finset I) (e : ℕ)
    (H : (A \ A₀.image f).card <= e) (K : (B \ B₀.image f).card <= e)
    (α : ℝ) (hα : 0 <= α)
    (z : 2 * d * A.card * B.card +
      (badExclusiveCount C k A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card <=
        α / 4 * A.card * B.card) :
    (1 - α) * ((A.biUnion parts).card : ℝ) * (B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter ((c k).Adj x)).card : ℝ) := by
  classical
  let fail := (A.product B).filter (fun p => ¬ TransportedExclusive f C k p.1 p.2)
  let l := (A.product B).filter (fun p => p ∈ irregular ∨ p ∈ fail)
  have g : l ⊆ A.product B := filter_subset _ _
  have q : fail.card ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
    have R := failures_extension_card_le (TransportedExclusive f C k)
      A B (A₀.image f) (B₀.image f) e (Fintype.card I) H K (card_le_univ _) (card_le_univ _)
    simpa only [transported_failures_card] using R
  have y : l.card ≤ irregular.card + fail.card := by
    apply le_trans ?_ (card_union_le irregular fail)
    apply card_le_card
    intro p S
    exact mem_union.mpr (mem_filter.mp S).2
  apply CommonRegularity.lift_density_indexed_of_bad_pairs (c k) parts n D w hw
    A B l d α P hα g
  · intro u T v U hnot
    have o : (u,v) ∈ A.product B := mem_product.mpr ⟨T,U⟩
    have r : (u,v) ∉ irregular :=
      fun h => hnot (mem_filter.mpr ⟨o,Or.inl h⟩)
    have m : TransportedExclusive f C k u v := by
      by_contra h
      have hf : (u,v) ∈ fail := mem_filter.mpr ⟨o,h⟩
      exact hnot (mem_filter.mpr ⟨o,Or.inr hf⟩)
    have E : u ≠ v := by
      obtain ⟨a,b,L,M,m⟩ := m
      intro G
      have t := f.injective (L.trans (G.trans M.symm))
      exact (C k).ne_of_adj m.1 t
    exact transported_exclusive_host_density c O parts η d n D f C s k m
      (F u v E r)
  · have Q : (fail.card : ℝ) ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
      exact_mod_cast q
    have N : (l.card : ℝ) ≤ irregular.card + (fail.card : ℝ) := by exact_mod_cast y
    linarith

end MatchingStability

end

section

open Finset
open scoped BigOperators

namespace MatchingStability

theorem selected_image_union
    {K I : Type*} [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K → I) (A : Finset (Fin 4)) :
    A.biUnion (fun j => (T j).image f) = (A.biUnion T).image f := by
  exact Finset.biUnion_image.symm

theorem image_blocks_disjoint
    {K I : Type*} [Fintype K] [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (b : BlockPartition T) (f : K ↪ I) :
    ∀ i j, i ≠ j → Disjoint ((T i).image f) ((T j).image f) := by
  intro i j a
  exact (Finset.disjoint_image f.injective).mpr (b.1 i j a)

theorem outside_image_blocks_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (a : BlockPartition T) (f : K ↪ I) :
    (PartitionExtension.outside (fun j => (T j).image f)).card =
      Fintype.card I - Fintype.card K := by
  rw [PartitionExtension.outside,
    card_sdiff_of_subset (subset_univ _),card_univ,
    selected_image_union,a.2,card_image_of_injective _ f.injective,card_univ]

theorem lifted_cluster_block_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (a : BlockPartition T) (f : K ↪ I) (j : Fin 4) :
    (PartitionExtension.extend (fun i => (T i).image f) 0 j).card =
      (T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0 := by
  rw [PartitionExtension.extend_card,
    card_image_of_injective _ f.injective,outside_image_blocks_card T a f]

theorem union_parts_card
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (a : Pairwise (fun i j => Disjoint (parts i) (parts j))) (A : Finset I) :
    (A.biUnion parts).card = ∑ i ∈ A, (parts i).card := by
  exact card_biUnion (fun i _ j _ b => a b)

theorem union_parts_card_bounds
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (b : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (a : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1)
    (A : Finset I) :
    w * A.card ≤ (A.biUnion parts).card ∧
      (A.biUnion parts).card ≤ (w + 1) * A.card := by
  rw [union_parts_card parts b]
  constructor
  · calc
      _ = ∑ i ∈ A, w := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ A, (parts i).card := sum_le_sum (fun i _ => (a i).1)
  · calc
      _ ≤ ∑ i ∈ A, (w + 1) := sum_le_sum (fun i _ => (a i).2)
      _ = _ := by simp [Nat.mul_comm]

theorem lifted_blocks_partition
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (r : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (g : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (c : univ.biUnion parts = univ) :
    BlockPartition (fun j =>
      (PartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) := by
  let S := PartitionExtension.extend (fun i => (T i).image f) 0
  have q : BlockPartition S := extend_is_partition _ 0 (image_blocks_disjoint T r f)
  constructor
  · intro j k m
    apply Finset.disjoint_left.mpr
    intro v o p
    obtain ⟨a, d, e⟩ := mem_biUnion.mp o
    obtain ⟨b, l, n⟩ := mem_biUnion.mp p
    have h : a ≠ b := fun t =>
      Finset.disjoint_left.mp (q.1 j k m) d (t.symm ▸ l)
    exact Finset.disjoint_left.mp (g h) e n
  · apply eq_univ_of_forall
    intro v
    have u : v ∈ univ.biUnion parts := c.symm ▸ mem_univ v
    obtain ⟨a, _, e⟩ := mem_biUnion.mp u
    have s : a ∈ univ.biUnion S := q.2.symm ▸ mem_univ a
    obtain ⟨j, _, d⟩ := mem_biUnion.mp s
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨a,d,e⟩⟩

theorem lifted_block_card_bounds
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [DecidableEq V]
    (T : Fin 4 → Finset K) (e : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (b : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (a : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1)
    (j : Fin 4) :
    let U := (PartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    w * (T j).card ≤ U.card ∧ U.card ≤
      (w + 1) * ((T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0) := by
  dsimp only
  obtain ⟨c,d⟩ := union_parts_card_bounds parts b w a
    (PartitionExtension.extend (fun i => (T i).image f) 0 j)
  rw [lifted_cluster_block_card T e f j] at c d
  exact ⟨(Nat.mul_le_mul_left w (Nat.le_add_right _ _)).trans c,d⟩

theorem host_card_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (d : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (b : univ.biUnion parts = univ)
    (w : ℕ) (c : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1) :
    w * Fintype.card K ≤ Fintype.card V ∧ Fintype.card V ≤
      w * Fintype.card K + (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨g,h⟩ := union_parts_card_bounds parts d w c univ
  rw [b,card_univ,card_univ] at g h
  have e : Fintype.card K ≤ Fintype.card I := Fintype.card_le_of_injective f f.injective
  have hsum : Fintype.card K + (Fintype.card I - Fintype.card K) = Fintype.card I := by omega
  refine ⟨(Nat.mul_le_mul_left w e).trans g,?_⟩
  nlinarith

end MatchingStability

end

section

open Finset SimpleGraph

namespace MatchingStability

/-- A uniform real budget for reduced-pair failures, discarded clusters and
irregular pairs. The constant 1000 leaves a substantial margin. -/
theorem lifted_exclusive_density_budget
    (A B A₀ B₀ t e bad α β d μ θ : ℝ)
    (hA₀ : 0 <= A₀) (hB₀ : 0 <= B₀) (a : A₀ <= A) (b : B₀ <= B)
    (v : 0 <= t) (hα : 0 <= α) (hμ : 0 <= μ)
    (o : μ * t / 5 <= A) (p : μ * t / 5 <= B)
    (s : e <= θ * t) (n : bad <= θ * t ^ 2)
    (hβ : β <= α / 100) (q : d <= α / 100)
    (hθ : 1000 * θ <= α * μ ^ 2) :
    2 * d * A * B + β * A₀ * B₀ + 2 * e * t + bad ≤ α / 4 * A * B := by
  have c : 0 ≤ A := hA₀.trans a
  have l : 0 ≤ B := hB₀.trans b
  have h : 0 ≤ A * B := mul_nonneg c l
  have hAB₀ : 0 ≤ A₀ * B₀ := mul_nonneg hA₀ hB₀
  have g : A₀ * B₀ ≤ A * B := mul_le_mul a b hB₀ c
  have r := mul_le_mul_of_nonneg_right q h
  have hβ' := mul_le_mul_of_nonneg_right hβ hAB₀
  have k := mul_le_mul_of_nonneg_left g (show 0 ≤ α / 100 by positivity)
  have f : 0 ≤ μ * t / 5 := by positivity
  have i := mul_le_mul o p f c
  have m := mul_le_mul_of_nonneg_left i hα
  have hθ' := mul_le_mul_of_nonneg_right hθ (sq_nonneg t)
  have u := mul_le_mul_of_nonneg_right s v
  have j := mul_nonneg hα h
  nlinarith

theorem selected_image_subset_extended
    {K I : Type*} [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K ↪ I) (S : Finset (Fin 4)) :
    (S.biUnion T).image f ⊆
      S.biUnion (PartitionExtension.extend (fun j => (T j).image f) 0) := by
  intro v e
  obtain ⟨a,c,rfl⟩ := mem_image.mp e
  obtain ⟨j,d,b⟩ := mem_biUnion.mp c
  exact mem_biUnion.mpr ⟨j,d,
    PartitionExtension.subset_extend _ 0 j (mem_image_of_mem f b)⟩

/-- All prescribed joins inherit host density `1-α` from a sufficiently
accurate exclusive reduced partition. The result uses exactly the lifted
block sets from the partition and size-transfer theorems. -/
theorem lifted_exclusive_densities
    {V K I : Type*} [DecidableEq V] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (ζ : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (ι : 0 <= d)
    (O : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (X : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w <= (parts i).card ∧ (parts i).card <= 2 * w)
    (irregular : Finset (I × I))
    (R : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : K ↪ I) (C : Fin 3 → SimpleGraph K)
    (N : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset K) (γ : BlockPartition T)
    (L : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (h : ∀ k S U, (k,S,U) ∈ L → S.Nonempty ∧ U.Nonempty)
    (m : ℕ) (α β μ θ : ℝ) (hα : 0 <= α) (hμ : 0 <= μ)
    (z : ExclusiveDensities C σ T β L)
    (F : ∀ j, μ * m <= ((T j).card : ℝ))
    (Y : (Fintype.card I : ℝ) / 5 <= m)
    (M : ((Fintype.card I - Fintype.card K : ℕ) : ℝ) <= θ * Fintype.card I)
    (l : (irregular.card : ℝ) <= θ * (Fintype.card I : ℝ) ^ 2)
    (hβsmall : β <= α / 100) (y : d <= α / 100)
    (hθsmall : 1000 * θ <= α * μ ^ 2) :
    let U : Fin 4 → Finset V := fun j =>
      (PartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    ∀ k S Q, (k,S,Q) ∈ L →
      (1 - α) * ((S.biUnion U).card : ℝ) * (Q.biUnion U).card ≤
        ∑ x ∈ S.biUnion U, (((Q.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ) := by
  classical
  dsimp only
  intro k S Q W
  let A₀ := S.biUnion T
  let B₀ := Q.biUnion T
  let blocks := PartitionExtension.extend (fun i => (T i).image f) 0
  let A := S.biUnion blocks
  let B := Q.biUnion blocks
  let e := Fintype.card I - Fintype.card K
  have p : A₀.image f ⊆ A := selected_image_subset_extended T f S
  have r : B₀.image f ⊆ B := selected_image_subset_extended T f Q
  have n : A₀.card ≤ A.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card p
  have o : B₀.card ≤ B.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card r
  have D : (A \ A₀.image f).card ≤ e := by
    have P := card_le_card
      (PartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 S)
    rw [outside_image_blocks_card T γ f,selected_image_union T f S] at P
    exact P
  have E : (B \ B₀.image f).card ≤ e := by
    have P := card_le_card
      (PartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 Q)
    rw [outside_image_blocks_card T γ f,selected_image_union T f Q] at P
    exact P
  have g : ∀ Z : Finset (Fin 4), Z.Nonempty →
      μ * m ≤ ((Z.biUnion T).card : ℝ) := by
    intro Z ε
    obtain ⟨j,κ⟩ := ε
    exact (F j).trans (Nat.cast_le.mpr
      (card_le_card (subset_biUnion_of_mem T κ)))
  have hA₀lower : μ * m ≤ (A₀.card : ℝ) := g S (h k S Q W).1
  have hB₀lower : μ * m ≤ (B₀.card : ℝ) := g Q (h k S Q W).2
  have G : (A₀.card : ℝ) ≤ A.card := by exact_mod_cast n
  have H : (B₀.card : ℝ) ≤ B.card := by exact_mod_cast o
  have hmul := mul_le_mul_of_nonneg_left Y hμ
  have q : μ * Fintype.card I / 5 ≤ (A.card : ℝ) := by nlinarith
  have s : μ * Fintype.card I / 5 ≤ (B.card : ℝ) := by nlinarith
  have δ := lifted_exclusive_density_budget
    A.card B.card A₀.card B₀.card (Fintype.card I) e irregular.card α β d μ θ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) G H (Nat.cast_nonneg _) hα hμ
    q s M l hβsmall y hθsmall
  have t : 2 * d * A.card * B.card +
      (badExclusiveCount C (σ k) A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card ≤
      α / 4 * A.card * B.card := by
    have ν := z k S Q W
    change (badExclusiveCount C (σ k) A₀ B₀ : ℝ) ≤ β * A₀.card * B₀.card at ν
    linarith
  have J := extended_host_density c ζ parts η d ι O X w hw irregular R
    f C N (σ k) A₀ B₀ A B e D E α hα t
  simpa only [A,B,blocks,Finset.biUnion_biUnion] using J

end MatchingStability

end

section

open Finset

namespace MatchingStability

theorem balanced_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (α : ℝ) (hα : 0 <= α) (hα₁ : α <= 1)
    (c : BalancedBlockSizes T m (α / 2))
    (a : ∀ i, w * (T i).card <= (U i).card)
    (b : M <= w * m + E) (d : 2 * (E : ℝ) <= α * M) :
    BalancedBlockSizes U M α := by
  intro i
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (c i) hw
  have f : (w : ℝ) * (T i).card ≤ (U i).card := by exact_mod_cast a i
  have j : (M : ℝ) ≤ (w : ℝ) * m + E := by exact_mod_cast b
  have g : 0 ≤ 1 - α / 2 := by linarith
  have e := mul_le_mul_of_nonneg_left j g
  have hαE := mul_nonneg hα h
  nlinarith

theorem strong_ec3_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (μ : ℝ) (hμ : 0 <= μ) (hμ₁ : μ <= 1)
    (d : StrongEC3BlockSizes T m μ)
    (e : ∀ i, w * (T i).card <= (U i).card)
    (a : w * m <= M) (b : M <= w * m + E)
    (c : 100000 * (E : ℝ) <= μ * M) :
    EC3BlockSizes U M μ := by
  let q : ℝ := (w : ℝ) * m
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have n : q ≤ M := by dsimp [q]; exact_mod_cast a
  have f : (M : ℝ) ≤ q + E := by dsimp [q]; exact_mod_cast b
  have l (i : Fin 4) : (w : ℝ) * (T i).card ≤ (U i).card := by exact_mod_cast e i
  have hμE := mul_le_mul_of_nonneg_right hμ₁ h
  refine ⟨?_, ?_⟩
  · have k := mul_le_mul_of_nonneg_left d.1 hw
    have g := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1 + 10 * μ)
    dsimp [q] at g
    nlinarith only [k, g, l 0, c, h, hμE]
  · intro j p
    have k := mul_le_mul_of_nonneg_left (d.2.1 j p) hw
    have o : 0 ≤ 1 - μ / 1000 := by linarith
    have g := mul_le_mul_of_nonneg_left f o
    have hμE' := mul_nonneg hμ h
    dsimp [q] at g
    nlinarith only [k, g, l j, c, h, hμE']

theorem lifted_host_quarter_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (c : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (a : univ.biUnion parts = univ)
    (w : ℕ) (b : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1)
    (m M : ℕ) (d : Fintype.card K = 4 * m) (e : Fintype.card V = 4 * M) :
    w * m ≤ M ∧ M ≤ w * m +
      (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨g,h⟩ := host_card_error f parts c a w b
  rw [d,e] at g h
  rw [d]
  constructor <;> nlinarith

theorem balanced_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (h : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (e : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (c : univ.biUnion parts = univ)
    (w : ℕ) (b : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1)
    (m M : ℕ) (g : Fintype.card K = 4 * m) (k : Fintype.card V = 4 * M)
    (α : ℝ) (hα : 0 <= α) (hα₁ : α <= 1)
    (d : BalancedBlockSizes T m (α / 2))
    (a : 2 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) <=
      α * (M : ℝ)) :
    BalancedBlockSizes (fun j =>
      (PartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M α := by
  apply balanced_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) α hα hα₁ d
    (fun i => (lifted_block_card_bounds T h f parts e w b i).1)
    (lifted_host_quarter_error f parts e c w b m M g k).2
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using a

theorem strong_ec3_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (h : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (e : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (c : univ.biUnion parts = univ)
    (w : ℕ) (b : ∀ i, w <= (parts i).card ∧ (parts i).card <= w + 1)
    (m M : ℕ) (g : Fintype.card K = 4 * m) (k : Fintype.card V = 4 * M)
    (μ : ℝ) (hμ : 0 <= μ) (hμ₁ : μ <= 1)
    (d : StrongEC3BlockSizes T m μ)
    (a : 100000 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) <=
      μ * (M : ℝ)) :
    EC3BlockSizes (fun j =>
      (PartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M μ := by
  obtain ⟨l,n⟩ := lifted_host_quarter_error f parts e c w b m M g k
  apply strong_ec3_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) μ hμ hμ₁ d
    (fun i => (lifted_block_card_bounds T h f parts e w b i).1) l n
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using a

end MatchingStability

end

section

namespace MatchingStability

theorem cluster_error_le_five
    (N M t w a : ℕ) (θ : ℝ) (hθ : 0 <= θ)
    (j : N = 4 * M) (i : w * t <= N)
    (b : (a : ℝ) <= θ * t)
    (f : 4 * (t : ℝ) <= θ * N) :
    ((w * a + t : ℕ) : ℝ) ≤ 5 * θ * M := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have g := mul_le_mul_of_nonneg_left b hw
  have e : (w : ℝ) * t ≤ N := by exact_mod_cast i
  have h := mul_le_mul_of_nonneg_left e hθ
  have l : (N : ℝ) = 4 * M := by exact_mod_cast j
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith

end MatchingStability

end

section

open Finset SimpleGraph

namespace MatchingStability
namespace HostReducedData

variable {M : ℕ} {c : Fin 3 → SimpleGraph (Fin (4 * M))}
  [∀ k, DecidableRel (c k).Adj] {α μ δ θ d : ℝ}

theorem transfer_error_budgets (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d) :
    2 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ α * M ∧
      100000 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ μ * M := by
  have b := cluster_error_le_five (4 * M) M D.t D.w (D.t - 4 * D.m)
    θ p.theta_pos.le rfl D.weight_bound D.core_loss
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using D.host_rounding)
  have a : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hα := mul_le_mul_of_nonneg_right p.theta_alpha a
  have hμ := mul_le_mul_of_nonneg_right p.theta_mu a
  have hθM := mul_nonneg p.theta_pos.le a
  constructor <;> nlinarith

theorem transfer_balanced (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (r : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (m : BlockPartition T)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (a : ∀ k S Q, (k,S,Q) ∈ J → S.Nonempty ∧ Q.Nonempty)
    (o : BalancedBlockSizes T D.m (α / 100))
    (b : ExclusiveDensities D.core_colors σ T (α / 100) J) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      BalancedBlockSizes U M α ∧ HostDensities c σ U α J := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (PartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have q : BlockPartition U := lifted_blocks_partition T m D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have h : BalancedBlockSizes T D.m (α / 2) := by
    intro i
    have n := o i
    have s : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
    have hαm := mul_nonneg p.alpha_pos.le s
    nlinarith
  have e : 2 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ α * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).1
  have g : BalancedBlockSizes U M α := balanced_lifted_block_sizes T m
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) α p.alpha_pos.le p.alpha_small h e
  have f : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have n := D.parts_size i
    have hw := D.w_pos
    exact ⟨n.1,by omega⟩
  have l : HostDensities c σ U α J := by
    exact lifted_exclusive_densities c r D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w f D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T m J a D.m
      α (α / 100) μ θ p.alpha_pos.le p.mu_pos.le b
      (p.balanced_minimum T D.m o)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_alpha p.density_alpha
  exact ⟨U,q,g,l⟩

theorem transfer_ec3 (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (m : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (h : BlockPartition T) (k : StrongEC3BlockSizes T D.m μ)
    (a : ExclusiveDensities D.core_colors σ T (δ / 100) EC1Joins) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (PartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have l : BlockPartition U := lifted_blocks_partition T h D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have b : 100000 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ μ * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).2
  have f : EC3BlockSizes U M μ := strong_ec3_lifted_block_sizes T h
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) μ p.mu_pos.le p.mu_le_one k b
  have e : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have n := D.parts_size i
    have hw := D.w_pos
    exact ⟨n.1,by omega⟩
  have g : HostDensities c σ U δ EC1Joins := by
    exact lifted_exclusive_densities c m D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w e D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T h EC1Joins EC1Joins_nonempty D.m
      δ (δ / 100) μ θ p.delta_pos.le p.mu_pos.le a
      (p.strong_ec3_minimum T D.m k)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_delta p.density_delta
  exact ⟨U,l,f,g⟩

theorem to_host_extremal (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (i : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c) :
    HostEC1 M c α ∨ HostEC2 M c α ∨ HostEC3 M c μ δ := by
  rcases D.alternatives with h1 | h2 | h3
  · obtain ⟨σ,T,e,h,g⟩ := h1
    obtain ⟨U,f,b,a⟩ := D.transfer_balanced p i σ T e EC1Joins
      EC1Joins_nonempty h g
    exact Or.inl ⟨σ,U,f,b,a⟩
  · obtain ⟨σ,T,e,h,g⟩ := h2
    obtain ⟨U,f,b,a⟩ := D.transfer_balanced p i σ T e EC2Joins
      EC2Joins_nonempty h g
    exact Or.inr (Or.inl ⟨σ,U,f,b,a⟩)
  · obtain ⟨σ,T,e,h,g⟩ := h3
    obtain ⟨U,f,b,a⟩ := D.transfer_ec3 p i σ T e h g
    exact Or.inr (Or.inr ⟨σ,U,f,b,a⟩)

end HostReducedData
end MatchingStability

end

section

open Finset

namespace EC1Interface

theorem relation_count {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r] :
    Nat.card {e : V × V // e.1 ∈ X ∧ e.2 ∈ Y ∧ r e.1 e.2} =
      ∑ x ∈ X, (Y.filter (r x)).card := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : V => x ∈ X ∧ y ∈ Y ∧ r x y)), Fintype.card_sigma]
  calc
    _ = ∑ x : V, if x ∈ X then (Y.filter (r x)).card else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X
      · simp only [if_pos hx, Fintype.card_subtype]
        congr 1
        ext y
        simp [hx]
      · simp [hx]
    _ = _ := by simp

theorem relation_count_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r]
    (a : ∀ x y, r x y → r y x) :
    (∑ x ∈ X, (Y.filter (r x)).card) = ∑ y ∈ Y, (X.filter (r y)).card := by
  rw [← relation_count X Y r, ← relation_count Y X r]
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      a _ _ e.property.2.2⟩
    invFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      a _ _ e.property.2.2⟩
    left_inv := fun e => by cases e; rfl
    right_inv := fun e => by cases e; rfl }

end EC1Interface

end

section

open SimpleGraph Finset

namespace MatchingStability

theorem labeled_density_of_block_partition
    (N : ℕ) (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj]
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin N))
    (m : BlockPartition U) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (d : HostDensities c σ U β J) :
    ∃ f : Fin N → Fin 4,
      (∀ j, Nat.card {v // f v = j} = (U j).card) ∧
      (∀ k S T, (k,S,T) ∈ J →
        (1 - β) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
          (Nat.card {e : Fin N × Fin N //
            f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c (σ k)).Adj e.1 e.2} : ℝ)) := by
  classical
  obtain ⟨f,hf⟩ := PartitionExtension.assignment_of_partition U m.1 m.2
  have b (S : Finset (Fin 4)) :
      (univ.filter (fun v : Fin N => f v ∈ S)) = S.biUnion U := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_biUnion]
    constructor
    · intro h
      exact ⟨f v,h,(hf v (f v)).mp rfl⟩
    · rintro ⟨i,hi,l⟩
      exact (hf v i).mpr l ▸ hi
  have a (S : Finset (Fin 4)) :
      Nat.card {v : Fin N // f v ∈ S} = (S.biUnion U).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,b]
  refine ⟨f,?_,?_⟩
  · intro j
    simpa only [mem_singleton,Finset.singleton_biUnion] using a {j}
  · intro k S T n
    have g : Nat.card {e : Fin N × Fin N //
        f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c (σ k)).Adj e.1 e.2} =
        ∑ x ∈ S.biUnion U, ((T.biUnion U).filter ((c (σ k)).Adj x)).card := by
      have h := EC1Interface.relation_count
        (univ.filter (fun v : Fin N => f v ∈ S))
        (univ.filter (fun v : Fin N => f v ∈ T)) ((c (σ k)).Adj)
      simp only [mem_filter,mem_univ,true_and] at h
      rw [b S,b T] at h
      exact h
    rw [a S,a T,g]
    push_cast
    exact d k S T n

end MatchingStability

end

section

open Finset SimpleGraph Filter
open scoped Fin.NatCast

namespace R1H2Proof

theorem cycle_rotate_val {m : ℕ} (a : 2 <= m) (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  haveI : NeZero m := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

theorem cycle_of_alternating_representatives {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (v : 2 <= m) (U : Finset V) (x y : Fin m → V)
    (w : Function.Injective x) (z : Function.Injective y) (t : ∀ i, x i ∉ U)
    (d : ∀ i, y i ∈ U ∧ G.Adj (x i) (y i) ∧ G.Adj (x (finRotate m i)) (y i)) :
    (cycleGraph (2 * m)).IsContained G := by
  have p (i j : Fin m) : x i ≠ y j := fun h => t i (by simpa only [h] using (d j).1)
  let half (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by have := a.isLt; omega⟩
  let f (a : Fin (2 * m)) := if a.val % 2 = 0 then x (half a) else y (half a)
  have o : Function.Injective f := by
    intro a b c
    by_cases k : a.val % 2 = 0 <;> by_cases e : b.val % 2 = 0
    · have n := congrArg Fin.val (w (by simpa [f, k, e] using c : x (half a) = x (half b)))
      dsimp [half] at n
      exact Fin.ext (by omega)
    · exact ((p _ _) (by simpa [f, k, e] using c : x (half a) = y (half b))).elim
    · exact ((p _ _) (by simpa [f, k, e] using c.symm : x (half b) = y (half a))).elim
    · have n := congrArg Fin.val (z (by simpa [f, k, e] using c : y (half a) = y (half b)))
      dsimp [half] at n
      exact Fin.ext (by omega)
  have step (a b : Fin (2 * m)) (u : (b - a).val = 1) : G.Adj (f a) (f b) := by
    have s := a.isLt
    have r := b.isLt
    rw [Fin.coe_sub] at u
    have c : b.val = a.val + 1 ∨ (a.val + 1 = 2 * m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2 * m - a.val + b.val = 2 * m + (b.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at u
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at u
        exact Or.inr (by omega)
    rcases c with h | ⟨q, l⟩
    · by_cases k : a.val % 2 = 0
      · have e : b.val % 2 ≠ 0 := by omega
        have n : half a = half b := Fin.ext (by dsimp [half]; omega)
        simpa only [f, k, e, if_true, if_false, ← n] using (d (half a)).2.1
      · have e : b.val % 2 = 0 := by omega
        have n : finRotate m (half a) = half b := by
          apply Fin.ext
          rw [cycle_rotate_val v]
          dsimp [half]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa only [f, k, e, if_true, if_false, ← n] using (d (half a)).2.2.symm
    · have k : a.val % 2 ≠ 0 := by omega
      have n : finRotate m (half a) = half b := by
        apply Fin.ext
        rw [cycle_rotate_val v]
        dsimp [half]
        simp [show a.val / 2 + 1 = m by omega, l]
      have e : b.val % 2 = 0 := by omega
      simpa only [f, k, e, if_true, if_false, ← n] using (d (half a)).2.2.symm
  let hom : cycleGraph (2 * m) →g G := ⟨f, by
    intro a b c
    rcases cycleGraph_adj'.mp c with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, o⟩⟩

namespace FourBlockAbsorption

private def nb {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (G.Adj x)

private def holes {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (fun y => ¬ G.Adj x y)

private def both {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x y : V) := U.filter (fun z => G.Adj x z ∧ G.Adj y z)

private theorem part {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) : (nb G U x).card + (holes G U x).card = U.card :=
  card_filter_add_card_filter_not (G.Adj x)

private theorem common {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a b : V) :
    (nb G U a).card ≤ (both G U a b).card + (holes G U b).card := by
  have sub : nb G U a ⊆ both G U a b ∪ holes G U b := by
    intro z e
    obtain ⟨c,d⟩ := mem_filter.mp e
    by_cases hb : G.Adj b z
    · exact mem_union_left _ (mem_filter.mpr ⟨c,d,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨c,hb⟩)
  exact (card_le_card sub).trans (card_union_le ..)

private theorem nb_restrict {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U : Finset V) (h : R ⊆ U) (x : V) :
    (nb G U x).card ≤ (nb G R x).card + (U.card-R.card) := by
  have sub : nb G U x ⊆ nb G R x ∪ (U \ R) := by
    intro z c
    obtain ⟨b,a⟩ := mem_filter.mp c
    by_cases hr : z ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,a⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b,hr⟩)
  simpa [card_sdiff_of_subset h] using (card_le_card sub).trans (card_union_le ..)

private theorem hole_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {R U : Finset V} (h : R ⊆ U) (x : V) : (holes G R x).card ≤ (holes G U x).card :=
  card_le_card (filter_subset_filter _ h)

/-- Order a finite set with its exceptional entries in mutually nonconsecutive
cyclic slots. Extend the injection assigning those entries even positions. -/
private theorem separated_order {V : Type*} [DecidableEq V] {m : ℕ} (n : 2 <= m)
    (S P : Finset V) (h : P ⊆ S) (o : S.card=m) (p : 2*P.card <= m) :
    ∃ x : Fin m → V, Function.Injective x ∧ (∀ i,x i ∈ S) ∧
      ∀ i, x i ∉ P ∨ x (finRotate m i) ∉ P := by
  classical
  let e := S.equivFinOfCardEq o
  let b (w : P) : Fin m := e ⟨w.val,h w.property⟩
  let k := P.equivFin
  let pos (w : P) : Fin m := ⟨2*(k w).val,by have := (k w).isLt; omega⟩
  have j : Function.Injective b := by
    intro v w eq; exact Subtype.ext (congrArg (fun z : S => z.val) (e.injective eq))
  have c : Function.Injective pos := by
    intro v w eq; apply k.injective; apply Fin.ext
    have eq' := congrArg Fin.val eq
    change 2*_ = 2*_ at eq'; omega
  obtain ⟨φ,hφ⟩ := Equiv.Perm.exists_extending_pair b pos j c
  let x (i : Fin m) := (e.symm (φ.symm i)).val
  have a (i : Fin m) (hi : x i ∈ P) : i=pos ⟨x i,hi⟩ := by
    rw [←hφ]
    have l : b ⟨x i,hi⟩=φ.symm i := by
      apply e.symm.injective; apply Subtype.ext
      simp [b,x]
    rw [l,φ.apply_symm_apply]
  refine ⟨x,Subtype.val_injective.comp (e.symm.injective.comp φ.symm.injective),
    fun i => (e.symm (φ.symm i)).property,?_⟩
  intro i
  by_contra! outside
  obtain ⟨hi,f⟩ := outside
  have g := congrArg Fin.val (a i hi)
  have d := congrArg Fin.val (a (finRotate m i) f)
  rw [cycle_rotate_val n] at d
  change i.val=2*(k ⟨x i,hi⟩).val at g
  change (i.val+1)%m=2*(k ⟨x (finRotate m i),f⟩).val at d
  have lt := (k ⟨x i,hi⟩).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at d
  omega

private theorem hall_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (b : 2 <= m) (R : Finset V) (x : Fin m → V) (d : Function.Injective x)
    (out : ∀ i,x i ∉ R)
    (a : ∀ s : Finset (Fin m), s.card <= (s.biUnion fun i => both G R (x i) (x (finRotate m i))).card)
    : cycleGraph (2*m) ⊑ G := by
  classical
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  obtain ⟨y,e,c⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp a
  exact cycle_of_alternating_representatives G b R x y d e out (fun i => mem_filter.mp (c i))

/-- Fill the gaps by Hall. A gap touching an exceptional center needs only
enough neighbors to cover the at most twice as many exceptional gaps. -/
private theorem absorb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (o : 2 <= m) (R S P : Finset V) (sep : Disjoint S R) (p : P ⊆ S)
    (r : S.card=m) (q : 2*P.card <= m)
    (one : ∀ a ∈ S, ∀ b ∈ S, a ∉ P ∨ b ∉ P → 2*P.card <= (both G R a b).card)
    (two : ∀ a ∈ S, ∀ b ∈ S, a ∉ P → b ∉ P → m <= (both G R a b).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨x,n,e,l⟩ := separated_order o S P p r q
  apply hall_cycle G o R x n (fun i => Finset.disjoint_left.mp sep (e i))
  intro s
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  change s.card ≤ (s.biUnion t).card
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have le (j : Fin m) (k : j ∈ s) : (t j).card ≤ (s.biUnion t).card :=
    card_le_card (fun z v => mem_biUnion.mpr ⟨j,k,v⟩)
  by_cases good : ∃ j ∈ s,x j ∉ P ∧ x (finRotate m j) ∉ P
  · obtain ⟨j,k,h₁,h₂⟩ := good
    exact (show s.card ≤ m by simpa using card_le_univ s).trans
      ((two _ (e j) _ (e _) h₁ h₂).trans (le j k))
  · let f (g : Fin m → V) := univ.filter (fun j => g j ∈ P)
    have c (g : Fin m → V) (hg : Function.Injective g) : (f g).card ≤ P.card :=
      card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) hg.injOn
    have sub : s ⊆ f x ∪ f (x ∘ finRotate m) := by
      intro j k
      by_cases h : x j ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          by by_contra hn; exact good ⟨j,k,h,hn⟩⟩)
    have u := (card_le_card sub).trans (card_union_le ..)
    have left := c x n
    have right := c _ (n.comp (finRotate m).injective)
    have w := (one _ (e i) _ (e _) (l i)).trans (le i hi)
    omega

/-- Extend the excellent centers in C to m centers of moderate degree into
U. Fewer than 2d extra centers are needed, including any selected from U. -/
private theorem dense_join {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m d : ℕ} (y : 0<d) (J : 1000*d <= m)
    (U C : Finset V) (o : Disjoint C U) (L : 2*m <= U.card+d)
    (I : m <= C.card+d) (j : ∑ x ∈ C, (holes G U x).card <= d*d)
    (f : m <= (univ.filter fun x => 16*d <= (nb G U x).card).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let E := C.filter fun x => (holes G U x).card ≤ d
  let D := univ.filter fun x => 16*d ≤ (nb G U x).card
  have u : E ⊆ C := filter_subset ..
  have n : (C \ E).card*d ≤ ∑ x ∈ C, (holes G U x).card := by
    calc (C \ E).card*d = ∑ _x ∈ C \ E,d := by simp
         _ ≤ ∑ x ∈ C \ E,(holes G U x).card := sum_le_sum <| by
           intro x g
           obtain ⟨s,t⟩ := mem_sdiff.mp g
           by_contra! h
           exact t (mem_filter.mpr ⟨s,h.le⟩)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  have small : (C \ E).card ≤ d := Nat.le_of_mul_le_mul_right (n.trans j) y
  have A := card_sdiff_add_card_eq_card u
  have v : E ⊆ D := by
    intro x g
    have B := (mem_filter.mp g).2
    change (holes G U x).card ≤ d at B
    exact mem_filter.mpr ⟨mem_univ _,by have := part G U x; omega⟩
  obtain ⟨S₀,h₀,hsize₀⟩ := exists_subset_card_eq (min_le_right m E.card)
  obtain ⟨S,h₀S,p,i⟩ := exists_subsuperset_card_eq (h₀.trans v)
    (hsize₀.trans_le (min_le_left ..)) f
  let P := S \ S₀
  let R := U \ P
  have w : P ⊆ S := sdiff_subset
  have M : P.card ≤ 2*d := by
    have h := card_sdiff_add_card_eq_card h₀S
    change P.card+S₀.card=S.card at h
    omega
  have rem : U.card ≤ R.card+P.card := card_le_card_sdiff_add_card
  have sep : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro x g H
    obtain ⟨r,q⟩ := mem_sdiff.mp H
    by_cases h : x ∈ S₀
    · exact Finset.disjoint_left.mp o (u (h₀ h)) r
    · exact q (mem_sdiff.mpr ⟨g,h⟩)
  have e (x) (g : x ∈ S) : 16*d ≤ (nb G R x).card+P.card := by
    have K : 16*d ≤ (nb G U x).card := (mem_filter.mp (p g)).2
    have h := nb_restrict G R U sdiff_subset x
    omega
  have c (x) (g : x ∈ S) (F : x ∉ P) : (holes G R x).card ≤ d := by
    have h : x ∈ S₀ := by by_contra z; exact F (mem_sdiff.mpr ⟨g,z⟩)
    exact (hole_mono G (show R ⊆ U from sdiff_subset) x).trans ((mem_filter.mp (h₀ h)).2)
  apply absorb G (by omega) R S P sep w i (by omega)
  · intro a k b l h
    rcases h with good | good
    · have eq : both G R a b=both G R b a := by ext; simp [both,and_comm]
      rw [eq]
      have := common G R b a
      have := e b l
      have := c a k good
      omega
    · have := common G R a b
      have := e a k
      have := c b l good
      omega
  · intro a k b l h₁ h₂
    have := part G R a
    have := common G R a b
    have := c a k h₁
    have := c b l h₂
    omega

/-- If at least 2m vertices see almost all of U in red, use outside
vertices as centers whenever possible. When too few are outside, use
m inside vertices as connectors and count missing gaps in each column. -/
private theorem red_finish {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m d : ℕ} (γ : 0<d) (δ : 1000*d <= m)
    (U Z : Finset V) (ε : 2*m <= U.card+d) (M : 2*m <= Z.card)
    (red : ∀ x ∈ Z,(holes G U x).card <= 33*d) : cycleGraph (2*m) ⊑ G := by
  classical
  by_cases outside : m ≤ 4*(Z \ U).card
  · obtain ⟨E,J,A⟩ := exists_subset_card_eq (min_le_right m (Z \ U).card)
    obtain ⟨S,u,n,q⟩ := exists_subsuperset_card_eq (J.trans sdiff_subset)
      (A.trans_le (min_le_left ..)) (by omega : m ≤ Z.card)
    let R := U \ S
    have N : (U∩S).card ≤ S.card-E.card := by
      rw [←card_sdiff_of_subset u]
      apply card_le_card
      intro x o
      obtain ⟨D,C⟩ := mem_inter.mp o
      exact mem_sdiff.mpr ⟨C,fun W => (mem_sdiff.mp (J W)).2 D⟩
    have F : R.card+(U∩S).card=U.card := card_sdiff_add_card_inter ..
    have k (a) (v:a ∈ S) (b) (w:b ∈ S) : m ≤ (both G R a b).card := by
      have ζ := (hole_mono G (show R ⊆ U from sdiff_subset) a).trans (red a (n v))
      have lb := (hole_mono G (show R ⊆ U from sdiff_subset) b).trans (red b (n w))
      have := part G R a
      have := common G R a b
      omega
    apply absorb G (by omega) R S ∅ (Finset.disjoint_left.mpr
      (fun _ Y X => (mem_sdiff.mp X).2 Y)) (empty_subset _) q (by simp)
    · simp
    · intro a v b w _ _
      exact k a v b w
  · have r := card_sdiff_add_card_inter Z U
    have j : m ≤ (Z∩U).card := by omega
    obtain ⟨T,I,α⟩ := exists_subset_card_eq j
    have Q : T ⊆ Z := I.trans inter_subset_left
    have P : T ⊆ U := I.trans inter_subset_right
    have O := card_sdiff_add_card_eq_card Q
    obtain ⟨S,q,sc⟩ := exists_subset_card_eq (show m ≤ (Z \ T).card by omega)
    let e := S.equivFinOfCardEq sc
    let x (i : Fin m) : V := (e.symm i).val
    have o : Function.Injective x := Subtype.val_injective.comp e.symm.injective
    have H (i : Fin m) : x i ∈ Z := (mem_sdiff.mp (q (e.symm i).property)).1
    have β (i : Fin m) : x i ∉ T := (mem_sdiff.mp (q (e.symm i).property)).2
    apply hall_cycle G (by omega) T x o β
    intro s
    let t (i : Fin m) := both G T (x i) (x (finRotate m i))
    change s.card ≤ (s.biUnion t).card
    by_cases full : T ⊆ s.biUnion t
    · exact (show s.card ≤ m by simpa using card_le_univ s).trans (α.symm.trans_le (card_le_card full))
    · obtain ⟨y,L,p⟩ := Finset.not_subset.mp full
      let B := (Z \ U) ∪ holes G U y
      have bsize := card_union_le (Z \ U) (holes G U y)
      have K := red y (Q L)
      have g (i : Fin m) (h : ¬G.Adj (x i) y) : x i ∈ B := by
        by_cases hu' : x i ∈ U
        · exact mem_union_right _ (mem_filter.mpr ⟨hu',fun z => h z.symm⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨H i,hu'⟩)
      let l (f : Fin m → V) := univ.filter fun i => f i ∈ B
      have c (f : Fin m → V) (hf : Function.Injective f) : (l f).card ≤ B.card :=
        card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) hf.injOn
      have subset : s ⊆ l x ∪ l (x ∘ finRotate m) := by
        intro i hi
        by_cases h : G.Adj (x i) y
        · have h' : ¬G.Adj (x (finRotate m i)) y :=
            fun h' => p (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨L,h,h'⟩⟩)
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g _ h'⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g _ h⟩)
      have bound := (card_le_card subset).trans (card_union_le ..)
      have h₁ := c x o
      have h₂ := c _ (o.comp (finRotate m).injective)
      change B.card ≤ _ at bsize
      rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · simp
      have row := common G T (x i) (x (finRotate m i))
      have parts := part G T (x i)
      have h₃ := (hole_mono G P _).trans (red _ (H i))
      have h₄ := (hole_mono G P _).trans (red _ (H (finRotate m i)))
      have bound' : (t i).card ≤ (s.biUnion t).card :=
        card_le_card (fun z M => mem_biUnion.mpr ⟨i,hi,M⟩)
      change (both G T (x i) (x (finRotate m i))).card ≤ _ at bound'
      omega

end FourBlockAbsorption

open FourBlockAbsorption

end R1H2Proof

open R1H2Proof R1H2Proof.FourBlockAbsorption MatchingStability

/-- Absorb the almost complete joins from two near-quarter blocks to their common side. -/
private theorem ec2_absorption {m : ℕ} (I : 1000 <= m)
    (c : Fin 3 → SimpleGraph (Fin (4 * m))) [∀ k, DecidableRel (c k).Adj]
    (f : (⊤ : SimpleGraph (Fin (4 * m))).IsEdgeColouring c)
    {β : ℝ} (hβ : β <= 1 / 1000000000) (h : HostEC2 m c β) :
    ∃ k, cycleGraph (2 * m) ⊑ c k := by
  classical
  obtain ⟨σ, W, R, g, l⟩ := h
  let α : ℝ := 1 / 1000000000
  let U := W 0 ∪ W 1
  have s (j : Fin 4) : (1 - α) * (m : ℝ) ≤ (W j).card :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) (Nat.cast_nonneg _)).trans (g j)
  have z (k : Fin 3) (j : Fin 4) (S : (k, {0, 1}, {j}) ∈ EC2Joins) :
      (1 - α) * ((W j).card : ℝ) * U.card ≤ ∑ x ∈ W j, ((nb (c (σ k)) U x).card : ℝ) := by
    have X : ({0, 1} : Finset (Fin 4)).biUnion W = U := by simp [U]
    have h := l k {0, 1} {j} S
    rw [X, singleton_biUnion] at h
    have V : (∑ x ∈ U, (((W j).filter ((c (σ k)).Adj x)).card : ℝ)) =
        ∑ x ∈ W j, ((nb (c (σ k)) U x).card : ℝ) := by
      exact_mod_cast EC1Interface.relation_count_symm _ _ ((c (σ k)).Adj) (fun _ _ h => h.symm)
    rw [V, mul_right_comm (1 - β)] at h
    refine le_trans ?_ h
    gcongr
  let d := m/1000
  have O : 0<d := by dsimp [d]; omega
  have P : 1000*d ≤ m := by dsimp [d]; omega
  have upper : m ≤ 2000*d := by dsimp [d]; omega
  have t : (m:ℝ) ≤ 2000*(d:ℝ) := by exact_mod_cast upper
  have q {i j : Fin 4} (h : i ≠ j) : Disjoint (W i) (W j) := R.1 i j h
  have N : 2*m ≤ U.card+d := by
    have p : U.card=(W 0).card+(W 1).card := card_union_of_disjoint (q (by decide))
    rw [p]
    have K := s 0
    have L := s 1
    dsimp [α] at K L
    exact_mod_cast (show 2*(m:ℝ) ≤ ((W 0).card:ℝ)+((W 1).card:ℝ)+d by linarith)
  let D (i : Fin 3) := univ.filter fun x => 16*d ≤ (nb (c (σ i)) U x).card
  by_contra no
  have A (i : Fin 3) (j : Fin 4) (K : j≠0) (L : j≠1)
      (density : (1-α)*((W j).card:ℝ)*U.card ≤ ∑ x ∈ W j,((nb (c (σ i)) U x).card:ℝ)) :
      (D i).card < m := by
    by_contra! plentiful
    let C := W j
    let G := c (σ i)
    have o : m ≤ C.card+d := by
      have lower := s j
      dsimp [α] at lower
      exact_mod_cast (show (m:ℝ) ≤ (C.card:ℝ)+d by change (m:ℝ) ≤ ((W j).card:ℝ)+d; linarith)
    have Q : C.card ≤ 4*m := by simpa using card_le_univ C
    have δ : U.card ≤ 4*m := by simpa using card_le_univ U
    have v : (C.card:ℝ) ≤ 8000*(d:ℝ) := by exact_mod_cast (show C.card ≤ 8000*d by omega)
    have w : (U.card:ℝ) ≤ 8000*(d:ℝ) := by exact_mod_cast (show U.card ≤ 8000*d by omega)
    have e : (∑ x ∈ C,(holes G U x).card)+(∑ x ∈ C,(nb G U x).card)=C.card*U.card := by
      rw [←sum_add_distrib]
      calc (∑ x ∈ C,((holes G U x).card+(nb G U x).card)) = ∑ _x ∈ C,U.card :=
             sum_congr rfl (fun x _ => (Nat.add_comm ..).trans (part G U x))
           _ = _ := by simp
    have b := congrArg (fun n : ℕ => (n:ℝ)) e
    push_cast at b
    change (1-α)*(C.card:ℝ)*U.card ≤ ∑ x ∈ C,((nb G U x).card:ℝ) at density
    have r : (∑ x ∈ C,((holes G U x).card:ℝ)) ≤ α*(C.card:ℝ)*U.card := by
      linarith only [b,density]
    have E : ∑ x ∈ C,(holes G U x).card ≤ d*d := by
      have J : α*(C.card:ℝ)*U.card ≤ α*(8000*(d:ℝ))*(8000*(d:ℝ)) := by
        gcongr <;> first | exact v | exact w | positivity
      have num : α*(8000*(d:ℝ))*(8000*(d:ℝ)) ≤ (d:ℝ)*d := by dsimp [α]; nlinarith [sq_nonneg (d:ℝ)]
      exact_mod_cast r.trans (J.trans num)
    have M : Disjoint C U := disjoint_union_right.mpr ⟨q K,q L⟩
    exact no ⟨σ i,dense_join G O P U C M N o E plentiful⟩
  have h₁ := A 1 2 (by decide) (by decide) (z 1 2 (by simp [EC2Joins]))
  have h₂ := A 2 3 (by decide) (by decide) (z 2 3 (by simp [EC2Joins]))
  let Z := univ \ (D 1 ∪ D 2)
  have u : 2*m ≤ Z.card := by
    have sum := card_sdiff_add_card_eq_card (subset_univ (D 1 ∪ D 2))
    change Z.card+(D 1 ∪ D 2).card=_ at sum
    rw [card_univ,Fintype.card_fin] at sum
    have := card_union_le (D 1) (D 2)
    omega
  apply no
  refine ⟨σ 0,red_finish (c (σ 0)) O P U Z N u ?_⟩
  intro x Y
  have hnot := (mem_sdiff.mp Y).2
  have H : (nb (c (σ 1)) U x).card < 16*d := by
    by_contra! h; exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have F : (nb (c (σ 2)) U x).card < 16*d := by
    by_contra! h; exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have cover : holes (c (σ 0)) U x ⊆ insert x (nb (c (σ 1)) U x ∪ nb (c (σ 2)) U x) := by
    intro y γ
    obtain ⟨B,T⟩ := mem_filter.mp γ
    by_cases he : y=x
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    have edge : (⊤ : SimpleGraph (Fin (4*m))).Adj x y := fun h => he h.symm
    rw [f.1,SimpleGraph.iSup_adj] at edge
    obtain ⟨i,hi⟩ := edge
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact (T hi).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨B,hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨B,hi⟩)
  have h := (card_le_card cover).trans (card_insert_le ..)
  have := card_union_le (nb (c (σ 1)) U x) (nb (c (σ 2)) U x)
  omega

end

namespace FourBlockPaths

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (b : k <= l) (f : Fin k ↪ A) (a : l <= Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE b i) = f i := by
  classical
  revert a
  induction l, b using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n c j =>
    intro a
    obtain ⟨g, hg⟩ := j (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have e := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at e
      omega
    obtain ⟨x, d⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g d, ?_⟩
    intro i
    change Fin.Embedding.snoc g d (Fin.castLE c i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]

end FourBlockPaths

namespace EC3DenseJoinProof
open Finset SimpleGraph R1H2Proof.FourBlockAbsorption

theorem dense_bipartite_cycle_with_exceptions
    (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A B₀ B : Finset (Fin (4 * m)))
    (L : 2 <= m) (I : 1 <= d) (H : 100 * d <= m)
    (s : Disjoint A B) (hB₀B : B₀ ⊆ B)
    (M : m + 10 * d <= A.card) (J : m <= B.card)
    (hB₀ : m <= B₀.card + m / 20)
    (g : ∀ x ∈ B₀, (A.filter (fun y => ¬ G.Adj x y)).card <= d)
    (j : ∀ x ∈ B, A.card <= 4 * (A.filter (G.Adj x)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨S₀, hS₀B₀, hS₀⟩ := exists_subset_card_eq (min_le_right m B₀.card)
  obtain ⟨S, hS₀S, l, K⟩ := exists_subsuperset_card_eq (hS₀B₀.trans hB₀B)
    (hS₀.trans_le (min_le_left ..)) J
  let P := S \ S₀
  have t : P ⊆ S := sdiff_subset
  have N : P.card ≤ m / 20 := by
    have h := card_sdiff_add_card_eq_card hS₀S
    change P.card + S₀.card = S.card at h
    omega
  have p : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro x E D
    exact Finset.disjoint_left.mp s D (l E)
  have good (x) (C : x ∈ S) (F : x ∉ P) : (holes G A x).card ≤ d := by
    have hxS₀ : x ∈ S₀ := by
      by_contra h
      exact F (mem_sdiff.mpr ⟨C, h⟩)
    exact g x (hS₀B₀ hxS₀)
  have c (x) (C : x ∈ S) : A.card ≤ 4 * (nb G A x).card :=
    j x (l C)
  apply absorb G L A S P p t K (by omega)
  · intro a q b r u
    rcases u with e | f
    · have i := common G A b a
      have v := c b r
      have k := good a q e
      have heq : both G A b a = both G A a b := by
        ext z
        simp only [both, mem_filter, and_comm]
      rw [heq] at i
      omega
    · have i := common G A a b
      have v := c a q
      have k := good b r f
      omega
  · intro a q b r e f
    have w := part G A a
    have i := common G A a b
    have n := good a q e
    have o := good b r f
    omega

end EC3DenseJoinProof

open Finset SimpleGraph
namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (P : 2 <= b) (Q : k <= b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (O : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (H : ∀ i j, j.val < k → x i ≠ y j)
    (I : ∀ i j, x i ≠ z j)
    (J : ∀ i j, i.val < k → y i ≠ z j)
    (A : ∀ i, i.val < k → G.Adj (x i) (y i))
    (v : ∀ i, k <= i.val → G.Adj (x i) (z i))
    (u : ∀ i, i.val < k → G.Adj (y i) (z i))
    (E : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let g (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let l (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let m (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if l a then x (g a) else if m a then y (g a) else z (g a)
  have q (a) (p : l a) :
      (a.val = 3 * (g a).val ∧ (g a).val < k) ∨
      (a.val = 2 * (g a).val + k ∧ k ≤ (g a).val) := by
    dsimp only [g, l] at *
    split <;> omega
  have e (a) (p : m a) :
      a.val = 3 * (g a).val + 1 ∧ (g a).val < k := by
    dsimp only [g, m] at *
    split <;> omega
  have r (a) (p : ¬ l a) (C : ¬ m a) :
      (a.val = 3 * (g a).val + 2 ∧ (g a).val < k) ∨
      (a.val = 2 * (g a).val + k + 1 ∧ k ≤ (g a).val) := by
    dsimp only [g, l, m] at *
    split <;> omega
  have F : Function.Injective f := by
    intro a c n
    by_cases p : l a
    · by_cases o : l c
      · have w := congrArg Fin.val (x.injective (by simpa only [f, if_pos p, if_pos o] using n))
        have C := q a p
        have hc' := q c o
        apply Fin.ext
        omega
      · by_cases d : m c
        · exact (H _ _ (e c d).2 (by simpa only [f, if_pos p, if_neg o, if_pos d] using n)).elim
        · exact (I _ _ (by simpa only [f, if_pos p, if_neg o, if_neg d] using n)).elim
    · by_cases hay : m a
      · by_cases o : l c
        · exact (H _ _ (e a hay).2 (by simpa only [f, if_neg p, if_pos hay, if_pos o] using n.symm)).elim
        · by_cases d : m c
          · have w := congrArg Fin.val (O (g a) (g c) (e a hay).2 (e c d).2
              (by simpa only [f, if_neg p, if_pos hay, if_neg o, if_pos d] using n))
            have C := e a hay
            have hc' := e c d
            exact Fin.ext (by omega)
          · exact (J _ _ (e a hay).2
              (by simpa only [f, if_neg p, if_pos hay, if_neg o, if_neg d] using n)).elim
      · by_cases o : l c
        · exact (I _ _ (by simpa only [f, if_neg p, if_neg hay, if_pos o] using n.symm)).elim
        · by_cases d : m c
          · exact (J _ _ (e c d).2
              (by simpa only [f, if_neg p, if_neg hay, if_neg o, if_pos d] using n.symm)).elim
          · have w := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg p, if_neg hay, if_neg o, if_neg d] using n))
            have C := r a p hay
            have hc' := r c o d
            apply Fin.ext
            omega
  have B (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (t : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have M := a.isLt
    have N := c.isLt
    have K := (g a).isLt
    have L := (g c).isLt
    rw [Fin.val_sub] at t
    have n : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at t
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at t
        exact Or.inr (by omega)
    by_cases p : l a
    · have D := q a p
      have o : ¬ l c := by
        intro h
        have s := q c h
        omega
      by_cases d : m c
      · have s := e c d
        have w : g a = g c := Fin.ext (by omega)
        simpa only [f, if_pos p, if_neg o, if_pos d, w] using A (g c) s.2
      · have s := r c o d
        have w : g a = g c := Fin.ext (by omega)
        have hi : k ≤ (g c).val := by omega
        simpa only [f, if_pos p, if_neg o, if_neg d, w] using v (g c) hi
    · by_cases hay : m a
      · have D := e a hay
        have o : ¬ l c := by
          intro h
          have s := q c h
          omega
        have d : ¬ m c := by
          intro h
          have s := e c h
          omega
        have s := r c o d
        have w : g a = g c := Fin.ext (by omega)
        simpa only [f, if_neg p, if_pos hay, if_neg o, if_neg d, ← w] using u (g a) D.2
      · have D := r a p hay
        have o : l c := by
          by_contra hn
          by_cases hyc : m c
          · have s := e c hyc
            omega
          · have s := r c hn hyc
            omega
        have s := q c o
        have w : finRotate b (g a) = g c := by
          apply Fin.ext
          rw [B]
          by_cases hlast : (g a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg p, if_neg hay, if_pos o, w] using E (g a)
  refine ⟨⟨⟨f, ?_⟩, F⟩⟩
  intro a c n
  rcases cycleGraph_adj'.mp n with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice

namespace EC3Matching

theorem matching_spliced_cycle {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (Λ : 2 <= m) (Θ : 1 <= d) (τ : 100*d <= m)
    (F : Disjoint A B)
    (ω : B.card < m) (ξ : m <= B.card + m/20)
    (Y : 2*m+10*d <= A.card+B.card)
    (Q : ∀ z ∈ B, (A.filter (fun a => ¬ G.Adj z a)).card <= d)
    (H : ∀ a ∈ A, (B.filter (fun z => ¬ G.Adj a z)).card <= d)
    (ν : ∃ u v : Fin (2*(m-B.card)) → V,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let b := B.card
  let k := 2*(m-b)
  have T : 2 ≤ b := by dsimp [b]; omega
  have σ : k ≤ b := by dsimp [b,k]; omega
  have U : b+k ≤ A.card := by dsimp [b,k]; omega
  have ρ : 4*d ≤ b := by dsimp [b]; omega
  have o : 2*b+k=2*m := by dsimp [b,k]; omega
  obtain ⟨u,v,χ,ψ,r,l⟩ := ν
  change Fin k → V at u v
  let f (i : Fin (2*k)) : A :=
    if h : i.val < k then ⟨u ⟨i.val,h⟩,(r _).1⟩
    else ⟨v ⟨i.val-k,by have := i.isLt; omega⟩,(r _).2.1⟩
  have hf : Function.Injective f := by
    intro i j n
    have c := congrArg Subtype.val n
    dsimp only [f] at c
    split at c <;> split at c
    · exact Fin.ext (congrArg (fun z : Fin k => z.val) (χ c))
    · exact (l _ _ c).elim
    · exact (l _ _ c.symm).elim
    · have h := congrArg (fun z : Fin k => z.val) (ψ c)
      change i.val-k=j.val-k at h
      exact Fin.ext (by omega)
  obtain ⟨p,κ⟩ := FourBlockPaths.extend_fin_embedding
    (show 2*k ≤ b+k by omega) (⟨f,hf⟩ : Fin (2*k) ↪ A)
    (by simpa using U)
  have ζ (i : Fin k) : (p ⟨i.val,by have := i.isLt; omega⟩).val = u i := by
    have h := congrArg Subtype.val (κ ⟨i.val,by have := i.isLt; omega⟩)
    simpa [f, i.isLt] using h
  have η (i : Fin k) : (p ⟨i.val+k,by have := i.isLt; omega⟩).val = v i := by
    have h := congrArg Subtype.val (κ ⟨i.val+k,by have := i.isLt; omega⟩)
    have X : ¬ i.val+k < k := by omega
    simpa [f, X] using h
  let xi (i : Fin b) : Fin (b+k) :=
    ⟨if i.val < k then i.val else i.val+k, by have := i.isLt; split <;> omega⟩
  let yi (i : Fin b) : Fin (b+k) := ⟨i.val+k, by have := i.isLt; omega⟩
  have β : Function.Injective xi := by
    intro i j n
    have h := congrArg Fin.val n
    dsimp only [xi] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  have δ : Function.Injective yi := by
    intro i j n
    have h := congrArg Fin.val n
    dsimp only [yi] at h
    exact Fin.ext (by omega)
  let x : Fin b ↪ V := ⟨fun i => (p (xi i)).val, Subtype.val_injective.comp (p.injective.comp β)⟩
  let y : Fin b ↪ V := ⟨fun i => (p (yi i)).val, Subtype.val_injective.comp (p.injective.comp δ)⟩
  have C (i) : x i ∈ A := (p (xi i)).property
  have D (i) : y i ∈ A := (p (yi i)).property
  have γ : ∀ i j : Fin b, j.val < k → x i ≠ y j := by
    intro i j ι n
    have h := congrArg Fin.val (p.injective (Subtype.ext n))
    dsimp only [xi,yi] at h
    split at h <;> omega
  have N (i : Fin b) (hi : k ≤ i.val) : x i = y i := by
    dsimp only [x,y,Function.Embedding.coeFn_mk]
    congr 2
    apply Fin.ext
    simp only [xi,yi,if_neg (by omega : ¬i.val<k)]
  have q (i : Fin b) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have Z : x i = u ⟨i.val,hi⟩ := by
      dsimp only [x,Function.Embedding.coeFn_mk,xi]
      simpa only [if_pos hi] using ζ ⟨i.val,hi⟩
    have α : y i = v ⟨i.val,hi⟩ := η ⟨i.val,hi⟩
    rw [Z,α]
    exact (r _).2.2
  let t (i : Fin b) : Finset V := B.filter
    (fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate b i)) z)
  have row (i : Fin b) : b ≤ (t i).card + 2*d := by
    let L := B.filter (fun z => ¬G.Adj (y i) z)
    let R := B.filter (fun z => ¬G.Adj (x (finRotate b i)) z)
    have sub : B ⊆ t i ∪ (L ∪ R) := by
      intro z g
      by_cases O : G.Adj (y i) z
      · by_cases h2 : G.Adj (x (finRotate b i)) z
        · exact mem_union_left _ (mem_filter.mpr ⟨g,O,h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨g,h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨g,O⟩))
    have S : L.card ≤ d := H _ (D i)
    have θ : R.card ≤ d := H _ (C _)
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := card_union_le L R
    dsimp [b]
    omega
  have e (z : V) (g : z ∈ B) (w : Fin b ↪ V) (hw : ∀ i,w i ∈ A) :
      (univ.filter (fun i : Fin b => ¬G.Adj (w i) z)).card ≤ d := by
    apply (card_le_card_of_injOn w (t := A.filter (fun a => ¬G.Adj z a)) ?_ w.injective.injOn).trans (Q z g)
    intro i hi
    exact mem_filter.mpr ⟨hw i,fun h => (mem_filter.mp hi).2 h.symm⟩
  have I : ∀ s : Finset (Fin b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have φ : (t i).card ≤ (s.biUnion t).card := card_le_card
        (fun z g => mem_biUnion.mpr ⟨i,hi,g⟩)
      have μ := row i
      omega
    · have J : B ⊆ s.biUnion t := by
        intro z g
        by_contra hnot
        have O := e z g y D
        let w : Fin b ↪ V := ⟨fun j => x (finRotate b j), x.injective.comp (finRotate b).injective⟩
        have h2 := e z g w (fun j => C _)
        let L := univ.filter (fun j : Fin b => ¬G.Adj (y j) z)
        let R := univ.filter (fun j : Fin b => ¬G.Adj (x (finRotate b j)) z)
        have sub : s ⊆ L ∪ R := by
          intro j ι
          by_cases S : G.Adj (y j) z
          · apply mem_union_right
            apply mem_filter.mpr
            refine ⟨mem_univ _,?_⟩
            intro θ
            exact hnot (mem_biUnion.mpr ⟨j,ι,mem_filter.mpr ⟨g,S,θ⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,S⟩)
        have Δ := (card_le_card sub).trans (card_union_le ..)
        change L.card ≤ d at O
        change R.card ≤ d at h2
        omega
      exact (show s.card ≤ b by simpa using card_le_univ s).trans (card_le_card J)
  obtain ⟨z,g,E⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp I
  let P : Fin b ↪ V := ⟨z,g⟩
  have M (i) : P i ∈ B := (mem_filter.mp (E i)).1
  have K (i) : G.Adj (y i) (P i) := (mem_filter.mp (E i)).2.1
  have ε (i) : G.Adj (P i) (x (finRotate b i)) := (mem_filter.mp (E i)).2.2.symm
  rw [←o]
  apply MatchingSplice.cycle_of_slots G T σ x P y
  · intro i j _ _ W
    exact y.injective W
  · exact γ
  · intro i j n
    exact Finset.disjoint_left.mp F (C i) (n ▸ M j)
  · intro i j _ n
    exact Finset.disjoint_left.mp F (D i) (n ▸ M j)
  · exact q
  · intro i hi
    rw [N i hi]
    exact K i
  · intro i _
    exact K i
  · exact ε

end EC3Matching

namespace EC3Absorption
private lemma bad_card_le_of_dense {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X Y : Finset (Fin N)) (d : ℕ) (m : 0 < d) (δ : ℝ)
    (hδ : δ * (X.card : ℝ) * (Y.card : ℝ) <= (d : ℝ) * (d : ℝ))
    (i : (1 - δ) * (X.card : ℝ) * (Y.card : ℝ) <=
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  classical
  let e := X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)
  have f : ∀ x ∈ X, (Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card = Y.card :=
    fun x _ => Finset.card_filter_add_card_filter_not (G.Adj x)
  have c : (∑ x ∈ X, (Y.filter (G.Adj x)).card) +
      (∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card) = X.card * Y.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card)
        = ∑ _x ∈ X, Y.card := Finset.sum_congr rfl f
      _ = X.card * Y.card := by simp
  have b : (∑ x ∈ X, ((Y.filter (fun y => ¬ G.Adj x y)).card : ℝ)) ≤
      (d : ℝ) * (d : ℝ) := by
    have k : ((∑ x ∈ X, (Y.filter (G.Adj x)).card : ℕ) : ℝ) +
        ((∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card : ℕ) : ℝ) =
        (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast c
    push_cast at k
    linarith
  have a : ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d * d := by
    exact_mod_cast b
  have g : e.card * (d + 1) ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card := by
    calc e.card * (d + 1) = ∑ _x ∈ e, (d + 1) := by simp
      _ ≤ ∑ x ∈ e, (Y.filter (fun y => ¬ G.Adj x y)).card := by
        apply Finset.sum_le_sum
        intro x l
        exact (Finset.mem_filter.mp l).2
      _ ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change e.card ≤ d
  by_contra! h
  have j : (d + 1) * (d + 1) ≤ d * d :=
    (Nat.mul_le_mul_right (d + 1) h).trans (g.trans a)
  nlinarith only [j]

private lemma exists_maximal_matching {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (K : ℕ) :
    (∃ u v : Fin K → V, Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j)) ∨
    (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧
      ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
  classical
  have m : ∀ k : ℕ, k ≤ K →
      (∃ u v : Fin k → V, Function.Injective u ∧ Function.Injective v ∧
        (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j)) ∨
      (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧ ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k E =>
      intro H
      rcases E (by omega) with ⟨u, v, B, C, e, d⟩ | hmax
      · let U : Finset V := Finset.univ.image u
        let W : Finset V := Finset.univ.image v
        let M : Finset V := U ∪ W
        have p : M ⊆ A := by
          intro z D
          rcases Finset.mem_union.mp D with h | h
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact (e i).1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact (e i).2.1
        have o : M.card ≤ 2 * k := by
          change (U ∪ W).card ≤ 2 * k
          have F := Finset.card_union_le U W
          have h2 : U.card ≤ k := (Finset.card_image_le).trans (by simp)
          have h3 : W.card ≤ k := (Finset.card_image_le).trans (by simp)
          omega
        by_cases hedge : ∃ x ∈ A \ M, ∃ y ∈ A \ M, G.Adj x y
        · obtain ⟨x, t, y, w, n⟩ := hedge
          have r : x ∈ A := (Finset.mem_sdiff.mp t).1
          have f : x ∉ M := (Finset.mem_sdiff.mp t).2
          have s : y ∈ A := (Finset.mem_sdiff.mp w).1
          have g : y ∉ M := (Finset.mem_sdiff.mp w).2
          have q : x ≠ y := G.ne_of_adj n
          left
          refine ⟨Fin.snoc u x, Fin.snoc v y, ?_, ?_, ?_, ?_⟩
          · intro a b c
            revert c
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) b <;> intro c
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact (f (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, c.symm⟩))).elim
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact (f (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, c⟩))).elim
            · simp only [Fin.snoc_castSucc] at c
              exact congrArg Fin.castSucc (B c)
          · intro a b c
            revert c
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) b <;> intro c
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact (g (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, c.symm⟩))).elim
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact (g (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, c⟩))).elim
            · simp only [Fin.snoc_castSucc] at c
              exact congrArg Fin.castSucc (C c)
          · intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simpa [Fin.snoc_last] using ⟨r, s, n⟩
            · simpa [Fin.snoc_castSucc] using e i'
          · intro a b c
            revert c
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) b <;> intro c
            · simp only [Fin.snoc_last] at c; exact q c
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact f (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, c.symm⟩))
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at c
              exact g (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, c⟩))
            · simp only [Fin.snoc_castSucc] at c
              exact d a' l c
        · push Not at hedge
          right
          exact ⟨M, p, by omega, hedge⟩
      · exact Or.inr hmax
  exact m K le_rfl

end EC3Absorption

namespace EC3Absorption

open Finset SimpleGraph

/-- Hall's criterion when each individual set has room for all indices. -/
private lemma chooseDistinct {I V : Type*} [Fintype I] [DecidableEq V]
    (a : I → Finset V) (c : ∀ i, Fintype.card I <= (a i).card) :
    ∃ f : I ↪ V, ∀ i, f i ∈ a i := by
  classical
  have b (s : Finset I) : s.card ≤ (s.biUnion a).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    exact (card_le_univ s).trans ((c i).trans
      (card_le_card fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩))
  obtain ⟨f, hf, d⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp b
  exact ⟨⟨f, hf⟩, d⟩

private lemma rotateVal {a : ℕ} (i : Fin a) :
    (finRotate a i).val = (i.val + 1) % a := by
  haveI : NeZero a := ⟨by have := i.isLt; omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Insert one vertex in each of a prescribed set of gaps of a clique cycle. -/
private lemma insertInGaps {N a : ℕ} (G : SimpleGraph (Fin N)) (M : 2 <= a)
    (z : Fin a ↪ Fin N) (S : Finset (Fin N)) (j : S ↪ Fin a)
    (u : ∀ x : S, x.val ∉ Set.range z)
    (m : ∀ i k, i ≠ k → G.Adj (z i) (z k))
    (o : ∀ x : S, G.Adj (z (j x)) x ∧ G.Adj x (z (finRotate a (j x))))
    (s : 4 <= a + S.card) : cycleGraph (a + S.card) ⊑ G := by
  classical
  let R : Finset ℕ := univ.image (fun x : S => (j x).val)
  have c (i : ℕ) : i ∈ R ↔ ∃ x : S, (j x).val = i := by simp [R]
  have H : R ⊆ range a := by
    intro i hi
    obtain ⟨x, rfl⟩ := (c i).mp hi
    exact mem_range.mpr (j x).isLt
  have q : R.card = S.card := by
    dsimp only [R]
    rw [card_image_of_injective (f := fun x : S => (j x).val) _
      (Fin.val_injective.comp j.injective), card_univ, Fintype.card_coe]
  let v (i : ℕ) := z ⟨i % a, Nat.mod_lt _ (by omega)⟩
  let tail (i : ℕ) : List (Fin N) := if h : i ∈ R then [((c i).mp h).choose.val] else []
  let b (i : ℕ) := v i :: tail i
  have p (i : ℕ) (hi : i < a) : v i = z ⟨i, hi⟩ := by
    dsimp [v]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hi)
  have next (i : ℕ) (hi : i < a) :
      v ((i + 1) % a) = z (finRotate a ⟨i, hi⟩) := by
    rw [p _ (Nat.mod_lt _ (by omega))]
    congr 1
    apply Fin.ext
    rw [rotateVal]
  have spec (i : ℕ) (hi : i < a) (d : i ∈ R) :
      let x := ((c i).mp d).choose
      j x = ⟨i, hi⟩ ∧ G.Adj (v i) x ∧ G.Adj x (v ((i + 1) % a)) := by
    let x := ((c i).mp d).choose
    have l : j x = ⟨i, hi⟩ := Fin.ext (((c i).mp d).choose_spec)
    refine ⟨l, ?_, ?_⟩
    · simpa only [p i hi, ← l] using (o x).1
    · simpa only [next i hi, ← l] using (o x).2
  have E (i k : ℕ) (hi : i < a) (B : k < a) (h : i ≠ k) : v i ≠ v k := by
    rw [p i hi, p k B]
    exact fun e => h (congrArg Fin.val (z.injective e))
  have n (i : ℕ) (x : S) : v i ≠ x := fun h => u x ⟨_, h⟩
  refine MatchingEmbedding.assemble_cycle (L := a) G s (by omega) v b
    (by simp [b]) (by simp [b]) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    by_cases d : i ∈ R
    · simp [b, tail, d, n]
    · simp [b, tail, d]
  · intro i hi
    by_cases d : i ∈ R
    · simpa [b, tail, d] using (spec i hi d).2.1
    · simp [b, tail, d]
  · intro i hi O
    by_cases d : i ∈ R
    · simpa [b, tail, d] using (spec i hi d).2.2
    · simp only [b, tail, dif_neg d, List.getLast_singleton]
      rw [p i hi, next i hi]
      apply m
      intro I
      have p : i = (i + 1) % a :=
        (congrArg Fin.val I).trans (rotateVal ⟨i, hi⟩)
      rcases eq_or_lt_of_le (show i + 1 ≤ a by omega) with hh | hh
      · rw [hh, Nat.mod_self] at p
        omega
      · rw [Nat.mod_eq_of_lt hh] at p
        omega
  · intro i hi k B t
    have g (r : ℕ) (x : Fin N) (l : x ∈ (b r).toFinset) :
        x = v r ∨ ∃ y : S, y.val = x ∧ (j y).val = r := by
      simp only [List.mem_toFinset, b, List.mem_cons] at l
      rcases l with l | l
      · exact Or.inl l
      unfold tail at l
      split at l
      · rename_i d
        exact Or.inr ⟨_, (List.mem_singleton.mp l).symm, ((c r).mp d).choose_spec⟩
      · exact (List.not_mem_nil l).elim
    rw [Finset.disjoint_left]
    intro x C D
    rcases g i x C with h | ⟨y, F, J⟩ <;>
      rcases g k x D with h' | ⟨K, w, A⟩
    · exact E i k hi B t (h.symm.trans h')
    · exact n i K (h.symm.trans w.symm)
    · exact n k y (h'.symm.trans F.symm)
    · exact t (J.symm.trans ((congrArg (fun y : S => (j y).val)
        (Subtype.ext (F.trans w.symm))).trans A))
  · have length (i : ℕ) : (b i).length = 1 + (if i ∈ R then 1 else 0) := by
      by_cases h : i ∈ R <;> simp [b, tail, h]
    simp only [length, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_boole, Nat.cast_id]
    rw [filter_mem_eq_inter, inter_eq_right.mpr H, q]

/-- Reserve consecutive pairs of clique vertices for exceptions, then use
unused gaps for the vertices adjacent to almost all of the clique. -/
private lemma cliqueAbsorb {N m d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A D₀ D : Finset (Fin N)) (ν : 2 <= m) (μ : 0 < d) (ζ : m + 1000 * d <= A.card)
    (η : 2 * m <= A.card + D.card) (M : Disjoint A D)
    (J : (D \ D₀).card <= 50 * d)
    (c : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (F : ∀ x ∈ D₀, (A.filter (fun y => ¬ G.Adj x y)).card <= d)
    (L : ∀ x ∈ D, A.card <= 3 * (A.filter (G.Adj x)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  by_cases W : 2 * m ≤ A.card
  · obtain ⟨e⟩ : Nonempty (Fin (2 * m) ↪ A) :=
      Function.Embedding.nonempty_of_card_le (by simpa using W)
    let f : cycleGraph (2 * m) →g G := ⟨fun i => (e i).val, by
      intro i j X
      exact c _ (e i).property _ (e j).property
        (fun h => X.ne (e.injective (Subtype.ext h)))⟩
    exact ⟨⟨f, Subtype.val_injective.comp e.injective⟩⟩
  obtain ⟨S, C, ι⟩ := exists_subset_card_eq (show 2 * m - A.card ≤ D.card by omega)
  let E := S \ D₀
  let T := S ∩ D₀
  have θ : E.card ≤ 50 * d := (card_le_card (sdiff_subset_sdiff_left D₀ C)).trans J
  have κ : T.card ≤ S.card := card_le_card inter_subset_left
  let V := E.equivFin.symm
  let exceptional (i : Fin (2 * E.card)) : Fin N :=
    (V ⟨i.val / 2, by have := i.isLt; omega⟩).val
  have ex_mem (i : Fin (2 * E.card)) : exceptional i ∈ D :=
    C (mem_sdiff.mp (V _).property).1
  obtain ⟨u, γ⟩ := chooseDistinct (fun i => A.filter (G.Adj (exceptional i))) (by
    intro i
    have := L _ (ex_mem i)
    simp only [Fintype.card_fin]
    omega)
  have R : 2 * E.card ≤ A.card := by omega
  obtain ⟨e, δ⟩ := FourBlockPaths.extend_fin_embedding R
    ⟨fun i => ⟨u i, (mem_filter.mp (γ i)).1⟩, fun _ _ h => u.injective (congrArg Subtype.val h)⟩
    (by simp)
  let z : Fin A.card ↪ Fin N := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  have U (i : Fin A.card) : z i ∈ A := (e i).property
  have q (i : Fin (2 * E.card)) : G.Adj (exceptional i) (z (Fin.castLE R i)) := by
    change G.Adj (exceptional i) (e (Fin.castLE R i)).val
    rw [δ i]
    exact (mem_filter.mp (γ i)).2
  let gaps (x : T) := (univ : Finset (Fin A.card)).filter
    (fun i => 2 * E.card ≤ i.val ∧ G.Adj x.val (z i) ∧ G.Adj x.val (z (finRotate A.card i)))
  obtain ⟨w, hw⟩ := chooseDistinct gaps (by
    intro x
    let H := A.filter (fun y => ¬ G.Adj x.val y)
    let initial := univ.filter (fun i : Fin A.card => i.val < 2 * E.card)
    let a (f : Fin A.card → Fin N) := univ.filter (fun i => f i ∈ H)
    have Y : initial.card ≤ 2 * E.card := by
      simpa using card_le_card_of_injOn Fin.val
        (s := initial) (t := range (2 * E.card))
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
    have v (f : Fin A.card → Fin N) (hf : Function.Injective f) : (a f).card ≤ d :=
      (card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) hf.injOn).trans
        (F _ (mem_inter.mp x.property).2)
    have cover : (univ : Finset (Fin A.card)) ⊆ gaps x ∪
        (initial ∪ a z ∪ a (z ∘ finRotate A.card)) := by
      intro i _
      simp only [gaps, initial, a, H, mem_union, mem_filter, mem_univ, true_and,
        Function.comp_apply, U, not_le]
      by_cases hi : i.val < 2 * E.card <;> by_cases h₁ : G.Adj x.val (z i) <;>
        by_cases h₂ : G.Adj x.val (z (finRotate A.card i)) <;> simp_all <;> omega
    have B := (card_le_card cover).trans (card_union_le ..)
    have K := (card_union_le (initial ∪ a z) (a (z ∘ finRotate A.card))).trans
      (Nat.add_le_add_right (card_union_le initial (a z)) _)
    have h₁ := v z z.injective
    have h₂ := v _ (z.injective.comp (finRotate A.card).injective)
    rw [card_univ, Fintype.card_fin] at B
    rw [Fintype.card_coe]
    omega)
  let k (x : E) : Fin A.card := ⟨2 * (E.equivFin x).val, by have := (E.equivFin x).isLt; omega⟩
  have β (x : E) : (k x).val < 2 * E.card := by
    have := (E.equivFin x).isLt
    dsimp [k]; omega
  have ε : Function.Injective k := by
    intro x y heq
    apply E.equivFin.injective
    apply Fin.ext
    have h := congrArg Fin.val heq
    change 2 * (E.equivFin x).val = 2 * (E.equivFin y).val at h
    omega
  have I (x : E) :
      G.Adj (z (k x)) x ∧ G.Adj x (z (finRotate A.card (k x))) := by
    let i := (E.equivFin x).val
    have hi : i < E.card := (E.equivFin x).isLt
    have hcast (b : ℕ) (α : b < 2) :
        exceptional ⟨2 * i + b, by omega⟩ = x := by
      have h : (2 * i + b) / 2 = i := by omega
      change (V ⟨(2 * i + b) / 2, _⟩).val = x.val
      rw [show (⟨(2 * i + b) / 2, by omega⟩ : Fin E.card) = E.equivFin x from Fin.ext h]
      exact congrArg Subtype.val (E.equivFin.symm_apply_apply x)
    have P : finRotate A.card (k x) = Fin.castLE R ⟨2 * i + 1, by omega⟩ := by
      apply Fin.ext
      rw [rotateVal]
      change (2 * i + 1) % A.card = 2 * i + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [P]
    have r := q ⟨2 * i + 0, by omega⟩
    have l := q ⟨2 * i + 1, by omega⟩
    rw [hcast 0 (by decide)] at r
    rw [hcast 1 (by decide)] at l
    exact ⟨r.symm, l⟩
  have n (x : S) (Z : x.val ∉ D₀) : x.val ∈ E := mem_sdiff.mpr ⟨x.property, Z⟩
  have o (x : S) (Z : x.val ∈ D₀) : x.val ∈ T := mem_inter.mpr ⟨x.property, Z⟩
  let pos (x : S) := if h : x.val ∈ D₀ then w ⟨x.val, o x h⟩ else k ⟨x.val, n x h⟩
  have p (x : T) : 2 * E.card ≤ (w x).val := (mem_filter.mp (hw x)).2.1
  have Q : Function.Injective pos := by
    intro x y h
    unfold pos at h
    split at h <;> split at h
    · exact Subtype.ext (congrArg (fun t : T => t.val) (w.injective h))
    · have h₁ := p ⟨x.val, o x (by assumption)⟩
      have h₂ := β ⟨y.val, n y (by assumption)⟩
      rw [h] at h₁
      omega
    · have h₁ := p ⟨y.val, o y (by assumption)⟩
      have h₂ := β ⟨x.val, n x (by assumption)⟩
      rw [← h] at h₁
      omega
    · exact Subtype.ext (congrArg (fun t : E => t.val) (ε h))
  have O (x : S) : G.Adj (z (pos x)) x ∧
      G.Adj x (z (finRotate A.card (pos x))) := by
    unfold pos
    split
    · obtain ⟨_, W, α⟩ := (mem_filter.mp (hw ⟨x.val, o x (by assumption)⟩)).2
      exact ⟨W.symm, α⟩
    · exact I ⟨x.val, n x (by assumption)⟩
  have length_eq : A.card + S.card = 2 * m := by omega
  rw [← length_eq]
  exact insertInGaps G (by omega) z S ⟨pos, Q⟩
    (fun x ⟨i, hi⟩ => Finset.disjoint_left.mp M (hi ▸ U i) (C x.property))
    (fun i j h => c _ (U i) _ (U j) (z.injective.ne h)) O (by omega)

end EC3Absorption

namespace EC3Absorption

open Finset SimpleGraph Filter MatchingStability R1H2Proof.FourBlockAbsorption

private def partner (k : Fin 3) : Fin 4 := ![1, 3, 2] k

private lemma partner_ne (k : Fin 3) : partner k ≠ 0 := by
  fin_cases k <;> decide

private lemma partner_mem (k : Fin 3) : (k, {0}, {partner k}) ∈ EC1Joins := by
  fin_cases k <;> decide

private lemma partner_middle (k : Fin 3) (a : k ≠ 1) : partner k = 1 ∨ partner k = 2 := by
  fin_cases k <;> simp_all [partner]

private lemma union_bound {V : Type*} [DecidableEq V] (A B C : Finset V) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- EC3 with the two middle blocks within the reduced-graph error of a quarter. -/
private theorem finish {m d : ℕ} (ε : 2 <= m) (P : 0 < d) (Λ : 1000 * d <= m)
    (c : Fin 3 → SimpleGraph (Fin (4 * m))) [∀ k, DecidableRel (c k).Adj]
    (τ : (⊤ : SimpleGraph (Fin (4 * m))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * m))) (ζ : BlockPartition U)
    (γ : m + 2000 * d <= (U 0).card)
    (v : ∀ k : Fin 3, k ≠ 1 → m <= (U (partner k)).card + 4 * d)
    (δ : ℝ) (hδ : δ * (4 * (m : ℝ)) * (4 * (m : ℝ)) <= (d : ℝ) * d)
    (hδpos : 0 < δ) (Q : HostDensities c σ U δ EC1Joins) :
    ∃ k, cycleGraph (2 * m) ⊑ c k := by
  classical
  let g (k : Fin 3) := c (σ k)
  letI : ∀ k, DecidableRel (g k).Adj := fun k => inferInstanceAs (DecidableRel (c (σ k)).Adj)
  have covers (x y : Fin (4 * m)) (S : x ≠ y) : ∃ k, (g k).Adj x y := by
    have h : (⊤ : SimpleGraph (Fin (4 * m))).Adj x y := S
    rw [τ.1, iSup_adj] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨σ.symm i, by simpa only [g, σ.apply_symm_apply] using hi⟩
  let r (k : Fin 3) := (U 0).filter (fun x => d < (holes (g k) (U (partner k)) x).card)
  let E (k : Fin 3) := (U (partner k)).filter (fun x => (holes (g k) (U 0) x).card ≤ d)
  let A := U 0 \ (r 0 ∪ r 2)
  have f : A ⊆ U 0 := sdiff_subset
  have o (k : Fin 3) : E k ⊆ U (partner k) := filter_subset ..
  have δcap (X Y : Finset (Fin (4 * m))) : δ * (X.card : ℝ) * Y.card ≤ (d : ℝ) * d := by
    have bound (X : Finset (Fin (4 * m))) : (X.card : ℝ) ≤ 4 * (m : ℝ) := by
      exact_mod_cast (show X.card ≤ 4 * m by simpa using card_le_univ X)
    apply le_trans _ hδ
    gcongr <;> apply bound
  have a (k : Fin 3) : (r k).card ≤ d ∧ (U (partner k) \ E k).card ≤ d := by
    have h : (1 - δ) * ((U 0).card : ℝ) * (U (partner k)).card ≤
        ∑ x ∈ U 0, (((U (partner k)).filter ((g k).Adj x)).card : ℝ) := by
      simpa only [singleton_biUnion, g] using Q k {0} {partner k} (partner_mem k)
    refine ⟨bad_card_le_of_dense (g k) _ _ d P δ (δcap _ _) h, ?_⟩
    have Ξ : (∑ x ∈ U 0, (((U (partner k)).filter ((g k).Adj x)).card : ℝ)) =
        ∑ y ∈ U (partner k), (((U 0).filter ((g k).Adj y)).card : ℝ) := by
      exact_mod_cast EC1Interface.relation_count_symm _ _ ((g k).Adj) (fun _ _ h => h.symm)
    rw [Ξ, mul_right_comm (1 - δ)] at h
    have eq : U (partner k) \ E k =
        (U (partner k)).filter (fun x => d < (holes (g k) (U 0) x).card) := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro e
        obtain ⟨J, η⟩ := Finset.mem_sdiff.mp e
        exact ⟨J, lt_of_not_ge fun θ => η (Finset.mem_filter.mpr ⟨J, θ⟩)⟩
      · intro ⟨J, θ⟩
        exact Finset.mem_sdiff.mpr ⟨J, fun η => (not_le_of_gt θ) (Finset.mem_filter.mp η).2⟩
    rw [eq]
    exact bad_card_le_of_dense (g k) _ _ d P δ (δcap _ _) h
  have Z : (U 0).card ≤ A.card + 2 * d := by
    have h₀ := a 0
    have h₂ := a 2
    have h := (card_le_card_sdiff_add_card (s := U 0) (t := r 0 ∪ r 2))
    have J := card_union_le (r 0) (r 2)
    change (U 0).card ≤ A.card + _ at h
    omega
  have u (k : Fin 3) (p : k ≠ 1) : m ≤ (E k).card + 5 * d := by
    have h := card_sdiff_add_card_eq_card (o k)
    have h' := (a k).2
    have Ψ := v k p
    omega
  have b (k : Fin 3) {X : Finset (Fin (4 * m))} (Δ : X ⊆ U 0) :
      ∀ x ∈ E k, (holes (g k) X x).card ≤ d :=
    fun x e => (hole_mono _ Δ x).trans (mem_filter.mp e).2
  have G (k : Fin 3) (p : k ≠ 1) : ∀ x ∈ A, (holes (g k) (E k) x).card ≤ d := by
    intro x e
    apply (hole_mono _ (o k) x).trans
    have ι : x ∉ r k := by
      have h := (mem_sdiff.mp e).2
      fin_cases k
      · exact fun ρ => h (mem_union_left _ ρ)
      · exact (p rfl).elim
      · exact fun ρ => h (mem_union_right _ ρ)
    exact le_of_not_gt (fun h => ι (mem_filter.mpr ⟨f e, h⟩))
  by_contra no
  have N (k : Fin 3) : ¬ cycleGraph (2 * m) ⊑ g k := fun h => no ⟨σ k, h⟩
  have V (k : Fin 3) (p : k ≠ 1) :
      ∃ M ⊆ A, M.card ≤ 20 * d ∧
        ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ (g k).Adj x y := by
    have sep : Disjoint A (E k) := (ζ.1 0 _ (partner_ne k).symm).mono f (o k)
    have size := u k p
    have F : m ≤ (E k).card + m / 20 := by omega
    have ι : (E k).card < m := by
      by_contra! h
      apply N k
      apply EC3DenseJoinProof.dense_bipartite_cycle_with_exceptions m d (g k) A (E k) (E k)
        ε P (by omega) sep Subset.rfl (by omega) h F (b k f)
      intro x e
      have h₁ := b k f x e
      have h₂ := part (g k) A x
      change A.card ≤ 4 * (nb (g k) A x).card
      omega
    rcases exists_maximal_matching (g k) A (2 * (m - (E k).card)) with h | ⟨M, ψ, ω, R⟩
    · exact (N k (EC3Matching.matching_spliced_cycle m d (g k) A (E k)
        ε P (by omega) sep ι F (by omega) (b k f) (G k p) h)).elim
    · exact ⟨M, ψ, by omega, R⟩
  obtain ⟨M₀, sub₀, size₀, free₀⟩ := V 0 (by decide)
  obtain ⟨M₂, sub₂, size₂, free₂⟩ := V 2 (by decide)
  let K := A \ (M₀ ∪ M₂)
  have l : K ⊆ U 0 := sdiff_subset.trans f
  have α : (U 0).card ≤ K.card + 42 * d := by
    have h := card_le_card_sdiff_add_card (s := A) (t := M₀ ∪ M₂)
    have J := card_union_le M₀ M₂
    change A.card ≤ K.card + _ at h
    omega
  have H : m + 1000 * d ≤ K.card := by omega
  have I : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (g 1).Adj x y := by
    intro x e y L S
    have mem₀ : K ⊆ A \ M₀ := fun x e =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp e).1, fun h => (mem_sdiff.mp e).2 (mem_union_left _ h)⟩
    have mem₂ : K ⊆ A \ M₂ := fun x e =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp e).1, fun h => (mem_sdiff.mp e).2 (mem_union_right _ h)⟩
    obtain ⟨k, p⟩ := covers x y S
    fin_cases k
    · exact (free₀ x (mem₀ e) y (mem₀ L) p).elim
    · exact p
    · exact (free₂ x (mem₂ e) y (mem₂ L) p).elim
  let outside := univ \ K
  let C (k : Fin 3) := outside.filter (fun x => K.card ≤ 3 * (nb (g k) K x).card)
  have z (k : Fin 3) : Disjoint K (C k) := disjoint_sdiff.mono_right (filter_subset ..)
  have T (k : Fin 3) : E k ⊆ C k := by
    intro x e
    have h₁ := b k l x e
    have h₂ := part (g k) K x
    have hnot : x ∉ K := fun h => Finset.disjoint_left.mp (ζ.1 0 _ (partner_ne k).symm)
      (l h) (o k e)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hnot⟩, by omega⟩
  have q (k : Fin 3) (p : k ≠ 1) : (C k).card < m := by
    by_contra! h
    apply N k
    have κ := u k p
    apply EC3DenseJoinProof.dense_bipartite_cycle_with_exceptions m d (g k) K (E k) (C k)
      ε P (by omega) (z k) (T k) (by omega) h (by omega) (b k l)
    intro x e
    have W := (mem_filter.mp e).2
    change K.card ≤ 4 * (nb (g k) K x).card
    omega
  have w : outside ⊆ C 0 ∪ C 2 ∪ C 1 := by
    intro x e
    have sub : K ⊆ nb (g 0) K x ∪ nb (g 2) K x ∪ nb (g 1) K x := by
      intro y L
      obtain ⟨k, p⟩ := covers x y (fun h => (mem_sdiff.mp e).2 (h ▸ L))
      fin_cases k
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨L, p⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨L, p⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨L, p⟩))
    have P := (card_le_card sub).trans (union_bound ..)
    by_cases h₀ : x ∈ C 0
    · exact mem_union_left _ (mem_union_left _ h₀)
    by_cases h₂ : x ∈ C 2
    · exact mem_union_left _ (mem_union_right _ h₂)
    have hg (k : Fin 3) (h : x ∉ C k) : 3 * (nb (g k) K x).card < K.card :=
      lt_of_not_ge (fun Θ => h (mem_filter.mpr ⟨e, Θ⟩))
    have χ := hg 0 h₀
    have h2 := hg 2 h₂
    exact mem_union_right _ (mem_filter.mpr ⟨e, by omega⟩)
  have B : 2 * m ≤ K.card + (C 1).card := by
    have J := card_sdiff_add_card_eq_card (subset_univ K)
    change outside.card + K.card = _ at J
    rw [card_univ, Fintype.card_fin] at J
    have h := (card_le_card w).trans (union_bound ..)
    have χ := q 0 (by decide)
    have h2 := q 2 (by decide)
    omega
  have O : ((C 1) \ E 1).card ≤ 50 * d := by
    have n (k : Fin 3) (p : k ≠ 1) (x : Fin (4 * m)) (e : x ∈ E k) :
        x ∉ C 1 := by
      intro D
      have sub : nb (g 1) K x ⊆ holes (g k) K x := by
        intro y L
        obtain ⟨ξ, ν⟩ := mem_filter.mp L
        exact mem_filter.mpr ⟨ξ, fun h =>
          SimpleGraph.disjoint_left.mp (τ.2 _ _ (σ.injective.ne p)) x y h ν⟩
      have W := (mem_filter.mp D).2
      have φ := (card_le_card sub).trans (b k l x e)
      omega
    have sub : C 1 \ E 1 ⊆ (U 0 \ K) ∪ (U 1 \ E 0) ∪ (U 2 \ E 2) ∪ (U 3 \ E 1) := by
      intro x e
      obtain ⟨D, μ⟩ := mem_sdiff.mp e
      have h : x ∈ univ.biUnion U := by rw [ζ.2]; exact mem_univ _
      obtain ⟨j, _, β⟩ := mem_biUnion.mp h
      fin_cases j
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_sdiff.mpr ⟨β, (mem_sdiff.mp (mem_filter.mp D).1).2⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨β, fun h => n 0 (by decide) x h D⟩)))
      · exact mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨β, fun h => n 2 (by decide) x h D⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨β, μ⟩)
    have h := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (union_bound ..) _))
    have Φ := card_sdiff_add_card_eq_card l
    have h₀ : (U 1 \ E 0).card ≤ d := (a 0).2
    have h₂ : (U 2 \ E 2).card ≤ d := (a 2).2
    have h₁ : (U 3 \ E 1).card ≤ d := (a 1).2
    omega
  exact N 1 (cliqueAbsorb (g 1) K (E 1) (C 1) ε P H B (z 1)
    O I (b 1 l) (fun x e => (mem_filter.mp e).2))

private theorem eventual_cycle (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ <= 1) :
    ∃ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∀ (c : Fin 3 → SimpleGraph (Fin (4 * m))) [∀ i, DecidableRel (c i).Adj],
        (⊤ : SimpleGraph (Fin (4 * m))).IsEdgeColouring c →
        HostEC3 m c μ δ → ∃ k, cycleGraph (2 * m) ⊑ c k := by
  let δ : ℝ := μ ^ 2 / 100000000
  refine ⟨δ, by positivity, ?_⟩
  obtain ⟨M, l⟩ := exists_nat_gt (2000 / μ)
  filter_upwards [eventually_ge_atTop (max 2 M)] with m hm c _ hc h
  obtain ⟨σ, U, n, a, density⟩ := h
  let d := Nat.floor (μ * (m : ℝ) / 1000)
  have b : 2000 < μ * (m : ℝ) := by
    have h := l.trans_le (show (M : ℝ) ≤ m by exact_mod_cast (show M ≤ m by omega))
    simpa only [mul_comm] using (div_lt_iff₀ hμ).mp h
  have o : 0 < d := Nat.le_floor (by norm_num; linarith)
  have p : (d : ℝ) ≤ μ * (m : ℝ) / 1000 := Nat.floor_le (by positivity)
  have f : μ * (m : ℝ) / 2000 ≤ (d : ℝ) := by
    have h := Nat.lt_floor_add_one (μ * (m : ℝ) / 1000)
    change μ * (m : ℝ) / 1000 < (d : ℝ) + 1 at h
    linarith
  have hμm := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have g : 1000 * d ≤ m := by exact_mod_cast (show 1000 * (d : ℝ) ≤ m by linarith)
  have j : m + 2000 * d ≤ (U 0).card := by
    exact_mod_cast (show (m : ℝ) + 2000 * d ≤ (U 0).card by linarith [a.1])
  have e (k : Fin 3) (q : k ≠ 1) : m ≤ (U (partner k)).card + 4 * d := by
    exact_mod_cast (show (m : ℝ) ≤ (U (partner k)).card + 4 * d by
      linarith [a.2 (partner k) (partner_middle k q)])
  have hδ : δ * (4 * (m : ℝ)) * (4 * (m : ℝ)) ≤ (d : ℝ) * d := by
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) f)
    dsimp [δ]
    linarith only [sq_nonneg (μ * (m : ℝ))]
  exact finish (by omega) o g c hc σ U n j e δ hδ (by positivity) density

end EC3Absorption

open Filter Finset SimpleGraph MatchingStability

namespace Erdos556H4

private lemma ec1_pair (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC1Joins) : ∃ a b : Fin 4, S = {a} ∧ T = {b} := by
  simp only [EC1Joins, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> cases h <;> exact ⟨_, _, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private lemma ec1_block_permutation :
    ∀ σ : Equiv.Perm (Fin 3), ∃ τ : Equiv.Perm (Fin 4),
      ∀ (k : Fin 3) (a b : Fin 4), (k,{a},{b}) ∈ EC1Joins →
        (σ.symm k,{τ a},{τ b}) ∈ EC1Joins ∨ (σ.symm k,{τ b},{τ a}) ∈ EC1Joins := by
  let _ : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
  let _ : Fintype (Equiv.Perm (Fin 4)) := fintypePerm
  decide

/-- Each permutation of the three opposite edge pairs of a tetrahedron
can be realized by relabelling its vertices. -/
private lemma relabel_ec1 {M : ℕ} (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] {α : ℝ} (h : HostEC1 M c α) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧ BalancedBlockSizes U M α ∧
      HostDensities c (Equiv.refl _) U α EC1Joins := by
  obtain ⟨σ, U, m, e, d⟩ := h
  obtain ⟨τ, hτ⟩ := ec1_block_permutation σ
  let W := fun j => U (τ j)
  refine ⟨W, ⟨fun i j l => m.1 _ _ (τ.injective.ne l), ?_⟩,
    fun j => e (τ j), ?_⟩
  · rw [← m.2]
    ext v
    simp only [mem_biUnion, mem_univ, true_and, W]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨τ i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨τ.symm i, by simpa only [τ.apply_symm_apply] using hi⟩
  · intro k S T h
    obtain ⟨a, b, rfl, rfl⟩ := ec1_pair k S T h
    simp only [singleton_biUnion, Equiv.refl_apply, W]
    rcases hτ k a b h with hab | hba
    · simpa only [singleton_biUnion, σ.apply_symm_apply] using
        d (σ.symm k) {τ a} {τ b} hab
    · have g : (∑ x ∈ U (τ b), (((U (τ a)).filter ((c k).Adj x)).card : ℝ)) =
          ∑ x ∈ U (τ a), (((U (τ b)).filter ((c k).Adj x)).card : ℝ) := by
        exact_mod_cast EC1Interface.relation_count_symm _ _ ((c k).Adj)
          (fun _ _ f => f.symm)
      simpa only [singleton_biUnion, σ.apply_symm_apply, g, mul_right_comm (1 - α)] using
        d (σ.symm k) {τ b} {τ a} hba

open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1

theorem stability : H4 := by
  classical
  unfold H4
  refine ⟨1 / 1000000000, 1, by norm_num, zero_lt_one, ?_⟩
  intro α hα hαsmall μ₁ hμ₁ hμ₁small
  let μ : ℝ := min (μ₁ / 2) (α / 100000)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμlt : μ < μ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hμsmall : μ ≤ α / 100000 := min_le_right _ _
  obtain ⟨δ₃, hδ₃, h⟩ := EC3Absorption.eventual_cycle μ hμ (hμlt.le.trans hμ₁small)
  obtain ⟨M₃, b⟩ := eventually_atTop.mp h
  obtain ⟨θ, d, p⟩ := exists_transfer_parameters α μ δ₃ hα
    (hαsmall.trans (by norm_num)) hμ hμsmall hδ₃
  obtain ⟨M₀, hM₀⟩ := eventual_reduced_host_dichotomy α μ δ₃ θ d p

  refine ⟨μ, hμ, hμlt, fun _ _ => ?_⟩
  filter_upwards [eventually_ge_atTop (2 * max (max M₀ M₃) 1000)] with n hn he
  obtain ⟨M, rfl⟩ := he
  rw [show M + M = 2 * M by omega, show 2 * (2 * M) = 4 * M by omega]
  intro c g
  let _ : ∀ k, DecidableRel (c k).Adj := fun _ => Classical.decRel _
  have a (x : ℝ) : x * (2 * (M : ℝ)) / 2 = x * M := by ring
  rcases hM₀ M (by omega) c g with hcycle | hdata
  · exact Or.inl hcycle
  obtain ⟨D⟩ := hdata
  rcases D.to_host_extremal p g with h1 | h2 | h3
  · obtain ⟨U, i, m, l⟩ := relabel_ec1 c h1
    obtain ⟨f, hf, e⟩ :=
      labeled_density_of_block_partition (4 * M) c (Equiv.refl _) U i α EC1Joins l
    refine Or.inr (Or.inl ⟨f, ?_, e⟩)
    intro j
    simpa only [Nat.cast_mul, Nat.cast_ofNat, a, hf] using m j
  · exact Or.inl (ec2_absorption (by omega) c g hαsmall h2)
  · exact Or.inl (b M (by omega) c g h3)

end Erdos556H4

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H4 :=
  Erdos556H4.stability

