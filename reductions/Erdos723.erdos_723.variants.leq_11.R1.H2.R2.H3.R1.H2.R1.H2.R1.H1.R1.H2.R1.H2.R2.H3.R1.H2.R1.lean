import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Reduction `R1` of `Erdos723...R2.H3.R1.H2`:
In any clique cover containing `tripleA`, `tripleB`, and `firstStarSeeds` (`base5`) where at least
one of `secondStarSeeds` is absent:
* If `secSeedA = {240,513,2056,4098,16640,41988}` is absent, the unique clique covering disjoint
  stars `240` (`{4,5,6,7}`) and `41988` (`{2,10,13,15}`) cannot contain pair `18432` (`{11,14}`),
  which already co-occurs with `240` in `{15,240,5120,8704,18432,33024}`. Classifying the
  4-matchings of `{0,1,3,8,9,11,12,14}` yields exactly four alternative blocks (`altA0..altA3`),
  split across `H1` and `H2`.
* If `secSeedA` is present and `secSeedB = {240,257,516,3072,8194,53256}` is absent, the unique
  clique covering disjoint stars `240` (`{4,5,6,7}`) and `53256` (`{3,12,14,15}`) cannot contain
  pair `8704` (`{9,13}`) or `513` (`{0,9}`), both already co-occurring with `240`. Classifying the
  4-matchings of `{0,1,2,8,9,10,11,13}` yields exactly two alternative blocks (`altB0`, `altB1`),
  forming `H3` and `H4`.

Credit: @kili1.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

open Finset
open scoped BigOperators

private def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

private def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

private abbrev Vertex := ↥vertices
private abbrev Cliques := Fin 111 → Finset Vertex

private def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
private def mask (v : Vertex) : Nat := code v.val

private def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def HasBlock (P : Finset (Fin 111)) (K : Cliques) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, (K p).image mask = b

private def base5 : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988},
   {15,240,5120,8704,18432,33024}, {15,1808,4224,8224,16448,34816},
   {15,1088,6432,8320,16400,33280}}

private def secSeedA : Finset Nat := {240,513,2056,4098,16640,41988}
private def secSeedB : Finset Nat := {240,257,516,3072,8194,53256}

private def base6 : Finset (Finset Nat) := insert secSeedA base5

private def altA0 : Finset Nat := {240,520,2050,4097,16640,41988}
private def altA1 : Finset Nat := {240,258,2056,4608,16385,41988}
private def altA2 : Finset Nat := {240,264,2050,4608,16385,41988}
private def altA3 : Finset Nat := {240,264,2560,4098,16385,41988}

private def altB0 : Finset Nat := {240,516,1025,2050,8448,53256}
private def altB1 : Finset Nat := {240,260,1025,2560,8194,53256}

private def CaseAlts (base alts : Finset (Finset Nat)) : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧
    (∀ b ∈ base, HasBlock P K b) ∧ ∃ b ∈ alts, HasBlock P K b

private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

private def star240 : Vertex := ⟨{4,5,6,7}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def star41988 : Vertex := ⟨{2,10,13,15}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def star53256 : Vertex := ⟨{3,12,14,15}, mem_union.mpr (Or.inl (by simp [stars]))⟩

private theorem no_other_starA : ∀ s ∈ stars,
    Disjoint star240.val s → Disjoint star41988.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint star240.val _) hA | exact (by decide : ¬ Disjoint star41988.val _) hB

private theorem no_other_starB : ∀ s ∈ stars,
    Disjoint star240.val s → Disjoint star53256.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint star240.val _) hA | exact (by decide : ¬ Disjoint star53256.val _) hB

private def remCoordsA : Finset (Fin 16) := {0,1,3,8,9,11,12,14}
private def remPairsA : Finset (Finset (Fin 16)) :=
  {{0,8},{0,9},{0,12},{0,14},{1,8},{1,11},{1,12},{3,8},{3,9},{3,11},{8,14},{9,11},{9,12}}
private def pairsA0 : Finset (Finset (Fin 16)) := {{0,8},{0,9},{0,12},{0,14}}
private def pairsA1 : Finset (Finset (Fin 16)) := {{1,8},{1,11},{1,12}}
private def pairsA3 : Finset (Finset (Fin 16)) := {{3,8},{3,9},{3,11}}
private def all5A : Finset (Finset Nat) := {secSeedA, altA0, altA1, altA2, altA3}

private def remCoordsB : Finset (Fin 16) := {0,1,2,8,9,10,11,13}
private def remPairsB : Finset (Finset (Fin 16)) :=
  {{0,8},{0,10},{1,8},{1,10},{1,11},{1,13},{2,8},{2,9},{2,11},{8,13},{9,11},{10,11}}
private def pairsB0 : Finset (Finset (Fin 16)) := {{0,8},{0,10}}
private def pairsB1 : Finset (Finset (Fin 16)) := {{1,8},{1,10},{1,11},{1,13}}
private def pairsB2 : Finset (Finset (Fin 16)) := {{2,8},{2,9},{2,11}}
private def all3B : Finset (Finset Nat) := {secSeedB, altB0, altB1}

private theorem rem_pair_subsetA (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint star240.val r) (hB : Disjoint star41988.val r)
    (hne : r ≠ {11,14}) : r ∈ remPairsA := by
  have hsub : r ⊆ remCoordsA := by
    intro i hi
    have hiA : i ∉ star240.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ star41988.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [star240, star41988, remCoordsA]
  have hcard : r.card = 2 := (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have hadm : ∀ s ∈ stars, (r ∩ s).card ≤ 1 := (mem_filter.mp hr).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ remCoordsA := hsub (by simp)
  have hb : b ∈ remCoordsA := hsub (by simp)
  have hadm' : ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
    intro s hs ⟨has, hbs⟩
    have hle := hadm s hs
    have hsub2 : ({a, b} : Finset (Fin 16)) ⊆ ({a, b} : Finset (Fin 16)) ∩ s := by
      intro z hz; simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨Or.inl rfl, has⟩
      · exact ⟨Or.inr rfl, hbs⟩
    have h2 : (({a, b} : Finset (Fin 16))).card ≤ (({a, b} : Finset (Fin 16)) ∩ s).card :=
      Finset.card_le_card hsub2
    rw [Finset.card_pair hab] at h2
    omega
  have hs0 := hadm' {0,1,2,3} (by decide)
  have hs1 := hadm' {4,5,6,7} (by decide)
  have hs2 := hadm' {4,8,9,10} (by decide)
  have hs3 := hadm' {5,8,11,12} (by decide)
  have hs4 := hadm' {0,6,11,13} (by decide)
  have hs5 := hadm' {1,7,9,14} (by decide)
  have hs6 := hadm' {2,10,13,15} (by decide)
  have hs7 := hadm' {3,12,14,15} (by decide)
  simp only [remCoordsA, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd (by decide) hne
    | decide
    | (exfalso; exact hs0 (by decide))
    | (exfalso; exact hs1 (by decide))
    | (exfalso; exact hs2 (by decide))
    | (exfalso; exact hs3 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private theorem rem_pair_subsetB (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint star240.val r) (hB : Disjoint star53256.val r)
    (hne1 : r ≠ {9,13}) (hne2 : r ≠ {0,9}) : r ∈ remPairsB := by
  have hsub : r ⊆ remCoordsB := by
    intro i hi
    have hiA : i ∉ star240.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ star53256.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [star240, star53256, remCoordsB]
  have hcard : r.card = 2 := (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have hadm : ∀ s ∈ stars, (r ∩ s).card ≤ 1 := (mem_filter.mp hr).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ remCoordsB := hsub (by simp)
  have hb : b ∈ remCoordsB := hsub (by simp)
  have hadm' : ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
    intro s hs ⟨has, hbs⟩
    have hle := hadm s hs
    have hsub2 : ({a, b} : Finset (Fin 16)) ⊆ ({a, b} : Finset (Fin 16)) ∩ s := by
      intro z hz; simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨Or.inl rfl, has⟩
      · exact ⟨Or.inr rfl, hbs⟩
    have h2 : (({a, b} : Finset (Fin 16))).card ≤ (({a, b} : Finset (Fin 16)) ∩ s).card :=
      Finset.card_le_card hsub2
    rw [Finset.card_pair hab] at h2
    omega
  have hs0 := hadm' {0,1,2,3} (by decide)
  have hs1 := hadm' {4,5,6,7} (by decide)
  have hs2 := hadm' {4,8,9,10} (by decide)
  have hs3 := hadm' {5,8,11,12} (by decide)
  have hs4 := hadm' {0,6,11,13} (by decide)
  have hs5 := hadm' {1,7,9,14} (by decide)
  have hs6 := hadm' {2,10,13,15} (by decide)
  have hs7 := hadm' {3,12,14,15} (by decide)
  simp only [remCoordsB, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd (by decide) hne1
    | exact absurd (by decide) hne2
    | decide
    | (exfalso; exact hs0 (by decide))
    | (exfalso; exact hs1 (by decide))
    | (exfalso; exact hs2 (by decide))
    | (exfalso; exact hs3 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private theorem classify_4pairsA
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ pairsA0)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ pairsA1)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ pairsA3)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairsA)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4) :
    ({240, 41988} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all5A := by
  simp only [pairsA0, mem_insert, mem_singleton] at hp1
  simp only [pairsA1, mem_insert, mem_singleton] at hp2
  simp only [pairsA3, mem_insert, mem_singleton] at hp3
  simp only [remPairsA, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl | rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl <;>
    first
    | exact absurd h12 (by decide)
    | (rcases hp3 with rfl | rfl | rfl <;>
        first
        | exact absurd h13 (by decide)
        | exact absurd h23 (by decide)
        | (rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd h14 (by decide)
            | exact absurd h24 (by decide)
            | exact absurd h34 (by decide)
            | decide))

private theorem classify_4pairsB
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ pairsB0)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ pairsB1)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ pairsB2)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairsB)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4) :
    ({240, 53256} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all3B := by
  simp only [pairsB0, mem_insert, mem_singleton] at hp1
  simp only [pairsB1, mem_insert, mem_singleton] at hp2
  simp only [pairsB2, mem_insert, mem_singleton] at hp3
  simp only [remPairsB, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd h12 (by decide)
    | (rcases hp3 with rfl | rfl | rfl <;>
        first
        | exact absurd h13 (by decide)
        | exact absurd h23 (by decide)
        | (rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd h14 (by decide)
            | exact absurd h24 (by decide)
            | exact absurd h34 (by decide)
            | decide))

private theorem classify_matchingsA (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairsA) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id) :
    ({240, 41988} : Finset Nat) ∪ S.image code ∈ all5A := by
  have h2card : ∀ p ∈ S, p.card = 2 := by
    intro p hp
    have hmem := hsub hp
    simp only [remPairsA, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbi_sub : S.biUnion id ⊆ remCoordsA := by
    intro i hi
    obtain ⟨p, hpS, hip⟩ := mem_biUnion.mp hi
    have hmem := hsub hpS
    have hpsub : p ⊆ remCoordsA := by
      simp only [remPairsA, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hpsub hip
  have hbi_card : (S.biUnion id).card = 8 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ p ∈ S, (id p).card = ∑ _p ∈ S, 2 := Finset.sum_congr rfl fun p hp => h2card p hp
    rw [hsum, sum_const, smul_eq_mul, hcard]
  have hbi_eq : S.biUnion id = remCoordsA :=
    eq_of_subset_of_card_le hbi_sub (by rw [hbi_card]; decide)
  have cover_pt (i : Fin 16) (hi : i ∈ remCoordsA) : ∃ p ∈ S, i ∈ p := by
    rw [← hbi_eq] at hi
    exact mem_biUnion.mp hi
  obtain ⟨p1, hp1S, h0p1⟩ := cover_pt 0 (by decide)
  obtain ⟨p2, hp2S, h1p2⟩ := cover_pt 1 (by decide)
  obtain ⟨p3, hp3S, h3p3⟩ := cover_pt 3 (by decide)
  have hp1 : p1 ∈ pairsA0 := by
    have hmem := hsub hp1S
    simp only [remPairsA, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (0 : Fin 16) ∈ _) h0p1)
  have hp2 : p2 ∈ pairsA1 := by
    have hmem := hsub hp2S
    simp only [remPairsA, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (1 : Fin 16) ∈ _) h1p2)
  have hp3 : p3 ∈ pairsA3 := by
    have hmem := hsub hp3S
    simp only [remPairsA, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (3 : Fin 16) ∈ _) h3p3)
  have hne12 : p1 ≠ p2 := by
    intro h; subst h; simp only [pairsA0, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsA1) hp2
  have hne13 : p1 ≠ p3 := by
    intro h; subst h; simp only [pairsA0, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsA3) hp3
  have hne23 : p2 ≠ p3 := by
    intro h; subst h; simp only [pairsA1, mem_insert, mem_singleton] at hp2
    rcases hp2 with rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsA3) hp3
  have hsub3 : ({p1, p2, p3} : Finset (Finset (Fin 16))) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p1, p2, p3} : Finset (Finset (Fin 16))).card = 3 := by
    rw [card_insert_of_notMem, card_pair hne23]; simp [hne12, hne13]
  have hsdiff_card : (S \ {p1, p2, p3}).card = 1 := by
    rw [card_sdiff_of_subset hsub3, hcard, hcard3]
  obtain ⟨p4, hp4_eq⟩ := card_eq_one.mp hsdiff_card
  have hp4_mem : p4 ∈ S \ {p1, p2, p3} := hp4_eq ▸ mem_singleton_self p4
  obtain ⟨hp4S, hp4Not⟩ := mem_sdiff.mp hp4_mem
  have hne14 : p1 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hne24 : p2 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hne34 : p3 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hSeq : S = {p1, p2, p3, p4} := by
    have hu : {p1, p2, p3} ∪ (S \ {p1, p2, p3}) = S := union_sdiff_of_subset hsub3
    rw [hp4_eq] at hu; rw [← hu]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [hSeq]
  exact classify_4pairsA p1 hp1 p2 hp2 p3 hp3 p4 (hsub hp4S)
    (hdisj hp1S hp2S hne12) (hdisj hp1S hp3S hne13) (hdisj hp1S hp4S hne14)
    (hdisj hp2S hp3S hne23) (hdisj hp2S hp4S hne24) (hdisj hp3S hp4S hne34)

private theorem classify_matchingsB (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairsB) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id) :
    ({240, 53256} : Finset Nat) ∪ S.image code ∈ all3B := by
  have h2card : ∀ p ∈ S, p.card = 2 := by
    intro p hp
    have hmem := hsub hp
    simp only [remPairsB, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbi_sub : S.biUnion id ⊆ remCoordsB := by
    intro i hi
    obtain ⟨p, hpS, hip⟩ := mem_biUnion.mp hi
    have hmem := hsub hpS
    have hpsub : p ⊆ remCoordsB := by
      simp only [remPairsB, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hpsub hip
  have hbi_card : (S.biUnion id).card = 8 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ p ∈ S, (id p).card = ∑ _p ∈ S, 2 := Finset.sum_congr rfl fun p hp => h2card p hp
    rw [hsum, sum_const, smul_eq_mul, hcard]
  have hbi_eq : S.biUnion id = remCoordsB :=
    eq_of_subset_of_card_le hbi_sub (by rw [hbi_card]; decide)
  have cover_pt (i : Fin 16) (hi : i ∈ remCoordsB) : ∃ p ∈ S, i ∈ p := by
    rw [← hbi_eq] at hi
    exact mem_biUnion.mp hi
  obtain ⟨p1, hp1S, h0p1⟩ := cover_pt 0 (by decide)
  obtain ⟨p2, hp2S, h1p2⟩ := cover_pt 1 (by decide)
  obtain ⟨p3, hp3S, h2p3⟩ := cover_pt 2 (by decide)
  have hp1 : p1 ∈ pairsB0 := by
    have hmem := hsub hp1S
    simp only [remPairsB, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (0 : Fin 16) ∈ _) h0p1)
  have hp2 : p2 ∈ pairsB1 := by
    have hmem := hsub hp2S
    simp only [remPairsB, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (1 : Fin 16) ∈ _) h1p2)
  have hp3 : p3 ∈ pairsB2 := by
    have hmem := hsub hp3S
    simp only [remPairsB, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (2 : Fin 16) ∈ _) h2p3)
  have hne12 : p1 ≠ p2 := by
    intro h; subst h; simp only [pairsB0, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsB1) hp2
  have hne13 : p1 ≠ p3 := by
    intro h; subst h; simp only [pairsB0, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsB2) hp3
  have hne23 : p2 ≠ p3 := by
    intro h; subst h; simp only [pairsB1, mem_insert, mem_singleton] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairsB2) hp3
  have hsub3 : ({p1, p2, p3} : Finset (Finset (Fin 16))) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p1, p2, p3} : Finset (Finset (Fin 16))).card = 3 := by
    rw [card_insert_of_notMem, card_pair hne23]; simp [hne12, hne13]
  have hsdiff_card : (S \ {p1, p2, p3}).card = 1 := by
    rw [card_sdiff_of_subset hsub3, hcard, hcard3]
  obtain ⟨p4, hp4_eq⟩ := card_eq_one.mp hsdiff_card
  have hp4_mem : p4 ∈ S \ {p1, p2, p3} := hp4_eq ▸ mem_singleton_self p4
  obtain ⟨hp4S, hp4Not⟩ := mem_sdiff.mp hp4_mem
  have hne14 : p1 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hne24 : p2 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hne34 : p3 ≠ p4 := fun h => hp4Not (h ▸ by simp)
  have hSeq : S = {p1, p2, p3, p4} := by
    have hu : {p1, p2, p3} ∪ (S \ {p1, p2, p3}) = S := union_sdiff_of_subset hsub3
    rw [hp4_eq] at hu; rw [← hu]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [hSeq]
  exact classify_4pairsB p1 hp1 p2 hp2 p3 hp3 p4 (hsub hp4S)
    (hdisj hp1S hp2S hne12) (hdisj hp1S hp3S hne13) (hdisj hp1S hp4S hne14)
    (hdisj hp2S hp3S hne23) (hdisj hp2S hp4S hne24) (hdisj hp3S hp4S hne34)

/-- First two alternative completions of `(240, 41988)` when `secSeedA` is absent. -/
def H1 : Prop := CaseAlts base5 {altA0, altA1}

/-- Last two alternative completions of `(240, 41988)` when `secSeedA` is absent. -/
def H2 : Prop := CaseAlts base5 {altA2, altA3}

/-- Alternative completion `{240,516,1025,2050,8448,53256}` of `(240, 53256)` when `secSeedA` is present. -/
def H3 : Prop := CaseAlts base6 {altB0}

/-- Alternative completion `{240,260,1025,2560,8194,53256}` of `(240, 53256)` when `secSeedA` is present. -/
def H4 : Prop := CaseAlts base6 {altB1}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  rintro ⟨P, K, hCov, ⟨hTriA, hTriB⟩, hFirst, hNotSec⟩
  let K' : Cliques := K
  have hCov' : Cover P K' := hCov
  have hBase5 : ∀ b ∈ base5, HasBlock P K' b := by
    intro b hb
    simp only [base5, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact hTriA
    · exact hTriB
    · exact hFirst _ (by decide)
    · exact hFirst _ (by decide)
    · exact hFirst _ (by decide)
  obtain ⟨hP, _, hSize, hPair⟩ := hCov'
  have hF0 : HasBlock P K' {15,240,5120,8704,18432,33024} := hBase5 _ (by decide)
  by_cases hSecA : HasBlock P K' secSeedA
  · -- secSeedA is present, so secSeedB must be absent
    have hNoSecB : ¬ HasBlock P K' secSeedB := by
      intro hSecB
      apply hNotSec
      intro b hb
      change b ∈ ({secSeedA, secSeedB} : Finset (Finset Nat)) at hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hSecA
      · exact hSecB
    have hBase6 : ∀ b ∈ base6, HasBlock P K' b := by
      intro b hb
      simp only [base6, mem_insert] at hb
      rcases hb with rfl | hb5
      · exact hSecA
      · exact hBase5 b hb5
    have hAB_ne : star240 ≠ star53256 := by decide
    have hAB_disj : Disjoint star240.val star53256.val := by decide
    obtain ⟨p, ⟨hpP, hAp, hBp⟩, hpUniq⟩ := (hPair star240 star53256 hAB_ne).1.mp hAB_disj
    have hStars_eq : (K' p).filter (fun v => v.val ∈ stars) = {star240, star53256} := by
      ext v
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hvP, hvS⟩
        by_contra hne
        push Not at hne
        have hvA : Disjoint star240.val v.val := (hPair star240 v (Ne.symm hne.1)).2 p hpP hAp hvP
        have hvB : Disjoint star53256.val v.val := (hPair star53256 v (Ne.symm hne.2)).2 p hpP hBp hvP
        exact no_other_starB v.val hvS hvA hvB
      · rintro (rfl | rfl)
        · exact ⟨hAp, by simp [star240, stars]⟩
        · exact ⟨hBp, by simp [star53256, stars]⟩
    have hStars_card : ((K' p).filter (fun v => v.val ∈ stars)).card = 2 := by
      rw [hStars_eq, card_pair hAB_ne]
    have hKp_card : (K' p).card = 6 := by
      have := hSize p hpP; rw [hStars_card] at this; omega
    let R : Finset Vertex := (K' p) \ {star240, star53256}
    have hSub2 : ({star240, star53256} : Finset Vertex) ⊆ K' p := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hR_card : R.card = 4 := by
      rw [card_sdiff_of_subset hSub2, hKp_card, card_pair hAB_ne]
    have hR_no8704 : ∀ v ∈ R, v.val ≠ {9,13} := by
      intro v hvR hv_eq
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      obtain ⟨p0, hp0P, hp0Eq⟩ := hF0
      have h240_in : 240 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      have h8704_in : 8704 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      obtain ⟨u1, hu1, hm1⟩ := mem_image.mp h240_in
      obtain ⟨u2, hu2, hm2⟩ := mem_image.mp h8704_in
      have hu1_eq : u1 = star240 := mask_injective (hm1.trans (by decide : 240 = mask star240))
      have hv_mask : mask v = 8704 := by rw [mask, hv_eq]; decide
      have hu2_eq : u2 = v := mask_injective (hm2.trans hv_mask.symm)
      rw [hu1_eq] at hu1; rw [hu2_eq] at hu2
      have hvne : star240 ≠ v := fun h => (by decide : star240.val ≠ {9,13}) (h ▸ hv_eq)
      obtain ⟨q, _, hqUniq⟩ := (hPair star240 v hvne).1.mp ((hPair star240 v hvne).2 p hpP hAp hvP)
      have hpq : p = q := hqUniq p ⟨hpP, hAp, hvP⟩
      have hp0q : p0 = q := hqUniq p0 ⟨hp0P, hu1, hu2⟩
      have hpp0 : p = p0 := hpq.trans hp0q.symm
      have h53256_in : 53256 ∈ (K' p0).image mask := hpp0 ▸ mem_image.mpr ⟨star53256, hBp, by decide⟩
      rw [hp0Eq] at h53256_in
      exact (by decide : ¬ 53256 ∈ ({15,240,5120,8704,18432,33024} : Finset Nat)) h53256_in
    have hR_no513 : ∀ v ∈ R, v.val ≠ {0,9} := by
      intro v hvR hv_eq
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      obtain ⟨p0, hp0P, hp0Eq⟩ := hSecA
      have h240_in : 240 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      have h513_in : 513 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      obtain ⟨u1, hu1, hm1⟩ := mem_image.mp h240_in
      obtain ⟨u2, hu2, hm2⟩ := mem_image.mp h513_in
      have hu1_eq : u1 = star240 := mask_injective (hm1.trans (by decide : 240 = mask star240))
      have hv_mask : mask v = 513 := by rw [mask, hv_eq]; decide
      have hu2_eq : u2 = v := mask_injective (hm2.trans hv_mask.symm)
      rw [hu1_eq] at hu1; rw [hu2_eq] at hu2
      have hvne : star240 ≠ v := fun h => (by decide : star240.val ≠ {0,9}) (h ▸ hv_eq)
      obtain ⟨q, _, hqUniq⟩ := (hPair star240 v hvne).1.mp ((hPair star240 v hvne).2 p hpP hAp hvP)
      have hpq : p = q := hqUniq p ⟨hpP, hAp, hvP⟩
      have hp0q : p0 = q := hqUniq p0 ⟨hp0P, hu1, hu2⟩
      have hpp0 : p = p0 := hpq.trans hp0q.symm
      have h53256_in : 53256 ∈ (K' p0).image mask := hpp0 ▸ mem_image.mpr ⟨star53256, hBp, by decide⟩
      rw [hp0Eq] at h53256_in
      exact (by decide : ¬ 53256 ∈ secSeedA) h53256_in
    let S : Finset (Finset (Fin 16)) := R.image Subtype.val
    have hS_card : S.card = 4 := by
      rw [card_image_of_injective R Subtype.val_injective, hR_card]
    have hS_sub : S ⊆ remPairsB := by
      intro r hr
      obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      have hvNotAB : v ∉ ({star240, star53256} : Finset Vertex) := (mem_sdiff.mp hvR).2
      have hneA : star240 ≠ v := fun h => hvNotAB (h ▸ by simp)
      have hneB : star53256 ≠ v := fun h => hvNotAB (h ▸ by simp)
      have hvNotStar : v.val ∉ stars := by
        intro hs
        have hmem : v ∈ (K' p).filter (fun w => w.val ∈ stars) := mem_filter.mpr ⟨hvP, hs⟩
        rw [hStars_eq] at hmem; exact hvNotAB hmem
      have hvRow : v.val ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1 := by
        rcases mem_union.mp v.property with hs | hr'
        · exact (hvNotStar hs).elim
        · exact hr'
      exact rem_pair_subsetB v.val hvRow ((hPair star240 v hneA).2 p hpP hAp hvP)
        ((hPair star53256 v hneB).2 p hpP hBp hvP) (hR_no8704 v hvR) (hR_no513 v hvR)
    have hS_disj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
      intro x hx y hy hxy
      obtain ⟨vx, hvx, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨vy, hvy, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact (hPair vx vy (fun h => hxy (congrArg Subtype.val h))).2 p hpP
        (mem_sdiff.mp hvx).1 (mem_sdiff.mp hvy).1
    have hBlock_eq : (K' p).image mask = ({240, 53256} : Finset Nat) ∪ S.image code := by
      have hKp_eq : K' p = {star240, star53256} ∪ R := (union_sdiff_of_subset hSub2).symm
      rw [hKp_eq, image_union, image_image]
      exact congrArg (· ∪ _) (by decide)
    have hIn3 : (K' p).image mask ∈ all3B := by
      rw [hBlock_eq]; exact classify_matchingsB S hS_sub hS_card hS_disj
    have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
    simp only [all3B, mem_insert, mem_singleton] at hIn3
    rcases hIn3 with hEq | hEq | hEq
    · exact hNoSecB (hEq ▸ hHas)
    · exact h3 ⟨P, K', hCov, hBase6, altB0, by decide, hEq ▸ hHas⟩
    · exact h4 ⟨P, K', hCov, hBase6, altB1, by decide, hEq ▸ hHas⟩
  · -- secSeedA is absent
    have hAB_ne : star240 ≠ star41988 := by decide
    have hAB_disj : Disjoint star240.val star41988.val := by decide
    obtain ⟨p, ⟨hpP, hAp, hBp⟩, hpUniq⟩ := (hPair star240 star41988 hAB_ne).1.mp hAB_disj
    have hStars_eq : (K' p).filter (fun v => v.val ∈ stars) = {star240, star41988} := by
      ext v
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hvP, hvS⟩
        by_contra hne
        push Not at hne
        have hvA : Disjoint star240.val v.val := (hPair star240 v (Ne.symm hne.1)).2 p hpP hAp hvP
        have hvB : Disjoint star41988.val v.val := (hPair star41988 v (Ne.symm hne.2)).2 p hpP hBp hvP
        exact no_other_starA v.val hvS hvA hvB
      · rintro (rfl | rfl)
        · exact ⟨hAp, by simp [star240, stars]⟩
        · exact ⟨hBp, by simp [star41988, stars]⟩
    have hStars_card : ((K' p).filter (fun v => v.val ∈ stars)).card = 2 := by
      rw [hStars_eq, card_pair hAB_ne]
    have hKp_card : (K' p).card = 6 := by
      have := hSize p hpP; rw [hStars_card] at this; omega
    let R : Finset Vertex := (K' p) \ {star240, star41988}
    have hSub2 : ({star240, star41988} : Finset Vertex) ⊆ K' p := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hR_card : R.card = 4 := by
      rw [card_sdiff_of_subset hSub2, hKp_card, card_pair hAB_ne]
    have hR_no18432 : ∀ v ∈ R, v.val ≠ {11,14} := by
      intro v hvR hv_eq
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      obtain ⟨p0, hp0P, hp0Eq⟩ := hF0
      have h240_in : 240 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      have h18432_in : 18432 ∈ (K' p0).image mask := hp0Eq ▸ by decide
      obtain ⟨u1, hu1, hm1⟩ := mem_image.mp h240_in
      obtain ⟨u2, hu2, hm2⟩ := mem_image.mp h18432_in
      have hu1_eq : u1 = star240 := mask_injective (hm1.trans (by decide : 240 = mask star240))
      have hv_mask : mask v = 18432 := by rw [mask, hv_eq]; decide
      have hu2_eq : u2 = v := mask_injective (hm2.trans hv_mask.symm)
      rw [hu1_eq] at hu1; rw [hu2_eq] at hu2
      have hvne : star240 ≠ v := fun h => (by decide : star240.val ≠ {11,14}) (h ▸ hv_eq)
      obtain ⟨q, _, hqUniq⟩ := (hPair star240 v hvne).1.mp ((hPair star240 v hvne).2 p hpP hAp hvP)
      have hpq : p = q := hqUniq p ⟨hpP, hAp, hvP⟩
      have hp0q : p0 = q := hqUniq p0 ⟨hp0P, hu1, hu2⟩
      have hpp0 : p = p0 := hpq.trans hp0q.symm
      have h41988_in : 41988 ∈ (K' p0).image mask := hpp0 ▸ mem_image.mpr ⟨star41988, hBp, by decide⟩
      rw [hp0Eq] at h41988_in
      exact (by decide : ¬ 41988 ∈ ({15,240,5120,8704,18432,33024} : Finset Nat)) h41988_in
    let S : Finset (Finset (Fin 16)) := R.image Subtype.val
    have hS_card : S.card = 4 := by
      rw [card_image_of_injective R Subtype.val_injective, hR_card]
    have hS_sub : S ⊆ remPairsA := by
      intro r hr
      obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      have hvNotAB : v ∉ ({star240, star41988} : Finset Vertex) := (mem_sdiff.mp hvR).2
      have hneA : star240 ≠ v := fun h => hvNotAB (h ▸ by simp)
      have hneB : star41988 ≠ v := fun h => hvNotAB (h ▸ by simp)
      have hvNotStar : v.val ∉ stars := by
        intro hs
        have hmem : v ∈ (K' p).filter (fun w => w.val ∈ stars) := mem_filter.mpr ⟨hvP, hs⟩
        rw [hStars_eq] at hmem; exact hvNotAB hmem
      have hvRow : v.val ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1 := by
        rcases mem_union.mp v.property with hs | hr'
        · exact (hvNotStar hs).elim
        · exact hr'
      exact rem_pair_subsetA v.val hvRow ((hPair star240 v hneA).2 p hpP hAp hvP)
        ((hPair star41988 v hneB).2 p hpP hBp hvP) (hR_no18432 v hvR)
    have hS_disj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
      intro x hx y hy hxy
      obtain ⟨vx, hvx, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨vy, hvy, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact (hPair vx vy (fun h => hxy (congrArg Subtype.val h))).2 p hpP
        (mem_sdiff.mp hvx).1 (mem_sdiff.mp hvy).1
    have hBlock_eq : (K' p).image mask = ({240, 41988} : Finset Nat) ∪ S.image code := by
      have hKp_eq : K' p = {star240, star41988} ∪ R := (union_sdiff_of_subset hSub2).symm
      rw [hKp_eq, image_union, image_image]
      exact congrArg (· ∪ _) (by decide)
    have hIn5 : (K' p).image mask ∈ all5A := by
      rw [hBlock_eq]; exact classify_matchingsA S hS_sub hS_card hS_disj
    have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
    simp only [all5A, mem_insert, mem_singleton] at hIn5
    rcases hIn5 with hEq | hEq | hEq | hEq | hEq
    · exact hSecA (hEq ▸ hHas)
    · exact h1 ⟨P, K', hCov, hBase5, altA0, by decide, hEq ▸ hHas⟩
    · exact h1 ⟨P, K', hCov, hBase5, altA1, by decide, hEq ▸ hHas⟩
    · exact h2 ⟨P, K', hCov, hBase5, altA2, by decide, hEq ▸ hHas⟩
    · exact h2 ⟨P, K', hCov, hBase5, altA3, by decide, hEq ▸ hHas⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
