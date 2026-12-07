import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Reduction `R1` of `Erdos723...R2.H3.R1.H3`:
In any clique cover with the seven present seed blocks (`tripleA`, `tripleB`, `firstStarSeeds`,
`secondStarSeeds`) and missing `lastSeed`, the unique clique containing the disjoint stars
`10305` (`{0,6,11,13}`) and `17026` (`{1,7,9,14}`) must contain four pairwise disjoint admissible
pairs partitioning the remaining eight coordinates `{2,3,4,5,8,10,12,15}` without reusing both
`5120` and `33024` (which already appear together in `{15,240,5120,8704,18432,33024}`).
There are exactly seven such alternative blocks, split into four hypotheses `H1..H4`.

Credit: @kili1.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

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

private def base7 : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988},
   {15,240,5120,8704,18432,33024}, {15,1808,4224,8224,16448,34816},
   {15,1088,6432,8320,16400,33280}, {240,513,2056,4098,16640,41988},
   {240,257,516,3072,8194,53256}}

private def lastSeed : Finset Nat := {20,264,5120,10305,17026,32800}

private def alt0 : Finset Nat := {36,264,5120,10305,17026,32784}
private def alt1 : Finset Nat := {36,1032,4112,10305,17026,33024}
private def alt2 : Finset Nat := {24,260,5120,10305,17026,32800}
private def alt3 : Finset Nat := {40,260,5120,10305,17026,32784}
private def alt4 : Finset Nat := {260,1032,4112,10305,17026,32800}
private def alt5 : Finset Nat := {24,1056,4100,10305,17026,33024}
private def alt6 : Finset Nat := {264,1056,4100,10305,17026,32784}

private def CaseAlts (alts : Finset (Finset Nat)) : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧
    (∀ b ∈ base7, HasBlock P K b) ∧ ∃ b ∈ alts, HasBlock P K b

private def starA : Vertex := ⟨{0,6,11,13}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def starB : Vertex := ⟨{1,7,9,14}, mem_union.mpr (Or.inl (by simp [stars]))⟩

private def remCoords : Finset (Fin 16) := {2,3,4,5,8,10,12,15}

private def remPairs : Finset (Finset (Fin 16)) :=
  {{2,4},{2,5},{2,8},{2,12},{3,4},{3,5},{3,8},{3,10},{4,12},{4,15},{5,10},{5,15},{8,15},{10,12}}

private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

private theorem no_other_star : ∀ s ∈ stars,
    Disjoint starA.val s → Disjoint starB.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint starA.val _) hA | exact (by decide : ¬ Disjoint starB.val _) hB

private theorem rem_pair_subset (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint starA.val r) (hB : Disjoint starB.val r) : r ∈ remPairs := by
  have hsub : r ⊆ remCoords := by
    intro i hi
    have hiA : i ∉ starA.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ starB.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [starA, starB, remCoords]
  have hcard : r.card = 2 := (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have hadm : ∀ s ∈ stars, (r ∩ s).card ≤ 1 := (mem_filter.mp hr).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ remCoords := hsub (by simp)
  have hb : b ∈ remCoords := hsub (by simp)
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
  simp only [remCoords, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | decide
    | (exfalso; exact hs0 (by decide))
    | (exfalso; exact hs1 (by decide))
    | (exfalso; exact hs2 (by decide))
    | (exfalso; exact hs3 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private def pairs2 : Finset (Finset (Fin 16)) := {{2,4},{2,5},{2,8},{2,12}}
private def pairs3 : Finset (Finset (Fin 16)) := {{3,4},{3,5},{3,8},{3,10}}
private def pairs15 : Finset (Finset (Fin 16)) := {{4,15},{5,15},{8,15}}

private def all8Blocks : Finset (Finset Nat) :=
  {lastSeed, alt0, alt1, alt2, alt3, alt4, alt5, alt6}

private theorem classify_4pairs
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ pairs2)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ pairs3)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ pairs15)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairs)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4)
    (hnot : ¬ (({10,12} : Finset (Fin 16)) ∈ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))) ∧
         ({8,15} : Finset (Fin 16)) ∈ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))))) :
    ({10305, 17026} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all8Blocks := by
  simp only [pairs2, mem_insert, mem_singleton] at hp1
  simp only [pairs3, mem_insert, mem_singleton] at hp2
  simp only [pairs15, mem_insert, mem_singleton] at hp3
  simp only [remPairs, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl | rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd h12 (by decide)
    | (rcases hp3 with rfl | rfl | rfl <;>
        first
        | exact absurd h13 (by decide)
        | exact absurd h23 (by decide)
        | (rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd h14 (by decide)
            | exact absurd h24 (by decide)
            | exact absurd h34 (by decide)
            | exact absurd (by decide) hnot
            | decide))

private theorem classify_matchings (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairs) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id)
    (hnot : ¬ ({10,12} ∈ S ∧ {8,15} ∈ S)) :
    ({10305, 17026} : Finset Nat) ∪ S.image code ∈ all8Blocks := by
  have h2card : ∀ p ∈ S, p.card = 2 := by
    intro p hp
    have hmem := hsub hp
    simp only [remPairs, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbi_sub : S.biUnion id ⊆ remCoords := by
    intro i hi
    obtain ⟨p, hpS, hip⟩ := mem_biUnion.mp hi
    have hmem := hsub hpS
    have hpsub : p ⊆ remCoords := by
      simp only [remPairs, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hpsub hip
  have hbi_card : (S.biUnion id).card = 8 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ p ∈ S, (id p).card = ∑ _p ∈ S, 2 := Finset.sum_congr rfl fun p hp => h2card p hp
    rw [hsum, sum_const, smul_eq_mul, hcard]
  have hbi_eq : S.biUnion id = remCoords :=
    eq_of_subset_of_card_le hbi_sub (by rw [hbi_card]; decide)
  have cover_pt (i : Fin 16) (hi : i ∈ remCoords) : ∃ p ∈ S, i ∈ p := by
    rw [← hbi_eq] at hi
    exact mem_biUnion.mp hi
  obtain ⟨p1, hp1S, h2p1⟩ := cover_pt 2 (by decide)
  obtain ⟨p2, hp2S, h3p2⟩ := cover_pt 3 (by decide)
  obtain ⟨p3, hp3S, h15p3⟩ := cover_pt 15 (by decide)
  have hp1 : p1 ∈ pairs2 := by
    have hmem := hsub hp1S
    simp only [remPairs, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (2 : Fin 16) ∈ _) h2p1)
  have hp2 : p2 ∈ pairs3 := by
    have hmem := hsub hp2S
    simp only [remPairs, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (3 : Fin 16) ∈ _) h3p2)
  have hp3 : p3 ∈ pairs15 := by
    have hmem := hsub hp3S
    simp only [remPairs, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (15 : Fin 16) ∈ _) h15p3)
  have hne12 : p1 ≠ p2 := by
    intro h; subst h
    simp only [pairs2, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairs3) hp2
  have hne13 : p1 ≠ p3 := by
    intro h; subst h
    simp only [pairs2, mem_insert, mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairs15) hp3
  have hne23 : p2 ≠ p3 := by
    intro h; subst h
    simp only [pairs3, mem_insert, mem_singleton] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∈ pairs15) hp3
  have hsub3 : ({p1, p2, p3} : Finset (Finset (Fin 16))) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p1, p2, p3} : Finset (Finset (Fin 16))).card = 3 := by
    rw [card_insert_of_notMem, card_pair hne23]
    simp [hne12, hne13]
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
    rw [hp4_eq] at hu
    rw [← hu]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [hSeq] at hnot ⊢
  exact classify_4pairs p1 hp1 p2 hp2 p3 hp3 p4 (hsub hp4S)
    (hdisj hp1S hp2S hne12) (hdisj hp1S hp3S hne13) (hdisj hp1S hp4S hne14)
    (hdisj hp2S hp3S hne23) (hdisj hp2S hp4S hne24) (hdisj hp3S hp4S hne34) hnot

/-- The two alternative completions of `(10305, 17026)` containing pair `36`. -/
def H1 : Prop := CaseAlts {alt0, alt1}

/-- The three alternative completions of `(10305, 17026)` containing pair `260`. -/
def H2 : Prop := CaseAlts {alt2, alt3, alt4}

/-- Alternative completion `{24, 1056, 4100, 10305, 17026, 33024}` of `(10305, 17026)`. -/
def H3 : Prop := CaseAlts {alt5}

/-- Alternative completion `{264, 1056, 4100, 10305, 17026, 32784}` of `(10305, 17026)`. -/
def H4 : Prop := CaseAlts {alt6}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4
  rintro ⟨P, K, hCov, ⟨hTriA, hTriB⟩, hFirst, hSecond, hNoLast⟩
  let K' : Cliques := K
  have hCov' : Cover P K' := hCov
  have hBase7 : ∀ b ∈ base7, HasBlock P K' b := by
    intro b hb
    simp only [base7, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hTriA
    · exact hTriB
    · exact hFirst _ (by decide)
    · exact hFirst _ (by decide)
    · exact hFirst _ (by decide)
    · exact hSecond _ (by decide)
    · exact hSecond _ (by decide)
  have hAB_ne : starA ≠ starB := by decide
  have hAB_disj : Disjoint starA.val starB.val := by decide
  obtain ⟨p, ⟨hpP, hpA, hpB⟩, _⟩ := (hCov'.2.2.2 starA starB hAB_ne).1.mp hAB_disj
  have hStarsIn : (K' p).filter (fun v => v.val ∈ stars) = {starA, starB} := by
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hvKp, hvStar⟩
      by_cases hvA : v = starA
      · simp [hvA]
      · by_cases hvB : v = starB
        · simp [hvB]
        · have dA := (hCov'.2.2.2 starA v (Ne.symm hvA)).2 p hpP hpA hvKp
          have dB := (hCov'.2.2.2 starB v (Ne.symm hvB)).2 p hpP hpB hvKp
          exact (no_other_star v.val hvStar dA dB).elim
    · intro hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨hpA, by simp [starA, stars]⟩
      · exact ⟨hpB, by simp [starB, stars]⟩
  have hStarCard : ((K' p).filter (fun v => v.val ∈ stars)).card = 2 := by
    rw [hStarsIn, card_pair hAB_ne]
  have hKpCard : (K' p).card = 6 := by
    have hw := hCov'.2.2.1 p hpP
    omega
  let R : Finset Vertex := (K' p).filter (fun v => v.val ∉ stars)
  have hRcard : R.card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := K' p) (p := fun v : Vertex => v.val ∈ stars)
    change ((K' p).filter (fun v => v.val ∈ stars)).card + R.card = (K' p).card at hsplit
    omega
  let S : Finset (Finset (Fin 16)) := R.image Subtype.val
  have hScard : S.card = 4 := by
    rw [card_image_of_injective R Subtype.val_injective, hRcard]
  have hSsub : S ⊆ remPairs := by
    intro r hr
    obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
    obtain ⟨hvKp, hvNotStar⟩ := mem_filter.mp hvR
    have hvRow := (mem_union.mp v.property).resolve_left hvNotStar
    have hvNeA : v ≠ starA := fun h => hvNotStar (h ▸ by simp [starA, stars])
    have hvNeB : v ≠ starB := fun h => hvNotStar (h ▸ by simp [starB, stars])
    have dA := (hCov'.2.2.2 starA v (Ne.symm hvNeA)).2 p hpP hpA hvKp
    have dB := (hCov'.2.2.2 starB v (Ne.symm hvNeB)).2 p hpP hpB hvKp
    exact rem_pair_subset v.val hvRow dA dB
  have hSdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
    intro a ha b hb hne
    obtain ⟨u, huR, huEq⟩ := mem_image.mp ha
    obtain ⟨w, hwR, hwEq⟩ := mem_image.mp hb
    have huw : u ≠ w := fun h => hne (huEq.symm.trans (congrArg Subtype.val h |>.trans hwEq))
    exact huEq ▸ hwEq ▸ (hCov'.2.2.2 u w huw).2 p hpP (mem_filter.mp huR).1 (mem_filter.mp hwR).1
  have hSnotBoth : ¬ ({10,12} ∈ S ∧ {8,15} ∈ S) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, huR, huEq⟩ := mem_image.mp h1
    obtain ⟨w, hwR, hwEq⟩ := mem_image.mp h2
    have huKp := (mem_filter.mp huR).1
    have hwKp := (mem_filter.mp hwR).1
    have huw : u ≠ w := fun h => (by decide : ({10,12} : Finset (Fin 16)) ≠ {8,15}) (huEq.symm.trans (congrArg Subtype.val h |>.trans hwEq))
    have hmu : mask u = 5120 := by rw [mask, huEq]; decide
    have hmw : mask w = 33024 := by rw [mask, hwEq]; decide
    obtain ⟨q, hqP, hqImg⟩ := hFirst {15,240,5120,8704,18432,33024} (by decide)
    have hqImg' : (K' q).image mask = {15,240,5120,8704,18432,33024} := hqImg
    have huKq : u ∈ K' q := by
      have hm : mask u ∈ (K' q).image mask := by rw [hqImg', hmu]; decide
      obtain ⟨u', hu', heq⟩ := mem_image.mp hm
      exact mask_injective heq ▸ hu'
    have hwKq : w ∈ K' q := by
      have hm : mask w ∈ (K' q).image mask := by rw [hqImg', hmw]; decide
      obtain ⟨w', hw', heq⟩ := mem_image.mp hm
      exact mask_injective heq ▸ hw'
    have hdisj := (hCov'.2.2.2 u w huw).2 p hpP huKp hwKp
    obtain ⟨_, _, huniq⟩ := (hCov'.2.2.2 u w huw).1.mp hdisj
    have hpq : p = q := (huniq p ⟨hpP, huKp, hwKp⟩).trans (huniq q ⟨hqP, huKq, hwKq⟩).symm
    have hAmem : mask starA ∈ (K' q).image mask := hpq ▸ mem_image_of_mem mask hpA
    rw [hqImg'] at hAmem
    have hA10305 : mask starA = 10305 := by decide
    rw [hA10305] at hAmem
    exact (by decide : ¬ (10305 : Nat) ∈ ({15,240,5120,8704,18432,33024} : Finset Nat)) hAmem
  have hImgEq : (K' p).image mask = ({10305, 17026} : Finset Nat) ∪ S.image code := by
    have hUnion : K' p = ({starA, starB} : Finset Vertex) ∪ R := by
      rw [← hStarsIn]
      exact (filter_union_filter_not_eq (fun v : Vertex => v.val ∈ stars) (K' p)).symm
    rw [hUnion, image_union]
    have hLeft : ({starA, starB} : Finset Vertex).image mask = {10305, 17026} := by
      simp [image_insert, image_singleton, mask, starA, starB, code]
    have hRight : R.image mask = S.image code := by
      rw [image_image]
      rfl
    rw [hLeft, hRight]
  have hIn8 : (K' p).image mask ∈ all8Blocks :=
    hImgEq ▸ classify_matchings S hSsub hScard hSdisj hSnotBoth
  have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
  simp only [all8Blocks, mem_insert, mem_singleton] at hIn8
  rcases hIn8 with heq | heq | heq | heq | heq | heq | heq | heq
  · exact hNoLast ⟨p, hpP, heq⟩
  · exact h1 ⟨P, K', hCov', hBase7, alt0, by simp, heq ▸ hHas⟩
  · exact h1 ⟨P, K', hCov', hBase7, alt1, by simp, heq ▸ hHas⟩
  · exact h2 ⟨P, K', hCov', hBase7, alt2, by simp, heq ▸ hHas⟩
  · exact h2 ⟨P, K', hCov', hBase7, alt3, by simp, heq ▸ hHas⟩
  · exact h2 ⟨P, K', hCov', hBase7, alt4, by simp, heq ▸ hHas⟩
  · exact h3 ⟨P, K', hCov', hBase7, alt5, by simp, heq ▸ hHas⟩
  · exact h4 ⟨P, K', hCov', hBase7, alt6, by simp, heq ▸ hHas⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
