import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Reduction `R1` of `Erdos723...R2.H3.R1.H1`:
In any clique cover containing `tripleA` and `tripleB` (`base2`) where at least one block in
`firstStarSeeds` is absent:
* If `fSeed0 = {15,240,5120,8704,18432,33024}` is absent, the unique clique covering disjoint
  stars `15` (`{0,1,2,3}`) and `240` (`{4,5,6,7}`) has 7 non-seed completions of `{8..15}`,
  split across `H1` (4 blocks) and `H2` (3 blocks).
* If `fSeed0` is present and `fSeed1 = {15,1808,4224,8224,16448,34816}` is absent, the unique
  clique covering stars `15` and `1808` (`{4,8,9,10}`) avoids `18432` (`{11,14}`, already paired
  with `15` in `fSeed0`), leaving 4 non-seed completions (`H3`).
* If `fSeed0` and `fSeed1` are present and `fSeed2 = {15,1088,6432,8320,16400,33280}` is absent,
  the unique clique covering stars `15` and `6432` (`{5,8,11,12}`) avoids `8704` (`{9,13}`) and
  `16448` (`{6,14}`), leaving 3 non-seed completions (`H4`).

Credit: @kili1.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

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

private def base2 : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}}

private def fSeed0 : Finset Nat := {15,240,5120,8704,18432,33024}
private def fSeed1 : Finset Nat := {15,1808,4224,8224,16448,34816}
private def fSeed2 : Finset Nat := {15,1088,6432,8320,16400,33280}

private def base3 : Finset (Finset Nat) := insert fSeed0 base2
private def base4 : Finset (Finset Nat) := insert fSeed1 base3

private def alt0_0 : Finset Nat := {15,240,4608,8448,17408,34816}
private def alt0_1 : Finset Nat := {15,240,5120,8448,18432,33280}
private def alt0_2 : Finset Nat := {15,240,5120,8704,16640,34816}
private def alt0_3 : Finset Nat := {15,240,3072,12288,16640,33280}
private def alt0_4 : Finset Nat := {15,240,2560,5120,24576,33024}
private def alt0_5 : Finset Nat := {15,240,2560,12288,17408,33024}
private def alt0_6 : Finset Nat := {15,240,3072,4608,24576,33024}

private def alt1_0 : Finset Nat := {15,1808,4160,8320,16416,34816}
private def alt1_1 : Finset Nat := {15,1808,2176,12288,16416,32832}
private def alt1_2 : Finset Nat := {15,1808,2176,4160,24576,32800}
private def alt1_3 : Finset Nat := {15,1808,2176,12288,16448,32800}

private def alt2_0 : Finset Nat := {15,576,6432,8208,17408,32896}
private def alt2_1 : Finset Nat := {15,576,1152,6432,24576,32784}
private def alt2_2 : Finset Nat := {15,576,6432,8320,17408,32784}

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

private def star15 : Vertex := ⟨{0,1,2,3}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def star240 : Vertex := ⟨{4,5,6,7}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def star1808 : Vertex := ⟨{4,8,9,10}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def star6432 : Vertex := ⟨{5,8,11,12}, mem_union.mpr (Or.inl (by simp [stars]))⟩

private theorem no_other_star0 : ∀ s ∈ stars, Disjoint star15.val s → Disjoint star240.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint star15.val _) hA | exact (by decide : ¬ Disjoint star240.val _) hB

private theorem no_other_star1 : ∀ s ∈ stars, Disjoint star15.val s → Disjoint star1808.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint star15.val _) hA | exact (by decide : ¬ Disjoint star1808.val _) hB

private theorem no_other_star2 : ∀ s ∈ stars, Disjoint star15.val s → Disjoint star6432.val s → False := by
  intro s hs hA hB
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide : ¬ Disjoint star15.val _) hA | exact (by decide : ¬ Disjoint star6432.val _) hB

private def remCoords0 : Finset (Fin 16) := {8,9,10,11,12,13,14,15}
private def remPairs0 : Finset (Finset (Fin 16)) :=
  {{8,13},{8,14},{8,15},{9,11},{9,12},{9,13},{9,15},{10,11},{10,12},{10,14},{11,14},{11,15},{12,13},{13,14}}
private def p0A : Finset (Finset (Fin 16)) := {{8,13},{8,14},{8,15}}
private def p0B : Finset (Finset (Fin 16)) := {{9,11},{9,12},{9,13},{9,15}}
private def p0C : Finset (Finset (Fin 16)) := {{10,11},{10,12},{10,14}}
private def all8_0 : Finset (Finset Nat) := {fSeed0, alt0_0, alt0_1, alt0_2, alt0_3, alt0_4, alt0_5, alt0_6}

private def remCoords1 : Finset (Fin 16) := {5,6,7,11,12,13,14,15}
private def remPairs1 : Finset (Finset (Fin 16)) :=
  {{5,13},{5,14},{5,15},{6,12},{6,14},{6,15},{7,11},{7,12},{7,13},{7,15},{11,15},{12,13},{13,14}}
private def p1A : Finset (Finset (Fin 16)) := {{5,13},{5,14},{5,15}}
private def p1B : Finset (Finset (Fin 16)) := {{6,12},{6,14},{6,15}}
private def p1C : Finset (Finset (Fin 16)) := {{7,11},{11,15}}
private def all5_1 : Finset (Finset Nat) := {fSeed1, alt1_0, alt1_1, alt1_2, alt1_3}

private def remCoords2 : Finset (Fin 16) := {4,6,7,9,10,13,14,15}
private def remPairs2 : Finset (Finset (Fin 16)) :=
  {{4,13},{4,14},{4,15},{6,9},{6,10},{6,15},{7,10},{7,13},{7,15},{9,15},{10,14},{13,14}}
private def p2A : Finset (Finset (Fin 16)) := {{4,13},{4,14},{4,15}}
private def p2B : Finset (Finset (Fin 16)) := {{7,10},{7,13},{7,15}}
private def p2C : Finset (Finset (Fin 16)) := {{6,9},{9,15}}
private def all4_2 : Finset (Finset Nat) := {fSeed2, alt2_0, alt2_1, alt2_2}

private theorem not_in_same_star {a b : Fin 16} (hab : a ≠ b)
    (hadm : ∀ s ∈ stars, (({a, b} : Finset (Fin 16)) ∩ s).card ≤ 1) :
    ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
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

private theorem rem_pair_subset0 (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint star15.val r) (hB : Disjoint star240.val r) : r ∈ remPairs0 := by
  have hsub : r ⊆ remCoords0 := by
    intro i hi
    have hiA : i ∉ star15.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ star240.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [star15, star240, remCoords0]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have ha : a ∈ remCoords0 := hsub (by simp)
  have hb : b ∈ remCoords0 := hsub (by simp)
  have hadm' := not_in_same_star hab (mem_filter.mp hr).2
  have hs2 := hadm' {4,8,9,10} (by decide)
  have hs3 := hadm' {5,8,11,12} (by decide)
  have hs4 := hadm' {0,6,11,13} (by decide)
  have hs5 := hadm' {1,7,9,14} (by decide)
  have hs6 := hadm' {2,10,13,15} (by decide)
  have hs7 := hadm' {3,12,14,15} (by decide)
  simp only [remCoords0, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | decide
    | (exfalso; exact hs2 (by decide))
    | (exfalso; exact hs3 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private theorem rem_pair_subset1 (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint star15.val r) (hB : Disjoint star1808.val r)
    (hne : r ≠ {11,14}) : r ∈ remPairs1 := by
  have hsub : r ⊆ remCoords1 := by
    intro i hi
    have hiA : i ∉ star15.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ star1808.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [star15, star1808, remCoords1]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have ha : a ∈ remCoords1 := hsub (by simp)
  have hb : b ∈ remCoords1 := hsub (by simp)
  have hadm' := not_in_same_star hab (mem_filter.mp hr).2
  have hs1 := hadm' {4,5,6,7} (by decide)
  have hs3 := hadm' {5,8,11,12} (by decide)
  have hs4 := hadm' {0,6,11,13} (by decide)
  have hs5 := hadm' {1,7,9,14} (by decide)
  have hs6 := hadm' {2,10,13,15} (by decide)
  have hs7 := hadm' {3,12,14,15} (by decide)
  simp only [remCoords1, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd (by decide) hne
    | decide
    | (exfalso; exact hs1 (by decide))
    | (exfalso; exact hs3 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private theorem rem_pair_subset2 (r : Finset (Fin 16))
    (hr : r ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1)
    (hA : Disjoint star15.val r) (hB : Disjoint star6432.val r)
    (hne1 : r ≠ {9,13}) (hne2 : r ≠ {6,14}) : r ∈ remPairs2 := by
  have hsub : r ⊆ remCoords2 := by
    intro i hi
    have hiA : i ∉ star15.val := Finset.disjoint_right.mp hA hi
    have hiB : i ∉ star6432.val := Finset.disjoint_right.mp hB hi
    fin_cases i <;> simp_all [star15, star6432, remCoords2]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hr).1).2
  have ha : a ∈ remCoords2 := hsub (by simp)
  have hb : b ∈ remCoords2 := hsub (by simp)
  have hadm' := not_in_same_star hab (mem_filter.mp hr).2
  have hs1 := hadm' {4,5,6,7} (by decide)
  have hs2 := hadm' {4,8,9,10} (by decide)
  have hs4 := hadm' {0,6,11,13} (by decide)
  have hs5 := hadm' {1,7,9,14} (by decide)
  have hs6 := hadm' {2,10,13,15} (by decide)
  have hs7 := hadm' {3,12,14,15} (by decide)
  simp only [remCoords2, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd (by decide) hne1
    | exact absurd (by decide) hne2
    | decide
    | (exfalso; exact hs1 (by decide))
    | (exfalso; exact hs2 (by decide))
    | (exfalso; exact hs4 (by decide))
    | (exfalso; exact hs5 (by decide))
    | (exfalso; exact hs6 (by decide))
    | (exfalso; exact hs7 (by decide))

private theorem classify_4pairs0
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ p0A)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ p0B)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ p0C)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairs0)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4) :
    ({15, 240} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all8_0 := by
  simp only [p0A, mem_insert, mem_singleton] at hp1
  simp only [p0B, mem_insert, mem_singleton] at hp2
  simp only [p0C, mem_insert, mem_singleton] at hp3
  simp only [remPairs0, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl | rfl <;>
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
            | decide))

private theorem classify_4pairs1
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ p1A)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ p1B)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ p1C)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairs1)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4) :
    ({15, 1808} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all5_1 := by
  simp only [p1A, mem_insert, mem_singleton] at hp1
  simp only [p1B, mem_insert, mem_singleton] at hp2
  simp only [p1C, mem_insert, mem_singleton] at hp3
  simp only [remPairs1, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl <;>
    first
    | exact absurd h12 (by decide)
    | (rcases hp3 with rfl | rfl <;>
        first
        | exact absurd h13 (by decide)
        | exact absurd h23 (by decide)
        | (rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd h14 (by decide)
            | exact absurd h24 (by decide)
            | exact absurd h34 (by decide)
            | decide))

private theorem classify_4pairs2
    (p1 : Finset (Fin 16)) (hp1 : p1 ∈ p2A)
    (p2 : Finset (Fin 16)) (hp2 : p2 ∈ p2B)
    (p3 : Finset (Fin 16)) (hp3 : p3 ∈ p2C)
    (p4 : Finset (Fin 16)) (hp4 : p4 ∈ remPairs2)
    (h12 : Disjoint p1 p2) (h13 : Disjoint p1 p3) (h14 : Disjoint p1 p4)
    (h23 : Disjoint p2 p3) (h24 : Disjoint p2 p4) (h34 : Disjoint p3 p4) :
    ({15, 6432} : Finset Nat) ∪ ({p1, p2, p3, p4} : Finset (Finset (Fin 16))).image code ∈ all4_2 := by
  simp only [p2A, mem_insert, mem_singleton] at hp1
  simp only [p2B, mem_insert, mem_singleton] at hp2
  simp only [p2C, mem_insert, mem_singleton] at hp3
  simp only [remPairs2, mem_insert, mem_singleton] at hp4
  rcases hp1 with rfl | rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl <;>
    first
    | exact absurd h12 (by decide)
    | (rcases hp3 with rfl | rfl <;>
        first
        | exact absurd h13 (by decide)
        | exact absurd h23 (by decide)
        | (rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd h14 (by decide)
            | exact absurd h24 (by decide)
            | exact absurd h34 (by decide)
            | decide))

private theorem matching_split (S U : Finset (Finset (Fin 16))) (C : Finset (Fin 16))
    (c1 c2 c3 : Fin 16)
    (hsub : S ⊆ U) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id)
    (h2 : ∀ p ∈ U, p.card = 2) (hUC : ∀ p ∈ U, p ⊆ C) (hC8 : C.card = 8)
    (hc1 : c1 ∈ C) (hc2 : c2 ∈ C) (hc3 : c3 ∈ C)
    (hno12 : ∀ p ∈ U, ¬ (c1 ∈ p ∧ c2 ∈ p))
    (hno13 : ∀ p ∈ U, ¬ (c1 ∈ p ∧ c3 ∈ p))
    (hno23 : ∀ p ∈ U, ¬ (c2 ∈ p ∧ c3 ∈ p)) :
    ∃ p1 p2 p3 p4 : Finset (Fin 16),
      p1 ∈ U ∧ c1 ∈ p1 ∧ p2 ∈ U ∧ c2 ∈ p2 ∧ p3 ∈ U ∧ c3 ∈ p3 ∧ p4 ∈ U ∧
      Disjoint p1 p2 ∧ Disjoint p1 p3 ∧ Disjoint p1 p4 ∧
      Disjoint p2 p3 ∧ Disjoint p2 p4 ∧ Disjoint p3 p4 ∧ S = {p1, p2, p3, p4} := by
  have hbi_sub : S.biUnion id ⊆ C := by
    intro i hi
    obtain ⟨p, hpS, hip⟩ := mem_biUnion.mp hi
    exact hUC p (hsub hpS) hip
  have hbi_card : (S.biUnion id).card = 8 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ p ∈ S, (id p).card = ∑ _p ∈ S, 2 := Finset.sum_congr rfl fun p hp => h2 p (hsub hp)
    rw [hsum, sum_const, smul_eq_mul, hcard]
  have hbi_eq : S.biUnion id = C := eq_of_subset_of_card_le hbi_sub (by rw [hbi_card, hC8])
  have cover_pt (i : Fin 16) (hi : i ∈ C) : ∃ p ∈ S, i ∈ p := by
    rw [← hbi_eq] at hi; exact mem_biUnion.mp hi
  obtain ⟨p1, hp1S, h1p1⟩ := cover_pt c1 hc1
  obtain ⟨p2, hp2S, h2p2⟩ := cover_pt c2 hc2
  obtain ⟨p3, hp3S, h3p3⟩ := cover_pt c3 hc3
  have hne12 : p1 ≠ p2 := fun h => hno12 p1 (hsub hp1S) ⟨h1p1, h ▸ h2p2⟩
  have hne13 : p1 ≠ p3 := fun h => hno13 p1 (hsub hp1S) ⟨h1p1, h ▸ h3p3⟩
  have hne23 : p2 ≠ p3 := fun h => hno23 p2 (hsub hp2S) ⟨h2p2, h ▸ h3p3⟩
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
  exact ⟨p1, p2, p3, p4, hsub hp1S, h1p1, hsub hp2S, h2p2, hsub hp3S, h3p3, hsub hp4S,
    hdisj hp1S hp2S hne12, hdisj hp1S hp3S hne13, hdisj hp1S hp4S hne14,
    hdisj hp2S hp3S hne23, hdisj hp2S hp4S hne24, hdisj hp3S hp4S hne34, hSeq⟩

private theorem classify_matchings0 (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairs0) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id) :
    ({15, 240} : Finset Nat) ∪ S.image code ∈ all8_0 := by
  have h2 : ∀ p ∈ remPairs0, p.card = 2 := by
    intro p hp; simp only [remPairs0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hUC : ∀ p ∈ remPairs0, p ⊆ remCoords0 := by
    intro p hp; simp only [remPairs0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno12 : ∀ p ∈ remPairs0, ¬ ((8 : Fin 16) ∈ p ∧ (9 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno13 : ∀ p ∈ remPairs0, ¬ ((8 : Fin 16) ∈ p ∧ (10 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno23 : ∀ p ∈ remPairs0, ¬ ((9 : Fin 16) ∈ p ∧ (10 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p1, p2, p3, p4, hp1U, h1, hp2U, h2', hp3U, h3, hp4U, d12, d13, d14, d23, d24, d34, rfl⟩ :=
    matching_split S remPairs0 remCoords0 8 9 10 hsub hcard hdisj h2 hUC (by decide)
      (by decide) (by decide) (by decide) hno12 hno13 hno23
  have hp1 : p1 ∈ p0A := by
    simp only [remPairs0, mem_insert, mem_singleton] at hp1U
    rcases hp1U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (8 : Fin 16) ∈ _) h1)
  have hp2 : p2 ∈ p0B := by
    simp only [remPairs0, mem_insert, mem_singleton] at hp2U
    rcases hp2U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (9 : Fin 16) ∈ _) h2')
  have hp3 : p3 ∈ p0C := by
    simp only [remPairs0, mem_insert, mem_singleton] at hp3U
    rcases hp3U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (10 : Fin 16) ∈ _) h3)
  exact classify_4pairs0 p1 hp1 p2 hp2 p3 hp3 p4 hp4U d12 d13 d14 d23 d24 d34

private theorem classify_matchings1 (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairs1) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id) :
    ({15, 1808} : Finset Nat) ∪ S.image code ∈ all5_1 := by
  have h2 : ∀ p ∈ remPairs1, p.card = 2 := by
    intro p hp; simp only [remPairs1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hUC : ∀ p ∈ remPairs1, p ⊆ remCoords1 := by
    intro p hp; simp only [remPairs1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno12 : ∀ p ∈ remPairs1, ¬ ((5 : Fin 16) ∈ p ∧ (6 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno13 : ∀ p ∈ remPairs1, ¬ ((5 : Fin 16) ∈ p ∧ (11 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno23 : ∀ p ∈ remPairs1, ¬ ((6 : Fin 16) ∈ p ∧ (11 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p1, p2, p3, p4, hp1U, h1, hp2U, h2', hp3U, h3, hp4U, d12, d13, d14, d23, d24, d34, rfl⟩ :=
    matching_split S remPairs1 remCoords1 5 6 11 hsub hcard hdisj h2 hUC (by decide)
      (by decide) (by decide) (by decide) hno12 hno13 hno23
  have hp1 : p1 ∈ p1A := by
    simp only [remPairs1, mem_insert, mem_singleton] at hp1U
    rcases hp1U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (5 : Fin 16) ∈ _) h1)
  have hp2 : p2 ∈ p1B := by
    simp only [remPairs1, mem_insert, mem_singleton] at hp2U
    rcases hp2U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (6 : Fin 16) ∈ _) h2')
  have hp3 : p3 ∈ p1C := by
    simp only [remPairs1, mem_insert, mem_singleton] at hp3U
    rcases hp3U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (11 : Fin 16) ∈ _) h3)
  exact classify_4pairs1 p1 hp1 p2 hp2 p3 hp3 p4 hp4U d12 d13 d14 d23 d24 d34

private theorem classify_matchings2 (S : Finset (Finset (Fin 16)))
    (hsub : S ⊆ remPairs2) (hcard : S.card = 4)
    (hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id) :
    ({15, 6432} : Finset Nat) ∪ S.image code ∈ all4_2 := by
  have h2 : ∀ p ∈ remPairs2, p.card = 2 := by
    intro p hp; simp only [remPairs2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hUC : ∀ p ∈ remPairs2, p ⊆ remCoords2 := by
    intro p hp; simp only [remPairs2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno12 : ∀ p ∈ remPairs2, ¬ ((4 : Fin 16) ∈ p ∧ (7 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno13 : ∀ p ∈ remPairs2, ¬ ((4 : Fin 16) ∈ p ∧ (9 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno23 : ∀ p ∈ remPairs2, ¬ ((7 : Fin 16) ∈ p ∧ (9 : Fin 16) ∈ p) := by
    intro p hp; simp only [remPairs2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p1, p2, p3, p4, hp1U, h1, hp2U, h2', hp3U, h3, hp4U, d12, d13, d14, d23, d24, d34, rfl⟩ :=
    matching_split S remPairs2 remCoords2 4 7 9 hsub hcard hdisj h2 hUC (by decide)
      (by decide) (by decide) (by decide) hno12 hno13 hno23
  have hp1 : p1 ∈ p2A := by
    simp only [remPairs2, mem_insert, mem_singleton] at hp1U
    rcases hp1U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (4 : Fin 16) ∈ _) h1)
  have hp2 : p2 ∈ p2B := by
    simp only [remPairs2, mem_insert, mem_singleton] at hp2U
    rcases hp2U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (7 : Fin 16) ∈ _) h2')
  have hp3 : p3 ∈ p2C := by
    simp only [remPairs2, mem_insert, mem_singleton] at hp3U
    rcases hp3U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : ¬ (9 : Fin 16) ∈ _) h3)
  exact classify_4pairs2 p1 hp1 p2 hp2 p3 hp3 p4 hp4U d12 d13 d14 d23 d24 d34

private theorem forbid_in_clique {P : Finset (Fin 111)} {K' : Cliques}
    (hPair : ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K' p ∧ y ∈ K' p) ∧
      (∀ p ∈ P, x ∈ K' p → y ∈ K' p → Disjoint x.val y.val))
    {p : Fin 111} (hpP : p ∈ P) {s1 s2 : Vertex} (h1p : s1 ∈ K' p) (h2p : s2 ∈ K' p)
    {b0 : Finset Nat} (hb0 : HasBlock P K' b0)
    (hm1 : mask s1 ∈ b0) (hm2not : mask s2 ∉ b0)
    {r : Finset (Fin 16)} (hr_in : code r ∈ b0) (hner : s1.val ≠ r)
    {v : Vertex} (hvP : v ∈ K' p) : v.val ≠ r := by
  intro hv_eq
  obtain ⟨p0, hp0P, hp0Eq⟩ := hb0
  have h1_in : mask s1 ∈ (K' p0).image mask := hp0Eq ▸ hm1
  have hr_in' : code r ∈ (K' p0).image mask := hp0Eq ▸ hr_in
  obtain ⟨u1, hu1, hmu1⟩ := mem_image.mp h1_in
  obtain ⟨u2, hu2, hmu2⟩ := mem_image.mp hr_in'
  have hu1_eq : u1 = s1 := mask_injective hmu1
  have hv_mask : mask v = code r := by rw [mask, hv_eq]
  have hu2_eq : u2 = v := mask_injective (hmu2.trans hv_mask.symm)
  rw [hu1_eq] at hu1; rw [hu2_eq] at hu2
  have hvne : s1 ≠ v := fun h => hner (h ▸ hv_eq)
  obtain ⟨q, _, hqUniq⟩ := (hPair s1 v hvne).1.mp ((hPair s1 v hvne).2 p hpP h1p hvP)
  have hpp0 : p = p0 := (hqUniq p ⟨hpP, h1p, hvP⟩).trans (hqUniq p0 ⟨hp0P, hu1, hu2⟩).symm
  have hm2_in : mask s2 ∈ (K' p0).image mask := hpp0 ▸ mem_image.mpr ⟨s2, h2p, rfl⟩
  rw [hp0Eq] at hm2_in
  exact hm2not hm2_in

/-- First four alternative completions of `(15, 240)` when `fSeed0` is absent. -/
def H1 : Prop := CaseAlts base2 {alt0_0, alt0_1, alt0_2, alt0_3}

/-- Last three alternative completions of `(15, 240)` when `fSeed0` is absent. -/
def H2 : Prop := CaseAlts base2 {alt0_4, alt0_5, alt0_6}

/-- Four alternative completions of `(15, 1808)` when `fSeed0` is present and `fSeed1` is absent. -/
def H3 : Prop := CaseAlts base3 {alt1_0, alt1_1, alt1_2, alt1_3}

/-- Three alternative completions of `(15, 6432)` when `fSeed0, fSeed1` are present and `fSeed2` is absent. -/
def H4 : Prop := CaseAlts base4 {alt2_0, alt2_1, alt2_2}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨P, K, hCov, ⟨hTriA, hTriB⟩, hNotFirst⟩
  let K' : Cliques := K
  have hCov' : Cover P K' := hCov
  have hBase2 : ∀ b ∈ base2, HasBlock P K' b := by
    intro b hb; simp only [base2, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hTriA
    · exact hTriB
  obtain ⟨hP, _, hSize, hPair⟩ := hCov'
  by_cases hF0 : HasBlock P K' fSeed0
  · have hBase3 : ∀ b ∈ base3, HasBlock P K' b := by
      intro b hb; simp only [base3, mem_insert] at hb
      rcases hb with rfl | hb2
      · exact hF0
      · exact hBase2 b hb2
    by_cases hF1 : HasBlock P K' fSeed1
    · have hBase4 : ∀ b ∈ base4, HasBlock P K' b := by
        intro b hb; simp only [base4, mem_insert] at hb
        rcases hb with rfl | hb3
        · exact hF1
        · exact hBase3 b hb3
      have hNoF2 : ¬ HasBlock P K' fSeed2 := by
        intro hF2; apply hNotFirst; intro b hb
        change b ∈ ({fSeed0, fSeed1, fSeed2} : Finset (Finset Nat)) at hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact hF0
        · exact hF1
        · exact hF2
      have hAB_ne : star15 ≠ star6432 := by decide
      obtain ⟨p, ⟨hpP, hAp, hBp⟩, _⟩ := (hPair star15 star6432 hAB_ne).1.mp (by decide)
      have hStars_eq : (K' p).filter (fun v => v.val ∈ stars) = {star15, star6432} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨hvP, hvS⟩; by_contra hne; push Not at hne
          exact no_other_star2 v.val hvS
            ((hPair star15 v (Ne.symm hne.1)).2 p hpP hAp hvP)
            ((hPair star6432 v (Ne.symm hne.2)).2 p hpP hBp hvP)
        · rintro (rfl | rfl)
          · exact ⟨hAp, by simp [star15, stars]⟩
          · exact ⟨hBp, by simp [star6432, stars]⟩
      have hKp_card : (K' p).card = 6 := by
        have := hSize p hpP; rw [hStars_eq, card_pair hAB_ne] at this; omega
      let R : Finset Vertex := (K' p) \ {star15, star6432}
      have hSub2 : ({star15, star6432} : Finset Vertex) ⊆ K' p := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hR_card : R.card = 4 := by
        rw [card_sdiff_of_subset hSub2, hKp_card, card_pair hAB_ne]
      let S : Finset (Finset (Fin 16)) := R.image Subtype.val
      have hS_card : S.card = 4 := by
        rw [card_image_of_injective R Subtype.val_injective, hR_card]
      have hS_sub : S ⊆ remPairs2 := by
        intro r hr; obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
        have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
        have hvNotAB : v ∉ ({star15, star6432} : Finset Vertex) := (mem_sdiff.mp hvR).2
        have hvNotStar : v.val ∉ stars := by
          intro hs; have hmem : v ∈ (K' p).filter (fun w => w.val ∈ stars) := mem_filter.mpr ⟨hvP, hs⟩
          rw [hStars_eq] at hmem; exact hvNotAB hmem
        have hvRow : v.val ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1 := by
          rcases mem_union.mp v.property with hs | hr'
          · exact (hvNotStar hs).elim
          · exact hr'
        exact rem_pair_subset2 v.val hvRow
          ((hPair star15 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hAp hvP)
          ((hPair star6432 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hBp hvP)
          (forbid_in_clique hPair hpP hAp hBp hF0 (by decide) (by decide) (by decide) (by decide) hvP)
          (forbid_in_clique hPair hpP hAp hBp hF1 (by decide) (by decide) (by decide) (by decide) hvP)
      have hS_disj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
        intro x hx y hy hxy
        obtain ⟨vx, hvx, rfl⟩ := mem_image.mp (mem_coe.mp hx)
        obtain ⟨vy, hvy, rfl⟩ := mem_image.mp (mem_coe.mp hy)
        exact (hPair vx vy (fun h => hxy (congrArg Subtype.val h))).2 p hpP
          (mem_sdiff.mp hvx).1 (mem_sdiff.mp hvy).1
      have hBlock_eq : (K' p).image mask = ({15, 6432} : Finset Nat) ∪ S.image code := by
        have hKp_eq : K' p = {star15, star6432} ∪ R := (union_sdiff_of_subset hSub2).symm
        rw [hKp_eq, image_union, image_image]; exact congrArg (· ∪ _) (by decide)
      have hIn4 : (K' p).image mask ∈ all4_2 := by
        rw [hBlock_eq]; exact classify_matchings2 S hS_sub hS_card hS_disj
      have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
      simp only [all4_2, mem_insert, mem_singleton] at hIn4
      rcases hIn4 with hEq | hEq | hEq | hEq
      · exact hNoF2 (hEq ▸ hHas)
      · exact h4 ⟨P, K', hCov, hBase4, alt2_0, by decide, hEq ▸ hHas⟩
      · exact h4 ⟨P, K', hCov, hBase4, alt2_1, by decide, hEq ▸ hHas⟩
      · exact h4 ⟨P, K', hCov, hBase4, alt2_2, by decide, hEq ▸ hHas⟩
    · -- fSeed0 present, fSeed1 absent
      have hAB_ne : star15 ≠ star1808 := by decide
      obtain ⟨p, ⟨hpP, hAp, hBp⟩, _⟩ := (hPair star15 star1808 hAB_ne).1.mp (by decide)
      have hStars_eq : (K' p).filter (fun v => v.val ∈ stars) = {star15, star1808} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨hvP, hvS⟩; by_contra hne; push Not at hne
          exact no_other_star1 v.val hvS
            ((hPair star15 v (Ne.symm hne.1)).2 p hpP hAp hvP)
            ((hPair star1808 v (Ne.symm hne.2)).2 p hpP hBp hvP)
        · rintro (rfl | rfl)
          · exact ⟨hAp, by simp [star15, stars]⟩
          · exact ⟨hBp, by simp [star1808, stars]⟩
      have hKp_card : (K' p).card = 6 := by
        have := hSize p hpP; rw [hStars_eq, card_pair hAB_ne] at this; omega
      let R : Finset Vertex := (K' p) \ {star15, star1808}
      have hSub2 : ({star15, star1808} : Finset Vertex) ⊆ K' p := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hR_card : R.card = 4 := by
        rw [card_sdiff_of_subset hSub2, hKp_card, card_pair hAB_ne]
      let S : Finset (Finset (Fin 16)) := R.image Subtype.val
      have hS_card : S.card = 4 := by
        rw [card_image_of_injective R Subtype.val_injective, hR_card]
      have hS_sub : S ⊆ remPairs1 := by
        intro r hr; obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
        have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
        have hvNotAB : v ∉ ({star15, star1808} : Finset Vertex) := (mem_sdiff.mp hvR).2
        have hvNotStar : v.val ∉ stars := by
          intro hs; have hmem : v ∈ (K' p).filter (fun w => w.val ∈ stars) := mem_filter.mpr ⟨hvP, hs⟩
          rw [hStars_eq] at hmem; exact hvNotAB hmem
        have hvRow : v.val ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1 := by
          rcases mem_union.mp v.property with hs | hr'
          · exact (hvNotStar hs).elim
          · exact hr'
        exact rem_pair_subset1 v.val hvRow
          ((hPair star15 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hAp hvP)
          ((hPair star1808 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hBp hvP)
          (forbid_in_clique hPair hpP hAp hBp hF0 (by decide) (by decide) (by decide) (by decide) hvP)
      have hS_disj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
        intro x hx y hy hxy
        obtain ⟨vx, hvx, rfl⟩ := mem_image.mp (mem_coe.mp hx)
        obtain ⟨vy, hvy, rfl⟩ := mem_image.mp (mem_coe.mp hy)
        exact (hPair vx vy (fun h => hxy (congrArg Subtype.val h))).2 p hpP
          (mem_sdiff.mp hvx).1 (mem_sdiff.mp hvy).1
      have hBlock_eq : (K' p).image mask = ({15, 1808} : Finset Nat) ∪ S.image code := by
        have hKp_eq : K' p = {star15, star1808} ∪ R := (union_sdiff_of_subset hSub2).symm
        rw [hKp_eq, image_union, image_image]; exact congrArg (· ∪ _) (by decide)
      have hIn5 : (K' p).image mask ∈ all5_1 := by
        rw [hBlock_eq]; exact classify_matchings1 S hS_sub hS_card hS_disj
      have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
      simp only [all5_1, mem_insert, mem_singleton] at hIn5
      rcases hIn5 with hEq | hEq | hEq | hEq | hEq
      · exact hF1 (hEq ▸ hHas)
      · exact h3 ⟨P, K', hCov, hBase3, alt1_0, by decide, hEq ▸ hHas⟩
      · exact h3 ⟨P, K', hCov, hBase3, alt1_1, by decide, hEq ▸ hHas⟩
      · exact h3 ⟨P, K', hCov, hBase3, alt1_2, by decide, hEq ▸ hHas⟩
      · exact h3 ⟨P, K', hCov, hBase3, alt1_3, by decide, hEq ▸ hHas⟩
  · -- fSeed0 absent
    have hAB_ne : star15 ≠ star240 := by decide
    obtain ⟨p, ⟨hpP, hAp, hBp⟩, _⟩ := (hPair star15 star240 hAB_ne).1.mp (by decide)
    have hStars_eq : (K' p).filter (fun v => v.val ∈ stars) = {star15, star240} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨hvP, hvS⟩; by_contra hne; push Not at hne
        exact no_other_star0 v.val hvS
          ((hPair star15 v (Ne.symm hne.1)).2 p hpP hAp hvP)
          ((hPair star240 v (Ne.symm hne.2)).2 p hpP hBp hvP)
      · rintro (rfl | rfl)
        · exact ⟨hAp, by simp [star15, stars]⟩
        · exact ⟨hBp, by simp [star240, stars]⟩
    have hKp_card : (K' p).card = 6 := by
      have := hSize p hpP; rw [hStars_eq, card_pair hAB_ne] at this; omega
    let R : Finset Vertex := (K' p) \ {star15, star240}
    have hSub2 : ({star15, star240} : Finset Vertex) ⊆ K' p := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hR_card : R.card = 4 := by
      rw [card_sdiff_of_subset hSub2, hKp_card, card_pair hAB_ne]
    let S : Finset (Finset (Fin 16)) := R.image Subtype.val
    have hS_card : S.card = 4 := by
      rw [card_image_of_injective R Subtype.val_injective, hR_card]
    have hS_sub : S ⊆ remPairs0 := by
      intro r hr; obtain ⟨v, hvR, rfl⟩ := mem_image.mp hr
      have hvP : v ∈ K' p := (mem_sdiff.mp hvR).1
      have hvNotAB : v ∉ ({star15, star240} : Finset Vertex) := (mem_sdiff.mp hvR).2
      have hvNotStar : v.val ∉ stars := by
        intro hs; have hmem : v ∈ (K' p).filter (fun w => w.val ∈ stars) := mem_filter.mpr ⟨hvP, hs⟩
        rw [hStars_eq] at hmem; exact hvNotAB hmem
      have hvRow : v.val ∈ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1 := by
        rcases mem_union.mp v.property with hs | hr'
        · exact (hvNotStar hs).elim
        · exact hr'
      exact rem_pair_subset0 v.val hvRow
        ((hPair star15 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hAp hvP)
        ((hPair star240 v (fun h => hvNotAB (h ▸ by simp))).2 p hpP hBp hvP)
    have hS_disj : Set.PairwiseDisjoint (S : Set (Finset (Fin 16))) id := by
      intro x hx y hy hxy
      obtain ⟨vx, hvx, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨vy, hvy, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact (hPair vx vy (fun h => hxy (congrArg Subtype.val h))).2 p hpP
        (mem_sdiff.mp hvx).1 (mem_sdiff.mp hvy).1
    have hBlock_eq : (K' p).image mask = ({15, 240} : Finset Nat) ∪ S.image code := by
      have hKp_eq : K' p = {star15, star240} ∪ R := (union_sdiff_of_subset hSub2).symm
      rw [hKp_eq, image_union, image_image]; exact congrArg (· ∪ _) (by decide)
    have hIn8 : (K' p).image mask ∈ all8_0 := by
      rw [hBlock_eq]; exact classify_matchings0 S hS_sub hS_card hS_disj
    have hHas : HasBlock P K' ((K' p).image mask) := ⟨p, hpP, rfl⟩
    simp only [all8_0, mem_insert, mem_singleton] at hIn8
    rcases hIn8 with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq
    · exact hF0 (hEq ▸ hHas)
    · exact h1 ⟨P, K', hCov, hBase2, alt0_0, by decide, hEq ▸ hHas⟩
    · exact h1 ⟨P, K', hCov, hBase2, alt0_1, by decide, hEq ▸ hHas⟩
    · exact h1 ⟨P, K', hCov, hBase2, alt0_2, by decide, hEq ▸ hHas⟩
    · exact h1 ⟨P, K', hCov, hBase2, alt0_3, by decide, hEq ▸ hHas⟩
    · exact h2 ⟨P, K', hCov, hBase2, alt0_4, by decide, hEq ▸ hHas⟩
    · exact h2 ⟨P, K', hCov, hBase2, alt0_5, by decide, hEq ▸ hHas⟩
    · exact h2 ⟨P, K', hCov, hBase2, alt0_6, by decide, hEq ▸ hHas⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
