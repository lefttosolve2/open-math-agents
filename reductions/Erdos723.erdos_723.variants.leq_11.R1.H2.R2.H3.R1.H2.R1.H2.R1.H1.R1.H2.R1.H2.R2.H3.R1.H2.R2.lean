import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
# A five-orbit obstruction for the first star in sector 212

Retain only blocks meeting a star. The five prescribed blocks prohibit
reusing any of their pairs. On the block through 15 and 2560 this leaves
a matching on ten coordinates with just seventeen possible edges.
There are ten matchings, paired by an involution of the five seeds.
It suffices to rule out partial covers for five representatives. The last
two are grouped because both use 16640. No condition on the second-star
seeds or on the completion by blocks without stars is needed.

The initial chart and bit encoding follow Jake Porter (PR 120286),
denstu473 (PR 167466), and the geometry of the seven-seed proof
in PR 263642, all in lefttosolve2/open-math-agents.
-/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2
open Finset
open scoped BigOperators

/- The matching calculation uses one clause per coordinate and one
incompatibility per pair of overlapping edges. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem matchings (b : Finset Nat) (a : 15 ∈ b) (d : 2560 ∈ b)
    (size : b.card ≤ 7)
    (small : ∀ x ∈ b, x ∈ ([15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256] : List Nat))
    (full : ∀ i < 16, ∃ x ∈ b, x.testBit i = true)
    (apart : ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0)
    (free : ∀ x ∈ b, x ≠ 15 → x ∉ ([15,240,1088,1808,4224,5120,6432,8224,8320,8704,16400,16448,18432,33024,33280,34816] : List Nat)) :
    b = {15,320,1056,2560,4112,24576,32896} ∨
    b = {15,320,1152,2560,4112,24576,32800} ∨
    b = {15,320,1152,2560,12288,16416,32784} ∨
    b = {15,1056,2560,4160,8208,16640,32896} ∨
    b = {15,1152,2560,4160,8208,16640,32800} ∨
    b = {15,384,1056,2560,4112,24576,32832} ∨
    b = {15,384,1056,2560,4160,24576,32784} ∨
    b = {15,384,2560,4160,8208,17408,32800} ∨
    b = {15,1152,2560,4112,8448,16416,32832} ∨
    b = {15,1152,2560,4160,8448,16416,32784} := by
  let edges : List Nat := [320,384,1056,1152,4112,4160,8208,8448,12288,16416,16640,17408,24576,32784,32800,32832,32896]
  have restrict (x : Nat) (hx : x ∈ b) (ne : x ≠ 15) (ne' : x ≠ 2560) : x ∈ edges := by
    have valid : ∀ n ∈ ([15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256] : List Nat), n &&& 15 = 0 →
        n &&& 2560 = 0 → n ∉ ([15,240,1088,1808,4224,5120,6432,8224,8320,8704,16400,16448,18432,33024,33280,34816] : List Nat) → n ∈ edges := by
      unfold edges
      decide +kernel
    exact valid x (small _ hx) (apart x hx 15 a ne) (apart x hx 2560 d ne') (free _ hx ne)
  have atBit (i : Nat) (hi : i < 16) (u : (15 : Nat).testBit i = false)
      (w : (2560 : Nat).testBit i = false) : ∃ n ∈ edges, n ∈ b ∧ n.testBit i = true := by
    obtain ⟨x,hx,he⟩ := full i hi
    have ne : x ≠ 15 := fun e => Bool.false_ne_true (u.symm.trans (e ▸ he))
    have ne' : x ≠ 2560 := fun e => Bool.false_ne_true (w.symm.trans (e ▸ he))
    exact ⟨x,restrict x hx ne ne',hx,he⟩
  have clash (x y : Nat) (ne : x ≠ y) (h : x &&& y ≠ 0) : x ∈ b → y ∈ b → False :=
    fun hx hy => h (apart x hx y hy ne)
  have enough (s : Finset Nat) (h : s.card = 7) (l : s ⊆ b) : b = s :=
    (Finset.eq_of_subset_of_card_le l (size.trans h.ge)).symm
  have c4 : 4112 ∈ b ∨ 8208 ∈ b ∨ 32784 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 4 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 4 = true → x ∈ ([4112,8208,32784] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c5 : 1056 ∈ b ∨ 16416 ∈ b ∨ 32800 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 5 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 5 = true → x ∈ ([1056,16416,32800] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c6 : 320 ∈ b ∨ 4160 ∈ b ∨ 32832 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 6 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 6 = true → x ∈ ([320,4160,32832] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c7 : 384 ∈ b ∨ 1152 ∈ b ∨ 32896 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 7 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 7 = true → x ∈ ([384,1152,32896] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c8 : 320 ∈ b ∨ 384 ∈ b ∨ 8448 ∈ b ∨ 16640 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 8 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 8 = true → x ∈ ([320,384,8448,16640] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c10 : 1056 ∈ b ∨ 1152 ∈ b ∨ 17408 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 10 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 10 = true → x ∈ ([1056,1152,17408] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c12 : 4112 ∈ b ∨ 4160 ∈ b ∨ 12288 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 12 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 12 = true → x ∈ ([4112,4160,12288] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c13 : 8208 ∈ b ∨ 8448 ∈ b ∨ 12288 ∈ b ∨ 24576 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 13 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 13 = true → x ∈ ([8208,8448,12288,24576] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c14 : 16416 ∈ b ∨ 16640 ∈ b ∨ 17408 ∈ b ∨ 24576 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 14 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 14 = true → x ∈ ([16416,16640,17408,24576] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have c15 : 32784 ∈ b ∨ 32800 ∈ b ∨ 32832 ∈ b ∨ 32896 ∈ b := by
    obtain ⟨n,hn,hb,hit⟩ := atBit 15 (by decide) (by decide) (by decide)
    have sub : ∀ x ∈ edges, Nat.testBit x 15 = true → x ∈ ([32784,32800,32832,32896] : List Nat) := by
      unfold edges
      decide +kernel
    have h := sub n hn hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [hb, true_or, or_true]
  have f0 := clash 320 384 (by decide) (by decide)
  have f1 := clash 320 4160 (by decide) (by decide)
  have f2 := clash 320 8448 (by decide) (by decide)
  have f3 := clash 320 16640 (by decide) (by decide)
  have f4 := clash 320 32832 (by decide) (by decide)
  have f5 := clash 384 1152 (by decide) (by decide)
  have f6 := clash 384 8448 (by decide) (by decide)
  have f7 := clash 384 16640 (by decide) (by decide)
  have f8 := clash 384 32896 (by decide) (by decide)
  have f9 := clash 1056 1152 (by decide) (by decide)
  have f10 := clash 1056 16416 (by decide) (by decide)
  have f11 := clash 1056 17408 (by decide) (by decide)
  have f12 := clash 1056 32800 (by decide) (by decide)
  have f13 := clash 1152 17408 (by decide) (by decide)
  have f14 := clash 1152 32896 (by decide) (by decide)
  have f15 := clash 4112 4160 (by decide) (by decide)
  have f16 := clash 4112 8208 (by decide) (by decide)
  have f17 := clash 4112 12288 (by decide) (by decide)
  have f18 := clash 4112 32784 (by decide) (by decide)
  have f19 := clash 4160 12288 (by decide) (by decide)
  have f20 := clash 4160 32832 (by decide) (by decide)
  have f21 := clash 8208 8448 (by decide) (by decide)
  have f22 := clash 8208 12288 (by decide) (by decide)
  have f23 := clash 8208 24576 (by decide) (by decide)
  have f24 := clash 8208 32784 (by decide) (by decide)
  have f25 := clash 8448 12288 (by decide) (by decide)
  have f26 := clash 8448 16640 (by decide) (by decide)
  have f27 := clash 8448 24576 (by decide) (by decide)
  have f28 := clash 12288 24576 (by decide) (by decide)
  have f29 := clash 16416 16640 (by decide) (by decide)
  have f30 := clash 16416 17408 (by decide) (by decide)
  have f31 := clash 16416 24576 (by decide) (by decide)
  have f32 := clash 16416 32800 (by decide) (by decide)
  have f33 := clash 16640 17408 (by decide) (by decide)
  have f34 := clash 16640 24576 (by decide) (by decide)
  have f35 := clash 17408 24576 (by decide) (by decide)
  have f36 := clash 32784 32800 (by decide) (by decide)
  have f37 := clash 32784 32832 (by decide) (by decide)
  have f38 := clash 32784 32896 (by decide) (by decide)
  have f39 := clash 32800 32832 (by decide) (by decide)
  have f40 := clash 32800 32896 (by decide) (by decide)
  have f41 := clash 32832 32896 (by decide) (by decide)
  have h5 := enough {15,320,1056,2560,4112,24576,32896} (by decide)
  have h7 := enough {15,320,1152,2560,4112,24576,32800} (by decide)
  have h8 := enough {15,320,1152,2560,12288,16416,32784} (by decide)
  have h33 := enough {15,1056,2560,4160,8208,16640,32896} (by decide)
  have h36 := enough {15,1152,2560,4160,8208,16640,32800} (by decide)
  have h18 := enough {15,384,1056,2560,4112,24576,32832} (by decide)
  have h19 := enough {15,384,1056,2560,4160,24576,32784} (by decide)
  have h20 := enough {15,384,2560,4160,8208,17408,32800} (by decide)
  have h35 := enough {15,1152,2560,4112,8448,16416,32832} (by decide)
  have h37 := enough {15,1152,2560,4160,8448,16416,32784} (by decide)
  simp only [insert_subset_iff, singleton_subset_iff] at h5 h7 h8 h33 h36 h18 h19 h20 h35 h37
  grind (splits := 60) only

def H1 : Prop :=
  let stars : Finset (Finset (Fin 16)) :=
    {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

  let vertices : Finset (Finset (Fin 16)) :=
    stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

  let Vertex := ↥vertices
  let Cliques := Fin 111 → Finset Vertex
  let code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
  let mask (v : Vertex) : Nat := code v.val
  ∀ (P : Finset (Fin 111)) (K : Cliques),
    (∀ p ∈ P, ∃ v ∈ K p, v.val ∈ stars) →
    (∀ p ∈ P, ∀ i, ∃ v ∈ K p, i ∈ v.val) →
    (∀ x y : Vertex, x ≠ y → ∀ p ∈ P, x ∈ K p → y ∈ K p →
      Disjoint x.val y.val ∧ ∀ q ∈ P, x ∈ K q → y ∈ K q → p = q) →
    (∀ x y : Vertex, x.val ∈ stars → x ≠ y → Disjoint x.val y.val →
      ∃ p ∈ P, x ∈ K p ∧ y ∈ K p) →
    (∀ b ∈ ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}} : Finset (Finset Nat)),
      ∃ p ∈ P, (K p).image mask = b) →
    (∃ p ∈ P, (K p).image mask ∈ ({{15,320,1056,2560,4112,24576,32896}} : Finset (Finset Nat))) → False

def H2 : Prop :=
  let stars : Finset (Finset (Fin 16)) :=
    {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

  let vertices : Finset (Finset (Fin 16)) :=
    stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

  let Vertex := ↥vertices
  let Cliques := Fin 111 → Finset Vertex
  let code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
  let mask (v : Vertex) : Nat := code v.val
  ∀ (P : Finset (Fin 111)) (K : Cliques),
    (∀ p ∈ P, ∃ v ∈ K p, v.val ∈ stars) →
    (∀ p ∈ P, ∀ i, ∃ v ∈ K p, i ∈ v.val) →
    (∀ x y : Vertex, x ≠ y → ∀ p ∈ P, x ∈ K p → y ∈ K p →
      Disjoint x.val y.val ∧ ∀ q ∈ P, x ∈ K q → y ∈ K q → p = q) →
    (∀ x y : Vertex, x.val ∈ stars → x ≠ y → Disjoint x.val y.val →
      ∃ p ∈ P, x ∈ K p ∧ y ∈ K p) →
    (∀ b ∈ ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}} : Finset (Finset Nat)),
      ∃ p ∈ P, (K p).image mask = b) →
    (∃ p ∈ P, (K p).image mask ∈ ({{15,320,1152,2560,4112,24576,32800}} : Finset (Finset Nat))) → False

def H3 : Prop :=
  let stars : Finset (Finset (Fin 16)) :=
    {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

  let vertices : Finset (Finset (Fin 16)) :=
    stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

  let Vertex := ↥vertices
  let Cliques := Fin 111 → Finset Vertex
  let code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
  let mask (v : Vertex) : Nat := code v.val
  ∀ (P : Finset (Fin 111)) (K : Cliques),
    (∀ p ∈ P, ∃ v ∈ K p, v.val ∈ stars) →
    (∀ p ∈ P, ∀ i, ∃ v ∈ K p, i ∈ v.val) →
    (∀ x y : Vertex, x ≠ y → ∀ p ∈ P, x ∈ K p → y ∈ K p →
      Disjoint x.val y.val ∧ ∀ q ∈ P, x ∈ K q → y ∈ K q → p = q) →
    (∀ x y : Vertex, x.val ∈ stars → x ≠ y → Disjoint x.val y.val →
      ∃ p ∈ P, x ∈ K p ∧ y ∈ K p) →
    (∀ b ∈ ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}} : Finset (Finset Nat)),
      ∃ p ∈ P, (K p).image mask = b) →
    (∃ p ∈ P, (K p).image mask ∈ ({{15,320,1152,2560,12288,16416,32784}} : Finset (Finset Nat))) → False

def H4 : Prop :=
  let stars : Finset (Finset (Fin 16)) :=
    {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

  let vertices : Finset (Finset (Fin 16)) :=
    stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

  let Vertex := ↥vertices
  let Cliques := Fin 111 → Finset Vertex
  let code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
  let mask (v : Vertex) : Nat := code v.val
  ∀ (P : Finset (Fin 111)) (K : Cliques),
    (∀ p ∈ P, ∃ v ∈ K p, v.val ∈ stars) →
    (∀ p ∈ P, ∀ i, ∃ v ∈ K p, i ∈ v.val) →
    (∀ x y : Vertex, x ≠ y → ∀ p ∈ P, x ∈ K p → y ∈ K p →
      Disjoint x.val y.val ∧ ∀ q ∈ P, x ∈ K q → y ∈ K q → p = q) →
    (∀ x y : Vertex, x.val ∈ stars → x ≠ y → Disjoint x.val y.val →
      ∃ p ∈ P, x ∈ K p ∧ y ∈ K p) →
    (∀ b ∈ ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}} : Finset (Finset Nat)),
      ∃ p ∈ P, (K p).image mask = b) →
    (∃ p ∈ P, (K p).image mask ∈ ({{15,1056,2560,4160,8208,16640,32896},{15,1152,2560,4160,8208,16640,32800}} : Finset (Finset Nat))) → False

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 4096 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  let stars : Finset (Finset (Fin 16)) :=
    {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

  let vertices : Finset (Finset (Fin 16)) :=
    stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

  let Vertex := ↥vertices
  let Cliques := Fin 111 → Finset Vertex

  let seed : Finset (Finset Nat) :=
    {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
      {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280}}

  let code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
  let mask (v : Vertex) : Nat := code v.val

  let Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
    P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

  let Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
    ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b

  let block (K : Cliques) (p : Fin 111) : Finset Nat := (K p).image mask
  let coords (m : Nat) : Finset Nat := m.bitIndices.toFinset
  let allowed : Finset Nat := vertices.image code
  let starMasks : Finset Nat := stars.image code
  let vertexMasks : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  have mask_injective : Function.Injective mask := by
    intro v w same
    have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
      unfold mask code
      rw [← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
        (fun _ _ _ _ h => Fin.ext h)]
      exact Finset.toFinset_bitIndices_sum_two_pow _
    apply Subtype.ext
    have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
    exact Finset.image_injective (fun _ _ h => Fin.ext h) h

  have vertex_size (v : Vertex) :
      v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
    by_cases hv : v.val ∈ stars
    · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
        simp only [stars, mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simpa [hv] using size _ hv
    · have row := (mem_union.mp v.property).resolve_left hv
      simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2

  have covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
      {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
    have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
      intro x hx y hy ne
      exact (h.2.2.2 x y ne).2 p hp hx hy
    have weight := h.2.2.1 p hp
    have total : ((K p).biUnion Subtype.val).card = 16 := by
      rw [card_biUnion disjoint]
      simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
      rw [← sum_filter]
      simp only [sum_const, Nat.nsmul_eq_mul]
      omega
    have all : (K p).biUnion Subtype.val = Finset.univ := by
      apply eq_univ_of_card
      simpa using total
    exact mem_biUnion.mp (all ▸ mem_univ i)

  have mask_coords (v : Vertex) : coords (mask v) = v.val.image Fin.val := by
    unfold coords mask code
    rw [← Finset.sum_image (s:=v.val) (g:=Fin.val) (f:=fun i=>2^i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _

  have block_allowed (K : Cliques) (p : Fin 111) : block K p ⊆ allowed := by
    intro m hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨v.val,v.property,rfl⟩

  have block_partition {P : Finset (Fin 111)} {K : Cliques}
      (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
      (block K p).biUnion coords = Finset.range 16 := by
    ext i
    constructor
    · intro hi
      obtain ⟨m,hm,hi⟩ := mem_biUnion.mp hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      rw [mask_coords] at hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr j.isLt
    · intro hi
      obtain ⟨v,hv,hiv⟩ := covers_coordinate h hp ⟨i,mem_range.mp hi⟩
      apply mem_biUnion.mpr
      refine ⟨mask v, mem_image_of_mem mask hv, ?_⟩
      rw [mask_coords]
      exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,hiv,rfl⟩

  have block_disjoint {P : Finset (Fin 111)} {K : Cliques}
      (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
      Set.PairwiseDisjoint (block K p : Set Nat) coords := by
    intro m hm n hn hmn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    change Disjoint (coords (mask v)) (coords (mask w))
    rw [mask_coords,mask_coords]
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,hea⟩ := mem_image.mp hi
    obtain ⟨b,hb,heb⟩ := mem_image.mp hj
    have eq : a = b := Fin.ext (hea.trans heb.symm)
    exact Finset.disjoint_left.mp ((h.2.2.2 v w
      (fun e => hmn (congrArg mask e))).2 p hp hv hw) ha (eq ▸ hb)

  have avoid_seed {P : Finset (Fin 111)} {K : Cliques}
      (h : Cover P K) (s : Seeded P K) {p : Fin 111} (hp : p ∈ P)
      (notSeed : block K p ∉ seed) {x y : Nat} (hne : x ≠ y)
      (hx : x ∈ block K p) (hy : y ∈ block K p) :
      ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b) := by
    intro b hb hxy
    obtain ⟨q,hq,hblock⟩ := s b hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have at_q (z : Vertex) (hz : mask z ∈ b) : z ∈ K q := by
      rw [←hblock] at hz
      obtain ⟨a,ha,eq⟩ := mem_image.mp hz
      exact mask_injective eq ▸ ha
    have apart := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).2 p hp hv hw
    obtain ⟨_,_,unique⟩ := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).1.mp apart
    have eq := (unique p ⟨hp,hv,hw⟩).trans
      (unique q ⟨hq,at_q v hxy.1,at_q w hxy.2⟩).symm
    subst q
    apply notSeed
    change (K p).image mask ∈ seed
    rw [hblock]
    exact hb

  have mask_mem_block (v : Vertex) (K : Cliques) (p : Fin 111) :
      mask v ∈ block K p ↔ v ∈ K p := by
    constructor
    · intro hv
      obtain ⟨w,hw,eq⟩ := mem_image.mp hv
      exact mask_injective eq ▸ hw
    · exact mem_image_of_mem mask

  have coords_disjoint (v w : Vertex) :
      Disjoint (coords (mask v)) (coords (mask w)) ↔ Disjoint v.val w.val := by
    rw [mask_coords,mask_coords]
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Finset.disjoint_left.mp h (mem_image_of_mem Fin.val hi)
        (mem_image_of_mem Fin.val hj)
    · intro h
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨a,ha,hea⟩ := mem_image.mp hi
      obtain ⟨b,hb,heb⟩ := mem_image.mp hj
      have eq : a = b := Fin.ext (hea.trans heb.symm)
      exact Finset.disjoint_left.mp h ha (eq ▸ hb)

  have coded_pair_unique {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
      {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y) :
      Disjoint (coords x) (coords y) ↔
        ∃! p, p ∈ P ∧ x ∈ block K p ∧ y ∈ block K p := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    let a : Vertex := ⟨v,hv⟩
    let b : Vertex := ⟨w,hw⟩
    change Disjoint (coords (mask a)) (coords (mask b)) ↔
      ∃! p, p ∈ P ∧ mask a ∈ block K p ∧ mask b ∈ block K p
    rw [coords_disjoint]
    have hab : a ≠ b := fun e => hne (congrArg mask e)
    simpa only [mask_mem_block] using (h.2.2.2 a b hab).1

  have block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
      {p : Fin 111} (hp : p ∈ P) :
      (block K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8 := by
    unfold block
    rw [Finset.card_image_of_injective _ mask_injective]
    exact h.2.2.1 p hp

  have star_mem (v : Vertex) : mask v ∈ starMasks ↔ v.val ∈ stars := by
    constructor
    · intro h
      obtain ⟨s,hs,he⟩ := mem_image.mp h
      let w : Vertex := ⟨s,Finset.mem_union_left _ hs⟩
      have eq : w = v := mask_injective he
      simpa only [←eq] using hs
    · intro h
      exact mem_image.mpr ⟨v.val,h,rfl⟩

  have starred_block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
      {p : Fin 111} (hp : p ∈ P) {s : Nat} (hs : s ∈ starMasks)
      (hsb : s ∈ block K p) : (block K p).card ≤ 7 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hsb
    have pos : 0 < ((K p).filter fun v => v.val ∈ stars).card :=
      Finset.card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,(star_mem v).mp hs⟩⟩
    have := block_card h hp
    omega
  have pair_in_nonseed {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
      {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y)
      (hd : Disjoint (coords x) (coords y))
      (hs : ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b)) :
      ∃ p ∈ P, x ∈ block K p ∧ y ∈ block K p ∧ block K p ∉ seed := by
    obtain ⟨p,⟨hp,hxp,hyp⟩,_⟩ := (coded_pair_unique h hx hy hne).mp hd
    exact ⟨p,hp,hxp,hyp,fun hb => hs _ hb ⟨hxp,hyp⟩⟩

  have checked_stars : ∀ s ∈ stars, code s ∈ vertexMasks.toFinset := by
    intro s hs
    rw [List.mem_toFinset]
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc : code ({0,1,2,3} : Finset (Fin 16)) = 15 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({4,5,6,7} : Finset (Fin 16)) = 240 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({4,8,9,10} : Finset (Fin 16)) = 1808 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({5,8,11,12} : Finset (Fin 16)) = 6432 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({0,6,11,13} : Finset (Fin 16)) = 10305 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({1,7,9,14} : Finset (Fin 16)) = 17026 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({2,10,13,15} : Finset (Fin 16)) = 41988 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
    · have hc : code ({3,12,14,15} : Finset (Fin 16)) = 53256 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
      rw [hc]
      decide +kernel
  have raw_pairs : ∀ a b : Fin 16, a ≠ b →
      (¬ (a ∈ ({0,1,2,3} : Finset (Fin 16)) ∧ b ∈ ({0,1,2,3} : Finset (Fin 16)))) →
      (¬ (a ∈ ({4,5,6,7} : Finset (Fin 16)) ∧ b ∈ ({4,5,6,7} : Finset (Fin 16)))) →
      (¬ (a ∈ ({4,8,9,10} : Finset (Fin 16)) ∧ b ∈ ({4,8,9,10} : Finset (Fin 16)))) →
      (¬ (a ∈ ({5,8,11,12} : Finset (Fin 16)) ∧ b ∈ ({5,8,11,12} : Finset (Fin 16)))) →
      (¬ (a ∈ ({0,6,11,13} : Finset (Fin 16)) ∧ b ∈ ({0,6,11,13} : Finset (Fin 16)))) →
      (¬ (a ∈ ({1,7,9,14} : Finset (Fin 16)) ∧ b ∈ ({1,7,9,14} : Finset (Fin 16)))) →
      (¬ (a ∈ ({2,10,13,15} : Finset (Fin 16)) ∧ b ∈ ({2,10,13,15} : Finset (Fin 16)))) →
      (¬ (a ∈ ({3,12,14,15} : Finset (Fin 16)) ∧ b ∈ ({3,12,14,15} : Finset (Fin 16)))) →
      2^a.val + 2^b.val ∈ vertexMasks := by
    decide +kernel
  have checked_pairs (a b : Fin 16) (hab : a ≠ b)
      (hg : ∀ s ∈ stars, (({a,b} : Finset (Fin 16)) ∩ s).card ≤ 1) :
      code {a,b} ∈ vertexMasks.toFinset := by
    have hgood : ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
      intro s hs hh
      have sub : ({a,b} : Finset (Fin 16)) ⊆ {a,b} ∩ s := by
        intro t ht
        refine mem_inter.mpr ⟨ht, ?_⟩
        rcases mem_insert.mp ht with rfl | ht
        · exact hh.1
        · exact (mem_singleton.mp ht) ▸ hh.2
      have hc := Finset.card_le_card sub
      have hd := hg s hs
      rw [Finset.card_pair hab] at hc
      omega
    rw [List.mem_toFinset]
    simpa [code, Finset.sum_pair hab] using raw_pairs a b hab
      (hgood ({0,1,2,3} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({4,5,6,7} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({4,8,9,10} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({5,8,11,12} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({0,6,11,13} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({1,7,9,14} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({2,10,13,15} : Finset (Fin 16)) (by simp [stars]))
      (hgood ({3,12,14,15} : Finset (Fin 16)) (by simp [stars]))

  have allowed_subset : allowed ⊆ vertexMasks.toFinset := by
    intro m hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    rcases mem_union.mp hs with hs | hs
    · exact checked_stars s hs
    · obtain ⟨hc,hgood⟩ := mem_filter.mp hs
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hc).2
      exact checked_pairs a b hab hgood
  -- The coordinate involution preserves the chart and the seed set.
  let turn (i : Fin 16) : Fin 16 :=
    ([1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15] : List (Fin 16)).getD i.val 0

  have twice : ∀ i, turn (turn i) = i := by decide
  have inj : Function.Injective turn := Function.Involutive.injective twice

  have stars_ok : ∀ s ∈ stars, s.image turn ∈ stars := by
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

  have vertices_ok : ∀ s ∈ vertices, s.image turn ∈ vertices := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact mem_union.mpr (Or.inl (stars_ok _ h))
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,(card_image_of_injective _ inj).trans (mem_powersetCard.mp a).2⟩,?_⟩))
    intro t ht
    have le := b _ (stars_ok _ ht)
    have hh : (t.image turn).image turn = t := by simp [image_image, Function.comp_def, twice]
    have hh' := (card_image_of_injective (s ∩ t.image turn) inj).le.trans le
    rwa [image_inter _ _ inj,hh] at hh'

  let flipV (v : Vertex) : Vertex := ⟨v.val.image turn, vertices_ok _ v.property⟩

  have back (v : Vertex) : flipV (flipV v) = v := by
    apply Subtype.ext
    change (v.val.image turn).image turn = v.val
    simp [image_image, Function.comp_def, twice]

  have injective : Function.Injective flipV := Function.Involutive.injective back

  have isStar (v : Vertex) : (flipV v).val ∈ stars ↔ v.val ∈ stars := by
    constructor
    · intro h
      rw [← back v]
      exact stars_ok _ h
    · exact stars_ok _

  let changeK (K : Cliques) : Cliques := fun p => (K p).image flipV

  have starCount (K : Cliques) (p : Fin 111) :
      ((changeK K p).filter fun v => v.val ∈ stars).card =
      ((K p).filter fun v => v.val ∈ stars).card := by
    simp only [changeK,filter_image,card_image_of_injective _ injective,isStar]

  have preserve {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) :
      Cover P (changeK K) := by
    refine ⟨h.1,?_,?_,?_⟩
    · simp only [starCount]
      exact h.2.1
    · intro p hp
      rw [starCount]
      unfold changeK
      rw [card_image_of_injective _ injective]
      exact h.2.2.1 p hp
    · intro x y ne
      have z := h.2.2.2 (flipV x) (flipV y) (injective.ne ne)
      have mem (v : Vertex) (p : Fin 111) : v ∈ changeK K p ↔ flipV v ∈ K p := by
        constructor
        · intro hv
          obtain ⟨w,hw,eq⟩ := mem_image.mp hv
          rw [← eq,back]
          exact hw
        · exact fun hv => mem_image.mpr ⟨flipV v,hv,back v⟩
      have dis : Disjoint (flipV x).val (flipV y).val ↔ Disjoint x.val y.val :=
        disjoint_image inj
      simp only [mem]
      rw [dis] at z
      exact z

  let move (n : Nat) : Nat := ∑ i ∈ coords n, 2 ^ (turn ⟨i % 16, Nat.mod_lt _ (by decide)⟩).val

  have act (v : Vertex) : move (mask v) = mask (flipV v) := by
    unfold move
    rw [mask_coords, sum_image (fun _ _ _ _ e => Fin.ext e)]
    change _ = ∑ i ∈ v.val.image turn, 2 ^ i.val
    rw [sum_image (fun _ _ _ _ e => inj e)]
    simp [Nat.mod_eq_of_lt (Fin.isLt _)]

  have moved (K : Cliques) (p : Fin 111) : block (changeK K) p = (block K p).image move := by
    simp [block, changeK, image_image, Function.comp_def, act]

  have onSeeds : seed.image (fun b => b.image move) = seed := by decide

  have preserve_seed {P : Finset (Fin 111)} {K : Cliques} (se : Seeded P K) :
      Seeded P (changeK K) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (onSeeds.symm ▸ hb :
        b ∈ seed.image (fun c => c.image move))
    obtain ⟨p,hp,hb⟩ := se a ha
    refine ⟨p,hp,?_⟩
    change block (changeK K) p = _
    rw [moved]
    exact congrArg (fun t => Finset.image move t) hb

  let Has (P : Finset (Fin 111)) (K : Cliques) (b : Finset Nat) : Prop := ∃ p ∈ P, block K p = b
  change ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧
    (Has P K {34,132,1808,10305,53256} ∧ Has P K {17,72,6432,17026,41988}) ∧
    (∀ b ∈ ({{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}} : Finset (Finset Nat)), Has P K b) ∧
    ¬ (∀ b ∈ ({{240,513,2056,4098,16640,41988},{240,257,516,3072,8194,53256}} : Finset (Finset Nat)), Has P K b)
  rintro ⟨P,K,cover,⟨tripleA,tripleB⟩,groupA,_⟩
  have se : Seeded P K := by
    intro b hb
    simp only [seed,mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact tripleA
    · exact tripleB
    · exact groupA _ (by decide)
    · exact groupA _ (by decide)
    · exact groupA _ (by decide)

  -- Recover the unique block through the chosen pair.
  have top : 15 ∈ starMasks := mem_image.mpr ⟨{0,1,2,3},by simp [stars],by decide⟩
  have m15 : 15 ∈ allowed := mem_image.mpr
    ⟨{0,1,2,3},mem_union_left _ (by simp [stars]),by decide⟩
  have m2560 : 2560 ∈ allowed := by
    refine mem_image.mpr ⟨{9,11},mem_union_right _ (mem_filter.mpr ⟨?_,?_⟩),by decide⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,by decide⟩
    · intro s hs
      simp only [stars,mem_insert,mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p,hp,ha,hd,hns⟩ := pair_in_nonseed cover m15 m2560
    (by decide) (by decide) (by decide)
  have cases := matchings (block K p) ha hd (starred_block_card cover hp top ha)
    (fun _ hx => List.mem_toFinset.mp (allowed_subset (block_allowed K p hx)))
    (by
      intro i hi
      obtain ⟨x,hx,hix⟩ := mem_biUnion.mp
        ((block_partition cover hp).symm ▸ mem_range.mpr hi : i ∈ (block K p).biUnion coords)
      exact ⟨x,hx,by simpa only [coords,List.mem_toFinset,Nat.mem_bitIndices] using hix⟩)
    (by
      intro x hx y hy ne
      have dis := Finset.disjoint_left.mp
        (show Disjoint (coords x) (coords y) from block_disjoint cover hp hx hy ne)
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_and,Nat.zero_testBit]
      cases ex : x.testBit j
      · rfl
      cases ey : y.testBit j
      · rfl
      exact (dis (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ex))
        (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ey))).elim)
    (by
      intro x hx ne hx'
      have used : ∃ b ∈ seed, x ∈ b ∧ 15 ∈ b := by
        have chk : ∀ x ∈ ([15,240,1088,1808,4224,5120,6432,8224,8320,8704,16400,16448,18432,33024,33280,34816] : List Nat),
            ∃ b ∈ seed, x ∈ b ∧ 15 ∈ b := by decide
        exact chk x hx'
      obtain ⟨b,hb,hxy⟩ := used
      exact avoid_seed cover se hp hns ne hx ha b hb hxy)
  -- Select one representative from each pair of matchings.
  have normal : ∃ L : Cliques, Cover P L ∧ Seeded P L ∧
      block L p ∈ ({{15,320,1056,2560,4112,24576,32896},{15,320,1152,2560,4112,24576,32800},{15,320,1152,2560,12288,16416,32784},{15,1056,2560,4160,8208,16640,32896},{15,1152,2560,4160,8208,16640,32800}} : Finset (Finset Nat)) := by
    rcases cases with e | e | e | e | e | e | e | e | e | e
    · refine ⟨K,cover,se,?_⟩
      rw [e]
      decide
    · refine ⟨K,cover,se,?_⟩
      rw [e]
      decide
    · refine ⟨K,cover,se,?_⟩
      rw [e]
      decide
    · refine ⟨K,cover,se,?_⟩
      rw [e]
      decide
    · refine ⟨K,cover,se,?_⟩
      rw [e]
      decide
    · refine ⟨changeK K,preserve cover,preserve_seed se,?_⟩
      rw [moved,e]
      decide
    · refine ⟨changeK K,preserve cover,preserve_seed se,?_⟩
      rw [moved,e]
      decide
    · refine ⟨changeK K,preserve cover,preserve_seed se,?_⟩
      rw [moved,e]
      decide
    · refine ⟨changeK K,preserve cover,preserve_seed se,?_⟩
      rw [moved,e]
      decide
    · refine ⟨changeK K,preserve cover,preserve_seed se,?_⟩
      rw [moved,e]
      decide

  obtain ⟨L,cL,sL,orient⟩ := normal
  -- Forget the other cliques. All star demands survive the restriction.
  let Q := P.filter fun q => ∃ v ∈ L q, v.val ∈ stars
  have marked : ∀ q ∈ Q, ∃ v ∈ L q, v.val ∈ stars := fun _ hq => (mem_filter.mp hq).2
  have full : ∀ q ∈ Q, ∀ i, ∃ v ∈ L q, i ∈ v.val :=
    fun _ hq => covers_coordinate cL (mem_filter.mp hq).1
  have unique : ∀ x y : Vertex, x ≠ y → ∀ q ∈ Q, x ∈ L q → y ∈ L q →
      Disjoint x.val y.val ∧ ∀ r ∈ Q, x ∈ L r → y ∈ L r → q = r := by
    intro x y ne q hq hx hy
    have mem := (mem_filter.mp hq).1
    have apart := (cL.2.2.2 x y ne).2 q mem hx hy
    obtain ⟨_,_,hu⟩ := (cL.2.2.2 x y ne).1.mp apart
    exact ⟨apart,fun r hr hxr hyr => (hu q ⟨mem,hx,hy⟩).trans
      (hu r ⟨(mem_filter.mp hr).1,hxr,hyr⟩).symm⟩
  have demand : ∀ x y : Vertex, x.val ∈ stars → x ≠ y → Disjoint x.val y.val →
      ∃ q ∈ Q, x ∈ L q ∧ y ∈ L q := by
    intro x y star ne dis
    obtain ⟨q,⟨hq,hx,hy⟩,_⟩ := (cL.2.2.2 x y ne).1.mp dis
    exact ⟨q,mem_filter.mpr ⟨hq,x,hx,star⟩,hx,hy⟩
  have keep (q : Fin 111) (hq : q ∈ P) (x : Nat) (hx : x ∈ starMasks)
      (h : x ∈ block L q) : q ∈ Q := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨hq,v,hv,(star_mem v).mp hx⟩
  have kept : Seeded Q L := by
    intro b hb
    obtain ⟨q,hq,eq⟩ := sL b hb
    refine ⟨q,?_,eq⟩
    have any : ∃ x ∈ b, x ∈ starMasks := by
      simp only [seed,mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1808,by decide,mem_image.mpr ⟨{4,8,9,10},by simp [stars],by decide⟩⟩
      · exact ⟨6432,by decide,mem_image.mpr ⟨{5,8,11,12},by simp [stars],by decide⟩⟩
      all_goals exact ⟨15,by decide,top⟩
    obtain ⟨x,hx,t⟩ := any
    exact keep q hq x t (by change x ∈ (L q).image mask; rwa [eq])
  simp only [mem_insert,mem_singleton] at orient
  have markedP : p ∈ Q := by
    apply keep p hp 15 top
    rcases orient with e|e|e|e|e <;> rw [e] <;> decide
  rcases orient with e|e|e|e|e
  · apply h1 Q L marked full unique demand kept
    refine ⟨p,markedP,?_⟩
    unfold block at e
    rw [e]
    decide
  · apply h2 Q L marked full unique demand kept
    refine ⟨p,markedP,?_⟩
    unfold block at e
    rw [e]
    decide
  · apply h3 Q L marked full unique demand kept
    refine ⟨p,markedP,?_⟩
    unfold block at e
    rw [e]
    decide
  · apply h4 Q L marked full unique demand kept
    refine ⟨p,markedP,?_⟩
    unfold block at e
    rw [e]
    decide
  · apply h4 Q L marked full unique demand kept
    refine ⟨p,markedP,?_⟩
    unfold block at e
    rw [e]
    decide
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2
