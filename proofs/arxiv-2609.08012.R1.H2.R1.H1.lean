import OMAReductions.R_arxiv_2609_08012_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Step `arxiv-2609.08012.R1.H2.R1.H1` (2-Uniform Graph `P_3` Counting Bound)

Proves `OMA.R_arxiv_2609_08012_R1_H2_R1.H1`: every 2-uniform graph `G` on `m ≥ 4` vertices
with average degree at least `δ > 2` contains at least `m * fallingFactorial δ 3` labelled
embeddings of the 3-edge simple path `P_3`.

## Proof Overview
1. **Middle-edge fiber counting:** Partition labelled embeddings `f : Fin 4 ↪ Fin m` of `P_3`
   by the directed middle edge `(u, v) = (f 1, f 2) ∈ dirEdges G`. Each fiber bijects with
   off-diagonal pairs `(w, z) ∈ ((N(u) \ {v}) × (N(v) \ {u}))` with `w ≠ z`, giving at least
   `(deg u - 1)(deg v - 1) - min(deg u - 1, deg v - 1)` extensions per directed edge.
2. **Exact separable dual inequality:** For `d = 2 * G.card / m ≥ δ > 2`, define the supporting
   tangent `L_d(z) = d(d - 1)(d - 2) + (3d^2 - 6d + 2)(z - d)` and vertex weight
   `dualWt d k = L_d(k) / (2k)` for `k ≥ 1` (`0` at `k = 0`). An explicit sum-of-squares /
   positive-cone polynomial identity establishes
   `dualWt d j + dualWt d k ≤ (j - 1)(k - 2)` for all `1 ≤ j ≤ k` and `d ≥ 2`, while
   `L_d(k) ≤ 2k * dualWt d k` holds for all `k : ℕ` (including `k = 0` since
   `L_d(0) = -d^2(2d - 3) ≤ 0`).
3. **Handshaking & tangent cancellation:** Summing over `dirEdges G` yields `∑_u 2 * deg u *
   dualWt d (deg u) ≥ ∑_u L_d(deg u) = m * fallingFactorial d 3 ≥ m * fallingFactorial δ 3`.
-/

namespace OMA.P_arxiv_2609_08012_R1_H2_R1_H1

open OMA.S_arxiv_2609_08012
open scoped BigOperators

/-! ## Section 1: Falling-factorial monotonicity and separable dual polynomial inequality -/

private lemma fallingFactorial_three (x : ℝ) :
    fallingFactorial x 3 = x * (x - 1) * (x - 2) := by
  unfold fallingFactorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  push_cast
  ring

private lemma fallingFactorial_three_mono {δ d : ℝ} (hδ : 2 ≤ δ) (hdd : δ ≤ d) :
    fallingFactorial δ 3 ≤ fallingFactorial d 3 := by
  rw [fallingFactorial_three, fallingFactorial_three]
  have hdiff :
      d * (d - 1) * (d - 2) - δ * (δ - 1) * (δ - 2) =
        (d - δ) * ((d - 2) * (d - 1) + δ * (d - 2) + δ * (δ - 2) + δ) := by
    ring
  have hnonneg : 0 ≤ (d - δ) * ((d - 2) * (d - 1) + δ * (d - 2) + δ * (δ - 2) + δ) := by
    refine mul_nonneg (by linarith) ?_
    have h1 : 0 ≤ (d - 2) * (d - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ δ * (d - 2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ δ * (δ - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

private def tangentSlope (d : ℝ) : ℝ :=
  3 * d ^ 2 - 6 * d + 2

private noncomputable def tangentLine (d z : ℝ) : ℝ :=
  fallingFactorial d 3 + tangentSlope d * (z - d)

private noncomputable def dualWt (d : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else tangentLine d (k : ℝ) / (2 * (k : ℝ))

private lemma tangentLine_le_two_mul_dualWt {d : ℝ} (hd : 2 ≤ d) (k : ℕ) :
    tangentLine d (k : ℝ) ≤ 2 * (k : ℝ) * dualWt d k := by
  unfold dualWt
  split_ifs with hk
  · subst hk
    rw [Nat.cast_zero, mul_zero]
    unfold tangentLine tangentSlope
    rw [fallingFactorial_three]
    have hid :
        d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (0 - d) =
          -(d ^ 2 * (2 * d - 3)) := by
      ring
    rw [hid]
    have hpos : 0 ≤ d ^ 2 * (2 * d - 3) := mul_nonneg (sq_nonneg d) (by linarith)
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have heq : 2 * (k : ℝ) * (tangentLine d (k : ℝ) / (2 * (k : ℝ))) =
        tangentLine d (k : ℝ) := by
      field_simp [hk_ne]
    linarith

private lemma tangentLine_div_add_le_of_le {d x y : ℝ}
    (hd : 2 ≤ d) (hx : 1 ≤ x) (hxy : x ≤ y) :
    tangentLine d x / (2 * x) + tangentLine d y / (2 * y) ≤ (x - 1) * (y - 2) := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hxy_sum_pos : 0 < x + y := by linarith
  have hsq_pos : 0 < (x + y) ^ 2 := by positivity
  have hpoly :
      (x + y) ^ 2 * (2 * x * y * (x - 1) * (y - 2) -
          (y * tangentLine d x + x * tangentLine d y)) =
        2 * x * y * (y - x) * (2 * x ^ 2 + y * (x - 1) * (y - x)) +
          (d * (x + y) - 2 * x * y) ^ 2 * ((2 * d - 3) * (x + y) + 2 * x * y) := by
    unfold tangentLine tangentSlope
    rw [fallingFactorial_three]
    ring
  have hrhs_nonneg :
      0 ≤ 2 * x * y * (y - x) * (2 * x ^ 2 + y * (x - 1) * (y - x)) +
        (d * (x + y) - 2 * x * y) ^ 2 * ((2 * d - 3) * (x + y) + 2 * x * y) := by
    have h1 : 0 ≤ 2 * x * y * (y - x) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * x ^ 2 + y * (x - 1) * (y - x) :=
      add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg hy_pos.le (by linarith)) (by linarith))
    have h3 : 0 ≤ (2 * d - 3) * (x + y) + 2 * x * y :=
      add_nonneg (mul_nonneg (by linarith) hxy_sum_pos.le) (by positivity)
    exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (sq_nonneg _) h3)
  have hnum_nonneg :
      0 ≤ 2 * x * y * (x - 1) * (y - 2) - (y * tangentLine d x + x * tangentLine d y) := by
    by_contra hneg
    have hlt : 2 * x * y * (x - 1) * (y - 2) -
        (y * tangentLine d x + x * tangentLine d y) < 0 := by linarith
    have hprod_neg :
        (x + y) ^ 2 * (2 * x * y * (x - 1) * (y - 2) -
          (y * tangentLine d x + x * tangentLine d y)) < 0 :=
      mul_neg_of_pos_of_neg hsq_pos hlt
    linarith
  have hdiff_eq :
      (x - 1) * (y - 2) - (tangentLine d x / (2 * x) + tangentLine d y / (2 * y)) =
        (2 * x * y * (x - 1) * (y - 2) - (y * tangentLine d x + x * tangentLine d y)) /
          (2 * x * y) := by
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hy_ne : y ≠ 0 := hy_pos.ne'
    field_simp [hx_ne, hy_ne]
  have hquot_nonneg :
      0 ≤ (2 * x * y * (x - 1) * (y - 2) - (y * tangentLine d x + x * tangentLine d y)) /
        (2 * x * y) :=
    div_nonneg hnum_nonneg (by positivity)
  linarith

private lemma dualWt_add_le_of_le {d : ℝ} (hd : 2 ≤ d) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    dualWt d j + dualWt d k ≤ ((j : ℝ) - 1) * ((k : ℝ) - 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  unfold dualWt
  rw [if_neg hj0, if_neg hk0]
  exact tangentLine_div_add_le_of_le hd
    (by exact_mod_cast hj) (by exact_mod_cast hjk)

/-! ## Section 2: Graph neighborhoods, directed edges, and handshaking -/

private def neighbors {m : ℕ} (G : Finset (Finset (Fin m))) (u : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun v => ({u, v} : Finset (Fin m)) ∈ G)

private def deg {m : ℕ} (G : Finset (Finset (Fin m))) (u : Fin m) : ℕ :=
  (neighbors G u).card

private def dirEdges {m : ℕ} (G : Finset (Finset (Fin m))) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => ({p.1, p.2} : Finset (Fin m)) ∈ G)

private lemma ne_of_pair_mem {m : ℕ} {G : Finset (Finset (Fin m))} (hG : IsUniform 2 G)
    {u v : Fin m} (h : ({u, v} : Finset (Fin m)) ∈ G) : u ≠ v := by
  intro huv
  subst huv
  have hp : ({u, u} : Finset (Fin m)) = {u} := by
    ext x
    simp
  have hc := hG ({u, u} : Finset (Fin m)) h
  rw [hp, Finset.card_singleton] at hc
  omega

private lemma notMem_neighbors_self {m : ℕ} {G : Finset (Finset (Fin m))}
    (hG : IsUniform 2 G) (u : Fin m) : u ∉ neighbors G u := by
  intro hu
  rw [neighbors, Finset.mem_filter] at hu
  exact ne_of_pair_mem hG hu.2 rfl

private lemma sum_dirEdges_fst {m : ℕ} (G : Finset (Finset (Fin m))) (f : Fin m → ℝ) :
    ∑ p ∈ dirEdges G, f p.1 = ∑ u : Fin m, (deg G u : ℝ) * f u := by
  have huniv : (Finset.univ : Finset (Fin m × Fin m)) =
      (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext ⟨u, v⟩
    simp
  unfold dirEdges
  rw [huniv, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter]
  change ∑ _ ∈ neighbors G u, f u = (deg G u : ℝ) * f u
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_dirEdges_snd {m : ℕ} (G : Finset (Finset (Fin m))) (f : Fin m → ℝ) :
    ∑ p ∈ dirEdges G, f p.2 = ∑ v : Fin m, (deg G v : ℝ) * f v := by
  have huniv : (Finset.univ : Finset (Fin m × Fin m)) =
      (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext ⟨u, v⟩
    simp
  unfold dirEdges
  rw [huniv, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hcomm : ∀ u ∈ (Finset.univ : Finset (Fin m)),
      (if ({u, v} : Finset (Fin m)) ∈ G then f v else 0) =
        (if ({v, u} : Finset (Fin m)) ∈ G then f v else 0) := by
    intro u _
    rw [Finset.pair_comm]
  rw [Finset.sum_congr rfl hcomm, ← Finset.sum_filter]
  change ∑ _ ∈ neighbors G v, f v = (deg G v : ℝ) * f v
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_dirEdges_add {m : ℕ} (G : Finset (Finset (Fin m))) (f : Fin m → ℝ) :
    ∑ p ∈ dirEdges G, (f p.1 + f p.2) = ∑ u : Fin m, 2 * (deg G u : ℝ) * f u := by
  rw [Finset.sum_add_distrib, sum_dirEdges_fst, sum_dirEdges_snd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

private lemma card_dirEdges_eq_two_mul_card {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : IsUniform 2 G) :
    (dirEdges G).card = 2 * G.card := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin m × Fin m => ({p.1, p.2} : Finset (Fin m)))
    (s := dirEdges G) (t := G)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hpart]
  have hfib : ∀ e ∈ G,
      ((dirEdges G).filter (fun p => ({p.1, p.2} : Finset (Fin m)) = e)).card = 2 := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hG e he)
    have hset :
        (dirEdges G).filter (fun p => ({p.1, p.2} : Finset (Fin m)) = {a, b}) =
          ({(a, b), (b, a)} : Finset (Fin m × Fin m)) := by
      ext ⟨x, y⟩
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, heq⟩
        have hxy : x ≠ y := ne_of_pair_mem hG hmem
        have hx : x ∈ ({a, b} : Finset (Fin m)) := by
          rw [← heq]
          exact Finset.mem_insert_self x {y}
        have hy : y ∈ ({a, b} : Finset (Fin m)) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hxy rfl)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he, rfl⟩
        · exact ⟨Finset.pair_comm x y ▸ he, Finset.pair_comm x y⟩
    rw [hset]
    exact Finset.card_pair (fun h => hab (Prod.mk.inj h).1)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_deg_eq_two_mul_card {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : IsUniform 2 G) :
    (∑ u : Fin m, (deg G u : ℝ)) = 2 * (G.card : ℝ) := by
  have h1 := sum_dirEdges_fst G (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← h1, card_dirEdges_eq_two_mul_card G hG, Nat.cast_mul, Nat.cast_ofNat]

/-! ## Section 3: Exact middle-edge decomposition and pointwise degree bound for `P_3` -/

private def extPairs {m : ℕ} (G : Finset (Finset (Fin m))) (u v : Fin m) :
    Finset (Fin m × Fin m) :=
  (((neighbors G u).erase v) ×ˢ ((neighbors G v).erase u)).filter (fun q => q.1 ≠ q.2)

private lemma dualWt_add_le_card_extPairs {m : ℕ} {G : Finset (Finset (Fin m))}
    {d : ℝ} (hd : 2 ≤ d) {u v : Fin m} (huv : (u, v) ∈ dirEdges G) :
    dualWt d (deg G u) + dualWt d (deg G v) ≤ ((extPairs G u v).card : ℝ) := by
  have hmemG : ({u, v} : Finset (Fin m)) ∈ G := (Finset.mem_filter.mp huv).2
  have hv_nu : v ∈ neighbors G u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmemG⟩
  have hu_nv : u ∈ neighbors G v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.pair_comm u v ▸ hmemG⟩
  have hdu_pos : 1 ≤ deg G u := Finset.card_pos.mpr ⟨v, hv_nu⟩
  have hdv_pos : 1 ≤ deg G v := Finset.card_pos.mpr ⟨u, hu_nv⟩
  let A := (neighbors G u).erase v
  let B := (neighbors G v).erase u
  have hA_card : (A.card : ℝ) = (deg G u : ℝ) - 1 := by
    have hc : A.card = deg G u - 1 := Finset.card_erase_of_mem hv_nu
    rw [hc, Nat.cast_sub hdu_pos, Nat.cast_one]
  have hB_card : (B.card : ℝ) = (deg G v : ℝ) - 1 := by
    have hc : B.card = deg G v - 1 := Finset.card_erase_of_mem hu_nv
    rw [hc, Nat.cast_sub hdv_pos, Nat.cast_one]
  let D := (A ×ˢ B).filter (fun q => ¬ q.1 ≠ q.2)
  have hsplit_nat : (extPairs G u v).card + D.card = A.card * B.card := by
    have hdisj : Disjoint (extPairs G u v) D :=
      Finset.disjoint_left.mpr
        (fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    have hunion : extPairs G u v ∪ D = A ×ˢ B := by
      ext q
      simp only [extPairs, A, B, D, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]
  have hsplit : ((extPairs G u v).card : ℝ) + (D.card : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hsplit_nat
  have hD_le_A : D.card ≤ A.card := by
    have hsub : D ⊆ A.image (fun x => (x, x)) := by
      intro ⟨x, y⟩ hq
      obtain ⟨hprod, hnotne⟩ := Finset.mem_filter.mp hq
      have hxy : x = y := not_ne_iff.mp hnotne
      subst hxy
      exact Finset.mem_image_of_mem _ (Finset.mem_product.mp hprod).1
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hD_le_B : D.card ≤ B.card := by
    have hsub : D ⊆ B.image (fun y => (y, y)) := by
      intro ⟨x, y⟩ hq
      obtain ⟨hprod, hnotne⟩ := Finset.mem_filter.mp hq
      have hxy : x = y := not_ne_iff.mp hnotne
      subst hxy
      exact Finset.mem_image_of_mem _ (Finset.mem_product.mp hprod).2
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rcases le_total (deg G u) (deg G v) with hle | hge
  · have hD_real : (D.card : ℝ) ≤ (deg G u : ℝ) - 1 := by
      rw [← hA_card]
      exact_mod_cast hD_le_A
    have hwt := dualWt_add_le_of_le hd hdu_pos hle
    have halg : ((deg G u : ℝ) - 1) * ((deg G v : ℝ) - 1) - ((deg G u : ℝ) - 1) =
        ((deg G u : ℝ) - 1) * ((deg G v : ℝ) - 2) := by ring
    rw [hA_card, hB_card] at hsplit
    linarith
  · have hD_real : (D.card : ℝ) ≤ (deg G v : ℝ) - 1 := by
      rw [← hB_card]
      exact_mod_cast hD_le_B
    have hwt := dualWt_add_le_of_le hd hdv_pos hge
    have halg : ((deg G u : ℝ) - 1) * ((deg G v : ℝ) - 1) - ((deg G v : ℝ) - 1) =
        ((deg G v : ℝ) - 1) * ((deg G u : ℝ) - 2) := by ring
    rw [hA_card, hB_card] at hsplit
    linarith

private lemma path_fiber_card_eq_extPairs {m : ℕ} {G : Finset (Finset (Fin m))}
    (hG : IsUniform 2 G) {u v : Fin m} (huv : (u, v) ∈ dirEdges G) :
    ((Finset.univ.filter (fun f : Fin 4 ↪ Fin m =>
        (({f 0, f 1} : Finset (Fin m)) ∈ G ∧
         ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
         ({f 2, f 3} : Finset (Fin m)) ∈ G) ∧ (f 1, f 2) = (u, v)))).card =
      (extPairs G u v).card := by
  have hmemG : ({u, v} : Finset (Fin m)) ∈ G := (Finset.mem_filter.mp huv).2
  have huv_ne : u ≠ v := ne_of_pair_mem hG hmemG
  apply Finset.card_bij (fun f _ => (f 0, f 3))
  · intro f hf
    obtain ⟨⟨hf01, _, hf23⟩, hmid⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj hmid
    rw [hf1] at hf01
    rw [hf2] at hf23
    have hf0_ne_v : f 0 ≠ v := by
      rw [← hf2]
      exact f.injective.ne (by decide)
    have hf3_ne_u : f 3 ≠ u := by
      rw [← hf1]
      exact f.injective.ne (by decide)
    have hf0_mem : f 0 ∈ (neighbors G u).erase v :=
      Finset.mem_erase.mpr
        ⟨hf0_ne_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.pair_comm (f 0) u ▸ hf01⟩⟩
    have hf3_mem : f 3 ∈ (neighbors G v).erase u :=
      Finset.mem_erase.mpr ⟨hf3_ne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf23⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hf0_mem, hf3_mem⟩, f.injective.ne (by decide)⟩
  · intro f₁ hf₁ f₂ hf₂ hext
    obtain ⟨hf₁_1, hf₁_2⟩ := Prod.mk.inj (Finset.mem_filter.mp hf₁).2.2
    obtain ⟨hf₂_1, hf₂_2⟩ := Prod.mk.inj (Finset.mem_filter.mp hf₂).2.2
    obtain ⟨hf0, hf3⟩ := Prod.mk.inj hext
    refine DFunLike.ext _ _ fun i => ?_
    fin_cases i
    · exact hf0
    · exact hf₁_1.trans hf₂_1.symm
    · exact hf₁_2.trans hf₂_2.symm
    · exact hf3
  · rintro ⟨w, z⟩ hwz
    obtain ⟨hprod, hwz_ne⟩ := Finset.mem_filter.mp hwz
    obtain ⟨hw_er, hz_er⟩ := Finset.mem_product.mp hprod
    obtain ⟨hw_ne_v, hw_nu⟩ := Finset.mem_erase.mp hw_er
    obtain ⟨hz_ne_u, hz_nv⟩ := Finset.mem_erase.mp hz_er
    have hw_ne_u : w ≠ u := fun h => notMem_neighbors_self hG u (h ▸ hw_nu)
    have hz_ne_v : z ≠ v := fun h => notMem_neighbors_self hG v (h ▸ hz_nv)
    have huw_G : ({u, w} : Finset (Fin m)) ∈ G := (Finset.mem_filter.mp hw_nu).2
    have hvz_G : ({v, z} : Finset (Fin m)) ∈ G := (Finset.mem_filter.mp hz_nv).2
    let fn : Fin 4 → Fin m :=
      fun i => if i = 0 then w else if i = 1 then u else if i = 2 then v else z
    have hfn_inj : Function.Injective fn := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [fn] at hij
      all_goals try rfl
      all_goals exfalso; tauto
    let f : Fin 4 ↪ Fin m := ⟨fn, hfn_inj⟩
    refine ⟨f, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ f, ⟨?_, ?_, ?_⟩, rfl⟩
    · exact Finset.pair_comm u w ▸ huw_G
    · exact hmemG
    · exact hvz_G

private lemma pathCopies_eq_sum_extPairs {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : IsUniform 2 G) :
    Nat.card {f : Fin 4 ↪ Fin m //
      ({f 0, f 1} : Finset (Fin m)) ∈ G ∧
      ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
      ({f 2, f 3} : Finset (Fin m)) ∈ G} =
      ∑ p ∈ dirEdges G, (extPairs G p.1 p.2).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let PSet := Finset.univ.filter (fun f : Fin 4 ↪ Fin m =>
    ({f 0, f 1} : Finset (Fin m)) ∈ G ∧
    ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
    ({f 2, f 3} : Finset (Fin m)) ∈ G)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun f : Fin 4 ↪ Fin m => (f 1, f 2))
    (s := PSet) (t := dirEdges G)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2.1⟩)
  change PSet.card = _
  rw [hpart]
  apply Finset.sum_congr rfl
  intro ⟨u, v⟩ huv
  have hfilt :
      PSet.filter (fun f => (f 1, f 2) = (u, v)) =
        Finset.univ.filter (fun f : Fin 4 ↪ Fin m =>
          (({f 0, f 1} : Finset (Fin m)) ∈ G ∧
           ({f 1, f 2} : Finset (Fin m)) ∈ G ∧
           ({f 2, f 3} : Finset (Fin m)) ∈ G) ∧ (f 1, f 2) = (u, v)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PSet]
  rw [hfilt]
  exact path_fiber_card_eq_extPairs hG huv

/-! ## Section 4: Main step theorem -/

theorem main : OMA.R_arxiv_2609_08012_R1_H2_R1.H1 := by
  intro m hm4 δ hδ2 G hG hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let d : ℝ := 2 * (G.card : ℝ) / (m : ℝ)
  have hδ_le_d : δ ≤ d := by
    have hmul := mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
    have hlhs : (2 : ℝ) * (δ / (2 : ℝ) * (m : ℝ)) = δ * (m : ℝ) := by ring
    rw [hlhs] at hmul
    have hdm : d * (m : ℝ) = 2 * (G.card : ℝ) := by
      dsimp only [d]
      field_simp [hm_ne]
    nlinarith
  have hd2 : 2 ≤ d := by linarith
  have hmono : (m : ℝ) * fallingFactorial δ 3 ≤ (m : ℝ) * fallingFactorial d 3 :=
    mul_le_mul_of_nonneg_left (fallingFactorial_three_mono hδ2.le hδ_le_d) hm_pos.le
  have hsum_deg : (∑ u : Fin m, (deg G u : ℝ)) = (m : ℝ) * d := by
    rw [sum_deg_eq_two_mul_card G hG]
    dsimp only [d]
    field_simp [hm_ne]
  have hsum_tangent :
      (m : ℝ) * fallingFactorial d 3 = ∑ u : Fin m, tangentLine d (deg G u : ℝ) := by
    unfold tangentLine
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_deg, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, mul_zero, add_zero]
  have hsum_vert :
      ∑ u : Fin m, tangentLine d (deg G u : ℝ) ≤
        ∑ u : Fin m, 2 * (deg G u : ℝ) * dualWt d (deg G u) := by
    apply Finset.sum_le_sum
    intro u _
    exact tangentLine_le_two_mul_dualWt hd2 (deg G u)
  have hsum_edge :
      ∑ p ∈ dirEdges G, (dualWt d (deg G p.1) + dualWt d (deg G p.2)) ≤
        ∑ p ∈ dirEdges G, ((extPairs G p.1 p.2).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact dualWt_add_le_card_extPairs hd2 hp
  rw [pathCopies_eq_sum_extPairs G hG, Nat.cast_sum]
  rw [← sum_dirEdges_add G (fun u => dualWt d (deg G u))] at hsum_vert
  linarith

end OMA.P_arxiv_2609_08012_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_08012_R1_H2_R1.H1 :=
  OMA.P_arxiv_2609_08012_R1_H2_R1_H1.main
