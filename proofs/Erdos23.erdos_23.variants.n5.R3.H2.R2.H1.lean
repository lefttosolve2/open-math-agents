import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
import Mathlib

/-!
Erdős Problem 23, 25 vertices, maximum degree at least 12.
The dense case uses degree bounds. The degree-12 and degree-13 cases
use finite certificates for the triangle-free graph outside a maximum-degree neighborhood.
-/

/- Erdos23N5Reduction -/
section

namespace N5Reduction
open Finset SimpleGraph
open scoped Classical
abbrev V := Fin 25
abbrev Col := V → Fin 2
noncomputable def w (G : SimpleGraph V) (i j : V) : ℕ := if G.Adj i j then 1 else 0
def total (a : V → V → ℕ) (U : Finset V) := ∑ i ∈ U, ∑ j ∈ U, a i j
noncomputable def mass (G : SimpleGraph V) := total (w G)
noncomputable def mono (G : SimpleGraph V) (c : Col) (i j : V) : ℕ :=
  if c i = c j then w G i j else 0
noncomputable def loss (G : SimpleGraph V) (c : Col) := total (mono G c)
theorem decompose (a : V → V → ℕ) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = 0) (U : Finset V) {x : V} (hx : x ∈ U) :
    total a U = total a (U.erase x) + 2 * (∑ j ∈ U.erase x, a x j) := by
  have h := Finset.insert_erase hx
  let B := U.erase x
  have hn : x ∉ B := Finset.notMem_erase x U
  change total a U = total a B + 2 * ∑ j ∈ B, a x j
  calc total a U = total a (insert x B) := congrArg (total a) h.symm
       _ = _ := by
         simp only [total, sum_insert hn, diag, zero_add, sum_add_distrib]
         conv_lhs => enter [2, 1, 2, i]; rw [sym i x]
         rw [two_mul]; ac_rfl
private theorem ws (G : SimpleGraph V) (i j : V) : w G i j = w G j i := by
  simp [w, G.adj_comm i j]
noncomputable def degreeOn (G : SimpleGraph V) (U : Finset V) (x : V) := ∑ j ∈ U, w G x j
private theorem orderedEdges (G : SimpleGraph V) : mass G univ = 2 * G.edgeFinset.card := by
  classical
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, mass, total, ← Finset.sum_product']
  rfl

private theorem wd (G : SimpleGraph V) (i : V) : w G i i = 0 := by simp [w]
private theorem ms (G : SimpleGraph V) (c : Col) (i j : V) : mono G c i j = mono G c j i := by
  simp [mono, eq_comm (a := c i) (b := c j), ws G i j]
private theorem md (G : SimpleGraph V) (c : Col) (i : V) : mono G c i i = 0 := by simp [mono, wd]
private theorem degree_erase (G : SimpleGraph V) (U : Finset V) {x : V} (hx : x ∈ U) :
    degreeOn G U x = ∑ j ∈ U.erase x, w G x j := by
  simpa [degreeOn, wd] using (sum_erase_add _ (fun j => w G x j) hx).symm
private theorem reinsert (G : SimpleGraph V) (U : Finset V) {x : V} (hx : x ∈ U) (c : Col) :
    ∃ c' : Col, loss G c' U ≤ loss G c (U.erase x) + 2 * (degreeOn G U x / 2) := by
  classical
  let B := U.erase x
  let atColor (t : Fin 2) := Function.update c x t
  let cost (t : Fin 2) := ∑ j ∈ B, if t = c j then w G x j else 0
  have costSum : cost 0 + cost 1 = degreeOn G U x := by
    rw [degree_erase G U hx]
    unfold cost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hj : c j = 0 ∨ c j = 1 := by omega
    rcases hj with hj | hj <;> simp [hj]
  have eqn (t : Fin 2) : loss G (atColor t) U = loss G c B + 2 * cost t := by
    rw [loss, decompose _ (ms G _) (md G _) U hx]
    have same : total (mono G (atColor t)) B = loss G c B := by
      unfold total loss
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp [mono, atColor, Function.update_of_ne (mem_erase.1 hi).1, Function.update_of_ne (mem_erase.1 hj).1]
    have sides : (∑ j ∈ B, mono G (atColor t) x j) = cost t := by
      apply sum_congr rfl
      intro j hj
      simp [atColor, mono, Function.update_of_ne (mem_erase.1 hj).1]
    change total (mono G (atColor t)) B + 2 * (∑ j ∈ B, mono G (atColor t) x j) = _
    rw [same, sides]
  change ∃ c', loss G c' U ≤ loss G c B + 2 * (degreeOn G U x / 2)
  by_cases h : cost 0 ≤ cost 1
  · exact ⟨atColor 0, by rw [eqn]; omega⟩
  · exact ⟨atColor 1, by rw [eqn]; omega⟩

end N5Reduction

end

/- Erdos23Dense -/
section

open Finset SimpleGraph N5Reduction
open scoped Classical

namespace Erdos23Dense
theorem degreeOn_eq_degree (G : SimpleGraph V) (v : V) :
    degreeOn G univ v = G.degree v := by
  rw [degreeOn, ← G.card_neighborFinset_eq_degree]
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  rfl
theorem mass_univ (G : SimpleGraph V) :
    mass G univ = 2 * G.edgeFinset.card := by
  change ∑ v, degreeOn G univ v = _
  simp only [degreeOn_eq_degree, G.sum_degrees_eq_twice_card_edges]
private theorem cut_independent (G : SimpleGraph V) (S : Finset V)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∃ c, loss G c univ + 2 * (∑ x ∈ S, G.degree x) = 2 * G.edgeFinset.card := by
  classical
  let c : Col := fun x => if x ∈ S then 0 else 1
  have step (x y : V) : w G x y = mono G c x y +
      (if x ∈ S then w G x y else 0) + (if y ∈ S then w G x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [w, mono, c, hx, hy, hind x hx y hy]
    · simp [mono, c, hx, hy]
    · simp [mono, c, hx, hy]
    · simp [mono, c, hx, hy]
  have left : (∑ x, ∑ y, if x ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    have h (x : V) : (∑ y, w G x y) = G.degree x := degreeOn_eq_degree G x
    simp_rw [← Finset.ite_sum_zero, h, ← Finset.sum_filter]
    simp
  have right : (∑ x, ∑ y, if y ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w, G.adj_comm y x]]
    exact left
  have hmass : mass G univ = (loss G c univ) +
      (∑ x, ∑ y, if x ∈ S then w G x y else 0) +
      (∑ x, ∑ y, if y ∈ S then w G x y else 0) := by
    change (∑ x, ∑ y, w G x y) = _
    simp only [loss, total, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => step x y
  rw [mass_univ, left, right] at hmass
  exact ⟨c, by omega⟩
private theorem independent_sum_le (G : SimpleGraph V) (hbad : ∀ c, 50 < loss G c univ)
    (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, G.degree x) + 26 ≤ G.edgeFinset.card := by
  obtain ⟨c, hc⟩ := cut_independent G S hS
  have hh := hbad c
  have even : 2 ∣ loss G c univ := by omega
  omega
private theorem neighbor_sum_le (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) (v : V) :
    (∑ x ∈ G.neighborFinset v, G.degree x) + 26 ≤ G.edgeFinset.card := by
  refine independent_sum_le G hbad (G.neighborFinset v) ?_
  intro x hx y hy ha
  exact ht {v,x,y} (is3Clique_triple_iff.mpr ⟨
    (G.mem_neighborFinset v x).mp hx, (G.mem_neighborFinset v y).mp hy, ha⟩)
private theorem sum_neighbors_degrees (G : SimpleGraph V) :
    (∑ v, ∑ x ∈ G.neighborFinset v, G.degree x) = ∑ v, G.degree v ^ 2 := by
  classical
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [G.adj_comm _ x]
  simp only [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
    sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, pow_two]
private theorem sum_sq_le (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) :
    (∑ v, G.degree v ^ 2) + 650 ≤ 25 * G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => neighbor_sum_le G ht hbad v)
  simpa [sum_add_distrib, sum_neighbors_degrees, sum_const, nsmul_eq_mul] using h
private theorem upper_edges (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) :
    G.edgeFinset.card ≤ 123 := by
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  have ht' := sum_sq_le G ht hbad
  let m := G.edgeFinset.card
  have h1 : (2*m)^2 ≤ 25 * ∑ v, G.degree v ^ 2 := by
    simpa [m] using hs
  have h2 : (∑ v, G.degree v ^ 2) + 650 ≤ 25*m := ht'
  by_contra! hh
  change 123 < m at hh
  have hz : (m - 124 : ℤ) * (4*m - 129) ≥ 0 := by
    apply mul_nonneg <;> omega
  zify at h1 h2 hh
  nlinarith
private theorem sum_partition_neighbors (G : SimpleGraph V) (v : V) (f : V → ℕ) :
    (∑ t ∈ G.neighborFinset v, f t) +
    (∑ t ∈ univ \ (insert v (G.neighborFinset v)), f t) + f v = ∑ t, f t := by
  classical
  have huv : v ∉ G.neighborFinset v := by simp
  have h := sum_sdiff (f := f) (subset_univ (insert v (G.neighborFinset v)))
  rw [sum_insert huv] at h
  omega
private theorem large_degree_lower_sq (G : SimpleGraph V) (v : V)
    (hs : (∑ u ∈ G.neighborFinset v, G.degree u) + 26 ≤ G.edgeFinset.card) :
    G.degree v ^ 2 + 53 * G.degree v + 38 * G.edgeFinset.card ≤
      (∑ u, G.degree u ^ 2) + 2960 := by
  classical
  let A := G.neighborFinset v
  let B := univ \ insert v A
  have hAv : v ∉ A := by simp [A]
  have hA : A.card = G.degree v := by simp [A]
  have hB : B.card + G.degree v = 24 := by
    have hB' : B.card = 25 - (A.card + 1) := by
      simp [B, Finset.card_sdiff_of_subset (Finset.subset_univ (insert v A)), hAv]
    have hbound : A.card+1 ≤ 25 := by
      simpa [hAv] using card_le_univ (s := insert v A)
    omega
  have tn (d : ℕ) : 15 * d ≤ d^2 + 56 := by
    by_cases h : d ≤ 7
    · nlinarith [mul_nonneg (show (7 : ℤ) - d ≥ 0 by omega) (show (8 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 7 ≥ 0 by omega) (show (d : ℤ) - 8 ≥ 0 by omega)]
  have tout (d : ℕ) : 23 * d ≤ d^2 + 132 := by
    by_cases h : d ≤ 11
    · nlinarith [mul_nonneg (show (11 : ℤ) - d ≥ 0 by omega) (show (12 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 11 ≥ 0 by omega) (show (d : ℤ) - 12 ≥ 0 by omega)]
  have sn := sum_le_sum (s := A) (fun u _ => tn (G.degree u))
  have so := sum_le_sum (s := B) (fun u _ => tout (G.degree u))
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, hA] at sn so
  have H1 := sum_partition_neighbors G v (fun x => G.degree x)
  have H2 := sum_partition_neighbors G v (fun u => G.degree u ^ 2)
  change (∑ u ∈ A, G.degree u) + (∑ u ∈ B, G.degree u) + G.degree v = _ at H1
  change (∑ u ∈ A, G.degree u ^ 2) + (∑ u ∈ B, G.degree u ^ 2) + G.degree v ^ 2 = _ at H2
  change (∑ u ∈ A, G.degree u) + 26 ≤ _ at hs
  rw [G.sum_degrees_eq_twice_card_edges] at H1
  omega
private theorem degree_le_11 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 118 ≤ G.edgeFinset.card) (hbad : ∀ c, 50 < loss G c univ) (v : V) :
    G.degree v ≤ 11 := by
  have hn := large_degree_lower_sq G v (neighbor_sum_le G ht hbad v)
  have hs := sum_sq_le G ht hbad
  let d := G.degree v
  let m := G.edgeFinset.card
  have h : d ^ 2 + 53*d + 13*m ≤ 2310 := by
    dsimp [d, m]
    omega
  by_contra! h'
  change 11 < d at h'
  change 118 ≤ m at hm
  have hd : 12 ≤ d := by omega
  nlinarith [Nat.pow_le_pow_left hd 2]
private theorem extend_cut (G : SimpleGraph V) (b : ℕ)
    (S : Finset V) (hcap : ∀ v, v ∉ S → G.degree v / 2 ≤ b) (c : Col) :
    ∃ c', loss G c' univ ≤ loss G c S + (2*b) * (25 - S.card) := by
  classical
  have h (W : Finset V) : ∃ c', loss G c' (S ∪ W) ≤ loss G c S + (2*b) * W.card := by
    induction W using Finset.induction_on with
    | empty => exact ⟨c, by simp⟩
    | @insert x W hx ih =>
      obtain ⟨c', hc'⟩ := ih
      rw [card_insert_of_notMem hx]
      have hu : S ∪ insert x W = insert x (S ∪ W) := by ext y; simp
      rw [hu, Nat.mul_add]
      by_cases hS : x ∈ S
      · rw [insert_eq_of_mem (mem_union_left _ hS)]
        exact ⟨c', by omega⟩
      · have hn : x ∉ S ∪ W := by simp [hS,hx]
        obtain ⟨c'', hc''⟩ :=
          reinsert G (insert x (S ∪ W)) (Finset.mem_insert_self ..) c'
        rw [erase_insert hn] at hc''
        have hd : degreeOn G (insert x (S ∪ W)) x ≤ G.degree x := by
          rw [← degreeOn_eq_degree G x]
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intros
          omega
        have hhalf := (Nat.div_le_div_right hd).trans (hcap x hS)
        exact ⟨c'', by omega⟩
  obtain ⟨d,hd⟩ := h (univ \ S)
  have hun : S ∪ (univ \ S) = univ := by rw [union_comm, sdiff_union_of_subset (subset_univ _)]
  rw [hun, card_sdiff_of_subset (subset_univ _)] at hd
  simpa using ⟨d, hd⟩
theorem neighbor_union_cut (G : SimpleGraph V) (ht : G.CliqueFree 3) (u v : V)
    (huv : G.Adj u v) :
    let S := G.neighborFinset u ∪ G.neighborFinset v
    S.card = G.degree u + G.degree v ∧ ∃ c, loss G c S = 0 := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have nb (a x : V) : x ∈ G.neighborFinset a ↔ G.Adj a x := G.mem_neighborFinset a x
  have hind (a : V) {x y : V} (hx : x ∈ G.neighborFinset a) (hy : y ∈ G.neighborFinset a) :
      ¬ G.Adj x y := fun h => ht {a,x,y} (is3Clique_triple_iff.mpr ⟨(nb ..).mp hx,(nb ..).mp hy,h⟩)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ht {u,v,x} (is3Clique_triple_iff.mpr ⟨huv,(nb ..).mp hx,(nb ..).mp hy⟩)
  change (A ∪ B).card = _ ∧ _
  refine ⟨by simp [card_union_of_disjoint hdis, A, B], ?_⟩
  let c : Col := fun x => if x ∈ A then 0 else 1
  refine ⟨c, ?_⟩
  unfold loss total
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  have hx' : x ∈ A ∨ x ∈ B := mem_union.mp hx
  have hy' : y ∈ A ∨ y ∈ B := mem_union.mp hy
  rcases hx' with hxA | hxB <;> rcases hy' with hyA | hyB
  · simp [mono, w, hind u hxA hyA]
  · have hyNA : y ∉ A := fun hyA => Finset.disjoint_left.mp hdis hyA hyB
    simp [mono, c, hxA, hyNA]
  · have hxNA : x ∉ A := fun hxA => Finset.disjoint_left.mp hdis hxA hxB
    simp [mono, c, hxNA, hyA]
  · simp [mono, w, hind v hxB hyB]
theorem edge_degree_sum_le_19 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) (hcap : ∀ v, G.degree v ≤ 11)
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 19 := by
  by_contra! h
  let S := G.neighborFinset u ∪ G.neighborFinset v
  obtain ⟨hS, c, hc⟩ := neighbor_union_cut G ht u v huv
  change S.card = _ at hS
  change loss G c S = 0 at hc
  obtain ⟨d,hd⟩ := extend_cut G 5 S (fun v _ => by have := hcap v; omega) c
  have := hbad d
  omega
private theorem sum_degree_high_low (G : SimpleGraph V) (D E : Finset V)
    (h : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ E) :
    (∑ x ∈ D, G.degree x) ≤ ∑ y ∈ E, G.degree y := by
  have hDE (x : V) (hx : x ∈ D) : G.degree x = ∑ y ∈ E, w G x y := by
    rw [← degreeOn_eq_degree G x]
    unfold degreeOn
    symm
    apply Finset.sum_subset (subset_univ _)
    intro y _ hy
    have hxy : ¬ G.Adj x y := fun hxy => hy (h x hx y hxy)
    simp [w, hxy]
  calc
    (∑ x ∈ D, G.degree x) = ∑ x ∈ D, ∑ y ∈ E, w G x y := sum_congr rfl hDE
    _ = ∑ y ∈ E, ∑ x ∈ D, w G y x := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ x y, w G x y = w G y x by intro x y; simp [w, G.adj_comm x y]]
    _ ≤ ∑ y ∈ E, G.degree y := by
      apply sum_le_sum
      intro y _
      rw [← degreeOn_eq_degree G y]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intros
      omega
private theorem high_degree_counts (G : SimpleGraph V)
    (hbad : ∀ c, 50 < loss G c univ) (htop : G.edgeFinset.card ≤ 123)
    (hcap : ∀ x, G.degree x ≤ 11)
    (hed : ∀ {u v : V}, G.Adj u v → G.degree u + G.degree v ≤ 19) :
    let A := univ.filter (fun x : V => 10 ≤ G.degree x)
    let C := univ.filter (fun x : V => G.degree x = 11)
    let B := univ.filter (fun x : V => G.degree x ≤ 8)
    A.card ≤ 9 ∧
      2 * G.edgeFinset.card + (∑ v ∈ B, (9 - G.degree v)) = 225 + A.card + C.card ∧
      11 * C.card ≤ 8 * (∑ v ∈ B, (9 - G.degree v)) := by
  let A := univ.filter fun x : V => 10 ≤ G.degree x
  let C := univ.filter fun x : V => G.degree x = 11
  let B := univ.filter fun x : V => G.degree x ≤ 8
  have hA (x : V) : x ∈ A ↔ 10 ≤ G.degree x := by simp [A]
  have hC (x : V) : x ∈ C ↔ G.degree x = 11 := by simp [C]
  have hB (x : V) : x ∈ B ↔ G.degree x ≤ 8 := by simp [B]
  have hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have := hA x |>.mp hx
    have := hA y |>.mp hy
    have := hed hxy
    omega
  have hAupper := independent_sum_le G hbad A hind
  have hAlower : 10 * A.card ≤ ∑ x ∈ A, G.degree x := by
    simpa [sum_const, nsmul_eq_mul, Nat.mul_comm] using
      (sum_le_sum (s := A) (fun x hx => (hA x).mp hx))
  have hAcard : A.card ≤ 9 := by omega
  have hadd (v : V) : G.degree v + (if v ∈ B then 9 - G.degree v else 0) =
      9 + (if v ∈ A then 1 else 0) + (if v ∈ C then 1 else 0) := by
    have := hcap v
    simp only [hA, hB, hC]
    split_ifs <;> omega
  have hhadd := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hadd v)
  have hsum : 2 * G.edgeFinset.card + (∑ v ∈ B, (9 - G.degree v)) =
      225 + A.card + C.card := by
    simp only [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, Nat.cast_id,
      card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hhadd
    simp_rw [← sum_filter] at hhadd
    simpa using hhadd
  have hsub := sum_degree_high_low G C B (fun x hx y hxy => by
    have := (hC x).mp hx
    have := hed hxy
    exact (hB y).mpr (by omega))
  have hcSum : (∑ x ∈ C, G.degree x) = 11 * C.card := by
    rw [sum_congr rfl (fun x hx => (hC x).mp hx), sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [hcSum] at hsub
  have hBlower : (∑ x ∈ B, G.degree x) ≤ 8 * ∑ x ∈ B, (9 - G.degree x) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have := (hB x).mp hx
    omega
  exact ⟨hAcard, hsum, hsub.trans hBlower⟩

/-- A triangle-free graph on 25 vertices with at least 118 edges admits a cut
whose two sides span at most 25 edges in total. -/
theorem dense_cut_118 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 118 ≤ G.edgeFinset.card) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have htop := upper_edges G ht hbad
  have hcap := degree_le_11 G ht hm hbad
  have hed := @edge_degree_sum_le_19 G ht hbad hcap
  obtain ⟨h₁, h₂, h₃⟩ := high_degree_counts G hbad htop hcap hed
  omega

end Erdos23Dense

end

/- DenseEnumeration -/
section

namespace Erdos23Enumeration

open Finset
open scoped BigOperators
abbrev AdjMatrix (n : ℕ) := Fin n → Fin n → Bool
def position (i j : ℕ) : ℕ :=
  max i j * (max i j - 1) / 2 + min i j
def adj (word i j : ℕ) : Bool :=
  if i = j then false else word.testBit (position i j)
def matrix (n word : ℕ) : AdjMatrix n :=
  fun i j => adj word i.val j.val
def degree {n : ℕ} (A : AdjMatrix n) (i : Fin n) : ℕ :=
  ∑ j, if A i j then 1 else 0
def orderedEdges {n : ℕ} (A : AdjMatrix n) : ℕ :=
  ∑ i, degree A i
def extend (n word neighbors : ℕ) : ℕ :=
  word ||| (neighbors <<< (n * (n - 1) / 2))
theorem adj_symm (word i j : ℕ) : adj word i j = adj word j i := by
  simp [adj, position, min_comm, max_comm, eq_comm (a := i)]
private theorem position_lt {i j n : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    position i j < n * (n - 1) / 2 := by
  let a := max i j
  let b := min i j
  have ha : a < n := max_lt hi hj
  have hb : b < a := by
    dsimp [a, b]
    omega
  have hn : 2 ≤ n := by omega
  have hA : a * (a - 1) + 2 * b < n * (n - 1) := by
    have step : a * (a - 1) + 2 * a = (a + 1) * a := by
      calc
        a * (a - 1) + 2 * a = a * ((a - 1) + 2) := by ring
        _ = (a + 1) * a := by rw [show a - 1 + 2 = a + 1 by omega, Nat.mul_comm]
    have le' : (a + 1) * a ≤ n * (n - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have aeven : 2 ∣ a * (a - 1) := by
    rcases Nat.even_or_odd a with h | h
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_left (show 2 ∣ a from ⟨k, by omega⟩) _
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  have neven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with h | h
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_left (show 2 ∣ n from ⟨k, by omega⟩) _
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  have h₁ := Nat.div_mul_cancel aeven
  have h₂ := Nat.div_mul_cancel neven
  change a * (a - 1) / 2 + b < n * (n - 1) / 2
  omega
theorem adj_extend_old {n word neighbors i j : ℕ} (hi : i < n) (hj : j < n) :
    adj (extend n word neighbors) i j = adj word i j := by
  by_cases hn : i = j
  · simp [adj, hn]
  · have hp := position_lt hi hj hn
    simp [adj, hn, extend, Nat.testBit_shiftLeft, not_le.mpr hp]
theorem adj_extend_last {n word neighbors i : ℕ} (hi : i < n)
    (hw : word < 2 ^ (n * (n - 1) / 2)) :
    adj (extend n word neighbors) n i = neighbors.testBit i := by
  have hn : n ≠ i := Nat.ne_of_gt hi
  have pos : position n i = n * (n - 1) / 2 + i := by
    simp [position, max_eq_left hi.le, min_eq_right hi.le]
  have hb : word.testBit (n * (n - 1) / 2 + i) = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
  simp [adj, hn, pos, extend, Nat.testBit_shiftLeft, hb]
private def encodeOn (values : List ℕ) : ℕ :=
  values.foldr (fun i w => 2 ^ i ||| w) 0
private theorem testBit_encodeOn (values : List ℕ) (i : ℕ) :
    (encodeOn values).testBit i = values.contains i := by
  induction values with
  | nil => simp [encodeOn]
  | cons v vs ih =>
    change ((2 ^ v ||| encodeOn vs).testBit i) = _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, ih, List.contains_cons]
    by_cases hv : v = i <;> simp [hv, eq_comm (a := i)]
def encodeMask (n : ℕ) (f : ℕ → Bool) : ℕ :=
  encodeOn ((List.range n).filter f)
theorem testBit_encodeMask (n i : ℕ) (f : ℕ → Bool) :
    (encodeMask n f).testBit i = (decide (i < n) && f i) := by
  rw [encodeMask, testBit_encodeOn]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter, List.mem_range]
theorem encodeMask_lt (n : ℕ) (f : ℕ → Bool) : encodeMask n f < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [testBit_encodeMask, not_lt.mpr hi]
theorem edgeLower_after_delete {n lower edges removed : ℕ}
    (hn : 2 ≤ n) (hl : lower ≤ edges) (hm : n * removed ≤ 2 * edges) :
    lower - (2 * lower) / n ≤ edges - removed := by
  let extra := edges - lower
  have heq : edges = lower + extra := by omega
  have hlo : 2 * lower < (2 * lower / n + 1) * n :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
  have hx : 2 * extra ≤ extra * n := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left extra hn
  have hq : 2 * edges / n < (2 * lower / n + 1) + extra := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [heq, Nat.add_mul, Nat.mul_add]
    omega
  have hdeg : removed ≤ 2 * edges / n := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    simpa [Nat.mul_comm] using hm
  omega
def Symmetric {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i j, A i j = A j i
def Loopless {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i, A i i = false
def TriangleFree {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i j k, A i j = true → A j k = true → A i k = false
def restrictLast {n : ℕ} (A : AdjMatrix (n + 1)) : AdjMatrix n :=
  fun i j => A i.castSucc j.castSucc
def relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) : AdjMatrix n :=
  fun i j => A (e i) (e j)
theorem degree_relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) (i : Fin n) :
    degree (relabel A e) i = degree A (e i) := by
  unfold degree relabel
  exact e.sum_comp fun j => if A (e i) j then 1 else 0
theorem orderedEdges_relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) :
    orderedEdges (relabel A e) = orderedEdges A := by
  unfold orderedEdges
  simp_rw [degree_relabel]
  exact e.sum_comp (degree A)
def liftEquiv {n : ℕ} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

@[simp] theorem liftEquiv_last {n : ℕ} (e : Fin n ≃ Fin n) :
    liftEquiv e (Fin.last n) = Fin.last n := by
  simp [liftEquiv, finSuccEquivLast_last]

@[simp] theorem liftEquiv_castSucc {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n) :
    liftEquiv e i.castSucc = (e i).castSucc := by
  simp [liftEquiv, finSuccEquivLast_castSucc]
theorem orderedEdges_restrictLast {n : ℕ} (A : AdjMatrix (n + 1))
    (hs : Symmetric A) (hl : Loopless A) :
    orderedEdges A = orderedEdges (restrictLast A) + 2 * degree A (Fin.last n) := by
  unfold orderedEdges
  rw [Fin.sum_univ_castSucc]
  have across (i : Fin n) :
      degree A i.castSucc = degree (restrictLast A) i + (if A (Fin.last n) i.castSucc then 1 else 0) := by
    rw [degree, Fin.sum_univ_castSucc, hs i.castSucc (Fin.last n)]
    rfl
  simp_rw [across, sum_add_distrib]
  have endDegree : degree A (Fin.last n) = ∑ i : Fin n, if A (Fin.last n) i.castSucc then 1 else 0 := by
    rw [degree, Fin.sum_univ_castSucc, hl]
    simp
  omega
theorem even_orderedEdges {n : ℕ} (A : AdjMatrix n) (hs : Symmetric A) (hl : Loopless A) :
    2 ∣ orderedEdges A := by
  induction n with
  | zero => simp [orderedEdges]
  | succ n ih =>
    rw [orderedEdges_restrictLast A hs hl]
    exact dvd_add (ih (restrictLast A) (fun i j => hs i.castSucc j.castSucc)
      (fun i => hl i.castSucc)) (dvd_mul_right _ _)
theorem exists_relabel_min_last {n : ℕ} (A : AdjMatrix (n + 1)) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), ∀ i,
      degree (relabel A e) (Fin.last n) ≤ degree (relabel A e) i := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image (univ : Finset (Fin (n + 1))) (degree A)
    univ_nonempty
  let e := Equiv.swap (Fin.last n) x
  use e
  intro i
  rw [degree_relabel, degree_relabel]
  have h : e (Fin.last n) = x := Equiv.swap_apply_left _ _
  rw [h]
  exact hx (e i) (mem_univ _)
theorem lower_restrictLast {n lower : ℕ} (hn : 1 ≤ n) (A : AdjMatrix (n + 1))
    (hs : Symmetric A) (hl : Loopless A) (hm : 2 * lower ≤ orderedEdges A)
    (hmin : ∀ i, degree A (Fin.last n) ≤ degree A i) :
    2 * (lower - 2 * lower / (n + 1)) ≤ orderedEdges (restrictLast A) := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin (n + 1)))) (fun i _ => hmin i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  obtain ⟨edges, hE⟩ := even_orderedEdges A hs hl
  rw [hE] at hm
  change (n + 1) * degree A (Fin.last n) ≤ orderedEdges A at hsum
  rw [hE] at hsum
  have hrec := edgeLower_after_delete (n := n + 1) (lower := lower)
    (edges := edges) (removed := degree A (Fin.last n)) (by omega) (by omega) hsum
  have hdel := orderedEdges_restrictLast A hs hl
  omega
def Covers (n lower : ℕ) (masks : List ℕ) : Prop :=
  ∀ A : AdjMatrix n, Symmetric A → Loopless A → TriangleFree A →
    2 * lower ≤ orderedEdges A →
    ∃ word ∈ masks, word < 2 ^ (n * (n - 1) / 2) ∧
      ∃ e : Fin n ≃ Fin n, relabel A e = matrix n word
def Eligible (n lower word neighbors : ℕ) : Prop :=
  let A := matrix (n + 1) (extend n word neighbors)
  (∀ i j : Fin n, neighbors.testBit i.val = true → neighbors.testBit j.val = true →
    adj word i.val j.val = false) ∧
  (∀ i : Fin n, degree A (Fin.last n) ≤ degree A i.castSucc) ∧
  2 * lower ≤ orderedEdges A
theorem covers_one : Covers 1 0 [0] := by
  intro A _ hl _ _
  refine ⟨0, by simp, by decide, Equiv.refl _, ?_⟩
  funext i j
  have h : i = j := Subsingleton.elim _ _
  subst j
  simpa [relabel, matrix, adj] using hl i
theorem covers_succ {n lower : ℕ} (hn : 1 ≤ n) {previous next : List ℕ}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous)
    (hbridge : ∀ word ∈ previous, ∀ neighbors < 2 ^ n, Eligible n lower word neighbors →
      ∃ newWord ∈ next, newWord < 2 ^ ((n + 1) * n / 2) ∧
        ∃ e, relabel (matrix (n + 1) (extend n word neighbors)) e = matrix (n + 1) newWord) :
    Covers (n + 1) lower next := by
  intro A hs hl ht hm
  obtain ⟨s, hmin⟩ := exists_relabel_min_last A
  let B := relabel A s
  have bs : Symmetric B := fun i j => hs (s i) (s j)
  have bl : Loopless B := fun i => hl (s i)
  have bt : TriangleFree B := fun i j k => ht (s i) (s j) (s k)
  have bm : 2 * lower ≤ orderedEdges B := by
    simpa [B, orderedEdges_relabel] using hm
  obtain ⟨word, hwmem, hw, e, hr⟩ := hprevious (restrictLast B)
    (fun i j => bs i.castSucc j.castSucc) (fun i => bl i.castSucc)
    (fun i j k => bt i.castSucc j.castSucc k.castSucc)
    (lower_restrictLast hn B bs bl bm hmin)
  let C := relabel B (liftEquiv e)
  let neighbors := encodeMask n (fun i =>
    if h : i < n then C (Fin.last n) (Fin.castSucc ⟨i, h⟩) else false)
  have nbit (i : Fin n) : neighbors.testBit i.val = C (Fin.last n) i.castSucc := by
    change (encodeMask n _).testBit i.val = _
    rw [testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]
  have prev (i j : Fin n) : C i.castSucc j.castSucc = adj word i.val j.val := by
    have h := congrFun (congrFun hr i) j
    simpa [C, relabel, restrictLast, matrix] using h
  have hC : C = matrix (n + 1) (extend n word neighbors) := by
    funext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simpa [C, relabel, matrix, adj] using bl (Fin.last n)
      | cast j => simpa [matrix, adj_extend_last j.isLt hw] using (nbit j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have h := bs ((liftEquiv e) i.castSucc) ((liftEquiv e) (Fin.last n))
        change C i.castSucc (Fin.last n) = C (Fin.last n) i.castSucc at h
        rw [h, ← nbit]
        simp [matrix, adj_symm _ i.val n, adj_extend_last i.isLt hw]
      | cast j => simpa [matrix, adj_extend_old i.isLt j.isLt] using prev i j
  have eligible : Eligible n lower word neighbors := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj
      rw [nbit] at hi hj
      rw [← prev]
      have ctf : TriangleFree C := fun a b c =>
        bt ((liftEquiv e) a) ((liftEquiv e) b) ((liftEquiv e) c)
      have cs : Symmetric C := fun a b => bs ((liftEquiv e) a) ((liftEquiv e) b)
      exact ctf i.castSucc (Fin.last n) j.castSucc ((cs _ _).trans hi) hj
    · intro i
      rw [← hC]
      change degree (relabel B (liftEquiv e)) (Fin.last n) ≤
        degree (relabel B (liftEquiv e)) i.castSucc
      simpa only [degree_relabel, liftEquiv_last, liftEquiv_castSucc, B] using
        hmin (e i).castSucc
    · rw [← hC]
      simpa [C, orderedEdges_relabel] using bm
  obtain ⟨newWord, hmem, hword, p, hrep⟩ :=
    hbridge word hwmem neighbors (encodeMask_lt _ _) eligible
  refine ⟨newWord, hmem, by simpa using hword, p.trans ((liftEquiv e).trans s), ?_⟩
  rw [← hrep, ← hC]
  funext i j
  simp only [B, C, relabel, Equiv.trans_apply]
def decodePerm (n : ℕ) (positive : 0 < n) (code : ℕ) (i : Fin n) : Fin n :=
  ⟨(code >>> (4 * i.val)) % 16 % n, Nat.mod_lt _ positive⟩
def validPerm (n : ℕ) (positive : 0 < n) (source target code : ℕ) : Prop :=
  let p := decodePerm n positive code
  (∀ i j, p i = p j → i = j) ∧
  ∀ i j, adj source (p i).val (p j).val = adj target i.val j.val

instance (n : ℕ) (positive : 0 < n) (source target code : ℕ) :
    Decidable (validPerm n positive source target code) := by
  unfold validPerm
  infer_instance

instance (n lower word neighbors : ℕ) : Decidable (Eligible n lower word neighbors) := by
  unfold Eligible
  infer_instance
def Witness := ℕ × ℕ × ℕ
private def isWitness (n source : ℕ) (positive : 0 < n)
    (next : Array ℕ) (target code : ℕ) : Prop :=
  ∃ h : target < next.size, next[target] < 2 ^ (n * (n - 1) / 2) ∧
    validPerm n positive source next[target] code

private instance (n source : ℕ) (positive : 0 < n)
    (next : Array ℕ) (target code : ℕ) :
    Decidable (isWitness n source positive next target code) := by
  unfold isWitness
  infer_instance
private def foundWitness (n source : ℕ) (next : Array ℕ) (w : Option Witness) : Prop :=
  match w with
  | none => False
  | some (_, target, code) => isWitness (n + 1) source (Nat.succ_pos n) next target code

private instance (n source : ℕ) (next : Array ℕ) (w : Option Witness) :
    Decidable (foundWitness n source next w) := by
  cases w with
  | none => exact instDecidableFalse
  | some entry =>
    rcases entry with ⟨_, target, code⟩
    unfold foundWitness
    infer_instance
def checksRow (n lower word : ℕ) (next : Array ℕ) (row : List Witness) : Prop :=
  ∀ p : Fin (2 ^ n), Eligible n lower word p.val →
    foundWitness n (extend n word p.val) next (row.find? (fun x => x.1 == p.val))

instance (n lower word : ℕ) (next : Array ℕ) (row : List Witness) :
    Decidable (checksRow n lower word next row) := by
  unfold checksRow
  infer_instance
theorem checked_row_sound {n lower word : ℕ} {next : Array ℕ} {row : List Witness}
    (valid : checksRow n lower word next row) :
    ∀ p < 2 ^ n, Eligible n lower word p →
      ∃ newWord ∈ next.toList, newWord < 2 ^ ((n + 1) * n / 2) ∧
        ∃ e, relabel (matrix (n + 1) (extend n word p)) e = matrix (n + 1) newWord := by
  intro p hp he
  have h := valid ⟨p, hp⟩ he
  change foundWitness n (extend n word p) next (row.find? (fun x => x.1 == p)) at h
  cases hfind : row.find? (fun x => x.1 == p) with
  | none => simp [hfind, foundWitness] at h
  | some entry =>
    rcases entry with ⟨_, target, code⟩
    rw [hfind] at h
    change isWitness (n + 1) (extend n word p) (Nat.succ_pos n) next target code at h
    obtain ⟨index, bound, valid⟩ := h
    obtain ⟨inj, adj_eq⟩ := valid
    let f := decodePerm (n + 1) (Nat.succ_pos n) code
    have inj' : Function.Injective f := fun _ _ => inj _ _
    let e := Equiv.ofBijective f ⟨inj', Finite.injective_iff_surjective.1 inj'⟩
    refine ⟨next[target], ?_, by simpa using bound, e, ?_⟩
    · exact Array.getElem_mem_toList index
    · funext i j
      exact adj_eq i j
theorem checked_layer_sound {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hrows : ∀ word ∈ previous.toList, ∃ row, checksRow n lower word next row) :
    Covers (n + 1) lower next.toList := by
  apply covers_succ hn hprevious
  intro word hword p hp he
  obtain ⟨row, hrow⟩ := hrows word hword
  exact checked_row_sound hrow p hp he
def checksLayer (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) : Prop :=
  ∀ i : Fin previous.size, checksRow n lower previous[i.val] next (rows[i.val]?.getD [])

instance (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) :
    Decidable (checksLayer n lower previous next rows) := by
  unfold checksLayer
  infer_instance
theorem checked_layer_indexed {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ} {rows : Array (List Witness)}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hchecked : checksLayer n lower previous next rows) :
    Covers (n + 1) lower next.toList := by
  apply checked_layer_sound hn hprevious
  intro word hword
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hword)
  exact ⟨rows[i]?.getD [], hchecked ⟨i, hi⟩⟩
private def profileDegree (n neighbors : ℕ) : ℕ :=
  ((List.range n).filter (fun i => neighbors.testBit i)).length
private theorem profileDegree_eq (n neighbors : ℕ) :
    profileDegree n neighbors = ∑ i : Fin n, if neighbors.testBit i.val then 1 else 0 := by
  induction n with
  | zero => simp [profileDegree]
  | succ n ih =>
    rw [profileDegree, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change profileDegree n neighbors + _ = _
    rw [ih]
    cases h : neighbors.testBit n <;> simp [h]
private def eligibleBool (n lower word neighbors : ℕ) : Bool :=
  let vertices := List.range n
  let deg := fun i => (vertices.filter (adj word i)).length
  let d := profileDegree n neighbors
  decide (2 * lower ≤ (vertices.map deg).sum + 2 * d) &&
    vertices.all (fun i => decide (d ≤ deg i + (if neighbors.testBit i then 1 else 0)))
private theorem length_filter_range_eq_sum (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ∑ i : Fin n, if f i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc, ih]
    cases h : f n <;> simp [h]
private theorem sum_range_eq_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]
    simp
private theorem eligibleBool_of_eligible {n lower word neighbors : ℕ}
    (hw : word < 2 ^ (n * (n - 1) / 2))
    (h : Eligible n lower word neighbors) : eligibleBool n lower word neighbors = true := by
  obtain ⟨_, hD, hE⟩ := h
  let A := matrix (n + 1) (extend n word neighbors)
  have asym : Symmetric A := fun i j => adj_symm _ i.val j.val
  have loopless : Loopless A := fun i => by simp [A, matrix, adj]
  have previous : restrictLast A = matrix n word := by
    funext i j
    exact adj_extend_old i.isLt j.isLt
  have lastAdj (i : Fin n) : A (Fin.last n) i.castSucc = neighbors.testBit i.val :=
    adj_extend_last i.isLt hw
  have lastDeg : degree A (Fin.last n) = profileDegree n neighbors := by
    rw [degree, Fin.sum_univ_castSucc, profileDegree_eq, loopless]
    simp only [lastAdj, Bool.false_eq_true, if_false, add_zero]
  have oldDeg (i : Fin n) : degree A i.castSucc =
      degree (matrix n word) i + (if neighbors.testBit i.val then 1 else 0) := by
    have oldAdj (j : Fin n) : A i.castSucc j.castSucc = matrix n word i j :=
      congrFun (congrFun previous i) j
    rw [degree, Fin.sum_univ_castSucc, asym i.castSucc (Fin.last n)]
    simp only [oldAdj, lastAdj, degree]
  simp only [eligibleBool, Bool.and_eq_true, decide_eq_true_eq]
  have vertexDegree (i : Fin n) : ((List.range n).filter (adj word i.val)).length =
      degree (matrix n word) i := length_filter_range_eq_sum n _
  have sumDegrees : ((List.range n).map (fun i =>
      ((List.range n).filter (adj word i)).length)).sum = orderedEdges (matrix n word) := by
    rw [sum_range_eq_fin]
    simp only [orderedEdges, vertexDegree]
  constructor
  · rw [sumDegrees]
    change 2 * lower ≤ orderedEdges A at hE
    rwa [orderedEdges_restrictLast A asym loopless, previous, lastDeg] at hE
  · apply List.all_eq_true.2
    intro i hi
    let f : Fin n := ⟨i, List.mem_range.1 hi⟩
    have hdeg := hD f
    change degree A (Fin.last n) ≤ degree A f.castSucc at hdeg
    rw [lastDeg, oldDeg] at hdeg
    simpa [f, vertexDegree f] using decide_eq_true hdeg
private def validPermBool (n source target code : ℕ) : Bool :=
  let p := fun i => (code >>> (4 * i)) % 16 % n
  (List.range n).all fun j => (List.range j).all fun i =>
    !(p i == p j) && (adj source (p i) (p j) == adj target i j)
private theorem validPerm_of_bool {n : ℕ} {positive : 0 < n} {source target code : ℕ}
    (h : validPermBool n source target code = true) :
    validPerm n positive source target code := by
  simp only [validPermBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  let p := decodePerm n positive code
  have pair (i j : Fin n) (hle : i < j) :
      p i ≠ p j ∧ adj source (p i).val (p j).val = adj target i.val j.val := by
    have hh := h j.val j.isLt i.val hle
    exact ⟨fun hp => hh.1 (congrArg Fin.val hp), hh.2⟩
  constructor
  · intro i j heq
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((pair i j hlt).1 heq).elim
    · exact he
    · exact ((pair j i hgt).1 heq.symm).elim
  · intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (pair i j hlt).2
    · simp [adj]
    · rw [adj_symm source, adj_symm target]
      exact (pair j i hgt).2
private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | i + 1 => f (i + 1)

@[simp] private theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) :
    forceNat x f = f x := by cases x <;> rfl
private def foundBoolAt (n source : ℕ) (lookup : ℕ → Option ℕ) (w : Option Witness) : Bool :=
  match w with
  | none => false
  | some (_, target, code) =>
    match lookup target with
    | none => false
    | some word => forceNat word fun target => forceNat source fun src =>
      forceNat code fun code => decide (target < 2 ^ ((n + 1) * n / 2)) &&
        validPermBool (n + 1) src target code
private def foundBool (n source : ℕ) (next : Array ℕ) (w : Option Witness) : Bool :=
  foundBoolAt n source (fun i => next[i]?) w
private theorem foundWitness_of_bool {n source : ℕ} {next : Array ℕ} {w : Option Witness}
    (h : foundBool n source next w = true) : foundWitness n source next w := by
  cases w with
  | none => simp [foundBool, foundBoolAt] at h
  | some ent =>
    rcases ent with ⟨_, target, code⟩
    cases hget : next[target]? with
    | none => simp [foundBool, foundBoolAt, hget] at h
    | some word =>
      obtain ⟨ht, eq⟩ := Array.getElem?_eq_some_iff.1 hget
      simp only [foundBool, foundBoolAt, forceNat_eq, hget, Bool.and_eq_true, decide_eq_true_eq] at h
      unfold foundWitness isWitness
      refine ⟨ht, ?_, ?_⟩
      · simpa [eq] using h.1
      · simpa [eq] using validPerm_of_bool h.2
def independentProfiles (word : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let smaller := independentProfiles word n
    smaller ++ (smaller.filter (fun p =>
      (List.range n).all (fun i => !p.testBit i || !adj word i n))).map (fun p => p + 2 ^ n)
theorem mem_independentProfiles {word n p : ℕ} (hp : p < 2 ^ n)
    (h : ∀ i j : Fin n, p.testBit i.val = true → p.testBit j.val = true →
      adj word i.val j.val = false) :
    p ∈ independentProfiles word n := by
  induction n generalizing p with
  | zero =>
    have hz : p = 0 := by simpa using hp
    simp [hz, independentProfiles]
  | succ n ih =>
    let r := p % 2 ^ n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos _
    have hr : r < 2 ^ n := Nat.mod_lt _ hpos
    have rbit (i : Fin n) : r.testBit i.val = p.testBit i.val := by
      simp [r, Nat.testBit_mod_two_pow, i.isLt]
    have hsmall : r ∈ independentProfiles word n := by
      apply ih hr
      intro i j hi hj
      rw [rbit] at hi hj
      exact h i.castSucc j.castSucc hi hj
    let q := p / 2 ^ n
    have hq : q < 2 := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hp
    have hp' : p = 2 ^ n * q + r := by
      simpa [q, r, Nat.add_comm] using (Nat.mod_add_div p (2 ^ n)).symm
    have hq' : q = 0 ∨ q = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ hq)
    rw [independentProfiles, List.mem_append]
    rcases hq' with hzero | hone
    · left
      simpa [hp', hzero] using hsmall
    · right
      apply List.mem_map.2
      refine ⟨r, List.mem_filter.2 ⟨hsmall, ?_⟩, by simp [hp', hone, Nat.add_comm]⟩
      have lastBit : p.testBit n = true := by
        rw [hp', Nat.testBit_two_pow_mul_add q hr]
        simp [hone]
      rw [List.all_eq_true]
      intro i hi
      have hi' : i < n := List.mem_range.1 hi
      cases hiBit : r.testBit i
      · simp
      · have hiP : p.testBit i = true := (rbit ⟨i, hi'⟩).symm.trans hiBit
        have hnon := h (Fin.castSucc ⟨i, hi'⟩) (Fin.last n) hiP lastBit
        simpa using hnon
private def checksRowBool (n lower word : ℕ) (next : Array ℕ) (row : List Witness) : Bool :=
  forceNat word fun word =>
  decide (word < 2 ^ (n * (n - 1) / 2)) &&
    (independentProfiles word n).all (fun p =>
      !eligibleBool n lower word p ||
        foundBool n (extend n word p) next (row.find? (fun x => x.1 == p)))
def checksLayerBool (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) : Bool :=
  (List.finRange previous.size).all fun i =>
    checksRowBool n lower previous[i.val] next (rows[i.val]?.getD [])
private theorem checksRow_of_bool {n lower word : ℕ} {next : Array ℕ} {row : List Witness}
    (hr : checksRowBool n lower word next row = true) :
    checksRow n lower word next row := by
  intro p he
  simp only [checksRowBool, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hp := List.all_eq_true.1 hr.2 p.val (mem_independentProfiles p.isLt he.1)
  rw [eligibleBool_of_eligible hr.1 he, Bool.not_true, Bool.false_or] at hp
  exact foundWitness_of_bool hp
def checksLayerWindow (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    checksRowBool n lower (previous[i]?.getD 0) next (rows[i]?.getD [])
theorem checked_layer_of_window {n lower start length : ℕ}
    {previous next : Array ℕ} {rows : Array (List Witness)}
    (h : checksLayerWindow n lower previous next rows start length = true)
    (i : Fin previous.size) (hi : start ≤ i.val ∧ i.val < start + length) :
    checksRow n lower previous[i.val] next (rows[i.val]?.getD []) := by
  have hm : i.val ∈ List.range' start length := by
    rwa [List.mem_range'_1]
  have hr := List.all_eq_true.1 h i.val hm
  rw [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hr
  exact checksRow_of_bool hr

/-- Each entry uses 16 bits for the neighborhood, 16 for the target index, and
64 for the relabeling. Packing keeps the large tables cheap to elaborate. -/
def unpackWitnesses (packed : ℕ × ℕ) : List Witness :=
  (List.range packed.1).map fun i =>
    let entry := (packed.2 >>> (96 * i)) % 2 ^ 96
    (entry % 2 ^ 16, (entry >>> 16) % 2 ^ 16, entry >>> 32)
def checksPackedWindow (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (ℕ × ℕ)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    checksRowBool n lower (previous[i]?.getD 0) next (unpackWitnesses (rows[i]?.getD (0, 0)))

/-- Dense arrays of fixed-width graph words, with 64 words per chunk. -/
structure GraphWordTable where
  count : ℕ
  width : ℕ
  chunks : Array ℕ
  decoded : Option (ℕ → ℕ)
def GraphWordTable.word (table : GraphWordTable) (i : ℕ) : ℕ :=
  match table.decoded with
  | some decode => decode i
  | none => ((table.chunks[i / 64]?.getD 0) >>> (table.width * (i % 64))) % 2 ^ table.width
def GraphWordTable.maskArray (table : GraphWordTable) : Array ℕ :=
  ((List.range table.count).map table.word).toArray
def GraphWordTable.lookup (table : GraphWordTable) (i : ℕ) : Option ℕ :=
  if i < table.count then some (table.word i) else none

@[simp] theorem GraphWordTable.size_maskArray (table : GraphWordTable) :
    table.maskArray.size = table.count := by simp [maskArray]

@[simp] theorem GraphWordTable.word_eq_getElem (table : GraphWordTable)
    (i : ℕ) (hi : i < table.maskArray.size) : table.maskArray[i] = table.word i := by
  simp [maskArray]
private theorem GraphWordTable.lookup_eq (table : GraphWordTable) (i : ℕ) :
    table.lookup i = table.maskArray[i]? := by
  by_cases hi : i < table.count
  · simp [lookup, maskArray, hi]
  · simp [lookup, maskArray, hi]
private def wordAt (rows : Array (Array ℕ)) (i : ℕ) : ℕ :=
  ((rows[i / 16]?.getD #[])[i % 16]?).getD 0
private def readWitnessCode (word : ℕ) : ℕ × ℕ :=
  let low := word % 65536
  let width := Nat.log2 (low ^^^ (low - 1))
  let tail := word >>> (width + 1)
  (2 ^ width + tail % 2 ^ width - 1, tail >>> width)
private def readWitnesses (width : ℕ) (permutations : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → List Witness
  | 0, _, _, _ => []
  | n + 1, word, lastProfile, lastTarget =>
    let (gap, afterGap) := readWitnessCode word
    let afterFlag := afterGap >>> 1
    let (target, afterTarget) :=
      if afterGap.testBit 0 then (afterFlag % 2 ^ width, afterFlag >>> width)
      else
        let (delta, rest) := readWitnessCode afterFlag
        (if delta % 2 = 0 then lastTarget + delta / 2 else lastTarget - (delta / 2 + 1), rest)
    let (rank, rest) := readWitnessCode afterTarget
    let profile := lastProfile + gap
    (profile, target, permutations rank) ::
      readWitnesses width permutations n rest profile target
private def decodeWitnesses (width : ℕ) (permutations : ℕ → ℕ) (word : ℕ) : List Witness :=
  let (count, rest) := readWitnessCode word
  readWitnesses width permutations count rest 0 0
private def witnessCheck (n lower word : ℕ) (target : GraphWordTable) (ws : List Witness) : Bool :=
  forceNat word fun word =>
  decide (word < 2 ^ (n * (n - 1) / 2)) &&
    (independentProfiles word n).all (fun p =>
      !eligibleBool n lower word p ||
        foundBoolAt n (extend n word p) target.lookup (ws.find? (fun x => x.1 == p)))
private theorem witnessCheck_sound {n lower word : ℕ} {target : GraphWordTable}
    {ws : List Witness} (checked : witnessCheck n lower word target ws = true) :
    checksRow n lower word target.maskArray ws := by
  apply checksRow_of_bool
  have lookup : target.lookup = (fun j => target.maskArray[j]?) := funext target.lookup_eq
  simpa only [witnessCheck, forceNat_eq, checksRowBool, lookup, foundBool] using checked
private def checksTree (p : ℕ → Prop) (start : ℕ) : ℕ → Prop
  | 0 => p start
  | depth + 1 => checksTree p start depth ∧ checksTree p (start + 2 ^ depth) depth
private instance (p : ℕ → Prop) (i : ℕ) [Decidable (p i)] :
    Decidable (checksTree p i 0) :=
  inferInstanceAs (Decidable (p i))
private theorem checksTree_at {p : ℕ → Prop} {depth start i : ℕ}
    (checked : checksTree p start depth) (lo : start ≤ i) (hi : i < start + 2 ^ depth) : p i := by
  induction depth generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    have equal : i = start := by omega
    change p start at checked
    simpa only [equal] using checked
  | succ depth ih =>
    change checksTree p start depth ∧ checksTree p (start + 2 ^ depth) depth at checked
    rw [pow_succ] at hi
    by_cases left : i < start + 2 ^ depth
    · exact ih checked.1 lo left
    · exact ih checked.2 (by omega) (by omega)

end Erdos23Enumeration

end

/- ProfileCertificate -/
section

namespace Erdos23Profile

open Finset
open scoped BigOperators

inductive Row (t : ℕ) where
  | edgeLower
  | edgeUpper
  | degree (i : Fin t)
  | cut (colors : ℕ)
  deriving DecidableEq
def ones (t mask : ℕ) : ℕ :=
  ((List.range t).filter (fun i => mask.testBit i)).length
theorem ones_eq_sum (t mask : ℕ) :
    ones t mask = ∑ i : Fin t, if mask.testBit i.val then 1 else 0 := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [ones, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change ones t mask + _ = _
    rw [ih]
    cases h : mask.testBit t <;> simp [h]
def addedLoss (t colors mask : ℕ) : ℕ :=
  min (1 + ones t (mask &&& ((2 ^ t - 1) ^^^ colors))) (ones t (mask &&& colors))
theorem addedLoss_eq_sum (t colors mask : ℕ) :
    addedLoss t colors mask =
      min (1 + ∑ i : Fin t, if mask.testBit i.val && !(colors.testBit i.val) then 1 else 0)
        (∑ i : Fin t, if mask.testBit i.val && colors.testBit i.val then 1 else 0) := by
  simp only [addedLoss, ones_eq_sum, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Fin.isLt, decide_true, Bool.true_xor]
def coefficient {t : ℕ} (row : Row t) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(ones t mask : ℤ)
  | .edgeUpper => ones t mask
  | .degree i => Int.ofNat (if mask.testBit i.val then 1 else 0)
  | .cut colors => -(addedLoss t colors mask : ℤ)
def bound {t : ℕ} (lo hi d beta edges : ℕ) (degree : Fin t → ℕ)
    (loss : ℕ → ℕ) (row : Row t) : ℤ :=
  match row with
  | .edgeLower => (edges : ℤ) + d - lo
  | .edgeUpper => (hi : ℤ) - edges - d
  | .degree i => (d : ℤ) - degree i
  | .cut colors => (loss colors : ℤ) - beta
def combined {t : ℕ} (certificate : List (Row t × ℕ))
    (f : Row t → ℤ) : ℤ :=
  (certificate.map (fun (row, weight) => (weight : ℤ) * f row)).sum
private theorem sum_coefficient_le {α : Type*} {t lo hi d beta edges m : ℕ}
    {S : Finset α} {profile : α → ℕ} {degree : Fin t → ℕ} {loss : ℕ → ℕ}
    (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = edges + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t, degree i + ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ loss colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (row : Row t) :
    (∑ x ∈ S, coefficient row (profile x)) ≤ bound lo hi d beta edges degree loss row := by
  cases row with
  | edgeLower =>
    simp only [coefficient, bound, sum_neg_distrib, ← Nat.cast_sum]
    omega
  | edgeUpper =>
    simp only [coefficient, bound, ← Nat.cast_sum]
    omega
  | degree i =>
    have h := hd i
    change (∑ x ∈ S, ((if (profile x).testBit i.val then 1 else 0 : ℕ) : ℤ)) ≤
      (d : ℤ) - (degree i : ℤ)
    rw [← Nat.cast_sum (R := ℤ) S (fun x => if (profile x).testBit i.val then 1 else 0)]
    omega
  | cut colors =>
    have h := hc colors
    simp only [coefficient, bound, sum_neg_distrib, ← Nat.cast_sum]
    omega
private theorem sum_combined_le {α : Type*} {t : ℕ} (S : Finset α)
    (profile : α → ℕ) (b : Row t → ℤ) (rows : List (Row t × ℕ))
    (h : ∀ row, (∑ x ∈ S, coefficient row (profile x)) ≤ b row) :
    (∑ x ∈ S, combined rows (fun row => coefficient row (profile x))) ≤ combined rows b := by
  induction rows with
  | nil => simp [combined]
  | cons entry rest ih =>
    obtain ⟨row, weight⟩ := entry
    simp only [combined, List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h row) (Int.natCast_nonneg weight)) ih

/-- A nonnegative linear combination may certify that every such family of profiles is impossible. -/
theorem profiles_impossible {α : Type*} {t lo hi d beta edges m : ℕ}
    {S : Finset α} {profile : α → ℕ} {degree : Fin t → ℕ} {loss : ℕ → ℕ}
    (rows : List (Row t × ℕ)) (lower : ℤ)
    (hcard : S.card = d) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = edges + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t, degree i + ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ loss colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (hlower : ∀ x ∈ S, lower ≤ combined rows (fun row => coefficient row (profile x)))
    (hstrict : combined rows (bound lo hi d beta edges degree loss) < (d : ℤ) * lower) : False := by
  have hu := sum_combined_le S profile _ rows (sum_coefficient_le hlo hhi he hd hc)
  have hl := sum_le_sum (f := fun _ : α => lower) (s := S) hlower
  simp only [sum_const, nsmul_eq_mul, hcard] at hl
  omega
def independentMask (t word mask : ℕ) : Prop :=
  ∀ i j : Fin t, mask.testBit i.val = true → mask.testBit j.val = true →
    Erdos23Enumeration.adj word i.val j.val = false
def maskLoss (t word colors : ℕ) : ℕ :=
  Erdos23Enumeration.orderedEdges (fun i j : Fin t =>
    Erdos23Enumeration.adj word i.val j.val && (colors.testBit i.val == colors.testBit j.val)) / 2
def maskEdges (t word : ℕ) : ℕ :=
  Erdos23Enumeration.orderedEdges (Erdos23Enumeration.matrix t word) / 2
def verifies {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ)) (lower : ℤ) : Prop :=
  (∀ mask : Fin (2 ^ t), independentMask t word mask.val →
    lower ≤ combined rows (fun row => coefficient row mask.val)) ∧
  combined rows
      (bound lo hi d beta (maskEdges t word)
        (Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word)) (maskLoss t word)) <
    (d : ℤ) * lower
theorem checked_profiles_impossible {α : Type*} {t lo hi d beta word m : ℕ}
    {S : Finset α} {profile : α → ℕ} (rows : List (Row t × ℕ)) (lower : ℤ)
    (hcert : verifies lo hi d beta word rows lower)
    (hcard : S.card = d) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = maskEdges t word + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t,
      Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) i +
        ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ maskLoss t word colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (hind : ∀ x ∈ S, profile x < 2 ^ t ∧ independentMask t word (profile x)) : False := by
  apply profiles_impossible rows lower hcard hlo hhi he hd hc _ hcert.2
  intro x hx
  obtain ⟨hb, hI⟩ := hind x hx
  exact hcert.1 ⟨profile x, hb⟩ hI

instance (t word mask : ℕ) : Decidable (independentMask t word mask) :=
  inferInstanceAs (Decidable (∀ i j : Fin t,
    mask.testBit i.val = true → mask.testBit j.val = true →
    Erdos23Enumeration.adj word i.val j.val = false))

instance {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ)) (lower : ℤ) :
    Decidable (verifies lo hi d beta word rows lower) := by
  unfold verifies
  infer_instance
private def sumBoolRow (t : ℕ) (f : ℕ → Bool) : ℕ := ((List.range t).filter f).length
private theorem sumBoolRow_eq (t : ℕ) (f : ℕ → Bool) :
    sumBoolRow t f = ∑ i : Fin t, if f i.val then 1 else 0 := by
  induction t with
  | zero => simp [sumBoolRow]
  | succ t ih =>
    rw [sumBoolRow, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change sumBoolRow t f + _ = _
    rw [ih]
    cases h : f t <;> simp [h]
private def sumBoolEdges (t : ℕ) (f : ℕ → ℕ → Bool) : ℕ :=
  ((List.range t).map (fun i => sumBoolRow t (f i))).sum / 2
private theorem sumBoolEdges_eq (t : ℕ) (f : ℕ → ℕ → Bool) :
    sumBoolEdges t f = Erdos23Enumeration.orderedEdges (fun i j : Fin t => f i.val j.val) / 2 := by
  have sumRange (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp
  simp [sumBoolEdges, sumRange, sumBoolRow_eq, Erdos23Enumeration.orderedEdges,
    Erdos23Enumeration.degree]
def verifiesWith {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ))
    (lower : ℤ) (profiles : List ℕ) (coeff : Row t → ℕ → ℤ) : Bool :=
  let edge := Erdos23Enumeration.adj word
  decide (combined rows
      (bound lo hi d beta (sumBoolEdges t edge) (fun i => sumBoolRow t (edge i.val))
        (fun colors => sumBoolEdges t (fun i j => edge i j && (colors.testBit i == colors.testBit j)))) <
    (d : ℤ) * lower) &&
  profiles.all (fun mask => decide (lower ≤ combined rows (fun row => coeff row mask)))
theorem verifies_of_verifiesWith {t lo hi d beta word : ℕ} {rows : List (Row t × ℕ)} {lower : ℤ}
    {profiles : List ℕ} {coeff : Row t → ℕ → ℤ}
    (hProfiles : profiles = Erdos23Enumeration.independentProfiles word t)
    (hCoeff : ∀ row mask, coeff row mask = coefficient row mask)
    (h : verifiesWith lo hi d beta word rows lower profiles coeff = true) :
    verifies lo hi d beta word rows lower := by
  simp only [verifiesWith, hProfiles, hCoeff, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · intro mask hI
    have hm := List.all_eq_true.1 h.2 mask.val
      (Erdos23Enumeration.mem_independentProfiles mask.isLt hI)
    exact of_decide_eq_true hm
  · have hEdges : sumBoolEdges t (Erdos23Enumeration.adj word) = maskEdges t word :=
      sumBoolEdges_eq _ _
    have hDegree : (fun i : Fin t => sumBoolRow t (Erdos23Enumeration.adj word i.val)) =
        Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) :=
      funext fun i => sumBoolRow_eq _ _
    have hLoss : (fun colors => sumBoolEdges t (fun i j =>
        Erdos23Enumeration.adj word i j && (colors.testBit i == colors.testBit j))) =
        maskLoss t word := funext fun _ => sumBoolEdges_eq _ _
    rw [hEdges, hDegree, hLoss] at h
    exact h.1
def verifiesBool {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ))
    (lower : ℤ) : Bool :=
  verifiesWith lo hi d beta word rows lower (Erdos23Enumeration.independentProfiles word t) coefficient
theorem verifies_of_bool {t lo hi d beta word : ℕ} {rows : List (Row t × ℕ)} {lower : ℤ}
    (h : verifiesBool lo hi d beta word rows lower = true) : verifies lo hi d beta word rows lower :=
  verifies_of_verifiesWith rfl (fun _ _ => rfl) h

/-- Decode one short integral cut certificate for a residual graph. -/
def unpackCutCertificate (t word : ℕ) : ℤ × List (Row t × ℕ) :=
  let lower := -Int.ofNat ((word >>> 3) % 32)
  let rows := (List.range (word % 8)).map fun i =>
    let entry := (word >>> (8 + 24 * i)) % 2 ^ 24
    let code := entry % 2 ^ 16
    let row := if code = 0 then Row.edgeLower else if code = 1 then Row.edgeUpper else
      if hi : code - 2 < t then Row.degree ⟨code - 2, hi⟩ else Row.cut (code - 2 - t)
    (row, entry >>> 16)
  (lower, rows)

end Erdos23Profile

end

/- Erdos23Residual25D13 -/
section

namespace Erdos23Residual25D13
open Erdos23Enumeration Erdos23Profile
private def masks1_4 : Array ℕ := #[
 0x0
]
private theorem covered1_4 : Covers 1 0 masks1_4.toList := covers_one
private def masks2_4 : Array ℕ := #[
 0x1
]
private def bridge2_4 : Array (List Witness) := #[
  [(1, 0, 0x10)]
]
private theorem checked2_use_4 {begin count : ℕ}
    (h : checksLayerWindow 1 1 masks1_4 masks2_4 bridge2_4 begin count = true)
    (i : Fin masks1_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 1 1 masks1_4[i.val] masks2_4 (bridge2_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked2_0_4 : checksLayerWindow 1 1 masks1_4 masks2_4 bridge2_4 0 1 = true := by
  decide +kernel
private theorem checked2_4 : checksLayer 1 1 masks1_4 masks2_4 bridge2_4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked2_use_4 checked2_0_4 i ⟨by omega, by omega⟩
private theorem covered2_4 : Covers 2 1 masks2_4.toList :=
  checked_layer_indexed (n := 1) (lower := 1) (by decide) covered1_4 checked2_4
private def masks3_4 : Array ℕ := #[
 0x3
]
private def bridge3_4 : Array (List Witness) := #[
  [(1, 0, 0x210), (2, 0, 0x201)]
]
private theorem checked3_use_4 {begin count : ℕ}
    (h : checksLayerWindow 2 2 masks2_4 masks3_4 bridge3_4 begin count = true)
    (i : Fin masks2_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 2 2 masks2_4[i.val] masks3_4 (bridge3_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked3_0_4 : checksLayerWindow 2 2 masks2_4 masks3_4 bridge3_4 0 1 = true := by
  decide +kernel
private theorem checked3_4 : checksLayer 2 2 masks2_4 masks3_4 bridge3_4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked3_use_4 checked3_0_4 i ⟨by omega, by omega⟩
private theorem covered3_4 : Covers 3 2 masks3_4.toList :=
  checked_layer_indexed (n := 2) (lower := 2) (by decide) covered2_4 checked3_4
private def masks4_4 : Array ℕ := #[
 0x33
]
private def bridge4_4 : Array (List Witness) := #[
  [(6, 0, 0x3210)]
]
private theorem checked4_use_4 {begin count : ℕ}
    (h : checksLayerWindow 3 4 masks3_4 masks4_4 bridge4_4 begin count = true)
    (i : Fin masks3_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 3 4 masks3_4[i.val] masks4_4 (bridge4_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked4_0_4 : checksLayerWindow 3 4 masks3_4 masks4_4 bridge4_4 0 1 = true := by
  decide +kernel
private theorem checked4_4 : checksLayer 3 4 masks3_4 masks4_4 bridge4_4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked4_use_4 checked4_0_4 i ⟨by omega, by omega⟩
private theorem covered4_4 : Covers 4 4 masks4_4.toList :=
  checked_layer_indexed (n := 3) (lower := 4) (by decide) covered3_4 checked4_4
private def masks5_4 : Array ℕ := #[
 0x1b3
]
private def bridge5_4 : Array (List Witness) := #[
  [(6, 0, 0x43210), (9, 0, 0x42301)]
]
private theorem checked5_use_4 {begin count : ℕ}
    (h : checksLayerWindow 4 6 masks4_4 masks5_4 bridge5_4 begin count = true)
    (i : Fin masks4_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 4 6 masks4_4[i.val] masks5_4 (bridge5_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked5_0_4 : checksLayerWindow 4 6 masks4_4 masks5_4 bridge5_4 0 1 = true := by
  decide +kernel
private theorem checked5_4 : checksLayer 4 6 masks4_4 masks5_4 bridge5_4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked5_use_4 checked5_0_4 i ⟨by omega, by omega⟩
private theorem covered5_4 : Covers 5 6 masks5_4.toList :=
  checked_layer_indexed (n := 4) (lower := 6) (by decide) covered4_4 checked5_4
private def masks6_4 : Array ℕ := #[
 0x19b3,0x25b3,0x65b3
]
private def bridge6_4 : Array (List Witness) := #[
  [(6, 0, 0x543210), (9, 1, 0x543210), (17, 1, 0x534210), (24, 1, 0x504213), (25, 2, 0x543210)]
]
private theorem checked6_use_4 {begin count : ℕ}
    (h : checksLayerWindow 5 8 masks5_4 masks6_4 bridge6_4 begin count = true)
    (i : Fin masks5_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 5 8 masks5_4[i.val] masks6_4 (bridge6_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_0_4 : checksLayerWindow 5 8 masks5_4 masks6_4 bridge6_4 0 1 = true := by
  decide +kernel
private theorem checked6_4 : checksLayer 5 8 masks5_4 masks6_4 bridge6_4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked6_use_4 checked6_0_4 i ⟨by omega, by omega⟩
private theorem covered6_4 : Covers 6 8 masks6_4.toList :=
  checked_layer_indexed (n := 5) (lower := 8) (by decide) covered5_4 checked6_4
private def masks7_4 : Array ℕ := #[
 0x365b3,0xce5b3
]
private def bridge7_4 : Array (List Witness) := #[
  [],
  [],
  [(6, 0, 0x6543210), (9, 0, 0x6452301), (17, 0, 0x6352401), (24, 0, 0x6052431), (25, 1, 0x6543210), (34, 0, 0x6243510), (36, 0, 0x6143520), (38, 1, 0x6452301)]
]
private theorem checked7_use_4 {begin count : ℕ}
    (h : checksLayerWindow 6 11 masks6_4 masks7_4 bridge7_4 begin count = true)
    (i : Fin masks6_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 6 11 masks6_4[i.val] masks7_4 (bridge7_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_0_4 : checksLayerWindow 6 11 masks6_4 masks7_4 bridge7_4 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_1 : checksLayerWindow 6 11 masks6_4 masks7_4 bridge7_4 2 1 = true := by
  decide +kernel
private theorem checked7_4 : checksLayer 6 11 masks6_4 masks7_4 bridge7_4 := by
  intro i
  have hi : i.val < 3 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked7_use_4 checked7_0_4 i ⟨by omega, h0⟩
  exact checked7_use_4 checked7_1 i ⟨by omega, by omega⟩
private theorem covered7_4 : Covers 7 11 masks7_4.toList :=
  checked_layer_indexed (n := 6) (lower := 11) (by decide) covered6_4 checked7_4
private def masks8_4 : Array ℕ := #[
 0x92365b3,0xcce5b3,0x12ce5b3,0x32ce5b3,0x4cce5b3,0xccce5b3
]
private def bridge8_4 : Array (List Witness) := #[
  [(73, 0, 0x76543210), (81, 0, 0x76534210), (88, 0, 0x76504213)],
  [(6, 1, 0x76543210), (9, 2, 0x76543210), (17, 2, 0x76534210), (24, 2, 0x76504213), (25, 3, 0x76543210), (34, 1, 0x76243510), (36, 1, 0x76143520), (38, 4, 0x76543210), (66, 1, 0x75243610), (68, 1, 0x75143620), (70, 4, 0x75643210), (96, 1, 0x72143650), (98, 4, 0x72643510), (100, 4, 0x71643520), (102, 5, 0x76543210)]
]
private theorem checked8_use_4 {begin count : ℕ}
    (h : checksLayerWindow 7 14 masks7_4 masks8_4 bridge8_4 begin count = true)
    (i : Fin masks7_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 7 14 masks7_4[i.val] masks8_4 (bridge8_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked8_0_4 : checksLayerWindow 7 14 masks7_4 masks8_4 bridge8_4 0 2 = true := by
  decide +kernel
private theorem checked8_4 : checksLayer 7 14 masks7_4 masks8_4 bridge8_4 := by
  intro i
  have hi : i.val < 2 := i.isLt
  exact checked8_use_4 checked8_0_4 i ⟨by omega, by omega⟩
private theorem covered8_4 : Covers 8 14 masks8_4.toList :=
  checked_layer_indexed (n := 7) (lower := 14) (by decide) covered7_4 checked8_4
private def masks9_4 : Array ℕ := #[
 0x1932ce5b3,0x2632ce5b3,0x464cce5b3,0x6ccce5b3,0x19ccce5b3,0x66ccce5b3
]
private def bridge9_4 : Array (List Witness) := #[
  [],
  [],
  [],
  [(25, 0, 0x876543210), (38, 1, 0x876543210), (70, 1, 0x875643210), (98, 1, 0x872643510), (100, 1, 0x871643520), (134, 1, 0x865743210), (162, 1, 0x862743510), (164, 1, 0x861743520), (194, 1, 0x852743610), (196, 1, 0x851743620), (224, 1, 0x821743650)],
  [(25, 1, 0x786543210), (38, 1, 0x687452301), (70, 2, 0x876543210), (98, 2, 0x876243510), (100, 2, 0x876143520), (137, 2, 0x867452301), (145, 2, 0x867352401), (152, 2, 0x867052431)],
  [(6, 3, 0x876543210), (9, 3, 0x867452301), (17, 3, 0x867352401), (24, 3, 0x867052431), (25, 4, 0x876543210), (34, 3, 0x876243510), (36, 3, 0x876143520), (38, 4, 0x867452301), (66, 3, 0x875243610), (68, 3, 0x875143620), (70, 4, 0x857462301), (96, 3, 0x872143650), (98, 4, 0x827465301), (100, 4, 0x817465302), (102, 5, 0x876543210), (129, 3, 0x864352701), (136, 3, 0x864052731), (137, 4, 0x846573210), (144, 3, 0x863052741), (145, 4, 0x836574210), (152, 4, 0x806574213), (153, 5, 0x867452301)]
]
private theorem checked9_use_4 {begin count : ℕ}
    (h : checksLayerWindow 8 18 masks8_4 masks9_4 bridge9_4 begin count = true)
    (i : Fin masks8_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 8 18 masks8_4[i.val] masks9_4 (bridge9_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_0_4 : checksLayerWindow 8 18 masks8_4 masks9_4 bridge9_4 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_1_4 : checksLayerWindow 8 18 masks8_4 masks9_4 bridge9_4 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_2_4 : checksLayerWindow 8 18 masks8_4 masks9_4 bridge9_4 4 2 = true := by
  decide +kernel
private theorem checked9_4 : checksLayer 8 18 masks8_4 masks9_4 bridge9_4 := by
  intro i
  have hi : i.val < 6 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked9_use_4 checked9_0_4 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked9_use_4 checked9_1_4 i ⟨by omega, h1⟩
  exact checked9_use_4 checked9_2_4 i ⟨by omega, by omega⟩
private theorem covered9_4 : Covers 9 18 masks9_4.toList :=
  checked_layer_indexed (n := 8) (lower := 18) (by decide) covered8_4 checked9_4
private def masks10 : Array ℕ := #[
 0x189464cce5b3,0x1919ccce5b3,0x2619ccce5b3,0x8919ccce5b3,0x10619ccce5b3,0x12619ccce5b3,0x666ccce5b3,0x966ccce5b3,0x1966ccce5b3,0x2666ccce5b3,
 0x6666ccce5b3,0x9966ccce5b3,0x19966ccce5b3
]
private def bridge10_4 : Array (List Witness) := #[
  [],
  [],
  [(393, 0, 0x9876543210), (401, 0, 0x9876534210), (408, 0, 0x9876504213)],
  [],
  [(25, 1, 0x9876543210), (38, 2, 0x9876543210), (70, 2, 0x9875643210), (98, 2, 0x9872643510), (100, 2, 0x9871643520), (137, 3, 0x9876543210), (145, 3, 0x9876534210), (152, 3, 0x9876504213), (262, 4, 0x9876543210), (290, 4, 0x9876243510), (292, 4, 0x9876143520), (294, 5, 0x9876543210), (322, 4, 0x9875243610), (324, 4, 0x9875143620), (326, 5, 0x9875643210), (352, 4, 0x9872143650), (354, 5, 0x9872643510), (356, 5, 0x9871643520)],
  [(6, 6, 0x9876543210), (9, 7, 0x9876543210), (17, 7, 0x9876534210), (24, 7, 0x9876504213), (25, 8, 0x9876543210), (34, 6, 0x9876243510), (36, 6, 0x9876143520), (38, 9, 0x9876543210), (66, 6, 0x9875243610), (68, 6, 0x9875143620), (70, 9, 0x9875643210), (96, 6, 0x9872143650), (98, 9, 0x9872643510), (100, 9, 0x9871643520), (102, 10, 0x9876543210), (129, 7, 0x9846537210), (136, 7, 0x9846507213), (137, 8, 0x9846573210), (144, 7, 0x9836507214), (145, 8, 0x9836574210), (152, 8, 0x9806574213), (153, 11, 0x9876543210), (257, 7, 0x9746538210), (264, 7, 0x9746508213), (265, 8, 0x9746583210), (272, 7, 0x9736508214), (273, 8, 0x9736584210), (280, 8, 0x9706584213), (281, 11, 0x9786543210), (384, 7, 0x9436508217), (385, 8, 0x9436587210), (392, 8, 0x9406587213), (393, 11, 0x9486573210), (400, 8, 0x9306587214), (401, 11, 0x9386574210), (408, 11, 0x9086574213), (409, 12, 0x9876543210)]
]
private theorem checked10_use_4 {begin count : ℕ}
    (h : checksLayerWindow 9 22 masks9_4 masks10 bridge10_4 begin count = true)
    (i : Fin masks9_4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 9 22 masks9_4[i.val] masks10 (bridge10_4[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_0_4 : checksLayerWindow 9 22 masks9_4 masks10 bridge10_4 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_1_4 : checksLayerWindow 9 22 masks9_4 masks10 bridge10_4 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_2_4 : checksLayerWindow 9 22 masks9_4 masks10 bridge10_4 4 2 = true := by
  decide +kernel
private theorem checked10_4 : checksLayer 9 22 masks9_4 masks10 bridge10_4 := by
  intro i
  have hi : i.val < 6 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked10_use_4 checked10_0_4 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked10_use_4 checked10_1_4 i ⟨by omega, h1⟩
  exact checked10_use_4 checked10_2_4 i ⟨by omega, by omega⟩
private theorem covered10 : Covers 10 22 masks10.toList :=
  checked_layer_indexed (n := 9) (lower := 22) (by decide) covered9_4 checked10_4
def masks11 : Array ℕ := #[
 0xcd89464cce5b3,0x32389464cce5b3,0x60c1919ccce5b3,0x332619ccce5b3,0x8d2619ccce5b3,0xcd2619ccce5b3,0x2852619ccce5b3,0x28d2619ccce5b3,0x321966ccce5b3,0x4c1966ccce5b3,
 0x1121966ccce5b3,0x3021966ccce5b3,0x40c1966ccce5b3,0x7001966ccce5b3,0x4c2666ccce5b3,0x8c2666ccce5b3,0x4122666ccce5b3,0xc6666ccce5b3,0x126666ccce5b3,0x326666ccce5b3,
 0x4c6666ccce5b3,0xcc6666ccce5b3,0x1326666ccce5b3,0xc9966ccce5b3,0x329966ccce5b3,0x2029966ccce5b3,0x2129966ccce5b3,0x2329966ccce5b3,0x6009966ccce5b3,0x39966ccce5b3,
 0xd9966ccce5b3,0x339966ccce5b3,0xcd9966ccce5b3,0x3339966ccce5b3
]
private def bridge11 : Array (List Witness) := #[
  [(102, 0, 0xa9876543210), (153, 0, 0xa8967452301), (281, 0, 0xa7958462301), (393, 0, 0xa4658792301), (401, 1, 0xa9876543210), (408, 1, 0xa9876540213), (550, 0, 0xa6849573210), (582, 0, 0xa5749683210), (610, 1, 0xa8967452301), (612, 1, 0xa8967451302)],
  [(774, 2, 0xa9876543210), (802, 2, 0xa9876243510), (804, 2, 0xa9876143520), (834, 2, 0xa9875243610), (836, 2, 0xa9875143620), (864, 2, 0xa9872143650)],
  [],
  [(774, 0, 0x6a987452301), (802, 0, 0x6a987425301), (804, 0, 0x6a987415302), (834, 0, 0x5a987426301), (836, 0, 0x5a987416302), (864, 0, 0x2a987416305)],
  [(537, 2, 0x9a876543210), (649, 0, 0x69a87452301), (657, 0, 0x69a87352401), (664, 0, 0x69a87052431)],
  [(25, 3, 0xa9876543210), (38, 3, 0xa8967452301), (70, 4, 0xa9876543210), (98, 4, 0xa9876243510), (100, 4, 0xa9876143520), (102, 5, 0xa9876543210), (137, 4, 0xa8967452301), (145, 4, 0xa8967352401), (152, 4, 0xa8967052431), (153, 5, 0xa8967452301), (262, 4, 0xa7698543210), (290, 4, 0xa7698243510), (292, 4, 0xa7698143520), (294, 5, 0xa7698543210), (322, 6, 0xa9876543210), (324, 6, 0xa9876543120), (326, 7, 0xa9876543210), (352, 6, 0xa9876243150), (354, 7, 0xa9876243510), (356, 7, 0xa9876143520), (521, 4, 0xa6789452301), (529, 4, 0xa6789352401), (536, 4, 0xa6789052431), (537, 5, 0xa6789452301), (641, 6, 0xa8967452301), (648, 6, 0xa8967452031), (649, 7, 0xa8967452301), (656, 6, 0xa8967352041), (657, 7, 0xa8967352401), (664, 7, 0xa8967052431)],
  [],
  [],
  [(25, 8, 0xa9876543210), (38, 9, 0xa9876543210), (70, 9, 0xa9875643210), (98, 9, 0xa9872643510), (100, 9, 0xa9871643520), (137, 10, 0xa9876543210), (145, 10, 0xa9876534210), (152, 10, 0xa9876504213), (265, 10, 0xa9786543210), (273, 10, 0xa9786534210), (280, 10, 0xa9786504213), (385, 11, 0xa9876543210), (392, 11, 0xa9876540213), (400, 11, 0xa9876530214), (518, 12, 0xa9876543210), (546, 12, 0xa9876243510), (548, 12, 0xa9876143520), (550, 5, 0x8a976543210), (578, 12, 0xa9875243610), (580, 12, 0xa9875143620), (582, 5, 0x8a975643210), (608, 12, 0xa9872143650), (610, 5, 0x8a972643510), (612, 5, 0x8a971643520), (896, 13, 0xa9876543210)],
  [(25, 9, 0x9a876543210), (38, 14, 0xa9876543210), (70, 15, 0xa9876543210), (98, 15, 0xa9876243510), (100, 15, 0xa9876143520), (137, 9, 0x9a846573210), (145, 9, 0x9a836574210), (152, 9, 0x9a806574213), (265, 9, 0x9a746583210), (273, 9, 0x9a736584210), (280, 9, 0x9a706584213), (385, 9, 0x9a436587210), (392, 9, 0x9a406587213), (400, 9, 0x9a306587214), (521, 16, 0xa9876543210), (529, 16, 0xa9876534210), (536, 16, 0xa9876504213), (537, 5, 0x89a76543210), (641, 16, 0xa9846537210), (648, 16, 0xa9846507213), (649, 5, 0x89a46573210), (656, 16, 0xa9836507214), (657, 5, 0x89a36574210), (664, 5, 0x89a06574213), (769, 16, 0xa9746538210), (776, 16, 0xa9746508213), (777, 5, 0x79a46583210), (784, 16, 0xa9736508214), (785, 5, 0x79a36584210), (792, 5, 0x79a06584213), (896, 16, 0xa9436508217), (897, 5, 0x49a36587210), (904, 5, 0x49a06587213), (912, 5, 0x39a06587214)],
  [(6, 17, 0xa9876543210), (9, 18, 0xa9876543210), (17, 18, 0xa9876534210), (24, 18, 0xa9876504213), (25, 19, 0xa9876543210), (34, 17, 0xa9876243510), (36, 17, 0xa9876143520), (38, 20, 0xa9876543210), (66, 17, 0xa9875243610), (68, 17, 0xa9875143620), (70, 20, 0xa9875643210), (96, 17, 0xa9872143650), (98, 20, 0xa9872643510), (100, 20, 0xa9871643520), (102, 21, 0xa9876543210), (129, 18, 0xa9846537210), (136, 18, 0xa9846507213), (137, 19, 0xa9846573210), (144, 18, 0xa9836507214), (145, 19, 0xa9836574210), (152, 19, 0xa9806574213), (153, 22, 0xa9876543210), (257, 18, 0xa9746538210), (264, 18, 0xa9746508213), (265, 19, 0xa9746583210), (272, 18, 0xa9736508214), (273, 19, 0xa9736584210), (280, 19, 0xa9706584213), (281, 22, 0xa9786543210), (384, 18, 0xa9436508217), (385, 19, 0xa9436587210), (392, 19, 0xa9406587213), (393, 22, 0xa9486573210), (400, 19, 0xa9306587214), (401, 22, 0xa9386574210), (408, 22, 0xa9086574213), (513, 18, 0xa8746539210), (520, 18, 0xa8746509213), (521, 19, 0xa8746593210), (528, 18, 0xa8736509214), (529, 19, 0xa8736594210), (536, 19, 0xa8706594213), (537, 22, 0xa8796543210), (640, 18, 0xa8436509217), (641, 19, 0xa8436597210), (648, 19, 0xa8406597213), (649, 22, 0xa8496573210), (656, 19, 0xa8306597214), (657, 22, 0xa8396574210), (664, 22, 0xa8096574213), (768, 18, 0xa7436509218), (769, 19, 0xa7436598210), (776, 19, 0xa7406598213), (777, 22, 0xa7496583210), (784, 19, 0xa7306598214), (785, 22, 0xa7396584210), (792, 22, 0xa7096584213), (896, 19, 0xa4306598217), (897, 22, 0xa4396587210), (904, 22, 0xa4096587213), (912, 22, 0xa3096587214)],
  [(6, 23, 0xa9876543210), (9, 23, 0xa8967452301), (17, 23, 0xa8967352401), (24, 23, 0xa8967052431), (25, 24, 0xa9876543210), (34, 23, 0xa9876243510), (36, 23, 0xa9876143520), (38, 24, 0xa8967452301), (66, 23, 0xa9875243610), (68, 23, 0xa9875143620), (70, 24, 0xa8957462301), (96, 23, 0xa9872143650), (98, 24, 0xa8927465301), (100, 24, 0xa8917465302), (102, 22, 0x9a876543210), (129, 23, 0xa8964352701), (136, 23, 0xa8964052731), (137, 24, 0xa9846573210), (144, 23, 0xa8963052741), (145, 24, 0xa9836574210), (152, 24, 0xa9806574213), (153, 22, 0x8a967452301), (257, 25, 0xa9876543210), (264, 25, 0xa9876540213), (265, 26, 0xa9876543210), (272, 25, 0xa9876530214), (273, 26, 0xa9876534210), (280, 26, 0xa9876504213), (281, 27, 0xa9876543210), (384, 25, 0xa9846530217), (385, 26, 0xa9846537210), (392, 26, 0xa9846507213), (393, 27, 0xa9846573210), (400, 26, 0xa9836507214), (401, 27, 0xa9836574210), (408, 27, 0xa9806574213), (514, 25, 0xa8967452301), (516, 25, 0xa8967451302), (518, 26, 0xa8967452301), (544, 25, 0xa8967421305), (546, 26, 0xa8967425301), (548, 26, 0xa8967415302), (550, 27, 0xa8967452301), (576, 25, 0xa8957421306), (578, 26, 0xa8957426301), (580, 26, 0xa8957416302), (582, 27, 0xa8957462301), (608, 26, 0xa8927416305), (610, 27, 0xa8927465301), (612, 27, 0xa8917465302), (768, 28, 0xa9876543210)],
  [(1, 29, 0xa9876543210), (2, 29, 0xa8967452301), (4, 29, 0xa8967451302), (6, 30, 0xa9876543210), (8, 29, 0xa9876540213), (9, 30, 0xa8967452301), (16, 29, 0xa9876530214), (17, 30, 0xa8967352401), (24, 30, 0xa8967052431), (25, 31, 0xa9876543210), (32, 29, 0xa8967421305), (34, 30, 0xa9876243510), (36, 30, 0xa9876143520), (38, 31, 0xa8967452301), (64, 29, 0xa8957421306), (66, 30, 0xa9875243610), (68, 30, 0xa9875143620), (70, 31, 0xa8957462301), (96, 30, 0xa9872143650), (98, 31, 0xa8927465301), (100, 31, 0xa8917465302), (102, 32, 0xa9876543210), (128, 29, 0xa9846530217), (129, 30, 0xa8964352701), (136, 30, 0xa8964052731), (137, 31, 0xa9846573210), (144, 30, 0xa8963052741), (145, 31, 0xa9836574210), (152, 31, 0xa9806574213), (153, 32, 0xa8967452301), (256, 29, 0xa9746530218), (257, 30, 0xa7964352801), (264, 30, 0xa7964052831), (265, 31, 0xa9746583210), (272, 30, 0xa7963052841), (273, 31, 0xa9736584210), (280, 31, 0xa9706584213), (281, 32, 0xa7968452301), (384, 30, 0xa4963052871), (385, 31, 0xa9436587210), (392, 31, 0xa9406587213), (393, 32, 0xa4968752301), (400, 31, 0xa9306587214), (401, 32, 0xa3968752401), (408, 32, 0xa0968752431), (409, 33, 0xa9876543210), (512, 29, 0xa8657421309), (514, 30, 0xa6875243910), (516, 30, 0xa6875143920), (518, 31, 0xa8657492301), (544, 30, 0xa6872143950), (546, 31, 0xa8627495301), (548, 31, 0xa8617495302), (550, 32, 0xa6879543210), (576, 30, 0xa5872143960), (578, 31, 0xa8527496301), (580, 31, 0xa8517496302), (582, 32, 0xa5879643210), (608, 31, 0xa8217496305), (610, 32, 0xa2879643510), (612, 32, 0xa1879643520), (614, 33, 0xa8967452301)]
]
private theorem checked11_use {begin count : ℕ}
    (h : checksLayerWindow 10 26 masks10 masks11 bridge11 begin count = true)
    (i : Fin masks10.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 10 26 masks10[i.val] masks11 (bridge11[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_0 : checksLayerWindow 10 26 masks10 masks11 bridge11 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_1 : checksLayerWindow 10 26 masks10 masks11 bridge11 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_2 : checksLayerWindow 10 26 masks10 masks11 bridge11 4 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_3 : checksLayerWindow 10 26 masks10 masks11 bridge11 6 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_4 : checksLayerWindow 10 26 masks10 masks11 bridge11 8 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_5 : checksLayerWindow 10 26 masks10 masks11 bridge11 10 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_6 : checksLayerWindow 10 26 masks10 masks11 bridge11 12 1 = true := by
  decide +kernel
private theorem checked11 : checksLayer 10 26 masks10 masks11 bridge11 := by
  intro i
  have hi : i.val < 13 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked11_use checked11_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked11_use checked11_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 6
  · exact checked11_use checked11_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 8
  · exact checked11_use checked11_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 10
  · exact checked11_use checked11_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 12
  · exact checked11_use checked11_5 i ⟨by omega, h5⟩
  exact checked11_use checked11_6 i ⟨by omega, by omega⟩
theorem covered11 : Covers 11 26 masks11.toList :=
  checked_layer_indexed (n := 10) (lower := 26) (by decide) covered10 checked11
private def certs : Array (ℤ × List (Row 11 × ℕ)) := #[
  (-1, [(.cut 0x266, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-6, [(.cut 0x366, 3), (.cut 0x19, 2)]),
  (-1, [(.degree 7, 1), (.cut 0x299, 1)]),
  (-1, [(.degree 5, 1), (.cut 0x166, 1)]),
  (-1, [(.cut 0x166, 1)]),
  (-1, [(.degree 2, 1), (.cut 0x166, 1)]),
  (-1, [(.cut 0x166, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 6, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 8, 1), (.cut 0x199, 1)]),
  (-6, [(.cut 0x199, 3), (.cut 0x66, 2)]),
  (-1, [(.degree 6, 1), (.cut 0x266, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 6, 1), (.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.cut 0x266, 1)]),
  (-1, [(.cut 0x199, 1)])
]
private def cutArgs_4 (i : ℕ) : ℤ × List (Row 11 × ℕ) := certs[i]?.getD (0, [])
private def checkCutWindow (begin count : ℕ) : Bool :=
  (List.range' begin count).all fun i => verifiesBool 0 117 13 26
    (masks11[i]?.getD 0) (cutArgs_4 i).2 (cutArgs_4 i).1
private theorem checkedCuts_use {begin count : ℕ} (h : checkCutWindow begin count = true)
    (i : Fin masks11.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    verifies 0 117 13 26 masks11[i.val] (cutArgs_4 i.val).2 (cutArgs_4 i.val).1 := by
  have h' := List.all_eq_true.1 h i.val (List.mem_range'_1.2 hi)
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at h'
  exact verifies_of_bool h'
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_0 : checkCutWindow 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_1 : checkCutWindow 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_2 : checkCutWindow 4 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_3 : checkCutWindow 6 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_4 : checkCutWindow 8 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_5 : checkCutWindow 10 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_6 : checkCutWindow 12 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_7 : checkCutWindow 14 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_8 : checkCutWindow 16 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_9 : checkCutWindow 18 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_10 : checkCutWindow 20 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_11 : checkCutWindow 22 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_12 : checkCutWindow 24 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_13 : checkCutWindow 26 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_14 : checkCutWindow 28 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_15 : checkCutWindow 30 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_16 : checkCutWindow 32 2 = true := by
  decide +kernel
private theorem checkedCuts : ∀ i : Fin masks11.size, verifies 0 117 13 26 masks11[i.val] (cutArgs_4 i.val).2 (cutArgs_4 i.val).1 := by
  intro i
  have hi : i.val < 34 := i.isLt
  by_cases h0 : i.val < 2
  · exact checkedCuts_use checkedCuts_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checkedCuts_use checkedCuts_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 6
  · exact checkedCuts_use checkedCuts_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 8
  · exact checkedCuts_use checkedCuts_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 10
  · exact checkedCuts_use checkedCuts_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 12
  · exact checkedCuts_use checkedCuts_5 i ⟨by omega, h5⟩
  by_cases h6 : i.val < 14
  · exact checkedCuts_use checkedCuts_6 i ⟨by omega, h6⟩
  by_cases h7 : i.val < 16
  · exact checkedCuts_use checkedCuts_7 i ⟨by omega, h7⟩
  by_cases h8 : i.val < 18
  · exact checkedCuts_use checkedCuts_8 i ⟨by omega, h8⟩
  by_cases h9 : i.val < 20
  · exact checkedCuts_use checkedCuts_9 i ⟨by omega, h9⟩
  by_cases h10 : i.val < 22
  · exact checkedCuts_use checkedCuts_10 i ⟨by omega, h10⟩
  by_cases h11 : i.val < 24
  · exact checkedCuts_use checkedCuts_11 i ⟨by omega, h11⟩
  by_cases h12 : i.val < 26
  · exact checkedCuts_use checkedCuts_12 i ⟨by omega, h12⟩
  by_cases h13 : i.val < 28
  · exact checkedCuts_use checkedCuts_13 i ⟨by omega, h13⟩
  by_cases h14 : i.val < 30
  · exact checkedCuts_use checkedCuts_14 i ⟨by omega, h14⟩
  by_cases h15 : i.val < 32
  · exact checkedCuts_use checkedCuts_15 i ⟨by omega, h15⟩
  exact checkedCuts_use checkedCuts_16 i ⟨by omega, by omega⟩
theorem verified (word : ℕ) (h : word ∈ masks11.toList) :
    ∃ rows : List (Row 11 × ℕ), ∃ lower, verifies 0 117 13 26 word rows lower := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
  exact ⟨_, _, checkedCuts ⟨i, hi⟩⟩

end Erdos23Residual25D13

end

/- Erdos23ResidualD12Initial -/
section

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks1_5 : Array ℕ := #[
 0x0
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered1_5 : Covers 1 0 masks1_5.toList := covers_one
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks2_5 : Array ℕ := #[
 0x1
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge2_5 : Array (List Witness) := #[
  [(1, 0, 0x10)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_use_5 {begin count : ℕ}
    (h : checksLayerWindow 1 1 masks1_5 masks2_5 bridge2_5 begin count = true)
    (i : Fin masks1_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 1 1 masks1_5[i.val] masks2_5 (bridge2_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_0_5 : checksLayerWindow 1 1 masks1_5 masks2_5 bridge2_5 0 1 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_5 : checksLayer 1 1 masks1_5 masks2_5 bridge2_5 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked2_use_5 checked2_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered2_5 : Covers 2 1 masks2_5.toList :=
  checked_layer_indexed (n := 1) (lower := 1) (by decide) covered1_5 checked2_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks3_5 : Array ℕ := #[
 0x3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge3_5 : Array (List Witness) := #[
  [(1, 0, 0x210), (2, 0, 0x201)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_use_5 {begin count : ℕ}
    (h : checksLayerWindow 2 2 masks2_5 masks3_5 bridge3_5 begin count = true)
    (i : Fin masks2_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 2 2 masks2_5[i.val] masks3_5 (bridge3_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_0_5 : checksLayerWindow 2 2 masks2_5 masks3_5 bridge3_5 0 1 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_5 : checksLayer 2 2 masks2_5 masks3_5 bridge3_5 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked3_use_5 checked3_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered3_5 : Covers 3 2 masks3_5.toList :=
  checked_layer_indexed (n := 2) (lower := 2) (by decide) covered2_5 checked3_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks4_5 : Array ℕ := #[
 0xb,0x13,0x33
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge4_5 : Array (List Witness) := #[
  [(1, 0, 0x3210), (2, 1, 0x3210), (4, 1, 0x3120), (6, 2, 0x3210)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_use_5 {begin count : ℕ}
    (h : checksLayerWindow 3 3 masks3_5 masks4_5 bridge4_5 begin count = true)
    (i : Fin masks3_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 3 3 masks3_5[i.val] masks4_5 (bridge4_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_0_5 : checksLayerWindow 3 3 masks3_5 masks4_5 bridge4_5 0 1 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_5 : checksLayer 3 3 masks3_5 masks4_5 bridge4_5 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked4_use_5 checked4_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered4_5 : Covers 4 3 masks4_5.toList :=
  checked_layer_indexed (n := 3) (lower := 3) (by decide) covered3_5 checked4_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks5_5 : Array ℕ := #[
 0x313,0x73,0x1b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge5_5 : Array (List Witness) := #[
  [],
  [(12, 0, 0x43210)],
  [(1, 1, 0x43210), (2, 1, 0x42301), (4, 1, 0x41302), (6, 2, 0x43210), (8, 1, 0x40213), (9, 2, 0x42301)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_use_5 {begin count : ℕ}
    (h : checksLayerWindow 4 5 masks4_5 masks5_5 bridge5_5 begin count = true)
    (i : Fin masks4_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 4 5 masks4_5[i.val] masks5_5 (bridge5_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_0_5 : checksLayerWindow 4 5 masks4_5 masks5_5 bridge5_5 0 3 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_5 : checksLayer 4 5 masks4_5 masks5_5 bridge5_5 := by
  intro i
  have hi : i.val < 3 := i.isLt
  exact checked5_use_5 checked5_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered5_5 : Covers 5 5 masks5_5.toList :=
  checked_layer_indexed (n := 4) (lower := 5) (by decide) covered4_5 checked5_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks6_5 : Array ℕ := #[
 0x1b13,0x4873,0x5b3,0x9b3,0x19b3,0x25b3,0x65b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge6_5 : Array (List Witness) := #[
  [(6, 0, 0x543210), (9, 0, 0x542301), (12, 0, 0x510324), (17, 0, 0x531402), (18, 0, 0x520413)],
  [(18, 1, 0x543210), (20, 1, 0x543120), (24, 0, 0x254301)],
  [(1, 2, 0x543210), (2, 3, 0x543210), (4, 3, 0x543120), (6, 4, 0x543210), (8, 2, 0x540213), (9, 5, 0x543210), (16, 2, 0x530214), (17, 5, 0x534210), (24, 5, 0x504213), (25, 6, 0x543210)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked6_use_5 {begin count : ℕ}
    (h : checksLayerWindow 5 7 masks5_5 masks6_5 bridge6_5 begin count = true)
    (i : Fin masks5_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 5 7 masks5_5[i.val] masks6_5 (bridge6_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked6_0_5 : checksLayerWindow 5 7 masks5_5 masks6_5 bridge6_5 0 3 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked6_5 : checksLayer 5 7 masks5_5 masks6_5 bridge6_5 := by
  intro i
  have hi : i.val < 3 := i.isLt
  exact checked6_use_5 checked6_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered6_5 : Covers 6 7 masks6_5.toList :=
  checked_layer_indexed (n := 5) (lower := 7) (by decide) covered5_5 checked6_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks7_5 : Array ℕ := #[
 0x31b13,0x49b13,0x61b13,0x109b13,0x34873,0xa4873,0x99b3,0x119b3,0x319b3,0x499b3,
 0xa5b3,0x825b3,0x8a5b3,0x1825b3,0x65b3,0xe5b3,0x365b3,0xce5b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge7_5 : Array (List Witness) := #[
  [(6, 0, 0x6543210), (9, 1, 0x6543210), (12, 2, 0x6543210), (17, 1, 0x6534120), (18, 2, 0x6534120), (33, 3, 0x6543210), (40, 1, 0x6043215), (48, 1, 0x6034125)],
  [(6, 4, 0x6543210), (9, 4, 0x6452301), (18, 4, 0x6325410), (20, 5, 0x6543210), (24, 1, 0x2563410), (33, 4, 0x6234501), (36, 1, 0x4365210), (40, 5, 0x6452301)],
  [(34, 4, 0x4653210), (36, 4, 0x4653120), (40, 3, 0x4265301), (48, 3, 0x3265401)],
  [(33, 4, 0x4563210), (36, 0, 0x4365210), (40, 4, 0x4560213), (48, 4, 0x3560214)],
  [(1, 6, 0x6543210), (2, 7, 0x6543210), (4, 7, 0x6543120), (6, 8, 0x6543210), (8, 6, 0x6540213), (9, 9, 0x6543210), (16, 6, 0x6530214), (17, 9, 0x6534210), (24, 9, 0x6504213), (32, 6, 0x6430215), (33, 9, 0x6435210), (40, 9, 0x6405213), (48, 9, 0x6305214)],
  [(1, 10, 0x6543210), (2, 10, 0x6452301), (4, 10, 0x6451302), (6, 9, 0x5643210), (8, 10, 0x6540213), (9, 9, 0x4652301), (16, 11, 0x6543210), (17, 12, 0x6543210), (24, 12, 0x6540213), (32, 11, 0x6452301), (34, 12, 0x6452301), (36, 12, 0x6451302), (48, 13, 0x6543210)],
  [(0, 14, 0x6543210), (1, 15, 0x6543210), (2, 15, 0x6452301), (4, 15, 0x6451302), (6, 16, 0x6543210), (8, 15, 0x6540213), (9, 16, 0x6452301), (16, 15, 0x6530214), (17, 16, 0x6352401), (24, 16, 0x6052431), (25, 17, 0x6543210), (32, 15, 0x6421305), (34, 16, 0x6243510), (36, 16, 0x6143520), (38, 17, 0x6452301)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_use_5 {begin count : ℕ}
    (h : checksLayerWindow 6 9 masks6_5 masks7_5 bridge7_5 begin count = true)
    (i : Fin masks6_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 6 9 masks6_5[i.val] masks7_5 (bridge7_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_0_5 : checksLayerWindow 6 9 masks6_5 masks7_5 bridge7_5 0 7 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_5 : checksLayer 6 9 masks6_5 masks7_5 bridge7_5 := by
  intro i
  have hi : i.val < 7 := i.isLt
  exact checked7_use_5 checked7_0_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered7_5 : Covers 7 9 masks7_5.toList :=
  checked_layer_indexed (n := 6) (lower := 9) (by decide) covered6_5 checked7_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks8_5 : Array ℕ := #[
 0xe049b13,0xd0a4873,0xc319b3,0x12319b3,0x12499b3,0x22499b3,0x60499b3,0x84499b3,0xa0499b3,0xe0499b3,
 0x308a5b3,0x448a5b3,0x608a5b3,0xc08a5b3,0xc48a5b3,0x61825b3,0x83825b3,0x840e5b3,0x900e5b3,0x2365b3,
 0x4365b3,0xc365b3,0x12365b3,0x40365b3,0x44365b3,0x80365b3,0x82365b3,0x92365b3,0xc0365b3,0xce5b3,
 0x2ce5b3,0x4ce5b3,0xcce5b3,0x12ce5b3,0x32ce5b3,0x4cce5b3,0xccce5b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge8_5 : Array (List Witness) := #[
  [],
  [(112, 0, 0x76543210)],
  [],
  [],
  [],
  [(104, 1, 0x76543210)],
  [],
  [],
  [(6, 2, 0x76543210), (9, 3, 0x76543210), (17, 3, 0x76534210), (24, 3, 0x76504213), (33, 3, 0x76435210), (40, 3, 0x76405213), (48, 3, 0x76305214), (65, 3, 0x75436210), (72, 3, 0x75406213), (80, 3, 0x75306214), (96, 3, 0x74306215)],
  [(6, 3, 0x67543210), (9, 4, 0x76543210), (17, 5, 0x76543210), (24, 5, 0x76540213), (33, 5, 0x76453210), (40, 5, 0x76450213), (48, 6, 0x76543210), (66, 7, 0x76543210), (68, 7, 0x76543120), (80, 8, 0x76543210), (96, 8, 0x76453210), (112, 9, 0x76543210)],
  [],
  [],
  [(6, 5, 0x65743210), (9, 7, 0x64752301), (17, 7, 0x53762401), (24, 10, 0x76543210), (34, 11, 0x76543210), (36, 11, 0x76543120), (48, 12, 0x76543210), (66, 11, 0x75634210), (68, 11, 0x75634120), (72, 12, 0x75634210), (96, 13, 0x76543210), (98, 14, 0x76543210), (100, 14, 0x76543120)],
  [(6, 8, 0x65743210), (9, 8, 0x64752301), (17, 12, 0x67543210), (24, 12, 0x67540213), (34, 12, 0x67452301), (36, 12, 0x67451302), (48, 15, 0x76543210), (65, 16, 0x76543210), (66, 16, 0x76452301), (68, 16, 0x76451302), (70, 9, 0x65743210), (72, 16, 0x76540213), (73, 9, 0x64752301)],
  [],
  [(66, 17, 0x76543210), (68, 17, 0x76543120), (72, 18, 0x76543210), (80, 18, 0x76534210), (96, 17, 0x76243150)],
  [(1, 19, 0x76543210), (2, 20, 0x76543210), (4, 20, 0x76543120), (6, 21, 0x76543210), (8, 19, 0x76540213), (9, 22, 0x76543210), (16, 19, 0x76530214), (17, 22, 0x76534210), (24, 22, 0x76504213), (32, 23, 0x76543210), (34, 24, 0x76543210), (36, 24, 0x76543120), (64, 25, 0x76543210), (65, 26, 0x76543210), (72, 26, 0x76540213), (73, 27, 0x76543210), (80, 26, 0x76530214), (81, 27, 0x76534210), (88, 27, 0x76504213), (96, 28, 0x76543210)],
  [(0, 29, 0x76543210), (1, 30, 0x76543210), (2, 31, 0x76543210), (4, 31, 0x76543120), (6, 32, 0x76543210), (8, 30, 0x76540213), (9, 33, 0x76543210), (16, 30, 0x76530214), (17, 33, 0x76534210), (24, 33, 0x76504213), (25, 34, 0x76543210), (32, 31, 0x76243150), (34, 32, 0x76243510), (36, 32, 0x76143520), (38, 35, 0x76543210), (64, 31, 0x75243160), (66, 32, 0x75243610), (68, 32, 0x75143620), (70, 35, 0x75643210), (96, 32, 0x72143650), (98, 35, 0x72643510), (100, 35, 0x71643520), (102, 36, 0x76543210)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_use_5 {begin count : ℕ}
    (h : checksLayerWindow 7 12 masks7_5 masks8_5 bridge8_5 begin count = true)
    (i : Fin masks7_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 7 12 masks7_5[i.val] masks8_5 (bridge8_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_0_5 : checksLayerWindow 7 12 masks7_5 masks8_5 bridge8_5 0 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_1 : checksLayerWindow 7 12 masks7_5 masks8_5 bridge8_5 16 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_5 : checksLayer 7 12 masks7_5 masks8_5 bridge8_5 := by
  intro i
  have hi : i.val < 18 := i.isLt
  by_cases h16 : i.val < 16
  · exact checked8_use_5 checked8_0_5 i ⟨by omega, by omega⟩
  · exact checked8_use_5 checked8_1 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered8_5 : Covers 8 12 masks8_5.toList :=
  checked_layer_indexed (n := 7) (lower := 12) (by decide) covered7_5 checked8_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks9_5 : Array ℕ := #[
 0x29e049b13,0x16d0a4873,0xe022499b3,0xc260499b3,0x6e0499b3,0x9e0499b3,0x11e0499b3,0x19e0499b3,0x42e0499b3,0x46e0499b3,
 0x50e0499b3,0x70e0499b3,0xc4448a5b3,0x6c48a5b3,0x18c48a5b3,0x19c48a5b3,0x30c48a5b3,0x64c48a5b3,0xc161825b3,0x60c365b3,
 0x90c365b3,0x220c365b3,0x410c365b3,0x600c365b3,0xc00c365b3,0xc10c365b3,0x1112365b3,0x4112365b3,0x5012365b3,0x6012365b3,
 0xc012365b3,0x2444365b3,0x4144365b3,0x6044365b3,0xc044365b3,0x4182365b3,0x4882365b3,0x6082365b3,0x8282365b3,0x8882365b3,
 0xa082365b3,0x192365b3,0x692365b3,0x1092365b3,0x1192365b3,0x1992365b3,0x5092365b3,0x5192365b3,0x6092365b3,0x60c0365b3,
 0x81c0365b3,0x82c0365b3,0x8202ce5b3,0x8802ce5b3,0x8404ce5b3,0x10cce5b3,0x20cce5b3,0x60cce5b3,0x90cce5b3,0x200cce5b3,
 0x220cce5b3,0x600cce5b3,0x800cce5b3,0x810cce5b3,0xa00cce5b3,0xe00cce5b3,0x112ce5b3,0x212ce5b3,0x912ce5b3,0x1012ce5b3,
 0x1112ce5b3,0x8012ce5b3,0x8212ce5b3,0x9012ce5b3,0x32ce5b3,0x132ce5b3,0x232ce5b3,0x632ce5b3,0x932ce5b3,0x1932ce5b3,
 0x2632ce5b3,0x4cce5b3,0x14cce5b3,0x64cce5b3,0x404cce5b3,0x424cce5b3,0x464cce5b3,0xc04cce5b3,0xccce5b3,0x1ccce5b3,
 0x6ccce5b3,0x19ccce5b3,0x66ccce5b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge9_5 : Array (List Witness) := #[
  [(41, 0, 0x876543210), (49, 0, 0x831460725), (70, 0, 0x875642301), (82, 0, 0x857124036), (112, 0, 0x813506274), (134, 0, 0x834167052), (137, 0, 0x851720463), (140, 0, 0x815302647)],
  [(22, 1, 0x876543210), (41, 1, 0x867452301), (73, 1, 0x857461302), (97, 1, 0x837261504), (104, 1, 0x804261537), (134, 1, 0x846570213), (146, 1, 0x826370415), (148, 1, 0x815370426)],
  [],
  [],
  [],
  [(224, 2, 0x876543210)],
  [(194, 3, 0x876543210), (196, 3, 0x876543120)],
  [(176, 3, 0x786543210)],
  [(161, 2, 0x786453210), (168, 2, 0x786450213)],
  [(6, 4, 0x876543210), (9, 5, 0x876543210), (17, 6, 0x876543210), (24, 6, 0x876540213), (25, 7, 0x876543210), (33, 6, 0x876453210), (40, 6, 0x876450213), (41, 7, 0x876453210), (48, 5, 0x867305214), (49, 7, 0x867305214), (56, 7, 0x867035214), (66, 8, 0x876543210), (68, 8, 0x876543120), (70, 9, 0x876543210), (80, 10, 0x876543210), (96, 10, 0x876453210), (112, 11, 0x876543210), (129, 10, 0x867305214), (130, 8, 0x867305214), (132, 8, 0x867305124), (134, 9, 0x867305214), (136, 10, 0x867035214), (137, 11, 0x547218306)],
  [(224, 1, 0x287645301)],
  [(196, 12, 0x876543210), (200, 12, 0x867452301)],
  [(194, 12, 0x758362401), (196, 12, 0x758361402), (200, 0, 0x275483610)],
  [(134, 2, 0x765843210), (137, 3, 0x674852301), (145, 3, 0x573862401), (152, 1, 0x278645301)],
  [(6, 13, 0x876543210), (9, 13, 0x867452301), (17, 13, 0x857362401), (24, 14, 0x876543210), (25, 15, 0x876543210), (34, 13, 0x846273510), (36, 14, 0x867452301), (38, 15, 0x867452301), (48, 16, 0x876543210), (66, 13, 0x835274610), (68, 14, 0x857362401), (70, 15, 0x857362401), (72, 16, 0x875634210), (96, 14, 0x824365701), (98, 15, 0x824365701), (100, 17, 0x876543210), (129, 13, 0x824365701), (132, 16, 0x846273510), (136, 14, 0x846273510), (137, 15, 0x846273510), (144, 14, 0x835274610), (145, 15, 0x835274610), (152, 17, 0x867452301)],
  [(193, 18, 0x876543210), (194, 18, 0x876452301), (196, 18, 0x876451302), (200, 18, 0x876540213)],
  [(134, 2, 0x675483210), (152, 0, 0x265470813), (162, 12, 0x647283510), (164, 12, 0x647183520), (176, 18, 0x786543210)],
  [],
  [],
  [],
  [],
  [(6, 19, 0x876543210), (9, 20, 0x876543210), (17, 20, 0x876534210), (24, 20, 0x876504213), (34, 21, 0x876543210), (36, 21, 0x876543120), (65, 22, 0x876543210), (72, 22, 0x876540213), (80, 22, 0x876530214), (96, 23, 0x876543210), (129, 22, 0x867543210), (136, 22, 0x867540213), (144, 22, 0x867530214), (160, 23, 0x867543210), (192, 24, 0x876543210), (193, 25, 0x876543210), (200, 25, 0x876540213), (208, 25, 0x876530214), (224, 9, 0x485763210)],
  [(6, 20, 0x786543210), (9, 20, 0x687452301), (17, 26, 0x876543210), (24, 26, 0x876540213), (34, 26, 0x867452301), (36, 26, 0x867451302), (65, 27, 0x876543210), (72, 27, 0x876540213), (80, 28, 0x876543210), (96, 29, 0x876543210), (130, 27, 0x867452301), (132, 27, 0x867451302), (144, 29, 0x867452301), (160, 28, 0x867452301), (192, 30, 0x876543210), (208, 7, 0x587643210), (224, 7, 0x486752301)],
  [],
  [(6, 21, 0x786543210), (9, 26, 0x768452301), (17, 26, 0x768352401), (24, 26, 0x768052431), (34, 21, 0x687243510), (36, 31, 0x876543210), (65, 32, 0x876543210), (72, 32, 0x876540213), (80, 32, 0x876530214), (96, 33, 0x876543210), (129, 32, 0x867243510), (132, 33, 0x867243510), (136, 32, 0x867240513), (144, 32, 0x867230514), (192, 34, 0x876543210), (193, 15, 0x487652301), (200, 15, 0x487652031), (208, 15, 0x387652041)],
  [],
  [(6, 22, 0x786543210), (9, 27, 0x786543210), (17, 27, 0x786534210), (24, 28, 0x786504213), (34, 32, 0x786543210), (36, 32, 0x786543120), (65, 35, 0x876543210), (72, 36, 0x876543210), (80, 36, 0x876534210), (96, 37, 0x876543210), (130, 38, 0x876543210), (132, 38, 0x876543120), (134, 25, 0x786543210), (136, 39, 0x876543210), (144, 39, 0x876534210), (152, 7, 0x578604213), (160, 40, 0x876543210), (162, 15, 0x478652301), (164, 15, 0x478651302)],
  [(1, 41, 0x876543210), (2, 41, 0x867452301), (4, 41, 0x867451302), (6, 42, 0x876543210), (8, 41, 0x876540213), (9, 42, 0x867452301), (16, 43, 0x876543210), (17, 44, 0x876543210), (24, 44, 0x876540213), (25, 45, 0x876543210), (32, 43, 0x867452301), (34, 44, 0x867452301), (36, 44, 0x867451302), (38, 45, 0x867452301), (64, 43, 0x854763210), (65, 44, 0x854763210), (72, 44, 0x854760213), (73, 45, 0x854763210), (80, 46, 0x876543210), (81, 47, 0x876543210), (88, 47, 0x876540213), (96, 48, 0x876543210), (128, 43, 0x845672301), (130, 44, 0x845672301), (132, 44, 0x845671302), (134, 45, 0x845672301), (144, 48, 0x854763210), (160, 46, 0x867452301), (162, 47, 0x867452301), (164, 47, 0x867451302)],
  [(6, 23, 0x786543210), (9, 29, 0x786543210), (17, 29, 0x786534210), (24, 29, 0x786504213), (34, 33, 0x786543210), (36, 33, 0x786543120), (65, 37, 0x786543210), (72, 37, 0x786540213), (80, 37, 0x786530214), (96, 49, 0x876543210), (129, 50, 0x876543210), (130, 51, 0x876543210), (132, 51, 0x876543120), (134, 9, 0x475863210), (136, 50, 0x876540213), (137, 7, 0x476852301), (144, 50, 0x876530214), (145, 7, 0x376852401), (152, 7, 0x76852431)],
  [],
  [(130, 52, 0x876543210), (132, 52, 0x876543120), (136, 53, 0x876543210), (144, 53, 0x876534210), (160, 52, 0x876243150), (192, 52, 0x875243160)],
  [(129, 52, 0x786543210), (132, 54, 0x876543210), (136, 52, 0x786540213), (144, 52, 0x786530214), (160, 54, 0x876243510), (192, 54, 0x875243610)],
  [(1, 55, 0x876543210), (2, 56, 0x876543210), (4, 56, 0x876543120), (6, 57, 0x876543210), (8, 55, 0x876540213), (9, 58, 0x876543210), (16, 55, 0x876530214), (17, 58, 0x876534210), (24, 58, 0x876504213), (32, 59, 0x876543210), (34, 60, 0x876543210), (36, 60, 0x876543120), (64, 59, 0x875643210), (66, 60, 0x875643210), (68, 60, 0x875643120), (96, 61, 0x876543210), (128, 62, 0x876543210), (129, 63, 0x876543210), (136, 63, 0x876540213), (137, 45, 0x687543210), (144, 63, 0x876530214), (145, 45, 0x687534210), (152, 45, 0x687504213), (160, 64, 0x876543210), (192, 64, 0x875643210), (224, 65, 0x876543210)],
  [(1, 66, 0x876543210), (2, 67, 0x876543210), (4, 67, 0x876543120), (6, 58, 0x786543210), (8, 66, 0x876540213), (9, 68, 0x876543210), (16, 69, 0x876543210), (17, 70, 0x876543210), (24, 70, 0x876540213), (32, 67, 0x876243150), (34, 58, 0x786243510), (36, 58, 0x786143520), (64, 67, 0x875243160), (66, 58, 0x785243610), (68, 58, 0x785143620), (96, 58, 0x782143650), (128, 71, 0x876543210), (130, 72, 0x876543210), (132, 72, 0x876543120), (134, 45, 0x678543210), (144, 73, 0x876543210), (160, 72, 0x876243150), (162, 45, 0x678243510), (164, 45, 0x678143520), (192, 72, 0x875243160), (194, 45, 0x578243610), (196, 45, 0x578143620), (224, 45, 0x278143650)],
  [(0, 74, 0x876543210), (1, 75, 0x876543210), (2, 76, 0x876543210), (4, 76, 0x876543120), (6, 77, 0x876543210), (8, 75, 0x876540213), (9, 78, 0x876543210), (16, 75, 0x876530214), (17, 78, 0x876534210), (24, 78, 0x876504213), (25, 79, 0x876543210), (32, 76, 0x876243150), (34, 77, 0x876243510), (36, 77, 0x876143520), (38, 80, 0x876543210), (64, 76, 0x875243160), (66, 77, 0x875243610), (68, 77, 0x875143620), (70, 80, 0x875643210), (96, 77, 0x872143650), (98, 80, 0x872643510), (100, 80, 0x871643520), (128, 76, 0x865243170), (130, 77, 0x865243710), (132, 77, 0x865143720), (134, 80, 0x865743210), (160, 77, 0x862143750), (162, 80, 0x862743510), (164, 80, 0x861743520), (192, 77, 0x852143760), (194, 80, 0x852743610), (196, 80, 0x851743620), (224, 80, 0x821743650)],
  [(0, 81, 0x876543210), (1, 82, 0x876543210), (2, 82, 0x867452301), (4, 82, 0x867451302), (6, 83, 0x876543210), (8, 82, 0x876540213), (9, 83, 0x867452301), (16, 82, 0x876530214), (17, 83, 0x867352401), (24, 83, 0x867052431), (25, 80, 0x786543210), (32, 82, 0x867421305), (34, 83, 0x876243510), (36, 83, 0x876143520), (38, 80, 0x687452301), (64, 84, 0x876543210), (66, 85, 0x876543210), (68, 85, 0x876543120), (70, 86, 0x876543210), (96, 85, 0x876243150), (98, 86, 0x876243510), (100, 86, 0x876143520), (128, 84, 0x867452301), (129, 85, 0x867452301), (136, 85, 0x867452031), (137, 86, 0x867452301), (144, 85, 0x867352041), (145, 86, 0x867352401), (152, 86, 0x867052431), (192, 87, 0x876543210)],
  [(0, 88, 0x876543210), (1, 89, 0x876543210), (2, 89, 0x867452301), (4, 89, 0x867451302), (6, 90, 0x876543210), (8, 89, 0x876540213), (9, 90, 0x867452301), (16, 89, 0x876530214), (17, 90, 0x867352401), (24, 90, 0x867052431), (25, 91, 0x876543210), (32, 89, 0x867421305), (34, 90, 0x876243510), (36, 90, 0x876143520), (38, 91, 0x867452301), (64, 89, 0x857421306), (66, 90, 0x875243610), (68, 90, 0x875143620), (70, 91, 0x857462301), (96, 90, 0x872143650), (98, 91, 0x827465301), (100, 91, 0x817465302), (102, 92, 0x876543210), (128, 89, 0x846530217), (129, 90, 0x864352701), (136, 90, 0x864052731), (137, 91, 0x846573210), (144, 90, 0x863052741), (145, 91, 0x836574210), (152, 91, 0x806574213), (153, 92, 0x867452301)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_use_5 {begin count : ℕ}
    (h : checksLayerWindow 8 15 masks8_5 masks9_5 bridge9_5 begin count = true)
    (i : Fin masks8_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 8 15 masks8_5[i.val] masks9_5 (bridge9_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_0_5 : checksLayerWindow 8 15 masks8_5 masks9_5 bridge9_5 0 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_1_5 : checksLayerWindow 8 15 masks8_5 masks9_5 bridge9_5 16 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_2_5 : checksLayerWindow 8 15 masks8_5 masks9_5 bridge9_5 32 5 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_5 : checksLayer 8 15 masks8_5 masks9_5 bridge9_5 := by
  intro i
  have hi : i.val < 37 := i.isLt
  by_cases h16 : i.val < 16
  · exact checked9_use_5 checked9_0_5 i ⟨by omega, by omega⟩
  · by_cases h32 : i.val < 32
    · exact checked9_use_5 checked9_1_5 i ⟨by omega, by omega⟩
    · exact checked9_use_5 checked9_2_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covered9_5 : Covers 9 15 masks9_5.toList :=
  checked_layer_indexed (n := 8) (lower := 15) (by decide) covered8_5 checked9_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def masks10 : Array ℕ := #[
 0x2929e049b13,0x3129e049b13,0x4629e049b13,0x2916d0a4873,0x5229e049b13,0x7029e049b13,0x10629e049b13,0x11229e049b13,0x1616d0a4873,0x6816d0a4873,
 0x8616d0a4873,0x10916d0a4873,0x18116d0a4873,0x19e022499b3,0x29e022499b3,0x38e022499b3,0x46e022499b3,0xc2e022499b3,0xe0e022499b3,0x106e022499b3,
 0x109e022499b3,0x19c260499b3,0x46c260499b3,0xc2c260499b3,0x109c260499b3,0x111c260499b3,0x10906e0499b3,0x11106e0499b3,0x13009e0499b3,0x12811e0499b3,
 0x14209e0499b3,0x15009e0499b3,0x14211e0499b3,0x619e0499b3,0x919e0499b3,0x1119e0499b3,0x1919e0499b3,0x2119e0499b3,0x2919e0499b3,0x3019e0499b3,
 0x3119e0499b3,0x4219e0499b3,0x4619e0499b3,0x5019e0499b3,0x6019e0499b3,0x7019e0499b3,0x8119e0499b3,0x8219e0499b3,0x8619e0499b3,0x8919e0499b3,
 0x10219e0499b3,0x10619e0499b3,0x12019e0499b3,0x14019e0499b3,0x14219e0499b3,0x16019e0499b3,0x18019e0499b3,0x18219e0499b3,0x18142e0499b3,0x646e0499b3,
 0x946e0499b3,0x1146e0499b3,0x3046e0499b3,0x4246e0499b3,0x4646e0499b3,0x5046e0499b3,0x7046e0499b3,0x8146e0499b3,0x8246e0499b3,0x8646e0499b3,
 0x10946e0499b3,0x18150e0499b3,0x670e0499b3,0x970e0499b3,0x1170e0499b3,0x4270e0499b3,0x8170e0499b3,0x8970e0499b3,0x18970e0499b3,0x19864c48a5b3,
 0x19c4448a5b3,0x26c4448a5b3,0x89c4448a5b3,0x98c4448a5b3,0x10906c48a5b3,0x11806c48a5b3,0x18106c48a5b3,0x12418c48a5b3,0x619c48a5b3,0x919c48a5b3,
 0x1819c48a5b3,0x1919c48a5b3,0x2219c48a5b3,0x2419c48a5b3,0x2619c48a5b3,0x3019c48a5b3,0x6019c48a5b3,0x6219c48a5b3,0x6419c48a5b3,0x8119c48a5b3,
 0x8419c48a5b3,0x8819c48a5b3,0x8919c48a5b3,0x9819c48a5b3,0x10419c48a5b3,0x10619c48a5b3,0x12419c48a5b3,0x664c48a5b3,0x964c48a5b3,0x1864c48a5b3,
 0x3064c48a5b3,0x9864c48a5b3,0x19c161825b3,0x26c161825b3,0x1c0060c365b3,0x6c10c365b3,0x9c10c365b3,0x18c10c365b3,0x19c10c365b3,0x22c10c365b3,
 0x26c10c365b3,0x48c10c365b3,0x49c10c365b3,0x58c10c365b3,0x60c10c365b3,0x120c10c365b3,0x1a05012365b3,0x1906012365b3,0x1824182365b3,0x60692365b3,
 0x90692365b3,0x110692365b3,0x220692365b3,0x500692365b3,0x600692365b3,0xa00692365b3,0x1010692365b3,0x1090692365b3,0x1100692365b3,0x1200692365b3,
 0x111192365b3,0x181192365b3,0x221192365b3,0x411192365b3,0x481192365b3,0x501192365b3,0x601192365b3,0x821192365b3,0x901192365b3,0xa01192365b3,
 0x1021192365b3,0x1081192365b3,0x1201192365b3,0x1221192365b3,0x1401192365b3,0x1801192365b3,0x11992365b3,0x21992365b3,0x61992365b3,0x91992365b3,
 0x101992365b3,0x111992365b3,0x191992365b3,0x201992365b3,0x221992365b3,0x261992365b3,0x401992365b3,0x411992365b3,0x491992365b3,0x501992365b3,
 0x511992365b3,0x601992365b3,0x801992365b3,0x821992365b3,0x861992365b3,0x901992365b3,0xa01992365b3,0xa21992365b3,0x1201992365b3,0x1221992365b3,
 0x1601992365b3,0x1a01992365b3,0x505092365b3,0x605092365b3,0xa05092365b3,0x906092365b3,0x1015092365b3,0x1025092365b3,0x1205092365b3,0x1a05092365b3,
 0x1906092365b3,0x15192365b3,0x25192365b3,0x65192365b3,0x85192365b3,0x95192365b3,0x185192365b3,0x205192365b3,0x225192365b3,0x585192365b3,
 0x605192365b3,0xa05192365b3,0xa25192365b3,0x1a05192365b3,0x1a25192365b3,0x606092365b3,0x1016092365b3,0x1106092365b3,0x6060cce5b3,0x9060cce5b3,
 0x22060cce5b3,0x60060cce5b3,0x81060cce5b3,0xa0060cce5b3,0x180060cce5b3,0x9090cce5b3,0x11090cce5b3,0x22090cce5b3,0x60090cce5b3,0x81090cce5b3,
 0x90090cce5b3,0xa0090cce5b3,0x102090cce5b3,0x110090cce5b3,0x120090cce5b3,0x180090cce5b3,0x24220cce5b3,0x42220cce5b3,0x44220cce5b3,0x81220cce5b3,
 0xa0220cce5b3,0xc0220cce5b3,0x180220cce5b3,0x1c0220cce5b3,0x81600cce5b3,0xa0600cce5b3,0x180600cce5b3,0x181600cce5b3,0x81810cce5b3,0x88810cce5b3,
 0xa0810cce5b3,0x102810cce5b3,0x108810cce5b3,0x120810cce5b3,0xa0a00cce5b3,0xc0a00cce5b3,0x101a00cce5b3,0x102a00cce5b3,0x140a00cce5b3,0x1e00cce5b3,
 0x2e00cce5b3,0x6e00cce5b3,0x9e00cce5b3,0x19e00cce5b3,0x22e00cce5b3,0x26e00cce5b3,0x80e00cce5b3,0x81e00cce5b3,0xa0e00cce5b3,0xe0e00cce5b3,
 0x90912ce5b3,0x110912ce5b3,0x820912ce5b3,0x900912ce5b3,0x1800912ce5b3,0x181112ce5b3,0x821112ce5b3,0x901112ce5b3,0x1801112ce5b3,0x828212ce5b3,
 0x848212ce5b3,0x908212ce5b3,0x1018212ce5b3,0x1048212ce5b3,0x1108212ce5b3,0x909012ce5b3,0x1019012ce5b3,0x1029012ce5b3,0x1020132ce5b3,0x1080132ce5b3,
 0x1040232ce5b3,0x10632ce5b3,0x20632ce5b3,0x60632ce5b3,0x90632ce5b3,0x200632ce5b3,0x220632ce5b3,0x600632ce5b3,0x1000632ce5b3,0x1010632ce5b3,
 0x1200632ce5b3,0x10932ce5b3,0x20932ce5b3,0x90932ce5b3,0x100932ce5b3,0x110932ce5b3,0x1000932ce5b3,0x1020932ce5b3,0x1100932ce5b3,0x1932ce5b3,
 0x11932ce5b3,0x21932ce5b3,0x61932ce5b3,0x91932ce5b3,0x191932ce5b3,0x261932ce5b3,0x2632ce5b3,0x12632ce5b3,0x22632ce5b3,0x62632ce5b3,
 0x92632ce5b3,0x262632ce5b3,0x402632ce5b3,0x422632ce5b3,0x462632ce5b3,0xc02632ce5b3,0xc22632ce5b3,0x1002632ce5b3,0x1012632ce5b3,0x1092632ce5b3,
 0x1402632ce5b3,0x1c02632ce5b3,0x102014cce5b3,0x108014cce5b3,0x140014cce5b3,0x180014cce5b3,0x1064cce5b3,0x2064cce5b3,0x6064cce5b3,0x9064cce5b3,
 0x20064cce5b3,0x22064cce5b3,0x40064cce5b3,0x42064cce5b3,0x60064cce5b3,0x80064cce5b3,0x81064cce5b3,0xc0064cce5b3,0x100064cce5b3,0x101064cce5b3,
 0x120064cce5b3,0x140064cce5b3,0x180064cce5b3,0x1c0064cce5b3,0x180404cce5b3,0x1424cce5b3,0x2424cce5b3,0x4424cce5b3,0x40424cce5b3,0x42424cce5b3,
 0x44424cce5b3,0x80424cce5b3,0x81424cce5b3,0xc0424cce5b3,0x100424cce5b3,0x101424cce5b3,0x104424cce5b3,0x180424cce5b3,0x181424cce5b3,0x464cce5b3,
 0x1464cce5b3,0x2464cce5b3,0x6464cce5b3,0x9464cce5b3,0x20464cce5b3,0x22464cce5b3,0x60464cce5b3,0x62464cce5b3,0x80464cce5b3,0x81464cce5b3,
 0x89464cce5b3,0xc0464cce5b3,0x180464cce5b3,0x181464cce5b3,0x189464cce5b3,0x1c04cce5b3,0x40c04cce5b3,0xc0c04cce5b3,0x100c04cce5b3,0x101c04cce5b3,
 0x101ccce5b3,0x201ccce5b3,0x801ccce5b3,0x10001ccce5b3,0x10201ccce5b3,0x10801ccce5b3,0x6ccce5b3,0x106ccce5b3,0x206ccce5b3,0x606ccce5b3,
 0x906ccce5b3,0x2006ccce5b3,0x2206ccce5b3,0x6006ccce5b3,0x10006ccce5b3,0x10106ccce5b3,0x10906ccce5b3,0x12006ccce5b3,0x16006ccce5b3,0x19ccce5b3,
 0x119ccce5b3,0x219ccce5b3,0x619ccce5b3,0x919ccce5b3,0x1919ccce5b3,0x2619ccce5b3,0x8019ccce5b3,0x8119ccce5b3,0x8919ccce5b3,0x10019ccce5b3,
 0x10219ccce5b3,0x10619ccce5b3,0x12619ccce5b3,0x18019ccce5b3,0x66ccce5b3,0x166ccce5b3,0x266ccce5b3,0x666ccce5b3,0x966ccce5b3,0x1966ccce5b3,
 0x2666ccce5b3,0x6666ccce5b3,0x9966ccce5b3,0x19966ccce5b3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge10Part0 : Array (List Witness) := #[
  [(41, 0, 0x9876543210), (49, 1, 0x9876543210), (70, 2, 0x9876543210), (82, 4, 0x9876543210), (112, 5, 0x9876543210), (134, 4, 0x9842375610), (137, 1, 0x9842375610), (140, 5, 0x9842375610), (262, 6, 0x9876543210), (274, 7, 0x9876543210), (322, 6, 0x9842375610), (324, 2, 0x9176543280), (336, 4, 0x9176543280), (386, 7, 0x9842375610), (388, 4, 0x9142375680)],
  [(22, 8, 0x9876543210), (41, 3, 0x9876543210), (73, 3, 0x9875643120), (97, 3, 0x9873625140), (104, 9, 0x9876543210), (134, 10, 0x9876543210), (146, 10, 0x9876325410), (148, 10, 0x9875316420), (265, 11, 0x9876543210), (289, 11, 0x9876325410), (296, 3, 0x9076543218), (321, 11, 0x9875316420), (328, 3, 0x9075643128), (352, 3, 0x9073625148), (385, 12, 0x9876543210)],
  [(25, 13, 0x9876543210), (41, 14, 0x9876543210), (49, 14, 0x9867534210), (56, 15, 0x9876543210), (70, 16, 0x9876543210), (112, 7, 0x3287560914), (134, 16, 0x9867534210), (168, 7, 0x4286570913), (194, 17, 0x9876543210), (196, 17, 0x9876543120), (224, 18, 0x9876543210), (262, 19, 0x9876543210), (265, 20, 0x9876543210), (273, 20, 0x9867534210), (280, 12, 0x5289746301)],
  [(25, 21, 0x9876543210), (41, 21, 0x9876453210), (49, 21, 0x9867305214), (56, 21, 0x9867035214), (70, 22, 0x9876543210), (112, 20, 0x3680972541), (134, 22, 0x9867305214), (137, 20, 0x5784962301), (194, 23, 0x9876543210), (196, 10, 0x5379864210), (265, 24, 0x9876543210), (273, 25, 0x9876543210), (280, 25, 0x9876540213), (289, 25, 0x9876453210), (296, 25, 0x9876450213), (304, 24, 0x9867305214)],
  [(265, 26, 0x9876543210), (273, 27, 0x9876543210), (280, 27, 0x9876540213), (289, 27, 0x9876453210), (296, 27, 0x9876450213), (304, 26, 0x9867305214), (336, 19, 0x3697085214), (352, 19, 0x3697084215), (385, 19, 0x5796483210), (392, 19, 0x5796480213)],
  [(262, 26, 0x8976543210), (304, 28, 0x9876543210), (322, 30, 0x9876543210), (324, 30, 0x9876543120), (336, 31, 0x9876543210), (352, 31, 0x9876453210), (386, 20, 0x5794682301), (388, 20, 0x5794681302)],
  [(262, 27, 0x8976543210), (296, 29, 0x9876543210), (322, 32, 0x9876543210), (324, 32, 0x9876543120), (352, 7, 0x3298560714), (386, 32, 0x9867305214), (388, 32, 0x9867305124), (392, 7, 0x5298374610)],
  [(6, 33, 0x9876543210), (9, 34, 0x9876543210), (17, 35, 0x9876543210), (24, 35, 0x9876540213), (25, 36, 0x9876543210), (33, 37, 0x9876543210), (40, 37, 0x9876540213), (41, 38, 0x9876543210), (48, 39, 0x9876543210), (49, 40, 0x9876543210), (56, 40, 0x9876540213), (66, 41, 0x9876543210), (68, 41, 0x9876543120), (70, 42, 0x9876543210), (80, 43, 0x9876543210), (96, 44, 0x9876543210), (112, 45, 0x9876543210), (129, 46, 0x9876543210), (130, 47, 0x9876543210), (132, 47, 0x9876543120), (134, 48, 0x9876543210), (136, 46, 0x9876540213), (137, 49, 0x9876543210), (258, 50, 0x9876543210), (260, 50, 0x9876543120), (262, 51, 0x9876543210), (288, 52, 0x9876543210), (320, 53, 0x9876543210), (322, 54, 0x9876543210), (324, 54, 0x9876543120), (352, 55, 0x9876543210), (384, 56, 0x9876543210), (386, 57, 0x9876543210), (388, 57, 0x9876543120)],
  [(265, 30, 0x8976543210), (273, 32, 0x8976543210), (280, 32, 0x8976540213), (289, 32, 0x8976453210), (296, 32, 0x8976450213), (304, 20, 0x3680792541), (385, 58, 0x9876543210), (388, 1, 0x5398276401), (392, 58, 0x9876540213)],
  [(6, 59, 0x9876543210), (9, 60, 0x9876543210), (17, 61, 0x9876543210), (24, 61, 0x9876540213), (25, 42, 0x8976543210), (33, 61, 0x9876453210), (40, 61, 0x9876450213), (41, 42, 0x8976453210), (48, 62, 0x9876543210), (49, 48, 0x8967305214), (56, 48, 0x8967035214), (66, 63, 0x9876543210), (68, 63, 0x9876543120), (70, 64, 0x9876543210), (80, 65, 0x9876543210), (96, 65, 0x9876453210), (112, 66, 0x9876543210), (129, 67, 0x9876543210), (130, 68, 0x9876543210), (132, 68, 0x9876543120), (134, 69, 0x9876543210), (136, 67, 0x9876540213), (137, 49, 0x5874962301), (257, 60, 0x9376548210), (264, 60, 0x9076548213), (265, 70, 0x9876543210), (272, 61, 0x9376540218), (273, 42, 0x3976548210), (280, 42, 0x976548213), (288, 61, 0x9376450218), (289, 42, 0x3976458210), (296, 42, 0x976458213), (304, 48, 0x3967085214), (384, 67, 0x9376540218), (385, 49, 0x5374962801), (392, 49, 0x5074962831)],
  [(262, 19, 0x3687095214), (265, 31, 0x8976543210), (289, 7, 0x3289460715), (296, 7, 0x289463715), (385, 71, 0x9876543210), (386, 58, 0x8967305214), (388, 58, 0x8967305124), (392, 71, 0x9876540213)],
  [(6, 72, 0x9876543210), (9, 73, 0x9876543210), (17, 74, 0x9876543210), (24, 74, 0x9876540213), (25, 45, 0x8976543210), (33, 74, 0x9876453210), (40, 74, 0x9876450213), (41, 45, 0x8976453210), (48, 72, 0x9306218547), (49, 49, 0x8967305214), (56, 49, 0x8967035214), (66, 75, 0x9876543210), (68, 75, 0x9876543120), (70, 66, 0x8976543210), (80, 75, 0x9306218547), (96, 75, 0x9306218457), (112, 66, 0x3906218547), (129, 76, 0x9876543210), (130, 74, 0x9306218547), (132, 74, 0x9306128547), (134, 49, 0x3960872541), (136, 76, 0x9876540213), (137, 77, 0x9876543210), (257, 76, 0x9786543210), (258, 74, 0x9306217548), (260, 74, 0x9306127548), (262, 49, 0x3960782541), (264, 76, 0x9786540213), (265, 77, 0x9786543210), (384, 73, 0x9306218547), (385, 77, 0x3960872541), (386, 45, 0x3906218547), (388, 45, 0x3906128547), (392, 77, 0x9036218547), (393, 78, 0x9876543210)],
  [(25, 80, 0x9876543210), (38, 81, 0x9876543210), (70, 81, 0x9785634120), (98, 17, 0x4862793510), (100, 17, 0x3751894620), (137, 82, 0x9876543210), (145, 32, 0x5387629401), (152, 83, 0x9876543210), (196, 58, 0x5371984620), (200, 4, 0x5493671802), (265, 32, 0x6478519302), (273, 82, 0x9785634120), (280, 83, 0x9785634120), (290, 58, 0x6482973510), (304, 4, 0x6394582701)],
  [(265, 84, 0x9876543210), (273, 84, 0x9875634210), (280, 85, 0x9876543210), (304, 32, 0x7695843210), (328, 32, 0x7596834210), (352, 17, 0x7965843210), (385, 86, 0x9876543210), (392, 25, 0x5796834210), (400, 25, 0x6795843210)],
  [(262, 85, 0x8976543210), (290, 25, 0x2486937510), (292, 87, 0x9876543210), (322, 25, 0x2385947610), (324, 87, 0x9875634210), (352, 3, 0x2789463510), (385, 17, 0x2843965701), (388, 83, 0x6978540213)],
  [(6, 88, 0x9876543210), (9, 89, 0x9876543210), (17, 89, 0x9875634210), (24, 90, 0x9876543210), (25, 91, 0x9876543210), (34, 92, 0x9876543210), (36, 93, 0x9876543210), (38, 94, 0x9876543210), (48, 95, 0x9876543210), (66, 92, 0x9875634210), (68, 93, 0x9875634210), (70, 94, 0x9875634210), (72, 95, 0x9875634210), (96, 96, 0x9876543210), (98, 97, 0x9876543210), (100, 98, 0x9876543210), (129, 99, 0x9876543210), (132, 100, 0x9876543210), (136, 101, 0x9876543210), (137, 102, 0x9876543210), (144, 101, 0x9875634210), (145, 102, 0x9875634210), (152, 103, 0x9876543210), (258, 88, 0x9276543810), (260, 104, 0x9876543210), (262, 105, 0x9876543210), (288, 93, 0x9276543810), (290, 94, 0x9276543810), (292, 106, 0x9876543210), (320, 93, 0x9275634810), (322, 94, 0x9275634810), (324, 106, 0x9875634210), (352, 98, 0x9276543810), (384, 100, 0x9276543810), (388, 57, 0x6479518302)],
  [(262, 32, 0x7685943210), (265, 32, 0x6784952301), (322, 32, 0x3285947610), (324, 83, 0x7859361402), (328, 2, 0x7285493610), (385, 32, 0x2384956701), (388, 2, 0x3685497210), (392, 83, 0x6849270513)],
  [(6, 107, 0x9876543210), (9, 108, 0x9876543210), (17, 108, 0x9875634210), (24, 109, 0x9876543210), (25, 98, 0x8976543210), (34, 107, 0x9846273510), (36, 107, 0x9746183520), (38, 103, 0x8967452301), (48, 110, 0x9876543210), (66, 107, 0x9835274610), (68, 107, 0x9735184620), (70, 103, 0x8957362401), (72, 110, 0x9875634210), (96, 107, 0x9432187650), (98, 103, 0x8924365701), (100, 103, 0x7914365802), (129, 108, 0x9842637510), (132, 110, 0x9846273510), (136, 109, 0x9846273510), (137, 98, 0x8946273510), (144, 109, 0x9835274610), (145, 98, 0x8935274610), (152, 111, 0x9876543210), (257, 108, 0x9741638520), (258, 110, 0x9746183520), (264, 109, 0x9746183520), (265, 98, 0x7946183520), (272, 109, 0x9735184620), (273, 98, 0x7935184620), (280, 111, 0x9786543120), (384, 109, 0x9432187650), (385, 98, 0x4932187650), (392, 111, 0x9486273150), (400, 111, 0x9385274160), (408, 79, 0x9876543210)],
  [(25, 112, 0x9876543210), (38, 113, 0x9876543210), (70, 71, 0x8765943210), (73, 58, 0x7846219305), (134, 71, 0x8675943210), (137, 58, 0x6847219305), (193, 113, 0x9321048765), (194, 71, 0x3210948765), (196, 71, 0x3120948765), (200, 18, 0x2130498765), (262, 18, 0x7685493210), (280, 5, 0x7265480913), (290, 58, 0x2341769850), (292, 58, 0x1342769850), (304, 112, 0x9321048765)],
  [(448, 114, 0x9876543210)],
  [(448, 26, 0x5498763210)],
  [(448, 22, 0x4895763210)],
  [(392, 27, 0x5498736210), (400, 27, 0x5398746210), (416, 16, 0x4985763210)],
  [(385, 16, 0x4895673210), (392, 16, 0x4895670213), (400, 16, 0x3895670214)],
  [(262, 114, 0x8976543210), (265, 26, 0x5489763210), (273, 26, 0x5389764210), (280, 26, 0x5089764213), (290, 22, 0x4985763210), (292, 22, 0x4985763120)],
  [(6, 115, 0x9876543210), (9, 116, 0x9876543210), (17, 116, 0x9876534210), (24, 117, 0x9876543210), (25, 118, 0x9876543210), (34, 119, 0x9876543210), (36, 119, 0x9876543120), (38, 120, 0x9876543210), (65, 116, 0x9543876210), (72, 121, 0x9876543210), (73, 122, 0x9876543210), (80, 121, 0x9876534210), (81, 122, 0x9876534210), (88, 123, 0x9876543210), (96, 124, 0x9876543210), (129, 116, 0x9543867210), (136, 121, 0x9867543210), (137, 122, 0x9867543210), (144, 121, 0x9867534210), (145, 122, 0x9867534210), (152, 123, 0x9867543210), (160, 124, 0x9867543210), (192, 117, 0x9543876210), (193, 118, 0x9543876210), (200, 123, 0x9543876210), (208, 123, 0x9534876210), (224, 48, 0x4859307216), (258, 119, 0x9543876210), (260, 119, 0x9543876120), (262, 120, 0x9543876210), (264, 124, 0x9543876210), (272, 124, 0x9534876210), (280, 48, 0x7589604213), (288, 125, 0x9876543210), (290, 102, 0x7489652301), (292, 102, 0x7489651302)],
  [(448, 13, 0x5987643210)],
  [(386, 84, 0x5498763210), (388, 84, 0x5498763120), (400, 14, 0x5987463210), (416, 21, 0x4896752301)],
  [(386, 21, 0x5987643210), (388, 21, 0x5987643120), (416, 126, 0x9876543210)],
  [(386, 14, 0x4896572301), (388, 14, 0x4896571302), (400, 127, 0x9876543210)],
  [(262, 26, 0x5487963210), (265, 26, 0x4586972301), (273, 13, 0x5897643210), (280, 13, 0x5897640213), (290, 13, 0x4896752301), (292, 13, 0x4896751302)],
  [(448, 8, 0x4398756210)],
  [(388, 81, 0x4978563210), (392, 80, 0x4987652301), (400, 80, 0x3987652401)],
  [(385, 81, 0x4869273510), (388, 0, 0x4386592701), (392, 81, 0x4869270513), (400, 81, 0x3869270514)],
  [(262, 22, 0x4785963210), (265, 13, 0x4876952301), (273, 13, 0x3876952401), (280, 13, 0x876952431), (290, 22, 0x4682973510), (292, 8, 0x4389756210)],
  [(386, 128, 0x9876543210), (388, 128, 0x9876543120), (392, 30, 0x5493872601), (400, 30, 0x5394872601), (416, 24, 0x4593872601)],
  [(386, 85, 0x5498730216), (388, 85, 0x5498730126), (400, 15, 0x5987430216), (416, 11, 0x4298765301)],
  [(386, 82, 0x4859372601), (388, 82, 0x4859371602), (392, 6, 0x4297386510), (400, 6, 0x3297486510)],
  [(265, 84, 0x5487963210), (273, 84, 0x5387964210), (280, 21, 0x5879604213), (292, 81, 0x4897563120), (321, 128, 0x8976543210), (328, 85, 0x5489730216), (336, 85, 0x5389740216), (352, 82, 0x4958372601)],
  [(262, 27, 0x5487936210), (273, 14, 0x5879364210), (290, 80, 0x4879652301), (292, 80, 0x4879651302), (321, 30, 0x5483972601), (336, 15, 0x5897340216), (352, 6, 0x4287396510)],
  [(262, 16, 0x4875963210), (265, 21, 0x4786952301), (273, 21, 0x3786952401), (280, 126, 0x8796504213), (321, 24, 0x4583972601), (328, 11, 0x4289765301), (336, 11, 0x3289765401)],
  [],
  [(6, 129, 0x9876543210), (9, 130, 0x9876543210), (17, 131, 0x9876543210), (24, 131, 0x9876540213), (34, 132, 0x9876543210), (36, 132, 0x9876543120), (65, 131, 0x9854763210), (72, 131, 0x9854760213), (80, 133, 0x9876543210), (96, 134, 0x9876543210), (130, 132, 0x9854763210), (132, 132, 0x9854763120), (144, 134, 0x9854763210), (160, 135, 0x9876543210), (257, 136, 0x9876543210), (264, 136, 0x9876540213), (265, 137, 0x9876543210), (272, 138, 0x9876543210), (273, 122, 0x5984763210), (280, 122, 0x5984760213), (288, 139, 0x9876543210), (320, 138, 0x9854763210), (321, 122, 0x7986543210), (328, 122, 0x7986540213), (336, 123, 0x7986530214), (352, 42, 0x4795863210), (384, 139, 0x9854763210), (400, 42, 0x6597843210), (416, 38, 0x6498752301)],
  [],
  [(6, 131, 0x8976543210), (9, 132, 0x8967452301), (17, 140, 0x9876543210), (24, 141, 0x9876543210), (34, 142, 0x9876543210), (36, 142, 0x9876543120), (65, 143, 0x9876543210), (72, 144, 0x9876543210), (80, 145, 0x9876543210), (96, 146, 0x9876543210), (130, 147, 0x9876543210), (132, 147, 0x9876543120), (144, 148, 0x9876543210), (160, 149, 0x9876543210), (258, 150, 0x9876543210), (260, 150, 0x9876543120), (262, 122, 0x5894763210), (264, 151, 0x9876543210), (288, 152, 0x9876543210), (290, 153, 0x9876543210), (292, 153, 0x9876543120), (320, 154, 0x9876543210), (328, 40, 0x7598634210), (352, 54, 0x7396852401), (384, 155, 0x9876543210), (386, 94, 0x6598743210), (388, 94, 0x6598743120), (416, 106, 0x6298743150)],
  [(1, 156, 0x9876543210), (2, 157, 0x9876543210), (4, 157, 0x9876543120), (6, 158, 0x9876543210), (8, 156, 0x9876540213), (9, 159, 0x9876543210), (16, 160, 0x9876543210), (17, 161, 0x9876543210), (24, 161, 0x9876540213), (25, 162, 0x9876543210), (32, 163, 0x9876543210), (34, 164, 0x9876543210), (36, 164, 0x9876543120), (38, 165, 0x9876543210), (64, 166, 0x9876543210), (65, 167, 0x9876543210), (72, 167, 0x9876540213), (73, 168, 0x9876543210), (80, 169, 0x9876543210), (81, 170, 0x9876543210), (88, 170, 0x9876540213), (96, 171, 0x9876543210), (128, 172, 0x9876543210), (130, 173, 0x9876543210), (132, 173, 0x9876543120), (134, 174, 0x9876543210), (144, 175, 0x9876543210), (160, 176, 0x9876543210), (162, 177, 0x9876543210), (164, 177, 0x9876543120), (256, 163, 0x9576843210), (258, 164, 0x9576843210), (260, 164, 0x9576843120), (262, 165, 0x9576843210), (288, 178, 0x9876543210), (290, 179, 0x9876543210), (292, 179, 0x9876543120), (320, 171, 0x9576843210), (352, 180, 0x9876543210), (384, 176, 0x9576843210), (386, 177, 0x9576843210), (388, 177, 0x9576843120), (416, 181, 0x9876543210)],
  [(6, 133, 0x8976543210), (9, 135, 0x8967452301), (17, 145, 0x8976543210), (24, 145, 0x8976540213), (34, 149, 0x8967452301), (36, 149, 0x8967451302), (65, 145, 0x8954763210), (72, 145, 0x8954760213), (80, 182, 0x9876543210), (96, 183, 0x9876543210), (130, 149, 0x8945672301), (132, 149, 0x8945671302), (144, 183, 0x9854763210), (160, 184, 0x9876543210), (257, 186, 0x9876543210), (258, 187, 0x9876543210), (260, 187, 0x9876543120), (262, 123, 0x7896530214), (264, 186, 0x9876540213), (265, 38, 0x7589643210), (288, 188, 0x9876543210), (290, 106, 0x7389652041), (292, 106, 0x7389651042), (384, 188, 0x9854763210), (386, 106, 0x5389472061), (388, 106, 0x5389471062), (416, 189, 0x9876543210)],
  [(1, 191, 0x9876543210), (2, 192, 0x9876543210), (4, 192, 0x9876543120), (6, 193, 0x9876543210), (8, 194, 0x9876543210), (9, 195, 0x9876543210), (16, 194, 0x9786534210), (17, 195, 0x9786534210), (24, 196, 0x9876543210), (25, 170, 0x8976543210), (32, 197, 0x9876543210), (34, 198, 0x9876543210), (36, 198, 0x9876543120), (38, 177, 0x8967452301), (64, 194, 0x9584736210), (65, 195, 0x9584736210), (72, 196, 0x9854763210), (73, 170, 0x8954763210), (80, 196, 0x9753864210), (81, 170, 0x7953864210), (88, 199, 0x9876543210), (96, 200, 0x9876543210), (128, 197, 0x9854763210), (130, 198, 0x9854763210), (132, 198, 0x9854763120), (134, 177, 0x8945672301), (144, 200, 0x9854763210), (160, 201, 0x9876543210), (162, 202, 0x9876543210), (164, 202, 0x9876543120), (256, 197, 0x9753864210), (258, 198, 0x9753864210), (260, 198, 0x9753864120), (262, 177, 0x7935682401), (264, 200, 0x9753864210), (288, 201, 0x9786534210), (290, 202, 0x9786534210), (292, 202, 0x9786534120), (384, 201, 0x9584736210), (386, 202, 0x9584736210), (388, 202, 0x9584736120), (416, 203, 0x9876543210), (418, 204, 0x9876543210), (420, 204, 0x9876543120)],
  [(6, 134, 0x8976543210), (9, 134, 0x8945672301), (17, 146, 0x8976543210), (24, 146, 0x8976540213), (34, 148, 0x8967452301), (36, 148, 0x8967451302), (65, 148, 0x8954763210), (72, 148, 0x8954760213), (80, 183, 0x8976543210), (96, 205, 0x9876543210), (130, 146, 0x8945672301), (132, 146, 0x8945671302), (144, 185, 0x9876543210), (160, 183, 0x8945672301), (257, 206, 0x9876543210), (258, 206, 0x9845672301), (260, 206, 0x9845671302), (262, 42, 0x4785963210), (264, 206, 0x9876540213), (265, 42, 0x7486952301), (272, 207, 0x9876543210), (273, 54, 0x7386952401), (280, 54, 0x7086952431), (384, 207, 0x9845672301), (386, 54, 0x4285963710), (388, 54, 0x4185963720), (400, 190, 0x9876543210)],
  [(385, 113, 0x4987563210), (386, 112, 0x4987652301), (388, 112, 0x4987651302), (392, 113, 0x4987560213), (400, 113, 0x3987560214)],
  [(262, 16, 0x4785693210), (280, 127, 0x8796504213), (290, 81, 0x4768293510), (292, 81, 0x4768193520), (328, 6, 0x4289076513), (336, 6, 0x3289076514), (352, 113, 0x4897563210)],
  [(265, 14, 0x4786592301), (273, 14, 0x3786592401), (280, 14, 0x786592431), (292, 0, 0x4376581902), (321, 82, 0x4758392601), (328, 82, 0x4758092631), (336, 82, 0x3758092641), (352, 112, 0x4897652301)],
  [],
  [],
  [],
  [],
  [],
  [(6, 208, 0x9876543210), (9, 209, 0x9876543210), (17, 209, 0x9876534210), (24, 209, 0x9876504213), (34, 210, 0x9876543210), (36, 210, 0x9876543120), (66, 210, 0x9875643210), (68, 210, 0x9875643120), (96, 211, 0x9876543210), (129, 212, 0x9876543210), (136, 212, 0x9876540213), (144, 212, 0x9876530214), (160, 213, 0x9876543210), (192, 213, 0x9875643210), (257, 212, 0x9786543210), (264, 212, 0x9786540213), (272, 212, 0x9786530214), (288, 213, 0x9786543210), (320, 213, 0x9785643210), (384, 214, 0x9876543210), (385, 118, 0x6987543210), (392, 118, 0x6987540213), (400, 118, 0x6987530214), (416, 70, 0x6495873210), (448, 70, 0x5496873210)],
  [(6, 209, 0x8976543210), (9, 215, 0x9876543210), (17, 216, 0x9876543210), (24, 216, 0x9876540213), (34, 217, 0x9876543210), (36, 217, 0x9876543120), (66, 217, 0x9875643210), (68, 217, 0x9875643120), (96, 218, 0x9876543210), (129, 219, 0x9876543210), (136, 219, 0x9876540213), (144, 220, 0x9876543210), (160, 221, 0x9876543210), (192, 221, 0x9875643210), (258, 222, 0x9876543210), (260, 222, 0x9876543120), (272, 223, 0x9876543210), (288, 224, 0x9876543210), (320, 224, 0x9875643210), (384, 225, 0x9876543210), (400, 36, 0x6598743210), (416, 51, 0x6497852301), (448, 51, 0x5497862301)],
  [],
  [(6, 210, 0x8976543210), (9, 217, 0x8976543210), (17, 217, 0x8976534210), (24, 217, 0x8976504213), (34, 210, 0x7986243510), (36, 226, 0x9876543210), (66, 227, 0x9876543210), (68, 228, 0x9876543210), (96, 228, 0x9786243510), (129, 229, 0x9876543210), (136, 229, 0x9876540213), (144, 229, 0x9876530214), (160, 230, 0x9876543210), (192, 231, 0x9876543210), (257, 229, 0x9786243510), (260, 230, 0x9786243510), (264, 229, 0x9786240513), (272, 229, 0x9786230514), (320, 231, 0x9786243510), (384, 232, 0x9876543210), (385, 105, 0x6498752301), (392, 105, 0x6498752031), (400, 105, 0x6398752041), (448, 233, 0x9876543210)],
  [(6, 211, 0x8976543210), (9, 218, 0x8976543210), (17, 218, 0x8976534210), (24, 218, 0x8976504213), (34, 228, 0x8796243510), (36, 228, 0x8796143520), (66, 228, 0x8795243610), (68, 228, 0x8795143620), (96, 211, 0x7982143650), (129, 234, 0x9876543210), (136, 234, 0x9876540213), (144, 234, 0x9876530214), (160, 235, 0x9876543210), (192, 235, 0x9875643210), (257, 234, 0x9782143650), (258, 235, 0x9782143650), (260, 235, 0x9781243650), (264, 234, 0x9782140653), (272, 234, 0x9782130654), (384, 236, 0x9876543210), (385, 237, 0x9876543210), (392, 237, 0x9876540213), (400, 237, 0x9876530214)],
  [],
  [(6, 212, 0x8976543210), (9, 219, 0x8976543210), (17, 219, 0x8976534210), (24, 220, 0x8976504213), (34, 229, 0x8976543210), (36, 229, 0x8976543120), (66, 229, 0x8975643210), (68, 229, 0x8975643120), (96, 234, 0x8976543210), (129, 238, 0x9876543210), (136, 239, 0x9876543210), (144, 239, 0x9876534210), (160, 240, 0x9876543210), (192, 240, 0x9875643210), (258, 241, 0x9876543210), (260, 241, 0x9876543120), (262, 118, 0x6897543210), (264, 242, 0x9876543210), (272, 242, 0x9876534210), (280, 36, 0x6589704213), (288, 243, 0x9876543210), (290, 105, 0x6489752301), (292, 105, 0x6489751302), (320, 243, 0x9875643210), (322, 105, 0x5489762301), (324, 105, 0x5489761302), (352, 237, 0x8976543210)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge10Part1 : Array (List Witness) := #[
  [(6, 213, 0x8976543210), (9, 221, 0x8976543210), (17, 221, 0x8976534210), (24, 221, 0x8976504213), (34, 230, 0x8976543210), (36, 230, 0x8976543120), (66, 231, 0x8975643210), (68, 231, 0x8975643120), (96, 235, 0x8976543210), (129, 240, 0x8976543210), (136, 240, 0x8976540213), (144, 240, 0x8976530214), (160, 244, 0x9876543210), (192, 245, 0x9876543210), (257, 246, 0x9876543210), (258, 247, 0x9876543210), (260, 247, 0x9876543120), (262, 70, 0x6485973210), (264, 246, 0x9876540213), (265, 51, 0x6487952301), (272, 246, 0x9876530214), (273, 51, 0x6387952401), (280, 51, 0x6087952431), (320, 248, 0x9876543210), (322, 233, 0x8975643210), (324, 233, 0x8975643120)],
  [(1, 249, 0x9876543210), (2, 250, 0x9876543210), (4, 250, 0x9876543120), (6, 251, 0x9876543210), (8, 249, 0x9876540213), (9, 252, 0x9876543210), (16, 249, 0x9876530214), (17, 252, 0x9876534210), (24, 252, 0x9876504213), (25, 253, 0x9876543210), (32, 250, 0x9782143650), (34, 254, 0x9876543210), (36, 254, 0x9876543120), (38, 255, 0x9876543210), (64, 250, 0x9782143560), (66, 254, 0x9875643210), (68, 254, 0x9875643120), (70, 255, 0x9875643210), (96, 251, 0x9782143650), (98, 255, 0x9782143650), (100, 255, 0x9781243650), (128, 256, 0x9876543210), (129, 257, 0x9876543210), (136, 257, 0x9876540213), (137, 180, 0x8697543210), (144, 257, 0x9876530214), (145, 180, 0x8697534210), (152, 180, 0x8697504213), (160, 258, 0x9876543210), (192, 258, 0x9875643210), (224, 259, 0x9876543210), (256, 256, 0x9782143650), (257, 257, 0x9782143650), (258, 258, 0x9782143650), (260, 258, 0x9781243650), (262, 259, 0x9782143650), (264, 257, 0x9782140653), (265, 180, 0x7298143650), (272, 257, 0x9782130654), (273, 180, 0x7298134650), (280, 180, 0x7298104653)],
  [],
  [],
  [(6, 215, 0x8796543210), (9, 260, 0x9876543210), (17, 261, 0x9876543210), (24, 261, 0x9876540213), (34, 215, 0x8796243510), (36, 215, 0x8796143520), (66, 215, 0x8795243610), (68, 215, 0x8795143620), (96, 215, 0x8792143650), (130, 262, 0x9876543210), (132, 262, 0x9876543120), (144, 263, 0x9876543210), (160, 262, 0x9876243150), (192, 262, 0x9875243160), (258, 262, 0x9786543210), (260, 262, 0x9786543120), (272, 263, 0x9786543210), (288, 262, 0x9786243150), (320, 262, 0x9785243160), (384, 264, 0x9876543210), (386, 120, 0x6987452301), (388, 120, 0x6987451302), (400, 64, 0x6594872301), (416, 120, 0x6987421305), (448, 120, 0x5987421306)],
  [],
  [(6, 216, 0x8796543210), (9, 261, 0x8976543210), (17, 261, 0x7986534210), (24, 265, 0x9876543210), (34, 216, 0x8796243510), (36, 216, 0x8796143520), (66, 216, 0x8795243610), (68, 216, 0x8795143620), (96, 216, 0x8792143650), (130, 266, 0x9876543210), (132, 266, 0x9876543120), (144, 267, 0x9876543210), (160, 266, 0x9876243150), (192, 266, 0x9875243160), (258, 266, 0x9786534210), (260, 266, 0x9786534120), (264, 267, 0x9786534210), (288, 266, 0x9786234150), (320, 266, 0x9785234160), (384, 268, 0x9876543210), (386, 91, 0x6598743210), (388, 91, 0x6598743120), (416, 91, 0x6298743150), (448, 91, 0x5298743160)],
  [],
  [(6, 222, 0x8796543210), (9, 262, 0x8976543210), (17, 266, 0x8976543210), (24, 266, 0x8976540213), (34, 222, 0x8796243510), (36, 224, 0x8796143520), (66, 222, 0x8795243610), (68, 224, 0x8795143620), (96, 224, 0x8792143650), (130, 269, 0x9876543210), (132, 270, 0x9876543210), (144, 271, 0x9876543210), (160, 270, 0x9876243510), (192, 270, 0x9875243610), (257, 272, 0x9876543210), (260, 273, 0x9876543210), (264, 272, 0x9876540213), (265, 120, 0x6897452301), (272, 274, 0x9876543210), (273, 91, 0x6589743210), (280, 91, 0x6589740213), (288, 273, 0x9876243510), (292, 51, 0x6489715302), (320, 273, 0x9875243610), (324, 51, 0x5489716302), (352, 51, 0x2489716305)],
  [(6, 223, 0x8796543210), (9, 263, 0x8976543210), (17, 267, 0x8976543210), (24, 267, 0x8976540213), (34, 223, 0x8796243510), (36, 223, 0x8796143520), (66, 223, 0x8795243610), (68, 223, 0x8795143620), (96, 223, 0x8792143650), (130, 271, 0x8976543210), (132, 271, 0x8976543120), (144, 275, 0x9876543210), (160, 271, 0x8976243150), (192, 271, 0x8975243160), (257, 276, 0x9876543210), (258, 277, 0x9876543210), (260, 277, 0x9876543120), (262, 36, 0x6587943210), (264, 276, 0x9876540213), (265, 64, 0x6584972301), (288, 277, 0x9876243150), (290, 36, 0x6287943510), (292, 36, 0x6187943520), (320, 277, 0x9875243160), (322, 36, 0x5287943610), (324, 36, 0x5187943620), (352, 36, 0x2187943650)],
  [],
  [(258, 278, 0x9876543210), (260, 278, 0x9876543120), (264, 279, 0x9876543210), (272, 279, 0x9876534210), (288, 278, 0x9876243150), (320, 278, 0x9875243160), (384, 278, 0x9865243170)],
  [(257, 278, 0x8976543210), (260, 280, 0x9876543210), (264, 278, 0x8976540213), (272, 278, 0x8976530214), (288, 280, 0x9876243510), (320, 280, 0x9875243610), (384, 280, 0x9865243710)],
  [(1, 281, 0x9876543210), (2, 282, 0x9876543210), (4, 282, 0x9876543120), (6, 283, 0x9876543210), (8, 281, 0x9876540213), (9, 284, 0x9876543210), (16, 281, 0x9876530214), (17, 284, 0x9876534210), (24, 284, 0x9876504213), (32, 285, 0x9876543210), (34, 286, 0x9876543210), (36, 286, 0x9876543120), (64, 285, 0x9875643210), (66, 286, 0x9875643210), (68, 286, 0x9875643120), (96, 287, 0x9876543210), (128, 285, 0x9865743210), (130, 286, 0x9865743210), (132, 286, 0x9865743120), (160, 287, 0x9867543210), (192, 287, 0x9857643210), (256, 288, 0x9876543210), (257, 289, 0x9876543210), (264, 289, 0x9876540213), (265, 162, 0x7698543210), (272, 289, 0x9876530214), (273, 162, 0x7698534210), (280, 162, 0x7698504213), (288, 290, 0x9876543210), (320, 290, 0x9875643210), (352, 253, 0x7986543210), (384, 290, 0x9865743210), (416, 253, 0x6987543210), (448, 253, 0x5987643210)],
  [(1, 291, 0x9876543210), (2, 292, 0x9876543210), (4, 292, 0x9876543120), (6, 284, 0x8976543210), (8, 291, 0x9876540213), (9, 293, 0x9876543210), (16, 294, 0x9876543210), (17, 295, 0x9876543210), (24, 295, 0x9876540213), (32, 292, 0x9876243150), (34, 284, 0x8976243510), (36, 284, 0x8976143520), (64, 292, 0x9875243160), (66, 284, 0x8975243610), (68, 284, 0x8975143620), (96, 284, 0x8972143650), (128, 292, 0x9865243170), (130, 284, 0x8965243710), (132, 284, 0x8965143720), (160, 284, 0x8962143750), (192, 284, 0x8952143760), (256, 296, 0x9876543210), (258, 297, 0x9876543210), (260, 297, 0x9876543120), (262, 162, 0x7689543210), (272, 298, 0x9876543210), (288, 297, 0x9876243150), (290, 162, 0x7689243510), (292, 162, 0x7689143520), (320, 297, 0x9875243160), (322, 162, 0x7589243610), (324, 162, 0x7589143620), (352, 162, 0x7289143650), (384, 297, 0x9865243170), (386, 162, 0x6589243710), (388, 162, 0x6589143720), (416, 162, 0x6289143750), (448, 162, 0x5289143760)],
  [(0, 299, 0x9876543210), (1, 300, 0x9876543210), (2, 301, 0x9876543210), (4, 301, 0x9876543120), (6, 302, 0x9876543210), (8, 300, 0x9876540213), (9, 303, 0x9876543210), (16, 300, 0x9876530214), (17, 303, 0x9876534210), (24, 303, 0x9876504213), (25, 304, 0x9876543210), (32, 301, 0x9876243150), (34, 302, 0x9876243510), (36, 302, 0x9876143520), (38, 305, 0x9876543210), (64, 301, 0x9875243160), (66, 302, 0x9875243610), (68, 302, 0x9875143620), (70, 305, 0x9875643210), (96, 302, 0x9872143650), (98, 305, 0x9872643510), (100, 305, 0x9871643520), (128, 301, 0x9865243170), (130, 302, 0x9865243710), (132, 302, 0x9865143720), (134, 305, 0x9865743210), (160, 302, 0x9862143750), (162, 305, 0x9862743510), (164, 305, 0x9861743520), (192, 302, 0x9852143760), (194, 305, 0x9852743610), (196, 305, 0x9851743620), (224, 305, 0x9821743650), (256, 301, 0x9765243180), (258, 302, 0x9765243810), (260, 302, 0x9765143820), (262, 305, 0x9765843210), (288, 302, 0x9762143850), (290, 305, 0x9762843510), (292, 305, 0x9761843520), (320, 302, 0x9752143860), (322, 305, 0x9752843610), (324, 305, 0x9751843620), (352, 305, 0x9721843650), (384, 302, 0x9652143870), (386, 305, 0x9652843710), (388, 305, 0x9651843720), (416, 305, 0x9621843750), (448, 305, 0x9521843760)],
  [(0, 306, 0x9876543210), (1, 307, 0x9876543210), (2, 308, 0x9876543210), (4, 308, 0x9876543120), (6, 309, 0x9876543210), (8, 307, 0x9876540213), (9, 310, 0x9876543210), (16, 307, 0x9876530214), (17, 310, 0x9876534210), (24, 310, 0x9876504213), (25, 305, 0x8976543210), (32, 308, 0x9876243150), (34, 309, 0x9876243510), (36, 309, 0x9876143520), (38, 311, 0x9876543210), (64, 312, 0x9876543210), (66, 313, 0x9876543210), (68, 313, 0x9876543120), (70, 314, 0x9876543210), (96, 313, 0x9876243150), (98, 314, 0x9876243510), (100, 314, 0x9876143520), (128, 312, 0x9867543210), (130, 313, 0x9867543210), (132, 313, 0x9867543120), (134, 314, 0x9867543210), (160, 313, 0x9867243150), (162, 314, 0x9867243510), (164, 314, 0x9867143520), (192, 315, 0x9876543210), (194, 316, 0x9876543210), (196, 316, 0x9876543120), (224, 316, 0x9876243150), (256, 317, 0x9876543210), (257, 318, 0x9876543210), (264, 318, 0x9876540213), (265, 319, 0x9876543210), (272, 318, 0x9876530214), (273, 319, 0x9876534210), (280, 319, 0x9876504213), (320, 320, 0x9876543210), (384, 320, 0x9867543210), (448, 321, 0x9876543210)],
  [],
  [(258, 322, 0x9876543210), (260, 322, 0x9876543120), (264, 323, 0x9876543210), (272, 323, 0x9876534210), (288, 322, 0x9876243150), (320, 324, 0x9876543210), (384, 325, 0x9876543210)],
  [(1, 326, 0x9876543210), (2, 327, 0x9876543210), (4, 327, 0x9876543120), (6, 328, 0x9876543210), (8, 326, 0x9876540213), (9, 329, 0x9876543210), (16, 326, 0x9876530214), (17, 329, 0x9876534210), (24, 329, 0x9876504213), (32, 330, 0x9876543210), (34, 331, 0x9876543210), (36, 331, 0x9876543120), (64, 332, 0x9876543210), (66, 333, 0x9876543210), (68, 333, 0x9876543120), (96, 334, 0x9876543210), (128, 335, 0x9876543210), (129, 336, 0x9876543210), (136, 336, 0x9876540213), (144, 336, 0x9876530214), (192, 337, 0x9876543210), (256, 338, 0x9876543210), (257, 339, 0x9876543210), (264, 339, 0x9876540213), (265, 165, 0x7698543210), (272, 339, 0x9876530214), (273, 165, 0x7698534210), (280, 165, 0x7698504213), (288, 340, 0x9876543210), (320, 341, 0x9876543210), (352, 255, 0x7986543210), (384, 342, 0x9876543210), (385, 179, 0x6489352701), (392, 179, 0x6489052731), (400, 179, 0x6389052741), (448, 343, 0x9876543210)],
  [(257, 324, 0x8976543210), (258, 325, 0x8967452301), (260, 325, 0x8967451302), (264, 324, 0x8976540213), (272, 324, 0x8976530214), (288, 325, 0x8967421305), (384, 344, 0x9876543210)],
  [(1, 345, 0x9876543210), (2, 346, 0x9876543210), (4, 347, 0x9876543210), (6, 333, 0x8976543210), (8, 345, 0x9876540213), (9, 336, 0x8967452301), (16, 345, 0x9876530214), (17, 336, 0x8967352401), (24, 336, 0x8967052431), (32, 347, 0x9876243510), (34, 333, 0x8976243510), (36, 334, 0x8976143520), (64, 348, 0x9876543210), (66, 349, 0x9876543210), (68, 350, 0x9876543210), (96, 350, 0x9876243510), (128, 351, 0x9876543210), (129, 352, 0x9876543210), (136, 352, 0x8967452031), (144, 352, 0x8967352041), (192, 353, 0x9876543210), (256, 354, 0x9876543210), (257, 355, 0x9876543210), (260, 356, 0x9876543210), (264, 355, 0x9876540213), (265, 179, 0x7598243610), (272, 355, 0x9876530214), (273, 179, 0x7598234610), (280, 179, 0x7598204613), (288, 356, 0x9876243510), (292, 255, 0x7896143520), (384, 357, 0x9876543210), (385, 358, 0x9876543210), (392, 358, 0x8967452031), (400, 358, 0x8967352041)],
  [(0, 359, 0x9876543210), (1, 360, 0x9876543210), (2, 361, 0x9876543210), (4, 361, 0x9876543120), (6, 362, 0x9876543210), (8, 360, 0x9876540213), (9, 363, 0x9876543210), (16, 360, 0x9876530214), (17, 363, 0x9876534210), (24, 363, 0x9876504213), (25, 314, 0x8796543210), (32, 364, 0x9876543210), (34, 365, 0x9876543210), (36, 365, 0x9876543120), (38, 319, 0x8697452301), (64, 364, 0x9785643210), (66, 365, 0x9785643210), (68, 365, 0x9785643120), (70, 319, 0x7598462301), (96, 366, 0x9876543210), (98, 367, 0x9876543210), (100, 367, 0x9876543120), (128, 368, 0x9876543210), (129, 369, 0x9876543210), (136, 369, 0x9876540213), (137, 370, 0x9876543210), (144, 369, 0x9876530214), (145, 370, 0x9876534210), (152, 370, 0x9876504213), (192, 371, 0x9876543210), (256, 368, 0x9785643210), (257, 369, 0x9785643210), (264, 369, 0x9785640213), (265, 370, 0x9785643210), (272, 369, 0x9785630214), (273, 370, 0x9785634210), (280, 370, 0x9785604213), (288, 371, 0x9785643210), (384, 372, 0x9876543210), (385, 373, 0x9876543210), (392, 373, 0x9876540213), (393, 374, 0x9876543210), (400, 373, 0x9876530214), (401, 374, 0x9876534210), (408, 374, 0x9876504213)],
  [(1, 375, 0x9876543210), (2, 375, 0x9867452301), (4, 375, 0x9867451302), (6, 337, 0x8976543210), (8, 375, 0x9876540213), (9, 337, 0x8967452301), (16, 375, 0x9876530214), (17, 337, 0x8967352401), (24, 337, 0x8967052431), (32, 375, 0x9867421305), (34, 337, 0x8976243510), (36, 337, 0x8976143520), (64, 376, 0x9876543210), (66, 353, 0x8976543210), (68, 353, 0x8976543120), (96, 353, 0x8976243150), (128, 376, 0x9867452301), (129, 353, 0x8967452301), (136, 353, 0x8967452031), (144, 353, 0x8967352041), (192, 377, 0x9876543210), (256, 378, 0x9876543210), (257, 379, 0x9876543210), (258, 379, 0x9867452301), (260, 379, 0x9867451302), (262, 343, 0x8976543210), (264, 379, 0x9876540213), (265, 343, 0x8967452301), (272, 379, 0x9876530214), (273, 343, 0x8967352401), (280, 343, 0x8967052431), (288, 379, 0x9867421305), (290, 343, 0x8976243510), (292, 343, 0x8976143520)],
  [],
  [(1, 380, 0x9876543210), (2, 381, 0x9876543210), (4, 381, 0x9876543120), (8, 382, 0x9876543210), (16, 382, 0x9876534210), (32, 381, 0x9876243150), (64, 381, 0x9875243160), (128, 382, 0x9846537210), (256, 383, 0x9876543210), (258, 384, 0x9876543210), (260, 384, 0x9876543120), (264, 385, 0x9876543210), (272, 385, 0x9876534210), (288, 384, 0x9876243150), (320, 384, 0x9875243160), (384, 385, 0x9846537210)],
  [(0, 386, 0x9876543210), (1, 387, 0x9876543210), (2, 388, 0x9876543210), (4, 388, 0x9876543120), (6, 389, 0x9876543210), (8, 387, 0x9876540213), (9, 390, 0x9876543210), (16, 387, 0x9876530214), (17, 390, 0x9876534210), (24, 390, 0x9876504213), (32, 391, 0x9876543210), (34, 392, 0x9876543210), (36, 392, 0x9876543120), (64, 391, 0x9875643210), (66, 392, 0x9875643210), (68, 392, 0x9875643120), (96, 393, 0x9876543210), (128, 387, 0x9846530217), (129, 390, 0x9846537210), (136, 390, 0x9846507213), (144, 390, 0x9836507214), (256, 394, 0x9876543210), (257, 395, 0x9876543210), (264, 395, 0x9876540213), (265, 396, 0x9876543210), (272, 395, 0x9876530214), (273, 396, 0x9876534210), (280, 396, 0x9876504213), (288, 397, 0x9876543210), (320, 397, 0x9875643210), (352, 398, 0x9876543210), (384, 395, 0x9846530217), (385, 396, 0x9846537210), (392, 396, 0x9846507213), (400, 396, 0x9836507214)],
  [(0, 399, 0x9876543210), (1, 400, 0x9876543210), (2, 401, 0x9876543210), (4, 401, 0x9876543120), (6, 402, 0x9876543210), (8, 400, 0x9876540213), (9, 403, 0x9876543210), (16, 400, 0x9876530214), (17, 403, 0x9876534210), (24, 403, 0x9876504213), (25, 404, 0x9876543210), (32, 401, 0x9876243150), (34, 402, 0x9876243510), (36, 402, 0x9876143520), (38, 405, 0x9876543210), (64, 401, 0x9875243160), (66, 402, 0x9875243610), (68, 402, 0x9875143620), (70, 405, 0x9875643210), (96, 402, 0x9872143650), (98, 405, 0x9872643510), (100, 405, 0x9871643520), (128, 406, 0x9876543210), (129, 407, 0x9876543210), (136, 407, 0x9876540213), (137, 408, 0x9876543210), (144, 407, 0x9876530214), (145, 408, 0x9876534210), (152, 408, 0x9876504213), (256, 409, 0x9876543210), (258, 410, 0x9876543210), (260, 410, 0x9876543120), (262, 411, 0x9876543210), (288, 410, 0x9876243150), (290, 411, 0x9876243510), (292, 411, 0x9876143520), (294, 412, 0x9876543210), (320, 410, 0x9875243160), (322, 411, 0x9875243610), (324, 411, 0x9875143620), (326, 412, 0x9875643210), (352, 411, 0x9872143650), (354, 412, 0x9872643510), (356, 412, 0x9871643520), (384, 413, 0x9876543210)],
  [(0, 414, 0x9876543210), (1, 415, 0x9876543210), (2, 416, 0x9876543210), (4, 416, 0x9876543120), (6, 417, 0x9876543210), (8, 415, 0x9876540213), (9, 418, 0x9876543210), (16, 415, 0x9876530214), (17, 418, 0x9876534210), (24, 418, 0x9876504213), (25, 419, 0x9876543210), (32, 416, 0x9876243150), (34, 417, 0x9876243510), (36, 417, 0x9876143520), (38, 420, 0x9876543210), (64, 416, 0x9875243160), (66, 417, 0x9875243610), (68, 417, 0x9875143620), (70, 420, 0x9875643210), (96, 417, 0x9872143650), (98, 420, 0x9872643510), (100, 420, 0x9871643520), (102, 421, 0x9876543210), (128, 415, 0x9846530217), (129, 418, 0x9846537210), (136, 418, 0x9846507213), (137, 419, 0x9846573210), (144, 418, 0x9836507214), (145, 419, 0x9836574210), (152, 419, 0x9806574213), (153, 422, 0x9876543210), (256, 415, 0x9746530218), (257, 418, 0x9746538210), (264, 418, 0x9746508213), (265, 419, 0x9746583210), (272, 418, 0x9736508214), (273, 419, 0x9736584210), (280, 419, 0x9706584213), (281, 422, 0x9786543210), (384, 418, 0x9436508217), (385, 419, 0x9436587210), (392, 419, 0x9406587213), (393, 422, 0x9486573210), (400, 419, 0x9306587214), (401, 422, 0x9386574210), (408, 422, 0x9086574213), (409, 423, 0x9876543210)]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bridge10_5 : Array (List Witness) := bridge10Part0 ++ bridge10Part1
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_use_5 {begin count : ℕ}
    (h : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 begin count = true)
    (i : Fin masks9_5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 9 18 masks9_5[i.val] masks10 (bridge10_5[i.val]?.getD []) :=
  checked_layer_of_window h i hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_0_5 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 0 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_1_5 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 16 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_2_5 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 32 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_3 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 48 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_4 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 64 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_5 : checksLayerWindow 9 18 masks9_5 masks10 bridge10_5 80 13 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedTen : checksLayer 9 18 masks9_5 masks10 bridge10_5 := by
  intro i
  have hi : i.val < 93 := i.isLt
  by_cases h48 : i.val < 48
  · by_cases h16 : i.val < 16
    · exact checked10_use_5 checked10_0_5 i ⟨by omega, by omega⟩
    · by_cases h32 : i.val < 32
      · exact checked10_use_5 checked10_1_5 i ⟨by omega, by omega⟩
      · exact checked10_use_5 checked10_2_5 i ⟨by omega, by omega⟩
  · by_cases h64 : i.val < 64
    · exact checked10_use_5 checked10_3 i ⟨by omega, by omega⟩
    · by_cases h80 : i.val < 80
      · exact checked10_use_5 checked10_4 i ⟨by omega, by omega⟩
      · exact checked10_use_5 checked10_5 i ⟨by omega, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem covered10 : Covers 10 18 masks10.toList :=
  checked_layer_indexed (n := 9) (lower := 18) (by decide) covered9_5 checkedTen

end Erdos23Residual25D12

end

/- Erdos23ResidualD12Targets -/
section

namespace Erdos23Residual25D12
open Erdos23Enumeration
private def table12Part0Dictionary : GraphWordTable := ⟨1, 4, #[
 0x3], none⟩
private def table12Part0 : GraphWordTable := ⟨5511, 0, #[
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0], none⟩
private def table12Part1Dictionary : GraphWordTable := ⟨351, 48, #[
 0x80261992365b44861992365b04261992365b40261992365bc0261992365b44261992365b0c261992365ba2261992365b92261992365b40191992365bc0191992365b44191992365b0c191992365ba2191992365b92191992365b4c191992365b32191992365b9019c10c365b21906092365b41a05092365b309864c48a5b8219c10c365b892419c48a5b0c9819c48a5bc06419c48a5b0c6419c48a5b486219c48a5bc02619c48a5b0c6219c48a5b842619c48a5bcd9864c48a5b339864c48a5b738970e0499b338970e0499b094219e0499b050619e0499b048919e0499b0c8919e0499bc08619e0499b047019e0499bc07019e0499b847019e0499b0c7019e0499be07019e0499b848619e0499b044619e0499b128646e0499b0c4619e0499be04619e0499b882619c48a5b043119e0499b843119e0499be03119e0499bc02919e0499b842919e0499b122919e0499b124619e0499b0c2919e0499b3058c10c365b8c2919e0499bc01919e0499be01919e0499b026816d0a487085229e049b1,0x8c26e00cce5b4c26e00cce5b4019e00cce5b4419e00cce5b0c19e00cce5bc019e00cce5b4c19e00cce5b3219e00cce5b49a25192365bb3a25192365bb1a25192365b33a25192365bc1a25192365b31a25192365b0da25192365b31a05192365b13a05192365b0da05192365b41a05192365b08a25192365b40a25192365b48a25192365b0381424cce5b44a25192365b40585192365b44585192365ba1a01992365b83a01992365b21601992365b05601992365b23601992365b13601992365b0d601992365b41601992365bc1601992365b21221992365b09221992365b0226e00cce5ba1221992365b83221992365b23221992365b13221992365bc1221992365b49221992365b45221992365b80a21992365ba0a21992365b82a21992365b04a21992365bc0a21992365b48a21992365b08a21992365b40861992365bc0861992365b04511992365b40511992365bc0511992365b44511992365b0c511992365bb0511992365b40491992365bc0491992365b44491992365ba2491992365b,0x9464cce5b0006464cce5b1181424cce5bc981424cce5b8d81424cce5b45c0064cce5b0dc0064cce5b81c0064cce5b13c0064cce5bc5c0064cce5b8dc0064cce5b03c02632ce5b81c02632ce5b85c02632ce5b13c02632ce5b0dc02632ce5b21092632ce5b03092632ce5b81092632ce5b85092632ce5b23092632ce5b13092632ce5b0d092632ce5b80c22632ce5b02c22632ce5b88c22632ce5b48c22632ce5b12c22632ce5b0cc22632ce5b02c02632ce5b00462632ce5b80462632ce5b02462632ce5b40462632ce5b04462632ce5bc4462632ce5bc0462632ce5b12462632ce5b0c462632ce5b00422632ce5b02422632ce5b44462632ce5b80262632ce5b8c262632ce5b84262632ce5b80092632ce5b80062632ce5b80261932ce5b8c261932ce5b84261932ce5b4c261932ce5b12261932ce5b0c261932ce5b4c191932ce5b32191932ce5b04e0e00cce5b02e0e00cce5b0ce0e00cce5bc0e0e00cce5b8026e00cce5b1226e00cce5b0c26e00cce5bc026e00cce5bc426e00cce5b,0xc00619ccce5b440619ccce5b120619ccce5b0c0619ccce5bc16006ccce5b416006ccce5b036006ccce5b4d6006ccce5b336006ccce5b456006ccce5b0d6006ccce5b410906ccce5b210906ccce5b030906ccce5bc50906ccce5b136006ccce5bc10906ccce5b330906ccce5b230906ccce5b0d0906ccce5b026006ccce5b802206ccce5b022206ccce5b200906ccce5b400606ccce5b020606ccce5b2189464cce5bcd89464cce5bc589464cce5b8189464cce5bc189464cce5b3389464cce5b2389464cce5b0d89464cce5b0181464cce5b8181464cce5b1181464cce5b0381464cce5bc181464cce5b4581464cce5b3181464cce5b1381464cce5b0d81464cce5b40c0464cce5b0089464cce5b4089464cce5b2089464cce5b130906ccce5b1289464cce5b0289464cce5b8089464cce5bc089464cce5b8489464cce5b2289464cce5b0c89464cce5b4081464cce5b1081464cce5b0062464cce5b8062464cce5b1262464cce5b0262464cce5bc862464cce5b0060464cce5b0022464cce5b,0x21966ccce5b040966ccce5b200966ccce5b220966ccce5b120966ccce5b400666ccce5b020666ccce5bc00666ccce5b440666ccce5b120666ccce5b0c0666ccce5b018019ccce5b012619ccce5bcd2619ccce5b8d2619ccce5b852619ccce5b812619ccce5b332619ccce5b0d2619ccce5b032619ccce5b010619ccce5b410619ccce5b050619ccce5b030619ccce5bc10619ccce5b450619ccce5b130619ccce5b0d0619ccce5b010219ccce5b090219ccce5b050219ccce5b008919ccce5b048919ccce5b208919ccce5b228919ccce5b128919ccce5b0c8919ccce5b008119ccce5b048119ccce5b108119ccce5b028119ccce5b002619ccce5b802619ccce5b042619ccce5b8c2619ccce5b842619ccce5b0c2619ccce5b001919ccce5b041919ccce5b021919ccce5b4c1919ccce5b321919ccce5b121919ccce5b0c1919ccce5b000919ccce5b040919ccce5b200919ccce5b020919ccce5b220919ccce5b120919ccce5b000619ccce5b400619ccce5b040619ccce5b020619ccce5b,0xcd9966ccce5b339966ccce5b0d9966ccce5b039966ccce5b019966ccce5b129966ccce5b009966ccce5b329966ccce5b0c9966ccce5b029966ccce5bcc6666ccce5b4c6666ccce5b326666ccce5b126666ccce5b0c6666ccce5b046666ccce5b026666ccce5b8c2666ccce5b842666ccce5b802666ccce5b4c2666ccce5b122666ccce5b0c2666ccce5b042666ccce5b022666ccce5b001966ccce5b4c1966ccce5b321966ccce5b121966ccce5b0c1966ccce5b041966ccce5b], none⟩
private def table12Part1 : GraphWordTable := ⟨5511, 9, #[
 0xe06c34190c86432190c86432190c86432190c86432190c06030180c06030180c06030180c0602e160b0542812098482210078301c0d0602c14090401c0c050200c0401008040200,0x1088442211088442211088442211088440201008040201008040201008040200f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783a1d,0x188c46231188c46231188c06030180c06030180c06030180c06030180c06030180c0602f178bc5e2f178bc5e2f178b85a2c158a454291409c4c2612894480e118884622108844221,0x1b0d86a351a8d46a351a8d46a351a8d468341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d06834198cc6633198cc6633198c86432190c86432190c86231,0x1d0e472391c8e472391c8e472391c8e472381c0e070381c0e070381c0e070381c0e070381c0e06e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e361b0d86c361b0d86c36,0x1e0f0783c1e8f87a3d1e8f47a3d1e8f47a3d1e8f47a3d1e0f47a3d1e0ec763b1d8ec763b1d8ec763b1e0ec763b1d8ec763a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a,0x211088442211088241209048241209048241209048241209048241209048241209048241209048241209048240201008040201008040200fc7e3f1f8fc7e3f1f8fc783c1e0f0783c,0x231188c46231188c46231148a45229148a45229148a45229148a452291488442211088442211086432190c86432190c86432190c86432190c86432190c86432190c8643211088442,
 0x2412492492492492492492492482412090482412090482412090472391c8e472391c8e47239188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46,0x2592c984b25128944a25128944a25128944a1f0f87c3e1f0f87c3e1f0f87c3e1f0f89048241209048241209048241209048241209048241209048241209048241209048241209048,0x271389c4e271389c4e271389c4e271389c4e269349a4d269349a4d269349a4d269349a4d269349a4d26934944a25128944a25128944a25128944a25128944a25128944a2592c964b,0x2a150a8542a14ca6532994ca6532994ca6532994ca65229148a45229148a45128944a25128944a25128940a05028140a05028140a05028130984c26130984c2613c9e4f2793c9e4e,0x2c160b0582c160b0582c160ae572b95cae572b95cae572b95cae572b95cac562b158ac562b158ac562b158ac562b158aa552a954aa552a954aa552a954aa552a954a8542a150a854,0x3017cbe5f2f97cbe5f2f97cbe5f2f178bc5e2f178bc5e2f178bc5d2e974ba5d2e974ba5d2e974b85c2e170b85c2d96cb65b2d96cb65b2d968b2592c964b2592c964b2592c160b058,0x341a0d068341a0d0683399cce673399cce6633198cc6633198cc6633198cc6632994ca6532990c86432190c8643218cc6633198cc66331188c46231188c46231188c26130980c060,0x379bcde6f379bcdc6e371b8dc6e371b4da6d369b4da6d369b4d86c361b0d86c361b0d86b359acd66b359acd66b359acd66b351a8d46a351a8d46a351a8d468349a0d068341a0d068,
 0x3a9d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e473391c8e472389c4e271389c4e070381c0e070381c0e06f379bcde6f,0x3b9dcee763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea75,0x3e9f4f87c3e1f0f87c3e1ecf67b3d9ecf87b3d9ecf47a3d1e8f47a3d1e8f47a3d1e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2783c1e0f0783c1e0f0773b9dcee773b9dcee77,0x42211088442211068341a0d068341a0d068341a0d068341209048241209048240a05028140a05028140201008040200fe7f3f9fcfe7f3f9fcfe7e3f1f8fc7e3f1f8fc7e3f1f8fa7d,0x46a351a8d46a351a8d46a351a8c45a29148a45229148a45229148a45225128944a21108844221108843a1d0e8743a1d0e8743a190c86432150a8542a150a852d168b45a2d168b484,0x46231188c462311890482412090482412090482391c8e472391c8e472391c8e472391c8e47241208f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1c8e46a351a8d,0x49249249248a45229148a45229148a45229148a45229148241209048241209048241209048241209048241209048241209048241209048241209048241188c46231188c46231188c,0x49a4d269349a4d269349a4d269649a4d269349a4d26954aa5128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a251269349a492492492492492,
 0x4c26130984c26130984c25d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a9549a4d2693,0x4b2592c964b2592c964b2592c964b2592c964b2592c964b2592c9e4f26532994ca6532994ca6532994ca65329d4e271389c4e271389c4e271389c4e271389c4e27136964d2653098,0x4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2693e9f4fa6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d3696,0x50a85429f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f5028140a05028140a05028140a05028140a05028140a05028140a05028140a050281349a4d269349a,0x5429148a45229148a45229148a45229148a45229148a45229148a45229148a45229148a45229148a453a9d4ca55228d44a25128944a25128542a150a8542a150a8542a150a8542a1,0x5229148a45229148a45229148a45229148a45229148a4522914ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8,0x56ab55aab55aad56ab55aad56ab55aad56ab55aad56ab55aad5eaf552a954aa552a954aa552a954aa572b95aad562b158ab55aa954a954a9148a45229148a45229148a45229148a4,0x562b158ac562b158ac562a552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a956ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad,
 0x59acd66b359acd66b45a2cd66b2592c562b0582b55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab558ac562b158ac562b158ac562b158ac562b158ac562b158ac562b158ac,0x5aad56ab55aad56ab55aad562b158ac562b158ac562b158ac562b158ac562b158ac562b1582c160b0582c160b0582c160b0582c160b0582c160b0582c160b359acd66b359acd66b3,0x5daed76bb5daed76bb5daed76bb5daed76bb5d2e974ba5badd6eb95cae572b95cae570b85c2e170b85c2dd6eb75badd6eb75badd6eb75badd6cb65b2d96cb65b2d96cb65b2d96ab5,0x6130984c160b0582c16030180c06030180c06030180bf5fafd7ebf5fafd7ebf5faf97cbe5f2f97cbe5f2f57abd5eaf57a69349a4d269349a4d2bc5e2f178bc5e2f178bc5e2f178bc,0x61b0d86c361b0d86c361b0d86c361b0d86c361b0d86c562b1188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c461b0d86c26130984c2,0x67b3d9ecf67b3d9ecf67b3d9ece673399ccd66b3196ca64b2190c86432190c86432190c763b1d8ec763b1d8ec6633198cc6633198cc6633198cc661b0d86c361b0d86c361b0d86c3,0x673399cce673399cce673399cce67339a6d26532994ca6532994ca6532994ca6532994ca6532994ca6532994ca6532994d1693459ecf67b419ecf67b3d9ecf67b3d9ecf67b3d9ecf,0x68b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2ce673399cce673399cce673399cce673399cce673399cce673399cce673399cce,
 0x6d369b4dd6eb75b8dc6e36db6db6db69b4da6d365b2d86c361aed76b359acd56ab51a8d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d1,0x6ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da,0x6c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb55aad56ab55aad5,0x6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbcde6f379bcde6f379bcde6f379bcde6f365b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96c361b0d86c361b0d8,0x70b89c2e170b85c2e170b85c4e170b85c2e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381bedf6fb7dbedf,0x72391c8e472391c8e472391c8e472391c8e472391c8e471b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e1,0x6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb95cae572b95cae572b95cae572b95cae572b95cae572b95cae271389c8e472391c8e472391c8e472391c8e472391c8e472391c8e4,0x753a9d2e974ba5d2e974ba5d2e974ba5d2e9743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e873b9dcee773b9dcee773b9dcee673399cce673399cce673399cce67337dbedf,
 0x77bb9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dced76bb5d8ec763b1d6eb75badd6eb75badd4ea753a9d4ea,0x68341a0d068341a0d068341a0d068341a0d068341a0d068341a0d0793c9e4f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f178bc5e2f0,0x79bcde6f379bcde6ef77bbddeef77bbddeef77bbde6ef77bbddeef77bbddeef77bbddeef77bbddeed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bb5daed76bcde8f3,0x7dbedf6fb7dbedf6fb7dbedf6fa7cbe5f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3ddeef77bbddeef77bbddeef77bbddeef77bbddeef67abcde6f379bcde6f3,0x81c0e070381c0e070381c0e070381c0e05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140e07028140a030180c01fefe7ebf1f6fb,0x84c26130984c26130984c26110884422110884422110884422110884422110884422110884422110884422110884422130984422110783416090381c0e070381c0e070381c0e0703,0x86c361b0d86c361b0d86432190c86432190c86432190c86432190c86432170b85c2e170b85c2e170b85c2e150a8542a150a8542a150a8542a150a84c26130984c26130984c261309,0x87c3e1f0f87c3e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170e8743a1d0e8743a1d0e874361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d,
 0x87c3e1f0f87c3e1f0f87c3e21108844221108844221108542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8543e1f0f87c3e1f0f,0x88c46231188c46231188c4221108844221108844221108844221108842a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150f87c3e1f0f87c3e1f0f87c3e1f0f,0x8a44e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4a25128944a25128944a25128944a25128944a251288c46231188c46231188c462311,0x8ac562b168ac562b1588c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c5229148a45229148a45229148a4522914,0x8ac562b158ac562b158ac562b158ac562d168b45a2d168b45a2d128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128b4562b15,0x8e472391c8e472371b8dc6e371b8dc6e371b8dc6e371b8dc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc66351a8cc6631178ac562b158ac562b158ac562b15,0x8dc6e371b8dc6e371b8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3b1d8ec763b1d8ec763b1d8ec763b1d8f47a3d1e8f47a3d1e8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e472391c,0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc8241209048241209048241209046e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b,
 0x9349a4d269349a4d2692c964b2592c964b2592c964b2592c964b2592c964b2592c9649249249249249249249249249249249249249249248e47229148a432190c7e3f1f8fc7e3f1f,0x92492532994ca6532994ca6532994ca6532994ca25128944a25128944a25128944a251289449e4f2793c9e4f2793c9e4f2793c9e4f279349a4d269349a4d269349a4d269349a4d26,0x9349a4d269349a4d269349a4d269349a4d269349a4d269349a4d2a954aa552a954aa552a954aa552a954aa4924924924924924924924924924924924924924924924924924924924,0x92c964b2592c964b2592c964b2592c964b25944a25128944a25128944ae572b95cae572b95cae572793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f279349a4d269349a4d26,0x95cae572b93c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793caa552a954aa552a954964b2592c964b2592c964b2592c964b2592c964b2592c964b25,0x96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb2592c964a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512b,0x98cc6633198cc26130984c26130984c26130984c26130984c26130984c26130984c26130984be5f2f974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e,0x994ca6532994ca6532994ca6532994ca6532994ca6532994ca6532994ca633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc66331,
 0x98cc6633198cc6633198cc66331984c26130984c26130984c26130984c26130984c26130984c26130984c2613397cbe5f2f97cce5f2f97cbe5f2f97cca6532994ca6532994ca6532,0x9b4da73399cce673399c4e271389bcde6f379bcde6f379bcda6d369b4da6d369b4da6d369b4da6d359acd66b359acd66b359a4d2673399cce673399cc6633198cc6633198cc66331,0x9ecf2793c9e4f2793c9e4f2793b9dcee773b9dcee77389c4e271389c4e271389c4e2753a9d4ea75369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36,0xa150a8541a0d068341a0d068341a0d068341a0d068341a0d068341a0502813f9fcfe7f3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecfa7d3e9f4fa7d3d9ecf67b3d,0xa25128944a25128944a25128944a25128944a25128944a25128944a25128943a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a150a8542a150a8542a150a8542a150a8542,0xa2d168b45a2d168b45a2d168b45a150a8542a150a8542a150a8542a150a8542a150a8542a150a85429fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fd168b44a25128944,0xa2d168b45a2d168b45a2d068341a0d068341a0d068341a0d068341a0d068341a0d068341a0d068341a05028140a05028140a050281409fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f,0xa4d269349a4d269349a4d269349a4d269349a4d269348a45229148a45229148a45229148a45229148a45228f47a3d1a8d46a35168b45a2d168b45a2d168b45a2d168b45a2d168b45,
 0xa4d269349a4d268d46a351a8d46a351a8d46a351a9b4da6d369b4da6d369b4da6d369b4da6d32994ca6532994ca6532994ca6532994ba552a954aa552a954aa552a954aa552a954a,0xa954aa552a8d46a351a8d46a351a8d46a350a8542a150a8542a150a8542a150a7d3e9f4fa753a9d4ea753a974ba5d2e974ba5d2e9349a4d269349a4d269349a4d269349a4d269349,0xaad56ab55aad56a552a954aa552a954aa552a954aa552a954aa552a954aa554aa552a954aa552a954a9d4ea753a9d4ea753a9d4ea753a9d4aa552a954aa552a954aa552a954aa552,0xaad56ab55ac562b158abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56aad56ab55,0xac562b158ac55eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf59acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd56ab55aad56ab55aad56ab55,0xaed76bb5daed7abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaed76bb5daed76bb5daed76bb5daed76bb5daed76b95cae572b95cae572b95cae572b95badd6eb75badd6eb558,0x576bb5daed76bb5d], none⟩
private def table12Part2Dictionary : GraphWordTable := ⟨485, 12, #[
 0x130c48c30c081c8088048200410210030300280c104484303802301881480c8303302306c36c16b06a36a1644e4363862361ce18e14e0cec37c27b07a2783744f2371cf18f14f0cf40a18310b182442223422a01901412c000b7c0f94f34fa37,0x3690620320b012032d0240220202228220a08a04a902502122112b02922912c01821811c21c11921521301281209d01b019115114312c0500800480208a00810830900d00b00910510288248283482010008cc04c84c03301800c0420110310,0x4150432430c34132420c20214211211010412410c15014111119375375173072cf28f28713711708f04f037013903503801089049506116c06a0603308300b12308b04bc03a03d03c23c13c22c1208200ac02a0224040048641628620e08e04e,0x4284284148328511508d4850c690450430411420c08c42612604cc048248144844244141240c4034a0428424482220108600ed16d069369162ce28e1362074074874374172c724f24720f0c7a05815035c0590530524520d1250c504d505425,0xf01580520500d21501420408400c003603001a21221009e0061040e81681260644621680e21488480a60283260180d60540c60480c2248090318317018086007002c31330cbd20d105302c8000100020c20520120040846826023843823213,0x88672633602622210780780f507406106046016806403103113002802e0288a88284a212102011401849320227c0784f6275273272268c6626526326a07617803e0380be0162161121184888ee0684e706616516316e07607007637337217017,0x449441a10087926917907817836888880cc34c3313c88c80488844044444206c42c82c0ac46c86c0e4c648e02740f44340bc81c09889481409127c8748f317c83c43c0b840440220c408814894080858854040248041048838c20810800068ce,0xccb4cb333c4a8c94c91310c988d84d1350cdc8448c3141340ccb1244a3121320caa3093000544540d0451054050044c1a22a12820b164ce], none⟩
private def table12Part2 : GraphWordTable := ⟨5511, 9, #[
 0x150a85225100a0382713094482311084401f0f074381b0c85434190c0002e160a8502612088401e090783c0a0e0603418070282c160a048140c090401c1007028180a04018080200,0x1f8d494492411c8c45220fc56431c8d4680521100683f208d4683c189007e2b170d47c3d190f00a2f198b86c3b158e872351c01460371a0b86c351a0cc6431180bc5c2d160ac1c0d,0x1b94ca4512813c604e269640a562c0ccae3a1c814ac532a9486451281509e30271347e5329144a04f181389a3f1581c544c1482c0e0f1482c160f0592c964b0582c1e0f248ac7249,0x261f0f07b25818e6723d1c4e0293c9b4f0773b12c12753a1cce471380a4de6e369b0d60804188c26a041a4d0673317cca6431988c2073017cbc5d2e1686e5329144a04f1816cb458,0x359e0ee8b45225104b3a9d0e6723c9b4d60543014b43702958b0872b90c725219144a0542796c0a8602968b03702958b0332b8e8725219144a054278c09c854220d0481401fcfc7d,0x49a612491261d0f87d4ba58544c3e255289349244987c482411e8e2612cf08b4512c0c73391e912882612cea743ca30da783ba2d144b049d4e87339225104b3a9d0e67946a30da6c,0x391e8e04b3c9b4967825824ea74399c8e04b369b0d60934a7c1069312793a07049a40c683019ccc5f32990ba532d1046a52289409e5b272710a844da05007f4d264fa974b130f894,0x582d95e6033998be653201d6ab40398cc4b3592780eb1582bcc05f2f1750c5a1b948a250278c152a80c2b95aac55aa952a853a9820a55228d2ea2261f128934c28540903c12c0c73,
 0x60b218ec662b1186c260b017ebe511317a7c5e25130a1502ed20782581972723d1c00c7936824f04b04ae8e8b9391c01206369b0d6694fad1700834989666159278d407349a162b7,0x4c131209045a289606399c8f471149d4f26d3a9dc96093a9d0e672149d4e86d361ad9ece6b2b1a6d26a8615cad56351a6d255aa9a2d067b394ea60833548a36632d8cc561b0994c9,0x3b2289609031cce47a44384ea743ca35186d3a9d0ee4b031d4e87339220ea74461b4d80870020c4613317d0a1b40b7cfede6eb704adb6d1f90a286cb6106d74d86d027f261f4987c,0x3a9d0e672369e0ee8b3b22896093a9d0e672369b0d68578211de81401fd32ed763add2e873bb9cae471bb5d8eb753a5d0e773395c8e371130f87d4ba59224c3e130f87d48930f88b,0x7439de6e672ba9d2e3713c9ecf574ba1e8e273bcdcaea74b8dc4f2733c5ecf5753a5d0f471b9de6e5753a5c6f278bb89678459d9144b04818f44b049d4e873391b4f07745a289609,0x743d9eaea7a38de4f1773a9d0e54ba892c4c3e261f8bb4a24d3078459ed144b031cce47a3c9b58ec56230994f86431df6c57d3e584f8603ddecf574ba1ceee72ba9d2e37b3d5d4e9,0x3aae8e8b9399e51a8c5125978934c28120694fbf4d2624f01cd26830194bc64743cddce571ba9d0f373395c6e2793218ec57d30994f86431df6c5623e584f8602fdd0ea743a9d0ea,0x79b95c6e678bb9eaf4733b9ccee72af126be5125978934c241382841a6dee814041608975f40d2c4c5e25126988140498905d1dd72ff453f9c2755d2e4f2ba801d0eeff3b229fce1,
 0x1a8e06405840c08437430d0703f838d6144a4395c7109190161058181086e342d9350e571fc1c56431c8d4705802908690783124b434218e5daf5743d1e4f372b89ccf675bd5e8e3,0x4c2892d0a840fe0e358516c56431cc1a1449864421e52874209e5a1a434b63f83906162b218e60c3585128930a24c32105a83906163585128924383428925284168685b839048639,0x65c7e3b1e8dbba3ae779c71eaf4773ae36f479b94d09f34468d0b131abe33188b9650c388b45472558a9686836208d4a914200b87e862516882358a0fc5713898aa271288af126be,0x903e984ca9047e4aeb8ebd5d4f4933cdcb258e475e2ee3c48ce00f9248ce5224f9a2351a90a763117431262d151cc50b28624c5a2a392a45080591c1262d151c9522840170fd9720,0x1c0e4932f974545c361f8e46a381c454703924cbe5d15170d87e391a8fc56391aa725a2877a02092c4e4a4509b7b9fe0b2c93a2a57243d1a2349f3446a3117952725228944164ecb,0x774da3b2678bb9ca934b4d6687d49a5a00934c27e61330427e42e04ecc26469344c56c9d8ca7e60054312618058aa1870392494864058a13cb4301b90068411c8d50c491c1261915,0xa5d24421f4e21136803fa69334ca5d2a934810d1c3ed7a3515ac10524fe8943a105282a70829147409fb2e7ac2654fa76cc9ec7e793b6632e3f3a6132a3b269c4ddcb398ece1e337,0x5b2757130044693f520446aa350a8486634f5b27632784f814b2058b164b486858e492052b458b32f0295a9d168a4ba2a4f2d0c06e401a0b86c411c8d4b2058b21102804d266994d,
 0xb0d1ac15fab579a75d0a4a9e084ae4a1350593d32b74bad526b221ac07d473fa251a8d57a1d5a8b420a505ac1051cfd2d3549a61449648d56687d4b55123539a40126988d27e349f,0x4fcc2666a8d27d63655aa7661520459235519098e634f5b276329f984693e6a8d27ea408b246a2e6357a76329f029640b162ccbc0a56a745a1030210dec7071c8d4b2592c966c541,0x38018f029b41dcdd67459e8f689b5492da703c59ce68b3922ad889445aed5699248ce00614da0dc73391e8f1677fc693f1a4fa763366981aa349fa91a811648d2c5606357a76331a,0x53291469c425d8509bbabdee87fb9a6a0b27b9269330593a7108284dbdd007fb825a6b6fb824d30a24b24aa755505c6e096aa24923539a281762a805bd26983c59ce078b3a2edd23,0x3b1bd1676b748ef7683b9bd167a3b1eed524b69bce68b391d9156c445aed5699248ef768379cce47a7f9d8b2592c966550593d32b74ba4aad4d7a5228e813fb0de6c357bc5dda4ab,0x4ce029b7fa5c9ee57ebed603f5c6bbbc36816fa00ff7cb9b7ab8ef7bdd0ff7cb9c164f724cc164f5c77bdd007f4ac0d2d354aa4d31035125aa7554ac0d2d5448d4e680a802552698,0x3c22cf6773ddba47683ba2cf47bb622308fe9248ed0b9391e8ee7b91da0ef6c445aed523b41cce47a3ba2f07664360a1438250e30438c15603f5c6bbbdbe7fbe5cf037fa5c9ee54c,0x8eba5d11b9339de2ee72b924b1cc3c75e938c33c66eee9b475e9269c3cf0d3772ce5c9258e475e92679bc5dce54ba8a6a944ba4d30a24b4d2007d4ba61455448e16a734802512698,
 0xa9cd200934c1ed14ff3dd9a610a24e08950b24e2a413d7ce2d84ca9f4ee3f3cc5cf9998a9047e74f961329db258e61dd38973bc66eeec44da3ae97462637269c4df113976b924b1c,0x294f1839208e46b2f18901c925c3c764d389bb9672f19bbba733672496391d933c5dce5724730f1d7a4e30cee9b3cf0cee72ce66ce48e475e92679bb9caa24b4d526985125aa891,0x85c180b91c610c7234c80db1e3c230c6c64076b9238e772495e2ed723da38f377396e0a24b5bd2698aa2d7076604638c74f57c655f19a9636144902c5b1839838e46b2f18d8e1649,0xc60e46aabb080c2b9655d8a83995358407600ad772cab532954961cc00f2e15cb2ad4ca451d840615cb1f52f035102b2a7d5f40d440a806532706250172516c8e3086391b63c7846,0x496833f715f40d2d94c9a4a69a0cf8a92b6f5e24d309f03e393e07c727e634f702db07195c598d58e8d27f3d9d3501f398eb246a438dcde6a634f5b2793b194f81dfa051e0162a31,0xd4ea113232583c526e399c8f477b3a2cf69f03964b2592ccaa532d3f69f4b5ba5e90447ebfc174da5d268c45995228f45409fd86c345d0e6548a35f40e6a2a4adbee0bc5f26206a2,0xc2c0aa7347e6833e2a805bd789449a60fa77149bace7bb71c6d56d14da0ee6eb3a2cf7aad4226464b0583c526e5c9c8f47745d9cdd67459e8f47bb71c6d56d14da0ee6eb3a2cf47b,0x3edc1453515400fb6fb824d30a24b2870b55151f6e0975165524a1c2d4e68fccf8aa016f4a24d307db825d453515400fb6fb82f12ebe4c2894385aa8aa007db825d4595ca64d24a1,
 0x5e24d31705f2896ab4b33816b83b33816ab4b341894388342a164a85e08950b831fb4b2a96dd85128d5a6eea803fdcdbc7ebfdcb57756fdcd347ebfc9e5485968a2509b40a00fe2a,0x733bb5b367a3cf0ce6d6b9672ed8eeb23cf479b99dce5b825d30a29a8aadf705e25d7c985165525347e67c556f4a24d316fb82f930a29a8aadf705e2f930a2ca64d2534d067c556f,0x8dce1cceed6e226cf48dc9a70e779e1b5b889cbb5edae8e477591e7a46e4ce779b99dce576c763d897a3cf0ce59ccd9e8f3c339b5b3976c77591e7a3cdccee72bb63bac8f625e986,0x430d0830b8312a1782250162a58c8e306841218ea2a581a42c75821c9262a581a10474391abb7591ec4b99ddad72ce66cf4c36b672ed8eeb23cf479b99dce576eba39878eeb23d89,0x8601c0a5843608944985e080e058a960690b1a92a18058aa1880341f906163525430684185e086a4a866c078058aebcb031c621880341f906162b1d608723525126164a860162b91,0x23ebcb031c62188a401a0fc830b158eb04391a928930cc142a1805d796318861d608730a24c30690720c2f050a25433603c02c575e58c621ac6401a41c830b1d6087235851289382,0x156d269b3d90aa256fb844578935f26144969a8a8556fb824d30a24b4d455959a3f0556fb82512e934c2892d839848705b0d7960563ac1100683f20c2f04352543363b01f0f00b15,0x6b86eb92877a660b2712d6e97a4ac07dae1b968a1369a3f5fd0a284d9ff4da512d3697a31151dae1b94200fe993f09697470fb5c36284dbdcfe7e82c9c4b5ba5e928ed70dec855b2,
 0x2c21a164a86014a659430d0830b1a928b0861a10617821a92b603c02944a7b6dad3a2daf2c0c718401a0fc822b1d0e46b911a104b0341d0e60b2712d6e97a46b86dde9912d2eb01f,0xb3a2cf76e258a4dd67459e8f7a9369c6d76ab4c909629371cce47ab3a2cf782854336b162c96075821cc28925883c2f04358512b605129edb6b4e8b6bcb163200d20e411d0e46a58,0xa98aade9449a60544b459eedc4b39a2ce47a3da28544b14d9d167bd49b4e36a9212c526e399c8f478b39eedc4b3c0a4dd67459ef55a8449b4e3847f490160f149b972723d1e11767,0xb71e8f68a369c64829371c8f47b7f9ec930c2b458b2381c9246a4a24944ac538b100682e1b0fc82391a814a659431046a4a02944a71618e307e41158e46b901a5c14535b825d44a1,0xc6eb7216dc057439655a9d4c105228e5b76946ad007fb9b7934993f5caedabbab79342511a65b47edbcb0452da38a03f286ba6c36803fdc12c783ba28f1674527cb2592c964f68a,0xdc65da815d0a9c20a55228d0b2dbb205be80be3793504965caecdfbe5cd35bbdbc1259a34288a5b586bbbc3681401fd2ea23c22cec9f4f964b2ab535e948a3a04fec3796adea7f61,0x170d8703f1c8d494492a9640a552c814a8552c8c718861f8ac723525124b25943608945902954b18c1d0e4b2594342c92590294cab8c1a104723552ef149409fd86f2d5de502c216,0x3c1d8f68970cad3e684fe0e3366999a8d09f35460d09fc6e6f7f9ab2a7b069d8cd9a609f3427d69664f9a8d1becd1640a562ce310c381c92618052b154b205de958a8552c8c71886,
 0x965ca5b7677a00ff7cb9b7aed736f5ca6aa24b556e2923c59edc0f3c0a6ce72455b9127195db4f0293759cf47bb7224da6b38c8a576d079e0526eb39c8f47b451e0ed6e3c1d9156d,0x2b14cab8c1a0d882391aa9147409fd12c379b0ee2f3a16aa9147409fcb6ec9a12a6b82256db68fdc0114b6ed7da38a1ae9bba86d007fb9b7b032dbb3bd017c6f6053504965c93504,0x95814b28624c300a562ce310c381c926180528940a6542a964638c431006841858e46a4a249650c49861650d0a249650c3824814adc22ae3320362cc30b2861c42c9259430e09205,0x3da2ada7d3c1dd12883c1dd156e079e05277b39c9156e44a22da0f3c1dce48ab7224dbc3441ace32295db41e7814da0ee6eb39c8f47b451e0ee8ab71e0ee76455b4f0774522510e1,0x6f6053499965ca5b76946ad007fb9b7b56deb94d4faa24b555240f3c22adc0f3c1bce476455b91288b683cf077455b913c4e1a21c32bb683cf17bb41dcde723d1d8f68a3e9e2dc78,0x2c814aa581d0e4b25985e0892590294caa581a10474391aca65b76ba5f1bd04965cae97cb9a6b77b7824b3482294cb5def7401fd7ca27f9d93e9f96dd9007fb9b7b029a4cdcaedab,0x3759ce68b391e8f68a459dadc78459d9156d459d8f68970cad3e684f9aa30684ff15649d5a466cd304fa7ecd304f9a8d19b2cc30b28683128b38225014aa58c8e30863a2c967044a,0xc0c1259724d412597242bbd02df401fef9736f37ee6deb925e6a975125aaa97490a6ce8bb712c1e7814d9ce68b3922adc7195db4526eb3a2cf47bb7224da6b38c8a576d2583cf029,
 0xe11571834c80da0e414342f050c2ca1a17822521a178224814a6552c63068411d0e50d0b24c30b286859250d0b24814a655c60d082391ac0d2c78b3a28f07645215de816fa02f8de,0x3da28f167455b8f1673b228f16745224e2e195ad569334fad56966b2ad569303501cd1becd218930c2ca1894494342c9205299571834430e0930c2ca18710a24a18710b24814ac53,0xb39c9156e44f13868836386576d079e2f7683b9bce47a3b1ed14783ba2adc783b9ed14783bd9d1489441c4f1673922adc0f3c0a6ce72455b9126d359c6452bb683cf0293759ce47a,0x76bd9d7877547b12f479e19e337773967336c3e270dad9ce270dad9b5c12d35b82892d71b8259240f3c22adc0f3c0a6ce72455b9132bb683cf06e391e8f68a3c1dd156e079e05277,0xe44fa77c776baf0f1ec4bb9cb399b71a3d897a61a6dc676bd9d7878f625e8f3c33b9cb399b61f13389ccdb1338c33b5ecebc3bab12f479e1a6ee59cf19d51ec4bd30cf19bbba6dc6,0x43014ad8c430d0710b1c92618860295b18861a0d87041858e46a4a24a18710625321973d63beb90c3e4b2a7dcce5f2b8fc8e4cef98c96432e7bcbe571d8efae430d85c9654fa773d,0x1c8d4944986218930c02f08b38c43428930c430e0930c0295b84552ce310d901b0e2144a24c30b28643014ac861b0e07e3525433188602ef4ac31c62185c361c0fc56391a928930c,0x1c9261805e76f4adcd2a154b24718e310c45170d8703f158e46a4a24c310c4986014a65918e310d0b1c926198c430e0724986014a3bd2b140a6542a964638c43100682e1b0e0830b,
 0x3c74453d03759f9e723d1ed156e079e01e78379c8ec8ab703cf089e270d100f3c5eed077379c8f4763da2adc7d3c1e0f68ab71f4f089441e0ee7b456310c0518e310c31c6218702b,0x9ccdb0dad9ce1b5b3624c3216491c126183885927203683c2f050c85e08950bc1124b034208e8730b24c3216491a104723551258fa969aa4ae27d4b7481e78e903cf089e99b7a40f,0xb3218950c436089405c8e30878225433044a2c0e872f4c34db8dd579f51dce59ccda71399b4e30cea7a3cf0d3772ce78cea7a619e337774db8dd8ebbabacf4eabcf0dd478cdddce5,0x1c928928685c310d0b24c310d0b254300b8c430d0830b1c8d494498621a150c43418958a9ebe3173ee6773b7209ef6bb2f96132a7d3bc4ce66d899bcdf11369be22729fb34cd3f83,0xc6218703924c300a861b0e06a4a860f00a31c62185c361c0fc72352512618054312a1805430d4950c1e014638c430fc56391a928930c4312a1886c112a1886254300a58c62187582,0x514d544969adc54535495c544964fd9a666a4fd96336699e7b398eb24693f8dcda7b069d8cd9a61334fd9a669f5a59a669fb2d9a666a7ec693fbecd5956966984cd3e05430e21805,0x9df327bc7e64f78f3e9dbb63d897a619dd36e33b712f479e19cb39e33b63d897a3cf0cee72ce66dc6c4e226dc6c4e2273c6c4e2273364c28a6a92b8a614535d02f126be4c2892d35,0x1c60a1838c112a1838c112618581b0e075821c928923824c30710b24c307049860d06c3820c2c72352512618388543071062529147409fd12c2d5a0512c3a16aa9147409fd127b3e,
 0x9bbb9cb399b71a71ad9cf1a71ad9b71a71ad9ccd8930c1c0e4930c200d0830b1c8d4944986126190a24c307049866406c3885128930c1c12618381c926182e1b0e07e391a928930c,0x1a928930c2c608950c2c0eb0439251261834858e4930c1a10616391a928930c85432144a8312a1906251267336e34e38d389ccd9d5269c4ddcb39e33aa70f19bbba6dc67549a70f1,0x86430b306251253e9fef466cd33b24693fe0b24693fdfef7753b19b34c26647228fc56391a928930c1c0e4930c170d8703f1c8d49449860140a861a92a18051e014638c430fc5639,0x7f9ed156eb75badd6d2c92a18052ca186a4a861646a4a860f00b4e8b164638c430fc56391a928930c2cc2e19162c8d2163924c30b30b254322c591a10616391a928930c861660c4a,0xc0dcae4dec0f40f47bb75b7a07a3ddbbc3a844f481e78e873ce47a3da2adc7a3ddb8968b3d1eedd6d3d1eedda9b5daad324b692ce68b391e8f68ab71eedcff3ddbada7bb73fa496d,0x49a6144969ac308e2b1c926183f1a92a1847228fc56391a928930c02a187e3525430780518e310c3f158e46a4a24c30690b1c926183420c2c7235251261906254320c4a24c3218de,0x78bc5e4f1f8a2511], none⟩
private def table12Part3 : GraphWordTable := ⟨5511, 2, #[
 0xfd540000005000000ffffffffffffe40,0x5500000eaaa400a0000000eaaa50000f,0x90003aaa9540000100003fffffffffea,0xafaa950feaa95503a95400a90029000a,0x3fd55503ea5554000faa55540002aaa7,0xa5fffaaa5500ffeaa55503feaa955400,0xa50faaa503faa9550002a8002aaa5fea,0x54003faaa5500d400a0000000faa94ea,
 0x6aaa57eaa953aa943eaa9503feaaa555,0x90faa950faaa540a954000000000aaa9,0xfaaa5500feaa9503d50aaa00000000fa,0x553ff55502aaa6aaa96aaaa57ff57f57,0xaa955aaaa9555aaaaa555ffea9554ff5,0x6aaa95fea557fd550aa9aaa96aaa95aa,0x5540fa93ea9500aa6aa56aa9aaa95969,0xa55aa57ff54aaa97feaa54ffd553fff5,
 0x3aaaaaaa54000000000eaafaaaaa96aa,0x3aa9555400000000003faaaa9540000,0x5aa56a955fa5543fa9555003d5034000,0xaa5aaaa955ea54e950f54fd503f5400a,0x540003ea8000002aa5aaa5757f50aa96,0x5003f5503f5550003ffd554000000ffd,0xaa940000555400002aa955000aaa55,0xaa54000003feaaa954000000000eaa50,
 0x40002aa540000a9000000faa554000fa,0xfd5554000003fd500003f54000000ffa,0xaaaaa95555500000000ffeaa95000003,0x2aaaa95400000feaa9555000000fffe,0xffeaaaa55554000000fff9402aaa5000,0xaaa950000ffaaa5540000,0xfff55500000f540000ffffffeaaaa954,0x2aaaaa9555500000feaa95540000,
 0x3fffffeaaaa550000aaaaaa5555500,0xaa540aaaa9550000aaaa95540003f550,0xfaa95000a9a6a95fd53faaa50faa540f,0x240aa9002a9002a903fd3fd43eaaa40,0x5554000003beaaaaa55000000000e900,0x3ffbfea40015002aa9000feaaaa,0xfffd55554000003ffffd55555,0xffaaaa955540000003ffaaaaa5555400,
 0x3ffffffffffffd2aaaaa95550000003,0xaa55540000ffd555400003ffd5550000,0xaaa9555540000000aaaaa55500002aaa,0xaaa540000aaaa0002aaaa9540000aaaa,0xeaaa5003feaaaaa55540000000000fea,0xfeaaaaa555500000000003,0x400000003aaaa40000028eaa95555000,0xa950000a955500000a94002a950003d,
 0xbfeaaaa555500000000002aaa5000900,0xff5554000000fffaaaa9555000000002,0xffeaaa555000003fd55500000003f,0xd50003ffaaa54000002aaa000002bf54,0xaaaa55550000000003fffffff,0xaaaa555500000000ffffeaaa554,0xf54000000ea9000ea90000aa9550,0x540eaa9500000003aa403aaaa9540000,
 0xa9e94feaaa55555400000003fa9,0x2aa5000029400000000002aaa550,0x3ff55554000000003fea954000faa954,0xa550ffaaaa555540000000003fea9540,0x5000000a7a93feaaa5555000000000fe,0x400ea900002aa9554000000fffaaa955,0xfea9540d400000ea40faa54000ea,0x950000002a7ea53feaaaa95555400000,
 0xffaa9540000ffaa540003fffeaaa,0xffaa5403faa55003faa5400ffaa9540,0x550000000003fea9540ffd5550000000,0xaa957fa953fd55500000ff55,0xa9aaaaa5550000002aa56aaaaaa55555,0xeaaaa90000002aaaaaaa555400000002,0x3faaaa550000003aeaaaa500000000,0x5400000000000feaaaa9554000000000,
 0xfaaa9400000003ea94003ea955,0xa95f5fd503fa95003f500fa803f5400,0x7f5403f50154000a96aaa95554000000,0x3faa5500000eba955400000a96a57f5,0xaaa55540000003fd55000000fea95000,0xfa9500fd5540000000fea95400003bfe,0xa5402aaa9555400000aa5500fd550000,0xfea9540003faa540000ebaaaa550000a,
 0xaa5500f5500003ea54003fd540000,0xaa0002aa0000a0a80a940aaa955500,0x900eaa540000000000aa00003aa90000,0xe4feaa9540000000feaaa5500000ea,0x903fd550000003faa9540000003ea540,0x3aa9540000aaa000000aa80002a00a,0x3400], none⟩
def table12 : GraphWordTable := ⟨5511, 0, #[], some (fun i => (table12Part0Dictionary.word (table12Part0.word i)) + ((table12Part1Dictionary.word (table12Part1.word i)) <<< 4) + ((table12Part2Dictionary.word (table12Part2.word i)) <<< 52) + ((table12Part3.word i) <<< 64))⟩
def masks12 : Array ℕ := table12.maskArray

end Erdos23Residual25D12

end

/- FastResidualCertificates -/
section

namespace Erdos23Catalogue.FastResidual

open Erdos23Enumeration
def lowerNeighbors (word n : ℕ) : ℕ :=
  (word >>> (n * (n - 1) / 2)) % 2 ^ n
theorem testBit_lowerNeighbors (word : ℕ) {n i : ℕ} (hi : i < n) :
    (lowerNeighbors word n).testBit i = adj word i n := by
  simp [lowerNeighbors, Nat.testBit_mod_two_pow, hi, adj, position, hi.ne,
    max_eq_right hi.le, min_eq_left hi.le]
theorem and_lowerNeighbors_eq_zero (word n p : ℕ) :
    (p &&& lowerNeighbors word n) = 0 ↔
      ∀ i < n, p.testBit i = true → adj word i n = false := by
  constructor
  · intro h i hi hp
    have he := congrArg (fun w : ℕ => w.testBit i) h
    simpa [Nat.testBit_and, hp, testBit_lowerNeighbors word hi] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [Nat.testBit_and, testBit_lowerNeighbors word hi]
      cases hp : p.testBit i <;> simp [hp, h i hi]
    · simp [lowerNeighbors, Nat.testBit_mod_two_pow, hi]
def independentProfiles (word : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let rest := independentProfiles word n
    let exclude := lowerNeighbors word n
    rest ++ (rest.filter fun p => (p &&& exclude) == 0).map (fun p => p + 2 ^ n)
theorem independentProfiles_eq (word n : ℕ) :
    independentProfiles word n = Erdos23Enumeration.independentProfiles word n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (p : ℕ) : ((p &&& lowerNeighbors word n) == 0) =
        (List.range n).all (fun i => !p.testBit i || !adj word i n) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, and_lowerNeighbors_eq_zero, List.all_eq_true]
      constructor
      · intro h i hi
        cases hp : p.testBit i <;> simp [hp, h i (List.mem_range.1 hi)]
      · intro h i hi hp
        simpa [hp] using h i (List.mem_range.2 hi)
    simp only [independentProfiles, Erdos23Enumeration.independentProfiles, ih, he]

end Erdos23Catalogue.FastResidual

end

/- FastDegreeTwelveCertificate -/
section

namespace Erdos23Profile

open Finset Erdos23Enumeration
private theorem ones_succ (t mask : ℕ) :
    ones (t + 1) mask = ones t mask + (if mask.testBit t then 1 else 0) := by
  rw [ones, List.range_succ, List.filter_append, List.length_append]
  cases h : mask.testBit t <;> simp [ones, h]
private theorem ones_add (a b mask : ℕ) :
    ones (a + b) mask = ones a mask + ones b (mask >>> a) := by
  induction b with
  | zero => simp [ones]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, ones_succ, ones_succ, ih,
      Nat.testBit_shiftRight, Nat.add_assoc]
private def nibbleCount (mask : ℕ) : ℕ :=
  (0x4332322132212110 >>> (4 * (mask % 16))) % 16
private theorem nibbleCount_checked : ∀ i : Fin 16, nibbleCount i.val = ones 4 i.val := by
  decide +kernel
private theorem nibbleCount_eq (mask : ℕ) : nibbleCount mask = ones 4 mask := by
  have h := nibbleCount_checked ⟨mask % 16, Nat.mod_lt _ (by decide)⟩
  have hleft : nibbleCount (mask % 16) = nibbleCount mask := by simp [nibbleCount]
  have hright : ones 4 (mask % 16) = ones 4 mask := by
    simp only [ones_eq_sum]
    apply sum_congr rfl
    intro i _
    have hbit : (mask % 16).testBit i.val = mask.testBit i.val := by
      change (mask % (2 ^ 4)).testBit i.val = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [hbit]
  simpa only [hleft, hright] using h
def countTwelve (mask : ℕ) : ℕ :=
  nibbleCount mask + (nibbleCount (mask >>> 4) + nibbleCount ((mask >>> 4) >>> 4))
theorem countTwelve_eq (mask : ℕ) : countTwelve mask = ones 12 mask := by
  simp only [countTwelve, nibbleCount_eq]
  rw [show 12 = 4 + 8 by decide, ones_add, show 8 = 4 + 4 by decide, ones_add]
private def coefficientTwelve (row : Row 12) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(countTwelve mask : ℤ)
  | .edgeUpper => countTwelve mask
  | .degree i => if mask.testBit i.val then 1 else 0
  | .cut colors => -(min (1 + countTwelve (mask &&& ((2 ^ 12 - 1) ^^^ colors)))
      (countTwelve (mask &&& colors)) : ℤ)
private theorem coefficientTwelve_eq (row : Row 12) (mask : ℕ) :
    coefficientTwelve row mask = coefficient row mask := by
  cases row <;> simp [coefficientTwelve, coefficient, countTwelve_eq, addedLoss]
def verifiesTwelve (lo hi d beta word : ℕ) (rows : List (Row 12 × ℕ)) (lower : ℤ) : Bool :=
  verifiesWith lo hi d beta word rows lower (Erdos23Catalogue.FastResidual.independentProfiles word 12)
    coefficientTwelve
theorem verifies_of_verifiesTwelve {lo hi d beta word : ℕ} {rows : List (Row 12 × ℕ)} {lower : ℤ}
    (h : verifiesTwelve lo hi d beta word rows lower = true) : verifies lo hi d beta word rows lower :=
  verifies_of_verifiesWith (Erdos23Catalogue.FastResidual.independentProfiles_eq word 12)
    coefficientTwelve_eq h

end Erdos23Profile

end

/- IndependentCut -/
section

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical
noncomputable def colorDegree (G : SimpleGraph V) (T : Finset V) (c : Col)
    (x : V) (b : Fin 2) : ℕ :=
  ∑ y ∈ T, if c y = b then w G x y else 0
theorem exists_loss_extend_independent (G : SimpleGraph V) (S T : Finset V)
    (disjoint : Disjoint S T) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (c : Col) :
    ∃ f : Col, (∀ y ∈ T, f y = c y) ∧
      loss G f (S ∪ T) =
        loss G c T + 2 * ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
  let chooseColor (x : V) : Fin 2 :=
    if colorDegree G T c x 0 ≤ colorDegree G T c x 1 then 0 else 1
  let f (x : V) : Fin 2 := if x ∈ S then chooseColor x else c x
  have agree (x : V) (hx : x ∈ T) : f x = c x := by
    have hnot : x ∉ S := fun hs => Finset.disjoint_left.1 disjoint hs hx
    simp [f, hnot]
  refine ⟨f, agree, ?_⟩
  have insideS : (∑ x ∈ S, ∑ y ∈ S, mono G f x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [mono, w, independent x hx y hy]
  have insideT : (∑ x ∈ T, ∑ y ∈ T, mono G f x y) = loss G c T := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [mono, mono, agree x hx, agree y hy]
  have cross : (∑ x ∈ S, ∑ y ∈ T, mono G f x y) =
      ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
    apply sum_congr rfl
    intro x hx
    have hcost : (∑ y ∈ T, mono G f x y) = colorDegree G T c x (chooseColor x) := by
      unfold colorDegree
      apply sum_congr rfl
      intro y hy
      rw [mono, agree y hy]
      have fx : f x = chooseColor x := if_pos hx
      simp only [fx, eq_comm (a := chooseColor x)]
    rw [hcost]
    by_cases h : colorDegree G T c x 0 ≤ colorDegree G T c x 1
    · simp [chooseColor, h]
    · simp [chooseColor, h, min_eq_right (le_of_not_ge h)]
  have crossSym : (∑ x ∈ T, ∑ y ∈ S, mono G f x y) =
      ∑ x ∈ S, ∑ y ∈ T, mono G f x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [mono, eq_comm (a := f x), w, G.adj_comm]
  simp only [loss, total]
  simp only [sum_union disjoint, sum_add_distrib, insideS, crossSym, insideT, zero_add]
  change _ = loss G c T + _
  rw [cross]
  omega

end N5Reduction

end

/- RootedProfileCut -/
section

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical
private theorem mass_eq (G : SimpleGraph V) :
    mass G univ = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, mass, total, ← Finset.sum_product']
  rfl
private theorem degreeOn_eq (G : SimpleGraph V) (x : V) :
    degreeOn G univ x = G.degree x := by
  simp [degreeOn, w, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
private theorem mass_union_independent (G : SimpleGraph V) {S T : Finset V}
    (hdis : Disjoint S T) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    mass G (S ∪ T) = mass G T + 2 * ∑ x ∈ S, degreeOn G T x := by
  have hz : (∑ x ∈ S, ∑ y ∈ S, w G x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [w, hs x hx y hy]
  have hc : (∑ x ∈ T, ∑ y ∈ S, w G x y) = ∑ x ∈ S, ∑ y ∈ T, w G x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [w, G.adj_comm]
  simp only [mass, total, degreeOn, sum_union hdis, sum_add_distrib, hz, hc, zero_add]
  omega
private theorem weight_sum_equiv {t : ℕ} (W : Finset V) (e : Fin t ≃ ↥W) (a : V → ℕ) :
    (∑ i : Fin t, a (e i)) = ∑ x ∈ W, a x :=
  (e.sum_comp (fun x => a x)).trans (sum_coe_sort W a)
private theorem noTriangle (G : SimpleGraph V) (ht : G.CliqueFree 3) {v x y : V}
    (vx : G.Adj v x) (vy : G.Adj v y) : ¬ G.Adj x y := by
  intro xy
  exact ht {v, x, y} (is3Clique_triple_iff.mpr ⟨vx, vy, xy⟩)
set_option maxHeartbeats 1500000 in
theorem cut_of_verified_residual {t d lo hi : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = 25)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t 26 masks)
    (verified : ∀ word ∈ masks, ∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
      Erdos23Profile.verifies lo hi d 26 word rows lower) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! bad
  let S := G.neighborFinset v
  let T : Finset V := univ \ S
  let W := T.erase v
  have cardS : S.card = d := hv
  have vT : v ∈ T := by simp [T, S]
  have vnot : v ∉ S := by simp [S]
  have disjoint : Disjoint S T :=
    Finset.disjoint_left.2 (fun _ hS hT => (mem_sdiff.1 hT).2 hS)
  have union : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have cardW : W.card = t := by
    rw [show W = T.erase v by rfl, card_erase_of_mem vT]
    change (univ \ S).card - 1 = t
    rw [card_sdiff_of_subset (subset_univ S), cardS]
    simp only [card_univ, Fintype.card_fin, V]
    omega
  have independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v x := by simpa [S] using hx
    have hvy : G.Adj v y := by simpa [S] using hy
    exact noTriangle G ht hvx hvy hxy
  have isolated : ∀ x ∈ T, ¬ G.Adj v x := by
    intro x hx h
    exact (Finset.mem_sdiff.1 hx).2 (by simpa [S] using h)
  have lossT (c : Col) : loss G c T = loss G c W := by
    have hd : ∀ x : V, mono G c x x = 0 := by simp [mono, w]
    have hs : ∀ x y : V, mono G c x y = mono G c y x := by
      intro x y
      simp [mono, eq_comm (a := c x), w, G.adj_comm]
    change total (mono G c) T = _
    rw [decompose _ hs hd T vT]
    have hz : (∑ j ∈ W, mono G c v j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [mono, w, isolated j (mem_of_mem_erase hj)]
    change loss G c W + 2 * (∑ j ∈ W, mono G c v j) = _
    simp [hz]
  have monoZero : mono G (fun _ => 0) = w G := by
    funext x y
    simp [mono]
  have massT : mass G T = mass G W := by
    simpa only [loss, mass, monoZero] using lossT (fun _ => 0)
  let e₀ : Fin t ≃ ↥W := (Finset.equivFinOfCardEq cardW).symm
  let A : Erdos23Enumeration.AdjMatrix t := fun i j => decide (G.Adj (e₀ i) (e₀ j))
  have ha : Erdos23Enumeration.orderedEdges A = mass G W := by
    unfold Erdos23Enumeration.orderedEdges Erdos23Enumeration.degree mass total
    simp only [A, decide_eq_true_eq]
    change (∑ i : Fin t, ∑ j : Fin t, w G (e₀ i) (e₀ j)) = _
    have inner (i : Fin t) := weight_sum_equiv W e₀ (w G (e₀ i))
    simp_rw [inner]
    exact weight_sum_equiv W e₀ (fun x => ∑ y ∈ W, w G x y)
  have asym : Erdos23Enumeration.Symmetric A := by
    intro i j
    change decide (G.Adj (e₀ i) (e₀ j)) = decide (G.Adj (e₀ j) (e₀ i))
    simp only [G.adj_comm (e₀ i) (e₀ j)]
  have aloop : Erdos23Enumeration.Loopless A := by
    intro i
    simp [A]
  have lowCore : 52 ≤ Erdos23Enumeration.orderedEdges A := by
    obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S T disjoint independent (fun _ => 0)
    rw [union] at hf
    have hEq : loss G f univ = mass G W := by
      have zeroLoss : loss G (fun _ => 0) T = mass G T := by
        unfold loss mass
        rw [monoZero]
      rw [zeroLoss, massT] at hf
      simpa [colorDegree] using hf
    have h := bad f
    obtain ⟨q, even⟩ := Erdos23Enumeration.even_orderedEdges A asym aloop
    omega
  obtain ⟨word, hmem, _, p, hmatrix⟩ := coverage A asym aloop
    (fun i j k => by
      simp only [A, decide_eq_true_eq, decide_eq_false_iff_not]
      intro hij hjk hik
      exact noTriangle G ht hij.symm hjk hik)
    lowCore
  let e : Fin t ≃ ↥W := p.trans e₀
  have adjacency (i j : Fin t) :
      decide (G.Adj (e i) (e j)) = Erdos23Enumeration.adj word i.val j.val := by
    exact congrFun (congrFun hmatrix i) j
  obtain ⟨rows, lower, hc⟩ := verified word hmem
  let profiles (x : V) :=
    Erdos23Enumeration.encodeMask t (fun i =>
      if h : i < t then decide (G.Adj x (e ⟨i, h⟩)) else false)
  have bits (x : V) (i : Fin t) :
      (profiles x).testBit i.val = decide (G.Adj x (e i)) := by
    change (Erdos23Enumeration.encodeMask t _).testBit i.val = _
    rw [Erdos23Enumeration.testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]
  have tInsert : insert v W = T := insert_erase vT
  have vnotW : v ∉ W := Finset.notMem_erase _ _
  have intoW (x : V) : Erdos23Profile.ones t (profiles x) = degreeOn G W x := by
    rw [Erdos23Profile.ones_eq_sum, degreeOn, ← weight_sum_equiv W e]
    apply sum_congr rfl
    intro i _
    simp [bits, w]
  have intoT (x : V) : degreeOn G T x = w G x v + Erdos23Profile.ones t (profiles x) := by
    rw [← tInsert, degreeOn, sum_insert vnotW, intoW]
    rfl
  have maskMass : 2 * Erdos23Profile.maskEdges t word = mass G W := by
    have h := Erdos23Enumeration.even_orderedEdges A asym aloop
    have same := Erdos23Enumeration.orderedEdges_relabel A p
    rw [hmatrix] at same
    rw [Erdos23Profile.maskEdges, same, Nat.mul_comm 2, Nat.div_mul_cancel h, ha]
  apply (Erdos23Profile.checked_profiles_impossible rows lower hc cardS heLo heHi
    (profile := profiles) ?_ ?_ ?_ ?_).elim
  · have h := mass_union_independent G disjoint independent
    rw [union, mass_eq, massT] at h
    have hd : (∑ x ∈ S, degreeOn G T x) = d + ∑ x ∈ S, Erdos23Profile.ones t (profiles x) := by
      simp_rw [intoT, sum_add_distrib]
      congr 1
      rw [← cardS]
      calc
        _ = ∑ _ ∈ S, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          have hvx : G.Adj v x := by simpa [S] using hx
          simp [w, hvx.symm]
        _ = S.card := by simp
    omega
  · intro i
    have coreDegree : Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) i =
        degreeOn G W (e i) := by
      rw [degreeOn, ← weight_sum_equiv W e]
      unfold Erdos23Enumeration.degree
      apply sum_congr rfl
      intro j _
      simp [Erdos23Enumeration.matrix, ← adjacency, w]
    have intoS : (∑ x ∈ S, if (profiles x).testBit i.val then 1 else 0) = degreeOn G S (e i) := by
      apply sum_congr rfl
      intro x _
      simp [bits, w, G.adj_comm]
    have hvz : w G (e i) v = 0 := by
      have hw : (e i : V) ∈ T := mem_of_mem_erase (e i).property
      simp [w, G.adj_comm, isolated _ hw]
    have dt : degreeOn G T (e i) = degreeOn G W (e i) := by
      rw [← tInsert, degreeOn, sum_insert vnotW, hvz, zero_add]
      rfl
    have hdeg : degreeOn G S (e i) + degreeOn G T (e i) = G.degree (e i) := by
      rw [← degreeOn_eq G (e i), ← union]
      unfold degreeOn
      rw [sum_union disjoint]
    rw [coreDegree, intoS, ← dt, add_comm, hdeg]
    exact hmax _
  · intro colors
    let c (x : V) : Fin 2 :=
      if hx : x ∈ W then if colors.testBit (e.symm ⟨x, hx⟩).val then 1 else 0 else 0
    have cv : c v = 0 := dif_neg vnotW
    have ci (i : Fin t) : c (e i) = if colors.testBit i.val then 1 else 0 := by
      simp [c, (e i).property]
    have cross (x : V) (hx : x ∈ S) :
        min (colorDegree G T c x 0) (colorDegree G T c x 1) =
          Erdos23Profile.addedLoss t colors (profiles x) := by
      rw [Erdos23Profile.addedLoss_eq_sum]
      have one : w G x v = 1 := by
        have h : G.Adj v x := by simpa [S] using hx
        simp [w, h.symm]
      simp only [colorDegree, ← tInsert, sum_insert vnotW, cv, one,
        Fin.zero_ne_one, if_false, zero_add]
      simp_rw [← weight_sum_equiv W e, ci]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro i _
        simp only [bits, w]
        cases colors.testBit i.val <;> by_cases h : G.Adj x (e i) <;> simp [h]
      · apply sum_congr rfl
        intro i _
        simp only [bits, w]
        cases colors.testBit i.val <;> by_cases h : G.Adj x (e i) <;> simp [h]
    let D : Erdos23Enumeration.AdjMatrix t :=
      fun i j => Erdos23Enumeration.adj word i.val j.val &&
        (colors.testBit i.val == colors.testBit j.val)
    have symmetric : Erdos23Enumeration.Symmetric D := by
      intro i j
      simp only [D, Erdos23Enumeration.adj_symm word i.val j.val]
      cases colors.testBit i.val <;> cases colors.testBit j.val <;> rfl
    have loopless : Erdos23Enumeration.Loopless D := by
      intro i
      simp [D, Erdos23Enumeration.adj]
    have coreLoss : Erdos23Enumeration.orderedEdges D = loss G c W := by
      unfold Erdos23Enumeration.orderedEdges Erdos23Enumeration.degree loss total
      simp_rw [← weight_sum_equiv W e]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hg : G.Adj (e i) (e j)
      · cases hi : colors.testBit i.val <;> cases hj : colors.testBit j.val <;>
          simp [D, mono, w, ci, ← adjacency, hg, hi, hj]
      · simp [D, mono, w, ← adjacency, hg]
    have hl : 2 * Erdos23Profile.maskLoss t word colors = loss G c W := by
      change 2 * (Erdos23Enumeration.orderedEdges D / 2) = _
      rw [Nat.mul_comm 2, Nat.div_mul_cancel (Erdos23Enumeration.even_orderedEdges D symmetric loopless),
        coreLoss]
    obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S T disjoint independent c
    rw [union, lossT c, ← hl] at hf
    have hcross := sum_congr (s₁ := S) rfl cross
    rw [hcross] at hf
    have hb := bad f
    omega
  · intro x hx
    refine ⟨Erdos23Enumeration.encodeMask_lt _ _, ?_⟩
    intro i j hi hj
    rw [bits, decide_eq_true_eq] at hi hj
    rw [← adjacency, decide_eq_false_iff_not]
    exact noTriangle G ht hi hj

/-- At degree at least 14, a neighborhood cut leaves at most ten nonisolated vertices
on its other side. Mantel's theorem bounds their edges by 25. -/
theorem cut_of_degree_ge_fourteen (G : SimpleGraph V) (ht : G.CliqueFree 3) (v : V)
    (hv : 14 ≤ G.degree v) : ∃ c, loss G c univ ≤ 50 := by
  classical
  let S := G.neighborFinset v
  let T : Finset V := univ \ S
  let W := T.erase v
  have vT : v ∈ T := by simp [T, S]
  have disjoint : Disjoint S T := Finset.disjoint_left.2 (fun _ hs ht => (mem_sdiff.1 ht).2 hs)
  have union : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
    fun x hx y hy => noTriangle G ht ((G.mem_neighborFinset v x).1 hx) ((G.mem_neighborFinset v y).1 hy)
  have hz : (∑ x ∈ W, w G v x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ht : x ∈ T := mem_of_mem_erase hx
    have hn : ¬ G.Adj v x := fun ha => (mem_sdiff.1 ht).2 ((G.mem_neighborFinset v x).2 ha)
    simp [w, hn]
  have eqMass : mass G T = mass G W := by
    unfold mass
    rw [decompose (w G) (by intro i j; simp [w, G.adj_comm i j]) (by intro i; simp [w]) T vT]
    change total (w G) W + 2 * (∑ x ∈ W, w G v x) = _
    rw [hz]
    simp
  have cardW : W.card ≤ 10 := by
    change 14 ≤ S.card at hv
    rw [show W = T.erase v by rfl, card_erase_of_mem vT]
    change (univ \ S).card - 1 ≤ 10
    rw [card_sdiff_of_subset (subset_univ S)]
    simp only [card_univ, Fintype.card_fin, V]
    omega
  let J := G.induce (W : Set V)
  have hJ : J.CliqueFree 3 := by
    apply (G.cliqueFree_induce_iff (W : Set V) 3).2
    intro A _ hA
    exact ht A hA
  have hE := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hJ
  dsimp only at hE
  have hsize : Fintype.card ↥(↑W : Set V) = W.card := Fintype.card_coe W
  rw [hsize] at hE
  have hrem : (W.card % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  have hsq : W.card ^ 2 ≤ 100 := by
    simpa [pow_two] using Nat.mul_le_mul cardW cardW
  have hj : J.edgeFinset.card ≤ 25 := by
    dsimp at hE
    rw [hrem] at hE
    omega
  have massW : mass G W = 2 * J.edgeFinset.card := by
    rw [J.two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
    change (∑ x ∈ W, ∑ y ∈ W, w G x y) = ∑ x : W, ∑ y : W, w G x y
    have h (x : V) := sum_coe_sort W (w G x)
    simp_rw [h]
    exact (sum_coe_sort W (fun x : V => ∑ y ∈ W, w G x y)).symm
  obtain ⟨c, _, hc⟩ := exists_loss_extend_independent G S T disjoint hs (fun _ => 0)
  rw [union] at hc
  have hcut : loss G (fun _ => 0) T = mass G T := by
    have h : mono G (fun _ => 0) = w G := by
      funext x y
      simp [mono]
    simp only [loss, mass, h]
  rw [hcut, eqMass, massW] at hc
  simp [colorDegree] at hc
  exact ⟨c, by omega⟩

end N5Reduction

end

/- CompactWitnesses -/
section

namespace Erdos23Residual25D12
open Erdos23Enumeration
private def table11Part0Dictionary : GraphWordTable := ⟨1, 4, #[
 0x3], none⟩
private def table11Part0 : GraphWordTable := ⟨1188, 0, #[
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
 0x0,0x0,0x0], none⟩
private def table11Part1Dictionary : GraphWordTable := ⟨118, 40, #[
 0x600632ce5be0e00cce5ba0e00cce5b81e00cce5b26e00cce5b19e00cce5b22e00cce5b06e00cce5b81600cce5bc0220cce5ba05192365ba25192365b605192365b585192365b225192365b906092365ba05092365ba01992365ba21992365b861992365b601992365b511992365b501992365b491992365b411992365b261992365b221992365b191992365b111992365b091992365b061992365b221192365b090692365b58c10c365b26c10c365b49c10c365b19c10c365b2419c48a5b0619c48a5b9819c48a5b8919c48a5b6419c48a5b6219c48a5b2619c48a5b1919c48a5b9864c48a5b8970e0499b0946e0499b8646e0499b7046e0499b4646e0499b8219e0499b6019e0499b4219e0499b0619e0499b8919e0499b8619e0499b7019e0499b4619e0499b3119e0499b2919e0499b1919e0499b6816d0a4875229e049b1,0x9966ccce5b6666ccce5b2666ccce5b1966ccce5b0966ccce5b0666ccce5b0266ccce5b0166ccce5b8919ccce5b8119ccce5b8019ccce5b2619ccce5b1919ccce5b0919ccce5b0619ccce5b0219ccce5b0119ccce5b2006ccce5b0106ccce5b6006ccce5b2206ccce5b0906ccce5b0606ccce5bc0c04cce5b80464cce5bc0464cce5b89464cce5b81464cce5b62464cce5b60464cce5b22464cce5b09464cce5b06464cce5bc0424cce5b81424cce5b44424cce5b42424cce5bc0064cce5b81064cce5b60064cce5b42064cce5b402632ce5b012632ce5bc22632ce5bc02632ce5b462632ce5b422632ce5b262632ce5b092632ce5b062632ce5b261932ce5b191932ce5b091932ce5b061932ce5b], none⟩
private def table11Part1 : GraphWordTable := ⟨1188, 7, #[
 0xe1c3060c183060c183060c142850a142850a142850a1428408102040810203060c183060c183060c1820408102040810204081020408080,0x2448912224489122448902040810203c70e1c3468d1a3060c182c58a142850a142850a12244891224489122440810204080e1c3870e1c387,0x366cd9b386cd9b366c9123468d1a3468d1a3264c993264c993060c172e5cb972c58b162c58b152a54a142850a142850a13264c993264c993,0x4c993264c993264c993264c993264c992a548912244891224489122448912244891224488d121408101f3c78f1c3870e1c3874e9d3a74e9b,0x5ab56ad5ab56ad5ab56ad5ab162c58b162c58b162c56ad52a54a952a54a952a54a952a54a952a54a952952a142850a142850a142850a1427,0x5cb972e5cad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5a54a952a54a952a54a952a54a952a54a952a54a952a54a956ad5ab56ad5ab56ad,0x6ed9b366cd9b3668d1a3468d1a3468d5ab56ad5ab56ad5ab56ad5a3468d1a3468d1a3468d1a3466c993264c993262c182f5eb972e5cb972e,0x81020408101fbe7cf9f3e7cf9f3e7cf9f3e7af1e3b76eddbb76eddbb76eddbb76eddbb76eddbb76e9d3a74e9d3a74e9d3a74e9cb86eddbb7,
 0x8f1e3468d1a3468d1a3468b162c58b162c58b162c5891224489122448912244890e1c3870e1c3870e1c3870e1c3870e142850a14283060c1,0x8b2e5cb972e5ca952a54a952a54a952a54a952a4c993264c99322448912244891224489122448912244891224488f1e3c78f1e3c78f1e3c7,0xa142850a142850a142850a142850a1427ce9b264c993264c993264c993264c9933264c99322c58b162c58b162c58b162c58b162c58b162c5,0xb15ebd7af5ebd7af5ebd7af5ebd7af5ab56ad5ab56ad5ab56ad5aad5ab56ad5ab56ad5ab4e9d3a74e9d3a74e9d3a74ea54a74a8d0a142850,0xbb76e5cb972e5cb972ddbb76eddbb76eddbb76eddbb76eddbb76ad5ab56ad5ab56ad5ab56ad59b366cd9b366cd9b366cd9b362c58b162c58,0xc3870e1c3870e1c383060c183060bf7efdfbf7efdfbf7addbb76eddbb76eddbb76ed5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56aedd,0xcf9f3e7cf9f3e7cf9f3e7cf9f3e7cd9b365cb972e2c58b162c58b162c58b264c993260c183060c183060c183060c1831e3c78f1e3c58b162,0xd9b366cd9b366cd9af56ad5ab56ad5ab56ad5ab56ad3a74e9d3a74e9d3a74e9d3a74e9d3a7468d1a3468d1a3468d1a3468d1a3468cf9f3e7,
 0xd5ab56ad5ab56acf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cd9b366cd9b366cd9b366dbb76eddbb76eddbb76eddbb76ecd9b366c,0xe7cb972e5cb972e5cb972e5cb972e5cb8f1e3c78f1e3c78f1e3c3870e1c3870e1c3870e1c37efdfbf76eddbb76ed7af5ebd7af5ebd5ab56a,0xebd7af5ebd7af5ebd7af5ebd7af4e9d3a74e9d3a74e7cf9f3e7cf9f3e7cf9f3], none⟩
private def table11Part2Dictionary : GraphWordTable := ⟨215, 11, #[
 0x86292491510510913042482603206204c19a184398330460358150590b03509a12a12c2544d0398328630c4384704d82a8541b283604c0e094128146088508a09700d0190302304580a1106112218380460620a40cb81708,0x68340641c8184302601ac148a904a0921212414608a1106124228139052018420829042024520a0024018540e8180180280408d0120144280480820c0140208220220240305889381828a1844432060858092c048c290d11,0x88b1048990318ac06c0c014468850098110a2041080550284501e120108008004081022110780800e00c208000800a10440c2160201202300212021c020522188b03892e04e08c911a135a48b301200e08831420c8451c05,0xccd19132198a3502810c180019180122240420811c40c811102082044104889], none⟩
private def table11Part2 : GraphWordTable := ⟨1188, 8, #[
 0x807171016150c0b0a09080706100e15141312110c0a09080706050f0d0c0b0a090605100f0d0c0b0a090807060504100f0e0d0c0b0a09080706050403020100,0x3332302e31302f2e0d2d282c222b212a29281528062807060523212026241d272421201f1e26251c24232221201f1e1d1c1b181a0c0b0908190e18140c0b0a09,0x184809473d464544340243424140243f1f1e253e402423213f1e3e1b1838093b3809373d103c150b0937083809360b3b0a383a09363505393809370836353402,0xf5e5a0c5d0b5c3a59095b544a534452504e0f390e5a0b3a595857560755544a534452345102504f4e0e0e0e4d4c30300e4837484b37454a444909474544340e,0x685b6756665554535265504f4e195a0b3a5956545351504e10645f6016635a0b3a5958575607555445625251614f4e0e605f5a0b3a595857544a5351504f4e0e,0x6f6d2f6c2e412c7e1f7b1e2a80797f787675747271706f6d2f6c2e41277e227d7c1f7b1e7a79783e77767574737271706f6e6d2f6c2e0f1a6b6a690c5d0b5c38,0x308f8e8d8c8b8a308971884d30842e87863f1e852a80797f75716d846c2e395e5a383a5983685b545361504e105a585754514f4e1082817f81227d7c74727170,0x9c9954514f4e100d435e095b9894579354514f4e0d9b0d435e9a636a1199095b98949757933554059634514f4e6063484b959457933451024f4e921891908d8a,
 0xa696a4a25ca1970596a04e9e0f5e6a9d955ca5989796504f0f5e6a9c995c98975496514f4ea49a6a1199a3a2a1970596a0344f4e9f9e34024f4e9f9e9d95504f,0x867c8580afaeadac435ea25c2898aaa6654f4eab9f9e435e95995c989710435ea25d5c2898aa9458570755a9355451a84f4e9f9e10435e63a7995d5c98976655,0x798ebaaf76adb4bdbcbb718bb36d6c2e0e430f10101e2a8079b88eafadb5b4b3b26c2eb0867e8079baafb92b7c7b2a80b88eafb7b629adb5b4b3b22fb16c2eb0,0x54105e636aa7995d5998979354a696655110639c9d955d9756935451504f10639c995d979354514f4e9190baaec1adb48c8bc0b3842e3943391010bfbe1e2a80,0x79ba0e5e9c95995d5997c75ec62d5d59c5a52898aa975496a050c44e9e0e9b5e6a9cc3955d59839897c293102d5d970893a936654f4eab9f9e106395995d9793,0xf435e5c5998a69665c75e59a59854500e435e599854514f4e43cd82b433bb71302fb12e86cc23bfbe3f852a80b89190bab4cbbcca716dc9846cc82eb086be80,0x9c99a35d595baa93a95451a84f4e9f9e5e63a75e63c3957876adb58a6d306c2eb0867c8079af76827876b7b629adb5bb71302fb12e86be858076aead435e5998,0x5d5baac293a9d09f9e5e0f5e5d0a5c095baa0596a04e9ece10cf0d5e5d095baa0893a934024f4e9f9ece100d5e639d95a35d5baa5693a950c44f9f9e100e5e63,
 0x338bb3b2302e86cc247e23be1e79b8ba7877761bd1b5bcca716dc96c2eb086cc7e7a79b8bac1d1b5ca87b0860d5e5d095baa3d5650c44f4e9f9ece0d5ec395a3,0xce10634b95a32d5d0893a934024f4e9f9ece649d95a35650c44f9f9ece189c1199a35451a84f4e9f9ecea7a3ab9fc395a3d09f9e8079b8bab5cab086bad21caf,0xd633302e86cc5ed52898aa024e9eced4d334024f4e9f9ece6a1199a30596a0344f4e9f9e], none⟩
def table11 : GraphWordTable := ⟨1188, 0, #[], some (fun i => (table11Part0Dictionary.word (table11Part0.word i)) + ((table11Part1Dictionary.word (table11Part1.word i)) <<< 4) + ((table11Part2Dictionary.word (table11Part2.word i)) <<< 44))⟩
def masks11 : Array ℕ := table11.maskArray
private def permutationTablePart0Dictionary : GraphWordTable := ⟨717, 20, #[
 0x437504372040123639708352073510438108230139210437103451034120872108021304653346508240174213a32104051343a1005214492151954775301742100821708214082136230143760723015243170213438505240152041382105130207214072133621064210832103021843650436205203163210372103021773210436104352043160523010421343150435103421030214431204021343210,0x739604987672541582135821048213482103065440653213067312065301157022570119a4752741527315270134150305145284104763347600461334610529413612093510438201830571302932104321a38520375107621053210352144319009218092170921409213302198721487213842138421065302372141580225801528017203134850a38506021387650846207461018302657019230121305,0x36a1034a1064a1063a1064120642133458040853435803012404123051a4431a0051242930661302062140621360173631702530185214439604395043920439104356073160520710712404217a0213620316243162401045136284162831628015283143870438605293152901a9750a672096710a452094510a352092431583018530163120741607315043a2019306615377590164810637107260134810,0x40153726312540143216072166840187964879539687584923968429583274913967419573165802825418396059876185473921509215531207821007164071543065834160736101670516702267012574130657163057365092031913026204130164401631573225731045233452030614406133015430764407631630226301153023a52039510968709485064820641809375063720879019481093710,0xb4610b35101b3083482058302a2b0686b01a2b0585b0197650280312830109157259010a517193087416a7315a8765a4312a8462a8352a3852a7461a7351a3751a3421a05a2405a140421550213a230138967089671b3091b548a5b14a3b100b9677ba60a5874b3960a79601b547295475236761357615394321825140026a783a69670a291a081592a0629424096a8901607852041343180431708760185401,0x81402b5431a45100612406123a3510b730565401783054b8591b3071803530854b3850b32104a859189455894185941a8501509245091404853432504082378302408137830140523753022830560973a0853a3970a35801930781302439803619446193741b0731b06319082761635207b1504b1203b1206ab4269b415ab3259b314328052308a8905a29051b4061b30590657184020a824193050b2590b157,0x62901a38102945719457b3820b3810824315298143680436701590243a9043a8043a7043a6043a50439701643516405b36500965826b0516b05b2401b2301129052190516a4516a3516a0562a4162a3162a0152a9192041049533495092a4192a3192a0152a4152a3152a01572101ab891ab7975a0285901150422504115032176022760115402b35200b759b24310a7590b5192703127301250315140285402,0x51072735201684216802123052104521035268412680116832268313062440623305241574296b81150722507187a90b7510b721021705154325170226a4126a3126a018b306491252a9571a9571b957b2341b20417295117a4917549b4810a8b97b8a97089138351083150831203895038920389103472083950839208391004623346201584215832763010475334750047133471025841258316294162931,
 0x1ab971ab57a19570b8692630861b08ab041a3180371603715074620745207415030167301571674226741376203752021076210752170604163076140761337610736203012761908938100b21572b5107654076532543116745167356174251742b82104721347210a9302a93015630126305746503765062741627316270107514075133812037120871208412074120a24019207151042745106108262081,0xa9217a9214a9213a92100a219a8217a8214a8213a82100a218a7214a7213a72100a217a4213a42100a2140a2133a2103021a98217982149821398210972149721397210942139421090213086140861338610528718762087610871608752087510871500862708617085270851707624075248421708657086540865338650305183051728431284012643126401041833418004813041538204182031b1957,0x710323617081042710627206121308a53019730297301862138621091362923613421676213926017612030814984316970109517569016590156701193023491030528214392140695874568794687980963815427096371542658742854789215892147294140218925416298159218492189521459213592104921349210893069830298301683026830139214463019630596302963019530295301a9218,0x21309513062104621036836101730617305173022130716045160353021664123], none⟩
private def permutationTablePart0 : GraphWordTable := ⟨4117, 10, #[
 0x130000101c000140400000018120441000005000030000003c060380d010020080001c0402805000040000c0000302c0a000000000102402020080000200407018000140001003000020040000000,0x84020140a0280000802010000182004804028020001f0601e0200f000080081d0201c0000706404008040040406c05000090000201c070140a0680b01402064010601705800028120440c0540b01414,0xa42800800000000041d0142708004000000101c0440c0500001808014000100f0100000803014000480500000080000480b0240c02000028000302003c0c044260140d02c050942408c120302200000,0xb40c0000301802000060080b000030b0120000600002000080a81a0380c00408014000000001c04000120481d03c00008220001204412040010040001003004040482b0a80e0102509023060170300d,0xd0080d80b008050280204805000070d4340100107c1805c0b0200b0100403c00000000cc3202c14088080000601400028000c430048020bc150080500000010050481105402020030200a014060882e,0x50000001b04003004120301e00041100140080502c060140007c03000060083f0f803004070100003c080e405018080f43c0740f008000ec3a0680c008160e4040e4380dc1302408000070100a0140b,0x14000100502000000390200602c05000000000000c010004d1304b0201b040050280a00836044000c430048070801d0744a00020124340d04811c1d00046114440a81303041050220180010c4200000,0x80217c5e1740301c140942408c0006c400b8260601701402000060080003c1d074001700816c001682a008591605715855150030043214c520cc51140080981e13c00048070104e060180983403001,
 0x2805028051a8690840002c0b1a06702c000282102c310c01201c040001204866000120c43004807010000bc65058340106401008074630e40a014491880a0806100460010340740f03c000e00100805,0x1c06f1b8021d8190341205c260cc500680e0647507c0201c100880007c2c1d00a000021cc7207c6e07c1c0a4711c06f1b80001c040006d0842102c0b01c041b02c010081ac0807c1c020040200008421,0xa0140001c04000310c0120488420c822041c05400020001703a2003a1fc7e1f4221f07b1e8790083816c701bc2e0986014c50050260300703000100781dc1200c0e1d41e1d02202c09034120b826,0x2501225494254940480024c922449023c8e190822341d1241d0108c22c020144a184381840f01c04228020081d0e40522802008050d00200000010802248821c5b21885020020381e02c010081f02805,0x78000140a0141102c9e2740527035028120442202c0526c9a264071cc1f1b8050a00807c6f1b81f070081c000000001a06701807014090009812c1f0700706c1025c96018000000a014310c01219895,0x2a40a014a829ca60006e1d814030520cc510b8070941f070a5290881d40c290881b84028c0000002024060240b028120440b1c0080200d00c010347028817038a1070000483a038410502d2809f07832,0x48b000c01088032ac0802805070080000a02000014120000002000000000440b00007010000042f2bcae01c20080ad2b00f0080f020ab0400810c391103b2745b26899088aa21800000000a8120440b,0x2e8b7080b82e449124630e4b7028050741d18c390000a080b8080b709c030d03c1200000005228022ac1d18c3902805074050000400800274392d83d2d4342d0b32c85a008002c44113c741d80c0240d,
 0x180201802084211a86933cce02c050003601802018972581d18c390000000002020781dc662a0310c012048cd330cb2acca324c831cc620cc5310c3208ac308c1300bf2f8bd2f08420c810bc642ec16,0x1035340b6050140c0d30d404050d1024b6028d434c0a348d1020030040a1b02c3400527035014210440b0e00a014070100b02c0a1a06702c1b040400640007c1c2604b0480a01400000070100001802,0x2c01f01cd90880c00c01360d702400088060083501c6c0b01c008061b02c00c0608808044701bc6e00010358d50706f1c80a19c0b0286813c7302870000700301c0200c0146f1b807010000882202800,0x290881d4a31b81c0141102c0a000e2384e01cc721b8000446f1b8120440b040101c06f1b80701002000390c430048df354720c430030de1e07702018000b0000dd0981c3705d06017098da0c8db36832,0x3e0f73d8f53d0f33c8f13c0461148d104ef3b8ed3b05a0a8382c4eb3a8b23a47602800150e80780c0002408c1a05c0e39ce6394de04c09100190180201c030041805c0e01c0400007010050e438390e3,0x9c152e8bb228083fc061000509cfe2042008020128c32081c0200f010340000f2281b0042000820020610800f00c4703c050d4fd10000020fc000370640801cfb010013e88c1089d10839010a601cf9,0x280507c6c0b004014731c81f1b81b04009088050d8000081b0401f0700a40c210fc3e0d90200002000b008807000030042205003004310c00304812270350141201c0001c04000052448f191014002f,0x485200091f4791d4711b46d1a469194651846117459162c486454aa4505a0a89a264221f07a44c28449114410f4390d4310b429094210741905410701bc6e14c520cc5114013378781dc121c06f1b808,
 0x5293b524fa5204210d47519455114310c43509415013f4f93d4f13b231364e9394e1374d9354d0424cd32200644c4604c12f4b92d4b12b4a9294a127499252c48621c2b2cd2448cb4491234885b168b2,0x2080f32d5b0e0380700f568a829ca60741d074b82dc1d0e4050b005014c10000000001010040d0040d00400000008000080000002008025655817157559555500654cf0549515414f5394d5308d52c63,0x56c2c0e565014005908b0b01d18c060080a3fd630296209c2018800128610800009c04124b91881558462124800d4052042d2042003c032d8b501cb501d602e15f0f03c5781d0755d5795d5701d0e405,0x584625d975189615d06203c00124b92e4005cc1d5c8b72dd712e0205a449075691244808170584625bd6e5b4625b96d01d6c5ad6a0bcc116ce9189691241d52d035a0061888c22c911903d18d6759863,0x6318b628fd6253e0808a0218861c1503c006181503c166148361183608ab2417f241812ed800717f0657e5f4645f41c4002f0557c2bd7b2b8b501c650d17a080fe2040a01420000ad2b0ff019795e177,0x2a0002a0001e077298a80c43001c046699966000000070100000997659952941201d9406c100219464c9e27422648c831cc4318c30299107005309902109123c644050009c150140a0158f6383463582,0x21876a1a729407010000c4300481204803005a66949407c1c1801f070081806625494000070100006c1002003005a468da20c4300c430049a16819f679976599507c1c0202a674310c012008006719b,0x25c96074630e55a0843f0f8366bc120440b2a40a014a8000a7298210fc3e0d8970481102c96028050740018c390481102c21028050fc000f836569af2a4a829ca600000000006b9ad375ac6adaa6a422,
 0x21084210286819cd2344210d80b0842102c1d18c3902c0b02c0000008198952500001802018020280501802569af2a4a829ca66d0972581d18c396cc210fc3e0d9b20481102db1028056c00021c2b,0x89c1701bf001bc6f9bd6f1bb6e9b90bdb80840807c1c06c1007c1c021b800066254941ac210fc3e0d81102c081ac9812c000000a0149725c0a01496259b76d9b54c81f2502125c9725c962589602805,0x840a0146a1a4210000a0481102c9c0d405340ff0440b71dc60fc0000c0100c01000070100300402008000080300403004120440a715c40d8d23449c0d46c0b0d835cff0481200c01015c37084c01405,0x2d803729c30206b051d5750060083b759d5051d40edd6755d40c9d3749d11344c12c0407069719d0711cb19dcf739cd0040019c36348d1360d70f4110d805731cb0440a729c91340a0280a02dc80d80b,0x771db7680c000080201232cab02019040087646f1b80001c040007527826031d803074685a067c210481102c0a01400028050000801c040000013c741a869084220041475dd10edcd028051b43434cd0,0x88220201102c9b268991c06f1b83a031f07bdee28d8207ded7b4737b0077ac685a1ea7a5e819c0b02de7799e51c81f1b86819c0b030df354720149c0d405791e3005e2785dd781df778003acea77565,0x3440b1b02c00c0101410020061c833024781ddf47cdf258cd434df258cd23446c27035340ff018b60f402029f13587302c741d01202c051b02c014d835c09340ff0180000c01014df354720149c0d405,0x27403361fd7e0b600c2226c9f05022025fc7dc0227899100190201f070087edfa7e4402ac0b7e1f57dc030406819c0b100190209d2741c071cb19c0c0306f1b8d77d9f50f4012749a27c331d022020d2,
 0x140140980c28ca3140148083a1b8d42709e07c9d0889e070081d201801ff28c3d0cc6e3fc3d00406340ff01803004df354722789e07c1f0c5cc1a0d42700702c0300404030b01d40c7f83a0209d36450,0x1d0dc04a123749d030220440b02805846100c20f83a0d0149e08a0c82c9c0160282a090ce081420709a06819d41d605806007fca38120306c1b75075104142801b0400c0500c0180200002001781d033,0xc0120221f87a1087e1e840310c01206012378781de1f87a10874fd2aca58721b388781dcdc848dd08808048cd330cb2ac1805c0e2c0220661a83e1913802000028603485e162d803022158521585213,0x1003004020080701000028090180200008000090481102c0901406008dc894e37f83a030120440b000cd32c76100198900d8902e0980c1c06f1b81805c0201e0d1ba1603a2388a218802287e1e84031,0x100c05c0e030e2384e01cc721ba108ba268b45d038a3388e11cc088b22b7fe2a7a86e7a000000070100a8a4e40241b0400801c040880b8a2278986819c0b06c101c06f1b84f1d0220200007c1c02007,0x8fe3e8f63c8ee3a8e5650e638110128721b388052703500400030003722538dfe0e80901802002378da0984635110898d2028ce06895fe09a328c6243621c8c22f7c4df1c0e41b4340703072c6734c35,0x92c07010030042201c0400c010000200a4a92534922473300a0141102805028b0064080e022020000010318c3918c39028050000091a4540c310c01206c100224420039270ff0440b90c6d90a410e240,0x9725b96a5996033820250ce5095e56956540b82603025374cd330cb2ac083722538ca47f83a220758580e8422e89a2d1740e0440b0281102e1f94e2894a0c944530525093e4e9361f87a100c43007a4c,
 0x99e669966498c6014c520cc511400300407010030066202805000250902306825090230681305c0e036569866097e2889e261a0679786b2604b1c06f07c1c0942408c1a05c0e07c1c0201f0700811a5d,0x148339e85114279052789de760b8269d40c9d2739c8009c6709bc2d9ba6d9b053148339ac511426a9a6680b82699e669966498e6b9aa699a26799a65992631805314833144500502e0980c9ae6a9a668,0x299b402805048000440b6c400028056c00021c2b2cc0a01402028050440b0240a014060080801c030043b758140504f1d285a1283a0a811042e0366b9aa699a28099e669967f992639f8609f67c9ec53,0x1f422a66989a66877697a1c56180aa1f6962689944c2808a951f694a4e921e879701bfa4690a3e8ea349a264225955b9055b0e688a328ba2a89a22871585ba180a014120001102ca90000a014a8000a7,0x3c8f1234071083aa2aac508410e9340d13c18c02aac43aa2abaa6aaaa6a81902f15530202a7a9880a964b00c01a92a3100192c486a8aa1a80da47e9a3b11ea7e9ea769ca6cb0169210b48621841a68ef,0xa04410000f00eb6ad45114014588272e815ad2b307c072eab2ac404556b0abc412280f0580f1585598c600de63182631801902007368413ecf23c48d118450ecf31103a3c09d4f14452c63ab965ab403,0xaf642af2bb80c1b0000303c0203c8a11cac56c382b08122819020070008b009030bc020000600800070040080fae8381842010019020000e00f000010018eae46d00800070049c17a81420ae2b702282,0xc32081f0700803ebcaee0306c0000cb82e01d18c392dc1d02805074390141d584620b02c0153b230ff01840074630e40a014000006012820184200e061184821884320abb11ccb004000201f0d004,
 0x32cab7589e274220301b0409c0d40509c6505834010642ec043188307c27b04035f17b2d48db00650d0ba0d4fd0142f058d0af6423febf1281f0583d00447af86d5fc2f064152041c010000041502805,0x64000080007c1c020140000018420064080001b040080800805014020310c012048781dc020001f07008030b00881919895252c3b08dd06c10294781dc12848dd08808048781dc0c0300300412334cc,0x2580a0141d18c390481102c21028050fc3e0d8972581d18c3925c96074630e4210fc3e0d8000000000002000020843f0f8360481102c0a01438002c7b1ac5374cd32c01000084080901802b107610038,0x28051a8690840001c030040b02c0a1a06702c080001f0701b040400646b2604b0180201802028050180225c96074630e55a0843f0f8366bc120440b2a40a014a8000a7298590843f0f83625c120440b,0xb20d2346c802c701bc6e00007010007fca30b8260300d0089e274141c06f1b81f070080501805c190206e8580e3649f088a306c100200c0200d050081344c07c4b02c6819cd2344210840b0140001400,0x78b006408088070101c0400c0180206c10020d23449c0d46c0b0071d0d835cd03fc0600003004df35472014220881102c9b268991c06f1b80a1a06702c09b200592247332cb1d80b028741a2cab2476,0x81f0700802805374cd330cb2ac083722538ca47f8881d40c0784f1d022388e1380731c86e0440b0240a018120440b1c06f1b8070121f87a100c4302941102e4b03406008400640875075368db27c32,0x12cdd334cc32c53148339ac511426a052699a0580b82699c0c99a6515c009926315860154371502e0985314833144500502e0980c14c520cc51140140b8260300a0140700c010c81f0701b0400a01406,
 0xa0168500284a0ca9a0a812a04129ca6b301f07008978081ac98], none⟩
private def permutationTablePart1Dictionary : GraphWordTable := ⟨502, 12, #[
 0x852526ab2a75b75892584ab1ab5b81356798894065ba55748218a0062875791429769859496984a98671495b84218716a65685672456670b747a1795965673527726365847538792b65721751985547768465761865675752674856756762765,0xb85251521a84ab0980158128681b76a72ba2ba17b08122477b24864164267964387641743a5b9576a257627657576ba3983b61a76b91a917b19a19681473213513526837a5243759a86958893587a95b806827b57b85a17a2549461462956926,0x471746a74658938947a97a9657374a719729452a89647678580583a169218513628b4986ab38902162179829756957b31382380568624720429a29a5a815924839a7418105608749a5627463064064371285a3a93a6b94b70b938a30688b08b3,0x9a832994a96a95aa49a69a59a799747098a65a302105113014005223024014357060741710463463754376b421b83794b73ba0b82ba4987a62b56972b929b19b29b5528518872a87a85876a2197b2a1265509a9245942a5a21497a87a9896895,0xb39a8b23a41a6a29646b75396a749a4938a28a11681654b59b85a96a37b9a68a5bb4a9a39a41032032046b4ba65b3ba9694537173b87b8a47a6809739708641534280164b874b06101402473615951734843238483a57191aa70a9398a652976,0x261175172271185182281286287a82a9496269221a51a52a61a62a65a51952961962965961862861762165178ba18a67b677b4ab8b89a12b21b7968737445b67b1a353b54b1b32a431a02923b24b32a94b9b72194194a569114a14b1606976b2,0x874816451ab41b82b8530540b69b5957b3b24b2b16b38b48b37b47793a80649689491492a73758867b522943a05b12b1239a5260aa5860bba78a5b866b5a83b26b62a61ab6ab7572567b71a71a9b30b21b9b09b3871156126861157127b90162,0x825a269a05868577a07a3a3886a97a9a6a47638458a7840a43a63a92a80a07904aa48a574684a22a32346a40196098a77a671a72a75a6848a4690693981961951826952715082591a29978361725870873], none⟩
private def permutationTablePart1 : GraphWordTable := ⟨4117, 9, #[
 0x78240c0000008020000008020e06810040106000040a058041209038000400000001001000001409000000a08038000c00028000804018000000008080200000000000000000000,0x1082820081007c000a018783a1c0700010020006c26090202c001a0306408160c00008000180000170b00406050500000000082012150a0000800098242403040381a09088142009,0x170b40000030b0002b080a8381f148280416068a04e030089802020382c2e17038002025070740c070e0001c0502824080012028121c0581c1a130e8240a010984c120e118880406,0x8c0c000e818041d0305404000803806010380814040b0241209018683a070b87c6231188bc5e19058281430010381a2f0201c0600018000000178002c090104c2609098241209,0x887c150105040031c0f4783b1d01c2e180d84c1215130140e17058000006098240a271c81006010a01870371b0d86c021a8440034000a4040107034220a0201c66200a0046032,0x493c9c4d19830180e04824044c0212c0414028040202250003c490f0e0700201000763b05810904708010004622910000021908122303048000214904120902810060301820803f,0x800064002000526502004c86331008c26201008c26030180665f13074485e060f4705d2e170b8020e16cb41c0c070b2580b95c161905158aa5429824124c138e43a02291442e50,0x50a4006d361aca0090984c120c0b01064130982480030f8740c1e058ac562935010d2180d85800050984c26090481c0e09190c82632098cc2609340001c00000c826133380ccc00,
 0x3b924ec76399cce6761e1d4e8743a01c48381e9cce6731d8ec7671179c800711b0d86c3b1d8ec6a120901c0e7003810565a37968de5b0d064dc1c0c02cb0172282c8858020285245,0x46a31160218010128a04a2510871388c08280d80c00041c80c3601430200603422110a840d859068240a0500073f9fcfe013f1f42a15010080201011f0f6333d17c4c00130b0f278,0x396532982592c96974ba5ce2954b2592a530885d280a35108044249a492290349a400000ba3cd28d4601c0e091904c12130481c0e0c020381c8a000241209470c00a05048386413,0x500bce4a0392806c3b4fa7d3c9f4f15ce0964e840b65b07868340a1a070dc040e02c3e58059602e5a2411c1617051143e1f1482804021fa7000694da686602048247e030186c4014,0x1183c020800aac7eaf57004800156ab156391f804f67b5380cc0853000554040da050081402a50207542a02a150e8082805079ed4ea6268009a3352a9146a2509dc92361b0d8e472,0x72d5680e06814d68b1805c2e32098c8640709a989a0e599081209599091604458956425028040a05040381a0546ac5620900000128d0982412130b0301c4204ac05203000e44627,0x450c006033e00c08bd040042cbd01890662c0e96578621301c4a0c2ca65443c1e0f000355dae82e1c0e261300b0502d72b95c2e0a4002a10d6e695b2d96c1b4d86052290b2d56ab4,0x648ac382b2d96d905a3796cb46f2db203245050658e19370658c172c31588580bb0c88580d308b46f2d1bcb4452907c00655b80182c01400c2c000b06c30005faf8d08e1801c0a09,
 0x4e01c921e69b48422110884c863310f9a22c4e0e070381c0f5a04f678019c2f179c99a73399cce2cc6633198120932d96464b25996464b2586aca650480e1105a552c951a9c02212,0x300402004c12c70381e8dc96150a8001073399cc2a151100804200e87402da3a1d0e8381c0f5b2240e8180ca26c179aed76b97c4c2613018f45f3da9dacd66ab502e6633199a22c,0x1ca0406e17007806031f8fc7e0311004004001900801600004804001804f8bd1c1ecf6a701811bcde6fb78c05e6eb7410dd6e210bc81001ecb016020c40281401fcfe7f6e36c1000,0x5990812e645b94280d02821785172391168b4581c1a8c458381a05588111a8c4580000020138c1c0e07235188b0703812e2070386635060c0188e09859c4420982426b0149309827,0x793c1e2f077bb9daec75958aaea5f3a5d0e71686c2c415f86c2c16348c040020484c12070384c120904824a8aa713881205198cd460c0f87c3e170b85c2e170b83018a3149040ab3,0x15045921105bd928945e84054fd7ebf4dc1c0e3edf6fc7e3ecb0172c11016b80023c52fa7c90482f80bae974f71d17decb8683d572007a3d1e8f3030616e0428adca20001000a0f2,0x400436010080c030381c120616020fe041d1f008045f131e8be2480964b2594cc06000301bfdfeff6781c0eb27c830185b2d800b62f64321902f4a0f0783c1e2713c9e383f9fc35,0x34b6400ef75a6c5b188b81e2d1575c51271385ba17e9b8906c5a1b0b446231134802202d87c39340086c32170a84c220f0601415648d4622c6432098c82609710381c0e46a3116b1,
 0x91c8e3ab78e94490994c946452118c807a8341b41a05220c7c08563447a3ab12b351a851402c4051c4046c903f4e1580e55219b4a8423600a351a0c06030532994c2c160b3823253,0x970483404020125a0b2411cb46f96114321961114904722b09864861948a4529587df2f995cae561f7cbe6572b050a41465954a8d4cf679fe53207b3ae512893c9a4ae7923a81e0f,0x20d08a451a0298cf6081bc90340511c201961cf0541c9d8d18e6e3706274174c96673389bcddacd4979166c0b9a87016580bcae561f0f91832579a4ce64992cb12625798359a92f,0x7b3da8546a0d16834105b8c70c82d920b65ca2320b60b2d8c4b85c2e1cce7431bd0a83416f379bd406f3781f3f9f4fa4052349a67673399cc90482391c341a0d4f4e00a0c8667852,0x70b85c2e12b9c2ac0baad513b53a938ea2110584aa0a220905ecf64f8d53e5308d3ca6350253a9b4c4f14e963508aed76ba5d05c2e12039c0394aa5331994a66351a949a4d21b747,0x39862b650178bc1f5a1b0d8763b391c9402928566b359001c8e4a0179c692ff8e472392f1933198cc16b2d96cb23118329529d606b574aa793c707f3f854110847238e17081c341a,0x6728944a2178c462311b0d86c71178000060301819cceb01c9415eaf9ecf6a70f8c46231673399c00002050280178bc6c361b1c8e4a0391c8e4a039282bc16aed72b95c0c060e673,0xa4522916cb59f69148b65acfb48b65acfb6ab4d92d1638088442d2699f442d2699f6cf66b22f2c7015242c2a7db298ec862b1c0470381c0e0703d12ae5704bb158ac5618ea0d062c,
 0x5e5eef579b28542a150ade6f1773f1f42a763b1d9a0cfbb0b03d753d9ed4e2c6c28ae817a2dcee6a1b95cae572b8dc0fb72b95cae3703edcae571b81f6e571b81f6df6eb25b6c701,0xba9ecf6a72e8b4d31016cea758cc662f1426531349a333d17c4c7b031ecf6a73db59acd66ab59aa22c4e2711005161da386c2e113983c1290426030604c02198e02ff7ebedf2cf66,0xad1d8ec5c2e170ed655241b201d0e98c3a1d1d8ece673398ecc2610301b1e6231188c46103188c461308180d8ec7638e8743a0140a140a050280502804eb8d010083a7b3da9cba75,0x3019bcde1137896c8258740c594ca6530982db21904b258e0703d30180c006cb0e070381e8e07a381c0f49e4f0a8f82a150a854003ccae50e67339890f67b539771b93325d72591,0x410b4a458cd6617a386e371b8040206ac87b5387c62311896198582c59332dc40a05005b5242c2b65319884014012a73198cc65db6db2e170b8db54198e8742e1d150a80e818101d,0x1c899ecd66ae271388c4e2710c160e8908844201037a1d02133f499c374108442a11baddcf20502804221508dd6eb74b07b3da9db4743a1d17e2e14c405b9d16e7338290d85b3665,0x1f8fc02010180c02040d004c0171fab158ab5582010ad56ab55a3f1f80480402010080030180c107b3da9f4975d18e07a3d20100803f1f8fc02010083c060300e271388ba35daed7,0x7080c7ede6f00c06226f0e644221f980c0032518174ba5d06c2c04020580804020fcf67b5380008743a1d174ba5d2bb2c16d38e07a4b119ed4e3f6f378060370b7844175a69b4a3f,
 0x309843c1e199376bb5da6cc9bb2caa04e5b1d81cb5fae6deb75a4d2680e704d008000001008040203019ecf6a757eb037041c0e07a381e8dc7a030180f56e0d56ab53a85d2b95d22,0x473881c68472dc12300681410012b3881db9dc39028ea182a8840100aa84e23442210e873399d122711931c0e0198cdc3a5d2b7c4e23580a407a5d287b6fb66d07c3e8f47b6db738,0x2e171505671388ace2710381c0e09a29c40e07159c4e20d858080e76bb0a20e07388d08e180101c3018010081304824663319ee7728d192a1500c4400864130100867bbdd6ef748e,0x128944a2559030180cdf28d460c062f41805070340a050080400e2deacc8642048381a05000c0080b58ac4381c048c8260946a3116130480000e44584c12b6de05b3a302e170b85c,0x7012090e145c8e445a2d16e2deacc864204a2ca2e445ac5c88b45b9116e64581c0e07038800a0502c61ecf60603061c22a2cd6605028142c0446a31161a0d068340ce0f037e25,0x410b78f15e32d89c65329a78a8a76bb0a2140080789c4331fdc5bd5990c85c4e271388b321024ac552a15386aa5504f7a4309acc840902bb773b946a351a05008002c0e068141001,0x211389c4e277409e4f2793c9e4f2773f9d1fe0f037fcd518379aa3e6b6db6db4306834bc5e4079974e5f277dcacc1fe0301808381c8a6db6db7c9e4f240201e4708020181dd6ebc7,0x2a15386aa55024260909958aa54e1aa80e070384decf67b3d9ecf6716f566b32190884090381dc5bd5990c840906814100d02958aa54e1aa8643204958ace271159c4e2070380e42,
 0x190c82632098246432098c826070385c2e170b82799740b85c2e170b8d46a1c0e070381c0e150a8b35995166b3028151a8d4622d1a8c0d85826130482412093d17c4d178c3d8ac55,0xf87c641f0f8c83e320984c3e1f1907c64130987c64130982412090485c2e171905c2e321904c2e17190c82632098c86432098c864131904c12321904c6413048c82609190c86413,0xe983babd5ea757a9d30714ba9d3077481a05029acd650df729563f1fe11389c03f440e07039b4d81c049a11c6834238d08e180c8121f0f87c3e320f87c3e320f87c641f1904c261f,0x48a40361b349a73b9d0d858d21bce801fafd880b5fae9ebad8d200000016cb60d9a4d200002d96cb614904824132ad97ebe5f241201b0b1a7ac6b35b08d6c26175030c26175185d4,0x76bb1d45028f740851ee0108498209042e1741a63b5db28f68a3da682e3b2520114804021389cd61826132b1d15fa6e26e7492f9df1016badd0e949a47b0900d9a62d904dafa20e9,0xe9fa3cf9c03f9bcb9df21120be3f141c5c2e7bae7bde1f00199fdf350f19ecf3e779e8f4030180c000000000f47a3d1e8f4943b5d8ea2b15486ee2a109d6b77cae03e1f35861d46b,0xf5fae4f27f5fafd61f09160884405897d7eb25be817ebf5fac3eb9052e5f20a052e572b97cae001ea7b3e550a87b3d9ecb85cac9ee170bbe569e768342564ff4ae806fab8dc1f3d4,0xf622513edf6fb513d0e83d1e8f40f8ac56100c91456100c914325261bdd72b90804068944a25128bdf67b3d9ecf67b0680b63b1cdc6e0207038b24a251f17505a5128945ebf0b017,
 0xf67b1f9ecf67b1f8d0685daed768b0482407039c022077dbedf9160901d76ba0ba75921203b2564257ba3c2425944a1732793be64e00007a84a25944a1edee1289564f70baefd9ec,0x13187e3f18140a04fb670b1feff7fbfc58251289564b27bbe19c974ba5ce22f1780805ecf67b1f6944a253e1f0f78944a255cae45e2f1789564b27bbdcb22f17be5f0a25125fd9ec,0x3ed9ecd64b1c05490b0a9f6ca63b258e02592c964b2993e9f6c963809f6c96380b6d504cf92f0c2628140a05028140a0502813f604ff7fbfdfeff7fbfdfe7c128944a25130984cfa,0x2e974b65b2d974040201289b193643219026032989a4d198984df3f9ca1a22c4e01cee492487a9148a45b2d67da4522d96b3ed22d96b3edaad364b458e030110885a4d33e885a4d3,0x7c28d47c5518b85c8303b3d9ecf7fbfdfeff7fb3c0f02813f205028140a05027dbfdfeff7fac84a25128944a25128944a2559031f07c81c0f5903320542a150a9f8fa15319882802,0x118e74ba53e00c06160212c0200d2e974a3f1f90080402000eea3f1f80402010f80c07f3f9ca2e8391316533f3f9ca3e7f39464eed76bb7d7c7f48140a04ff7fddb27027f8944a25,0x670781bf100537fbfdfeff7fbf716f566b3219081209049a11c3028b91c88b45a2c1a0502820020e068151a8c458000056713881c0e070340a42048040004020104e23261307227,0x45a3860300205c2e171905c2e320b8c826130b85c64171904c26171904c2609048241207038c864131904c1232098246432098c826091904c12200a01c0e0704a989a4d19f3546a3,
 0x6b359a0d66847038d08e070c01a0518562b15846f451a8c], none⟩
private def permutationTablePart2Dictionary : GraphWordTable := ⟨1013, 16, #[
 0xb98aba8508a9ab67b49809a709a5a896ba87987b987696b298abb298ab94b637b83aba96a6b2ab68a86ba89bab85ba59ba64ba57ab780a68b765ab978ba998baab95ba94a975b9a5a6b8b798098aa986b692a8b9ba78b9a70a950a97ba68a987a98bba76a9b59ba89ab8ba95b9a8ba89ab890a89ba9709a8a9b8ab980a98ba98,0xa87098706a20a620a85ba74ba84ba93b968a864ab87ba58b5928b9a9764ab76987a9875985ba87276b2b672ab75b6296b92ab590a460a570a790694b975b7a6ab46b764976a98629865a692b6a89a8bb482b691a8b7b8a909a205a207a48ab9a9b7ba79a9769872986bba67a7b80a760a78089ab9a4ab57ab799ab7a792a97b,0xa5b9a95bb97896a26b98b85ab95aa9b2b1980a6707a9087607920a260a370a48097a087a08640a590a250a320a390a58090a093a0794ba90a9b3b963b654b957b5a797ab97baa869b607b235a963a964976b9763a76bab96b9a2981a982a985a982b98528a63b89a7a928a96ba62a965a9686a2996b1ba759a5bb698b0980a94,0x9860a960872079a0765076a0875086a08960a750842087409640a92095009530958085a06a805a8ba28a9b49ba4b7569b8a7ba6ab45ab54b4979a87b987b87ab97a7ba997539754986a9864b80a8a9b96a49a679a639a7b5ab75ba7ba86a972a8639ba78a6486a47a298a69b642b945ba45b967ab48a87ba6b1b762a978b6a2,0x89634ba59a6454ab76b4764b9a7689528975a794a82ba85ba879a8757694a876b9a19652975297629765965b975b4ab986a38b67879285a4b961b435b937ba37b3a7b648b948ba48b4a8ab24b295b297ab26ab378a6b96a596a87b6276b196b59ab596b8b7a8b481b627a6896b21a695a6986a92b6897b98b985b2898a5b0975,0x9a3b983aa950a953a958a90ba83bb384b204b195b517b8a3b423b4320a930852076907540a450a54086208690850085308410783084908560847078a06820865097407950948092a0a290a820a530a640a420a860a74084a83ba84ba87baa5b2a7b4a5926ab77ab676ba69a797a55ab84ba997859863a7b99a7598719a7896a3,0x87621ab8248657866785759885a7769886a7a7917a19462b468b6a4935871b8a79537916765446871476593269429624a7b17a1b9a2b8b4a358992a4468992a38a4b76a424a6a8b36a4224966745a624b093b094b0971b852b85b168b268b179b279b1898794ab52856a937a062836284729572913592359392b482a582a2153,0x24ab67234a797623276463716372765326b34b79769262a9845ba68b9b656ba29ba5956b6a2b69a16ab296a1896b74b9ba6582ab7ab829a4a78b19b429b485b385bab7a597b8b451b452b425b671b4282a8676a284b29b5a95ba7b89a6856a216b196b296b916b8226a3b659b759b789b785b795b5a9807296329642a7425930,
 0x86a967357a21b86a8b6a7a288a6786538654896446b346a3243754384b356b376b489b379b489b689b1629ab2a4b2a6bab866b8a61a995a497a6896a98a698a497a898a798a56428368732baa8b4a8b6796b9b7a687a85a085a386a18a568a6584a286a23ba26a1b273a298624ba4a7b2ba49a857a62697262974986273b14ab,0x76507643768376847693a852a862a8657a96a763a764876a9ab2921a951a952a952b972bb9a687638764ba69b865b875b876b965b976b9867652865287528765765b865b875b876b209a239a249a47922b4a719472944a9b386a486a97869a720ab93ab948b548a57863786478963ba97923792479a289538954864386938694,0xb7a9798a872b7985a75ba785a753a75442ab45272436543658a6684a4ab5834b83b4834a67096739a5b883a4269345ab598649a78972896789a6897b8976508a35ba45ba5430964b58b259a714ba58a254ba764a1ab72ab7b67476427645759b852ba819a829a859891a892a895a981b87538754895b8b3a592b8a3b571a572a,0x65ab68a452ba62ba65ba7a9b6ab81a982a985a986a986a7b96ab7ab96b7a52b35726894a839438a248a278a274ba75ba6ba757466b549b579b3653ab63ab64a593abba5493ba94ba49ab45a746a889b779b832ab4a6b3a9b63ba64ba36a946a96ab459a842ba64ab4b6a6ba45a8b8ab689ba864b86ba975a43ab4a8b89ab43ba,0xb730b740b743b830b840b843b870b873b874b930b940b943b970b973b974b980b983b984ba30ba40ba43ba70ba73ba80ba8373ab74ab83ab84ab94abab43ab73ab74ab83ab84ab9387ab73ba86abb9a39ab09ab39ab482ba9ba39b7595ab67a569a875ab76ab75a976a967b5463a23458349463b472a7a4b5293267395b23b58,0x791062a068a068707a107a802460764084608a706420785062406840a170a280a060a490a520a23075908a408a5034a035a050a053a08340835039a08390750075307580530030a0a0905800583080a083a0590059305980529051a052a058a0592b1a8b2a8b218b5a8b518b528b618b628b658b918b928b958ba1885abb430,0x731073202a9087005870762075605430763075a08610941094209700947097309780a6106a1096806140621065106810a65095a0689078005420789065205a90859065a054a05640547068506920965079307390586078406950497095706480860080908950742057307490489037504750a3803a804a805740548094a0751,0xa180a300a400a430a700a730a800a830a840a9009a309a4049a03a90798060506490630064006700635064306730645064a067408190829082a087909a605210761052407520760059a069a06a9065404a909720723086307210714078207290724085409630976029a], none⟩
private def permutationTablePart2 : GraphWordTable := ⟨4117, 10, #[
 0x400500403004010200903c08008000000702401038020080d0000100000014030000c008010080202c0202800024010000001408000020000201c06014010040000000000040000000c000000200400,0x700d06c040001a0200a05005000080240b02c02064070240003c080181800017058070440401804014030241501c030500104c0400c0b02401014080000901c04000000281200c02008080140204405,0xc02f02c210302e0202d0b02b0a81a0a4280000602c270982200c0e02c030500f09415014040902302c0902c2201c0700c03008020842000c1f004060041e00c00000010040407805014080441d01c02,0xec2c00c0c02c0b05802008090300906c060e804048010e41901822008070143800c140dc360d4350d422014340581c07c06018010041201805050330140b0300c050320200100431088220080202402,0x244d020070203f00c141303512c38128141241101801004061200404847018460f4041140502c4410c081080b00c090d4351044110409100400302d0fc3e0240601004048130f4050f0020080801c00,0x88611803c0f00e0380c0840202c5f0845e01c0f1500c0302117408088050145c16c09024090e0380082a1685a16458024571585501c5401400048240041314c04148510dc220205013c4f13c330dc4e,0xcc2a08875080161d0731c8090200f03c0f1503f02008084711c4711c0701c0020086f0385b1b86d1b06c1b00903c6b1680706c161a86909468020671981e01400138120186519063004041880611c11,0xa03e20405000740441220012048480180600401010041fc3a1f804010120647d1f07b0e4460642406419018111e8790dc370dc22088221e01e078050144a0fc0703c5008420080090300b1dc141d80b,
 0x8822248912388e2389023c6d1b86e1b84e0008e1b84c1304c060180604f13c8d2302222c8b22c8a2288a10c0d0344f13c2b08833224882208721c6b218770a00806c2b1a415214070dc8420c1c0a482,0x160581600b084210300802ca2284a027c590202716022030162789e0cc081b03f274421d876270760a82a26c9a26498260401344d13409058160582101c0702409020972580e0380e1c0082549424c1c,0x2d4b42d0b42d0b42d0b32ccb3048b22c4b02b0632bcae2b4ac04c0614c012acaa2a4a829ca629ca611ca50180701ca41e03728c4f13c0300c050c47001c090240900c540200803c0f0300c0840700802,0x1d8ce334cd330cc32cca324c831cc612877044c5310c3308c2304862181c300082fcbe0582a2f48401c69094bc2f0bc02015198bb0681a2e8b900cb81e01e2dc000a4082d8040100118c120481900401,0x44e20802a0a89e2789e278071d408384e037c9d37821374dc37005368db368723648c360d735cd6358d6354d434cd201c0703008080211bc711c4701c0081c0700701c038d10dc05014d0340d033c76,0x1d01104411044111d00701c7a1e4ea3a84f00c223a43c0f00901c0701c160200808408084e808c2301c0702408020330cc330cc500845008421024e70240300c09160e614008020e5390e30ec430b026,0x18060e83a40012018f706419064ff2d404120fe004fd048013e8fc3ecfa3e4f93e0f73dcf7018af3d87b1fc19118f53d4460e43d2b4ad3d0f43ccf200412018013c4f03bca63b8ed2a0ec0f4eb1d074,0x310891602d3091244514450c244d13449114411043d0e344342fc1712d0d2110c42c69094340dc84429094210841d07419052ed040fd03160b80984a128054083202008044e70a501018060188001004,
 0x8822088224bc930701c0701c0240300c090b82e0152e4b52c4ad2b4a92925c544a01405127499254952501524490cc33123225220c1214811f4791d4711b4691631519461180c91745866351153501f,0x240902c0b1793b130350d4354e8080840c030350d435084214e40701c0f02409030360d4350d5384dd374d80b02c0b02d354d1334c9324c80e0380e038081c0704c5311b1304c130311304c13025094,0x10d4a1094952147108422749d274ce50c2a0a875088751d4330cc540dc37014214a44b51945368da510e7368da36cda368c10741d36143508cd505401c93f4f8d8360da3613d4f5394e5391b93c02458,0x842108450140d802c0701c07378200802008020080de020330cc2a0a82a140500a82a0a816058501414e08020080330cc33140500302108421534095300752c50030e70200802008020e53905f17c44,0x561572d8f6120241ed5618c80049562a0a92acaa29846119553b9545500601808080201d445024e9338ce338ce0300c0240905009050031284a1c0700681a0695354952545515440e0380e5414f02408,0x5583a1fc12004f85ad6b5a8ed3e1695a1642b03d019673d5663d1633d8473d87f01966119651ed643d15455163588ee3b9612d8483e0f93ccec580b057d5f5795d004ed5715c118190f55b0195a09159,0x1184611806018120f4ad2b56a2b419064b55b8040183d018481204812001049705ad60580013b8fc3f16e5b8fb5bcb52d56e5b8fa3e8fd3f4063f43a2d0b42d0b55816a3fcff3fc125b4b60916c12063,0x18d39d8c6318b629896218761982605856118360981405016017f5f8581617d5f17b5e97a5e579020080dca4001785dd7608c9b5d5745cd723a006018065c480200120483a018060183d0641906406,
 0x6d5b56d1a56cc586c9b16b1b06bdae4c5ad6b1ab669aa6a5a869da6695a468da2685a067d9e678076759c24d9b6699966197659966559565595204812048165193649916459063d8f63902020111384e,0x75428429d4751d374820741d0745d1741cf73867425cd419062edcc19dcb72905208bb725c871dc7719c6725c871dc7719c6714ba2e503711c4035c3709c1701bf6f8d46f5bc6edba6e5b86dd156d9b6,0x20cc07c5107c1ef7b9ed045ec7a9eb43dea1650e215e9454d87a1e7344281982c799e57646a791e3789e1759d67590e7804b77c200cdde43461184bd7745705c68771db769d91a90b7606875dd6759d6,0x831ed82e0a8260881e0716206811111ad131add680d111acdb1ae0281605816048120380a01801ff7f9fe7f9fd7f1fc305fb7e9f97e1f701c077d9f57d5f57b1067b1067d1f47d1f37c81c7c5107b885,0x8922488e2388a22884008821c1be1f87a1d870140241c86e1a866198621885e1625e16338972789e0aa156e1b725c9d25c9e350691a4290a4751d41f0884b0ce1484e1283a118420f83e0e838cc835ed,0x6fe3b49a3b014058ea3932ccb328ca8e2378dd0145610842102313f8da360141484235500d735e348ce1484d248ca318c22f8ba2d8b22b10e2a8a6288a0e50f02c3907089c2289a257d22388c0588621,0x950f894e5205251946519425094042108541524a92a4a93e4e934ca328ca9324b92a4a41249926499214751c8c2324791a4605014916459164490e4390a41902408fe3f8fc078fa3d8f63d8f23c6fdbf,0x79c840380e0380e0f8d1344d1344370dc370dc370dc370dc370dc0a0b82e0b82e0140501405014050140501405000000000000000000000000098e62985bf9826097e5e9765c96e5a9665895e5695654,
 0x13e7343d0f00c0902409025ef7bdef0300c032729c6709be6e4a66d0525c9b26b9ae6a344d10dc370dc370dc3708e699a26799e6799e661866599665995039926499264384e1384e1384e1384e1384e1,0x97687a1a86a1684a0e82a0a81a027f7e19e8744a0380e0380e5314c5327e0867d9f27c9ee7a9e6789e1324ca779da759d5340ac2e0b89307005014930701c0726b9ae749adef9cd0f43e7343d0f13c4f,0xa268ea367a9ea7aa300f0801605809024200300ca2e8a1705c170db15054024092303f0fc3f0fc21030200fc210840c03091a24db16c5b16c541503f0fc3f0fc210840ca208f08421030961c47123c4b,0x2c0b2589617496a4d3b4ec090253b4ec5e4ec5e4ed3b1785e17a92a46914c5314c40c25c8e1705b16c6e1ba92a4691a42900200701c070842103288a246f1b86e1b80c258711c68812c360868f4e138,0x2682faa6a8a9ea67a6a5a92a4a908c1caa3a76368daa2a86a1a853ea829fa7a9da704c374dc3729b1605816058160581605816139a6a9aa68e2a6609a6298a629734d9ea4691a5a91a5694024090240b,0x512bb0aebaaeab9ae2b833c761dab7aa2b6330cc330e739eb5ad0ccacab3ac81d360cd328cd50d43774dd370dc334ca3354952549ac53f8da36a8aa1a86a19c0301d2b0ac2afabaadab2ab67d9faa873,0x10c4301c0708822b0420886c18dac0afce0380df37c3f0fce1384e13844e138080dc37545515449d2749d08145368daafabd54525af2a1545515454451144058160593351144058cf1d876311304c130,0x524ce278dd3749e27ac43749d37149278dc3709eb10dcb22c8b22c1b06c1086c1b06c10849d374dc37020b054651946b16c5b149d4a6c77a54651ac6b16409009e370dc2789eb10dc50ec3b0a5495043,
 0xb5254b5254b4ed2b46d088a22b3ce23894988549526ce88621b353c4f2ccb3014b2eca0cc330cc33080200809d27545368da275290804b13146518350d4355184f13c42b2548a7a9e4551586216274dd,0x140721c821084e71c82116058160580200802058160581405816008020081400827c59b94a1b90a08b07728826046e3b8ae2b86e1b82dfb7e211102c31ede38eddb72dbb6ad9b62d8b62d7b5ed6aded5,0xbaaeaba4200802005816058160581600c0701c0701c50140500cc330cc08360d836008020211c87239ce7b042008020080200802034cd3534e739ce7032e8ba14b6b40902c0b02c0bb9ee6b999966450,0x8c2308ce808ee7b9ee7bc8d35354d534bbbc4540fc3f0fc3f0fc3f084d8360d8360d8360d8360d8360501402108421140501405014050360d83605014050140721c821086f0bbeeebb472bb2ebbaeea,0xcc21b1ec7020160581605816058d8360d8360d83605014050140d8084210842108421086f2be8de3780b02c0b02ef9be6f952d4b0800cb1ec7b1c200802008421b06c1b06f8bdef6bd6f4bcef3bcc23,0xc2307c1b05c1303c0b01c0683c000c0cc330cc0c08020bfeffbf94a01c0701c0701efdbf2fbbec54150540fc3f0fc3f0fc3f0fc3f0200808021084210302008020080200800c0300c080330cc330cc33,0x246018060182e41846118461c48611830ec3b0ec4711c44701c00c398e60393cb32ccc42cec3ef2beaf2c3b0ec370dbeafac330b378de378090240bb4ed2b494b52d4b0240b02c0b02c0bc2b0ac2b09,0x114451144511718117133a715c5715c5715c5f16c5715c51df77ec5b16c502409024090240902409c4ce902c0b02c0b02c0b08421084090240b02c0b02c0bc4f13050e9338ce3380c0300c0300c07814,
 0xc7b1dc74751d475c70310c4220884e138370dc370dc37c6f1bc6ec0c6ae9ba445050140501402409024e9338ce3380c0300c0300c51cde378de0842108421114140501402409c370dc3719c671911445,0xcd734cd333ccb32cc731cc731cc32fcbf2ecbb2ecb8e1384e1384e1384e13872dcb32bcaf2aca7291e87aca327c9c791e4370dec3c9b25c9724c8f23c6f1bc6edfc8b222789e278330cc33c8720c7f1f,0xd1b46d1744d1343d0f43d0c771dc771dc771dc771df423ac11050140501405014050140509d050140509d2749d2740701de6d0741c6719c640802340cff3ecf73dcf33bceb3ace738ce337cdf37cdf36,0x298eeda367d9b65d93633b8eed4362d8571d835fd5f57d7b57d5f5dd735cd6ca9d6b59d5f58d5f58d5f56d57541495555451d3f53d4752d4752d4750d403dd3f4ed374cd2f4ad274916748d1f47d1b46,0xd437ddf4ed0655bd44eedf3500f77811f7bdef7ade77801b771ff76dd83ddd75fdd37356f72568f2dc7702a024dbca9db8631ec7bdb0aa2a8a8db5715c76d2aca92aca9db0a801801daf6ada4ee298a6,0xddcb6e4f922bd0040391e4448e4390daf6be0f83e3d60e38ece3404e338b04f77e2b8adaf89e2387e18b02c3862c385e10a529500e0f83e08ee3e0f8e04af2bcf8064192bc46e035fdff7f1487ddf8ec,0xd7f5f5a16859966dd3a22b0f6dd87f01ba3e0f833d5680f4f43d374e8b732b3a1d7fa0e8161e6b9a59b740f79fe7b83e779ddf77ddf774e739be696258966ddf99e6398e5d00e4589e5b952b4ade5377,0x583b4ecfb2ec15fec4f03c3b0ec100ebc7d1f3aee63981f3adeb3ace6799e67aaeaf733b4241f7abdcd61587a5eaba9e87a85879ae9cf855956e83a0e983d01ba3dcf9c3d568118ade6b9ae97a43db7a,
 0x2b4adf11695a3c3f0fc23cfc1f07c1f00390e43a0e8f80e8b5effbeef3bd2b0633d87b1fcae1fc13048aeeebb75af96e83baee7b95ad64593bceec3d0f79fe8fbaee7b93e36bee3b73ed602bbb6ed56b,0x3e804f3fcff47b7de378f43cff37cdde378f3bb7de378f3778f3778f33cbf2fcb0e83a0e84611b8ff24ad2b7c3f0cadf24ad2b7caf13c4f24ad0481204bc8f1fc4f0cadf18b52d7c32b4f83e3c5f0fc3,0x4812048120481200401004010040100401007a1f4bba3ecfbf583a0e83a0e804010040139eed8fe0481200401f57aaea7a1f2380f4bd4ee8fb3efd3dcfcdf116ede0fb3ed6fe87d2ee8fbe7bb63e8fb,0xf6bd95c1705c39f0180601bd83bbd73e4f93e4b6018481204812048123b7de3783f8fe048120481204812e9cf612048120481ed56559565587f1fc7f1fc7f1fc7f1fc7f1fc7f04cfe3f8fe3f81204812,0xf13b6ed96eedbc23ccf32bfc1f07c1f7fdff97e0f77e43f360d7d6ef8fe2f7fe1f7bdbf6fe0f77dbf6fdff83ddd7d6e5bbdff7bdbf6fddf6fdcf6fc1de3785bf7801806018060183d0f43d0641906419,0x9063fa3e85783a0e8460f4ad11846f9fccf306318c7f1fc7f1fc123f4b52d43d0f43df5cb52d7c92b4ad2b8b5edb74dd35f5b96ef24ad2b7af40100400fc5bbe6d835f5bbc45bb6bf9bc4f4b5f5b96e,0x123cff3fcf01004ef7a0e83cef3bce0180601806018060183d01819064190f43d0f43d0f43d01806018060184611846118461183d0f43d0f43d0f43d0181906406018190640100401190241946518c64,0x18c060180601bf3fcbf1fc7f0fbfef5555555555fbbedfb7ecfb3ecfb07f1fc7f1fc7f1fc7f1ffeb5c762fa3e83f0fc3f04611846fabe9fa43a0e83a010040103d0f41204812048b62d8b62d84812048,
 0x3f4dc15a2a07b1eca855956091560902455b5b2a76edb86318c63], none⟩
def permutationTable : GraphWordTable := ⟨4117, 0, #[], some (fun i => (permutationTablePart0Dictionary.word (permutationTablePart0.word i)) + ((permutationTablePart1Dictionary.word (permutationTablePart1.word i)) <<< 20) + ((permutationTablePart2Dictionary.word (permutationTablePart2.word i)) <<< 32))⟩
private def bridgeWitnessWords : Array (Array ℕ) := #[
#[0x1,0x1,0x1,0x1,0x2b0b002,0x1,0x1,0x1,0x1,0xb305002,0x1,0x1,0x630d3002,0x1,0x1,0x1],
#[0x1,0x1,0x133a003233002,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x2c0602c0c0b361e2cb3f81bd00b55030705503361bd00b55033b0550280701e2cb0702cd878b2cec0b3e80b08b1e0b1702cf1a210b0c2c18262a150,0x1,0xb0180b3b078b2cfe0251002c9e80327027a00cb094400b27a00cec09e80280701e2cb0702cd878b2cec0b3e80b08b1e0b1702cf1a210b603133e0021818e2a130,0x1,0x6c808180b3b078b263b81b2031894c00b6c8023f0253002db2038ec1b20280701e2cb0702cd878b2cec0b3e81b20309b2011e0b1702983c61200b80461200a80c18b806060c2a130,0x1,0xb2180b0cc068842c4a02c31a210b1468842c30b034078b20571c09f8000c761e2cb3b02cfa02c22c782c5c0860f06c08418780c18b806061c2a130,0x1,0x1,0x78b2ccb8f6028200b414013b81a119e2cb1270e6041403090500500701e2cb0702cd878b2cec0b3e80b08b1e0ae05c06060f06c08418780c18b806062c2a150,0x1,0x1],
#[0x2700c18680040302c8300822c61858001a43020893095c008425500017d44d1800844d0800380c616000290d01e2cb0702cd878b2cec0b3e80b089607818b817018583c7040211bf00380c18b806063c2a150,0x9f80180c135a001403070c0025761356002d3520001851c02c182099b096400b6220043861e00b817061e000510701e2cb0702095d84d3800b4d2800061ec0b3e808e0218581e062e05c06160f1c100846fc00e03062e01818182a150,0x1,0x68842c140b060b0302c31a210b1468842c30b034078b20a11c09f80005f61e2cb3b0270fa018380861607818b817018583c1b021060e03062e01818382a130,0x1,0x1,0x1a118b08b1280b0c68842c51a210b0c2c0d0082d74d88005807027e00043d82cc8e0ec06027fe8135e000184861607818b817018583c1b021060e03062e01818582a110,0x25c0023d680c5c6023f4db800b25b0024b2a8136a0021096c000c3309700080897000950701e2c830c7025c001c761366002c9700043ec09700017fa0181808616078180715c09700283c1b021060e03062e01818782a130,0x1,0x601ec608334609900073b0990010582c31a210832544dc8008426400e03099000330d00831f2640021c7018f0d82f002d72640015fb01870fa018180861607818d817018383c1b021060e03062e01818982a130,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x4eb8000118604ea8008613a600012cc4e8800844e78000d5ea04e6800844e58000114a04e480007d3138e0021138a002513860021138200012cc55003541404df800844de8000114a06260007d30a480210a380250a280210a180012cc20d503013760000448b1e0b17020cff1c100846fc001f4c7140218610012ea1d0,0x1,0x13ce00036f9813ca002113c6000267a81a036d93c2002d3be00019d20dbe604ee8003024ed80010fe0632008462e00b81281898001fcc292008428e009428a00842860004d3083640c062a003024ec800091782e170180d1f1c100846fc001fcc71402186100136a150,0x1,0x1,0x4fe8008613f6002313f2002113ee00013d1404fa8008613e6000244306c800dd3095c0084255002513e2002113de002313da00013c140632008462e000914a04f58008c292008428e009428a00842860004f3083740c062a000912612000d3784f48000915c06034fc25f00210974008c7140218610013ea1b0,0x78b2c1c18d802182cb1e2cb0e0b17020e1fe0632008462e00704a06260008930a480210a380250a280210a1800164c20df03018a80024c861878186170180d5f1c100846fc00224c71402186100166a130,0x1,0x1,0x1,0x1,0x1,0x1,0x141a00023f78b2c4701416002185048000edb096400b62200075386c800eb5c140e00026ff81a03b5940a002c984000754b398083ac940600026fe818880036c9402000265e0984000db5c13fe000267c25f00210974008c714021861001aea110,0xa780306098c00860a78011c29600cd462002d45e0018ca8800818516800c185158008614520011c2690033513800b2690008ea02a200c544a001329a00cd446002d442002543e00184a78008e20265003150e8004c99c00cd436002c99c0092650013980a8803150c8004ca6803350b800b29a0092a20042850a800c182630021829e00470a58033509800b296002142c542200211b20184a68008118d80315078008463600430b168842c30a5802220f1e4e0,0x520800b51f8006327f0008b851e8006327b002c9d400cca0c00a2e14760018c9e400b27300332810012e09ac00cc9f400b27700084a14004aa051c8008451b8006128300081146a00184a04008426f003127f0028a205198006127d002109b400c49ec004118f80312790008e63e00612710028a600c1849dc008464200c49d400410a98031273000862a6006090700a32098c9c400b41c03326f0008984880cd8e803326d002d908008382c7030cd8f802ca9801142c49ac008463a008c0c2220f9e620],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x5258000a106052480083028b00136098ca2c0010dfe05238000a12c0a1c0010d8289002c352280090f85502c3287001436154010d070109000a12c19180043612202c352180090f82b0d918014360b2f80b0448808c2c340b32cd848808302cd08406a190,0x1,0x1,0x14a20020605278000bb630030c3030c103011fd4149a000116300c3040c30c0c046434042400114b02cd82ccb3e0b32cd82cbe00c3040c30c0c08340b32cd821803004402d06040ea130,0x1],
#[0x1,0x1090007b6530800bd814be00032f5814ba002310700129652d8000cb241c032a814b200060114ae002314aa00045434064a000cb2c1918008d848805832aa00483e0960c9d0028360b2f81070018045298008c28d00020340849728d00020d826c020c06060d060416a150,0x2137fe05358000c9ce048808c2c10b8aa028200c114d200230a08004ac34064a000c92c0bc3614ce002caa802f8532800b274024360b2f80b0448808c2e0d0531800b18f0d826c020c06060d06041ea110,0x1,0x1,0x1,0x99004803053b800b61868004ff53a8001134700ab801e0d86160078353980011538538800087b0ab80332ae0013dd8537800113070109000872c09d00683608507295000457e084ff29300044f60b2f80b042139314da000424d018783291002d828f0030306d8070d060426a170,0x54480083054380088360a1400145d50a00045d1c02b8361506000c354080010f8297000c353f800f0d853e80011707019280031cb02740220d84880145ca5400117f82145ca4c00117d8230be053d8008426c023063c0d01830d4f2003c360a3c008306d80b0d06042ea150,0x1,0x1220230b042c140b2612202982c982c11220230853434042400064b02740320d8488014bcaa800467e0852f2740046760b8be018e0426c023063c0d01830c63c3609b0083018b0d060436a130,0x2c30b042163d41522000127951e0002f5702c10b0c215d0d0109000332c151a00048f60856f2aa00121f82159c9d0011dd818e2f80618109b00c3063603415160028c60c3609b00603018f0d06043ea110,0x1,0x1,0x1,0x1,0xc24b114041c02d863a00169d54e0004d7e030169d54a002d8551800135de0642008c2a600169115420004d6a8085a4454f8008c54e800283281536002e0115320023152e002a034152a002e0ca4400b615260020c1c700b461004b6a0f0],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x2181d8556800b55580013d0e05548000890c1e820602cec1e2cbc361868005bf1c02a1002ca7c0013d70a740000f38217b3c0a6c00089180e08c26042c541e830429900231e812502c1038230b0902cd085b6a150,0x1,0x5628008c5618000812602a30032305608008c55f800c1157a00125055d8008c55c800c10a8c0010540be01156e0023156a0005bf340559800b5588001097155e000204e0862cf029b0001f46038230bc047240241507a0c10a64008c7a04940b040e08c2c240960d0605bea1b0,0x1,0x15aa00056c615a60000bec568800b2b2001998e056780002f182a5000176d81e2cb360865f1c0566800b565800113715920000ece1c9001853c158e0000ec60ac8030c2b20019311c900171540be010aa030ac8012502c10b0c2702406160d0605c6a150,0x867f615ca002d5c60004fe3815c20000dc1056f80005f7a078b278360a9c00187c700a8400b29f0004fdc29d0000a4e1c9001893c15ba00017c615b6002315b20036011c900179540b8115ae002304b00195940a9c00173110c08c18b02406160d0605cea130,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x2ad00066c61616000096c584800b5838001911c160a002182ab000095b0581800b580800083615fe000686780aa4008615fa0028c15f6000094615f2001c0c57b8008457a80095057980084578800080c5778001826815da002d5d600020d81180181f057480084573800080c10808900c2d08686a170,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0xacc00ac65600041ac163e00231948030464e0011f540ac400c10ac400b03163a000666a81636002d858c800cd62e00047c7058a800a61626000104b02af00332af002c3616220034238030f0d61e00243603047c0bc045868009030b0900c2d0868ea130,0x1,0x1,0x1,0x1,0x59480002d0605938000590c086a40c065a0002d1859280000b8c0aec00059182b90030c59180084590800e81502b700210ad400280c13400684150058,0x59c80018706059b8000530c0960d859a800b59980018238166200061c60b0c0004bb165e002d65a000614702c100014c6165600001db02bf002caf40050d813c006840f0078],
#[0x1,0x5a780010f0605a680009f0c09c361696002d69200068e38168e002c36168a002d68600040c705a080009f9859f8000092c167a002c4d005836167600063c0f0068,0x2b600c0602b60020302e3616a2002cad80332b600a218154030d82c5002dcb00cdcb00100c15401803072c034361bd00b550335501e0b872c0332c5002dcb00e823808c3601300b310333100403021803031034361e2cb32782e0c40cc1300b3101a07e078b2ccb060b1c2cde2cb0702c31a210b12c10b168842cc82cde2cb142c5a210b0c2c221afe560,0x1,0x5a98000a70602cec08767580acc00015b1958000feb02cb00052cc652008464e00119540b24008413c02c0c2c700065c150048,0xc20602c060230c600c306030108c030c3152021030c430e1305480840c310c3040c315480840c0208a02cd878b2ccb0302c0c0b361e2cb32cb82cde2c987e04502c30cc30206030e1c0c334502c30101c0b0c68842c4b042c5a21087872011001b9d140b0c077d4181b95a210b0c0c2221dde4a0,0x1,0x16ce0005761808807616ca002d6c60004663816c2000574616be0002c6c5ae800b65e001a57e05ad800b5ac800119716ae000024e16aa0005c40f0058,0xb0305b8800a181050030d85b7800b2d100332d1001421805100c18144032c2cd002c5100cc5100c76028200b41403341403060b3c0020f716da00078f5b5800b2cf000a08e0230d804c02cc40ccc40100c09c03031004361e2cb32215b86e801e3c1300b310141f81e2cb32c181440083dc65e001e3cb3400b1440281c0b0c68842c4882c465e001bd56d2002105100207c8181e3de2c88254181bd5a210b0c2c22203e560,0x31012180888761702002d6fe00052e380887f616fa002d6f6003c1f816f2002d6ee00052ea16ea00001c96e60005cc0f0048,0xb0303103886014c00c36170a002cb5400ccb5400082180b361e2cb32707602d3002c5300cc5300c9814c03314c0332d3002c53000823808c3601300b310333100403021803031034361e2cb3223db86e801e7c1300b3100a07e078b2ccb060b1c2cde2cb0702c3088bc45c180020d4530022d10608352c1088af206079f78b222950607052c1053008c2c22223e520,0x224ff6066200b6e801dbce0224db0b7c00b2dd00260ae05c3800842db00027cc2d9002822d70001640f0038,0x1,0x5cd800f00c17320002a76172e0000fd2c05ca8000b7185c9800159317220021199800697a171e0000fec5c6800845c580010331712000614150048,0x260302e50020c1c300300c175a000410c01180418118060c2e100210460311180603070c00964c29700211878008d570c0095c45d58001e357520021174e00342280898f6174a002d7460008d72e500140302300c0c40a361e2cb3225db85d08001e3c1300b3100955f8173e002cb8c00235c4600818225b70b8c001c7d73a002c460281c08964c1b0210608d52257119980078d2e100210460095721b60078f78b2255506071d68842c30460222251e4e0,0x6e8024d0c1772001c36176e002d76a0000551c01824d982eb00210ba4000b1e85d9800b5d8800015a82e700012c975e001c00f0048],
#[0x6e8024fec1786002d78200029d9c01821f319b802119a800575505df800845de80010f3177600061c8ae8000b40f0038,0x2f0ec08a03188a03418c02c31a210b1228d4c179200210bbc0023b48a009c442ef00084d5e38002188a01822280c822808a02d82ccb32c0c0b0302cd82281d78a0007e7228027fb86e801f9cb32c7e0227bcbb400235c8a0106089e5c67200235cb32c1c089ccc1b0210608ed2271106084d6884226fc86d801e7cb8c8a0099d4181cd5a210b0c2c22267e460,0x5e780001fb179a002d7960002a67018221306c084182015406c08418c306308606a40f0038,0x2cb0b18b2302c31a210b12c4c1a210b12c10985a118b088ad62817aa0007ef6198800a075e98001f9cc40100c08600c0c40d0d82ccb322adb86e801f1cc40ccc40b81f80bc0281d7a20007e72c1822a9706097f2ccb07022a3306c0841823f48a844182175a2108a7f20607c72cc8a6d4181d15a210b0c2c22295e460,0x22f5706099778b2ccb2981a210b12c10b85a08cb378b2c4b22808b8f6198802dba00a17310080c09c0303100b5f60bc0b182b3c8b7ee1ba007d704c02cc402d17e02f02c60a172c1822db706098778b2c1c08b5cc1b02106090522d51060865688422d3c8181f5de2c8b454181d35a210b0c2c222cbe460,0x6c0841824b48c3441821d5a210b123094c17ce00211cf002435cd0030111cf0021b57ca00360dcf002e3d7c6002dcd006173400bfe281cf00263d85f0800b5ef80028bd7ba000c1430182e30c0c40303d85ed800b73c007ef73400bdee1ba007ef04c02cc402fd7e05ec800b5eb80028bdcd004182307706098f78b2c1c08c0cc1b02106090d2301106086d688422ffc8181fbde2c8bf54181d55a210b0c2c222f7e4e0,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x30311319b802119a802540bd400842f300059cc2f100067c8ae8000e67808c47617e6002d7e20027e05f7800b5f6800167a85f580003925f480019f8e04502c3030fd86720021f7c1a2108c3cc74402241c700b4610087ea0f0,0x5100315982eb00210ba400ba180a002d806000306a0b9c00898020001977808c56c5ff800b5fe800ab817f6002117f2000304c5fb800897ea000196381140b0c0c4f619d800935f0688423133199802241c700b46100936a0f0,0x1],
#[0x1,0x18220028606078000359860680005ba6065a0003518605800a302bb00016c60ae4008c604800c10af8011502b7003042b50023180e000644150058,0x1,0x60e800a18183600057f61832002d82e00046e380ab40019d182c3000156c60a800b2f7000664702c100015460aac000236c0afc00b2bd000c3618260006440f0068,0x61a80030f860619800161d8618800b61780011d8e0616800161d8615800b61480011d1c184e0002cc10612800023e8611800b6108005836183e00064c0f0058,0x1,0x8c5f98187a0002e5987600011f5818720002e6c65600047ac0b2c008c65200c119380046d502c9003c0461b8008c2c7000664150048,0x18a60003fc30628800a18189e00336189a002da080336820022181a2803361896002d9f803367e004760624800b67a00cd9e800c86e188e0009ef622800b2fd00112fd00288a02cd8621800b27c03327c011d81882002c5500cc5500c9805400c7f6860027bcbec00b0540287e078b2ccb0604200c7dc6760027bcbe400b108041c08c7cc61f800842c20022f5a0800c6c4744008bd67e008427c00c6f21b6009ef78b231d5184022f59e8021055008c2c22319e4e0,0x25839818b6000c4d98b2002d8ae0002e73804d00313b0b7c00b2dd0038ae062a8000b310b6c008c2d9002822d700016c0f0048,0x2ff00060662e800b2ff000c19c013c00c3cc66e00c119a8011502f5003042f300057cc2f10006748ae8000d40f0038,0xc262c62c630030c304603041180c4460084c030c1030c430339118be000a3d0c1183060830908a02cd81080cc42033108021d80b32ccb2608cdf6860028fcb32181f801100323cbb400247c304181080331719c8008ef1180cc460281c0bc0c1832310b080091d232f11d10023b4420304108032bc871c008ef0c330c0cad461008ed2c10b0c0c222329e420,0x18d20003fc42c20024b4150035d11d10024b442030427c03127c00d6510610092d2c105500c45500410b12ccb378b2c4b22808e0d8633800b63280008327c0060760631800b63080008315403260150034dda1800a472fb002c1500b07e02f02c6020cb0604200d35c67600291cbe400b108041c08d34c1832510b080092505400d244744009251080c109f00347c86d80291de2c8d2d461009252c1055008c2c22345e4e0,0xc1810b480312d200410b380312ce00c10c3400c4c3400a1102280c48a030430b003130b0010430900313090004188a01c08b580312d600d07602632d600ccb58012e0b280332ca00ccc1c00ccc1c00a1b80b180332c600ccc1400ccc14001098054038cc0c00ccc0c00ccb480332d200506e00c330c33301003330100040604203870460331180ccb380332ce00900c0b042c4b0405403105401041080c44203042ca00c4b28028b80c330c332280cc8a02810b12c10b180312c60041030c4304cb32cc309235f40c0,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x237dd8fa0003a5c63d8008463c8008c63b8000af263a8000e91e0237b8c18e6002318e200210aa400153f40c3c003796c18de002118da002318d600076d50237926031500210c4c008c31100076cd02ccc3c00b60b0302cd08dc6a110,0x1,0x1,0x1,0x190e0006076190a002d906002f8640800b63f80015770c64000213831700060778038230b042385aa02e60022110b880230b7800804956023c08e0c981a58008844692008c68e00201340b6802d5602d86e08302cd08dfea110,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x19260023192200210c6c003830a06478008306468000e7186458008c6448008469a0017f1408e24980bc80210bb80230ba8006a4150058,0x64f80001db193a002d9360020e064c80083064b8000ab182a50000763064a8001a9d86a200b69e00be0bf802cbe80076760bd8006a40f0058,0xb6802d56033558040606e08302c0c0980c15601361be02db818d94a0008d878b26355804b82cde2c8e775c02e600842e2001d35946000e5c42de001d359420008d560332da00b5580c556008140b0306e0830239931a580211a480074d5c0e5c468e001d35a210b3a0b6802d5600c3558010b86e0cdbe02db81360b378b2c50b1720840e08c2c2238de460,0x195e0023195a0005458c6c0037926558001510a013400de6306548008c6538008465a00151f408e2db032100210c7c008c31d000764150058,0x1708c68842c4b01808f363065a8008c659800846588002c94b0180b130720840e0c570410b1688423c5d500b980210b8800acd5c0efc42de002b35a08cb378b2c4b0502c0c0b03023b931a580211a48007d55c0edc468e001f55a210b3a1e2cb32cb82cde2cb360b378b2781418481720840e08c2c223a7e460],
#[0x1,0x38230b19e2c8f4d1c013c00e0f61976002d972002f865b800b2ba0015170c640001d383170005fc0f0048,0x1996002319920008678b261323000f4df40663800b6628003795c1986002119820023197e0002ac997a00039c0f0048,0x2e600842e2002655703ef10b7800995683efd9aa0003df78b2c4b123edd300cac0084329000ba5327000f9c4325000ba568a0023550336f402d540c55403e7d5019a6002119a2000ba55c0f9c46678002e95a08cb378b2c4b0502c0c1b820c08f8cc31500210c4c002e15703e110c44002e15a210be0e8666800b32300320c8f7ee10b003bddbe02db80f776060ef778b23dd5060e6d720840e08c2c223d9e520,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x66c8008180cc40083066b8000df1832f00230cb400846a60016d81401c,0x19ba0020603330020c19b600027461aa801888c00c,0x1,0x6728008180c0800dc6306718008c6708008466f800149814014,0x23f3c6033700230cd400843020037f81400c],
#[0x1,0x67880083067780037fd8676800b6758001491c1ab800dff60cfc00b33d002f8674800b67380014970cec00005383390005b40f0048,0x19fe000fcfb067e800b67d800bf0343002cd04003715c19f2002119ee002319ea00027499e600037c0f0028,0x1,0x1,0x6848008181a0e0020c1a0a00060c61a0600033ec680800b6b20018381c01c,0x1,0x6888008181a1e0020c1a1a002d8685800b6aa0010181c014,0x1,0x1a460020c1a42002d868f8008b068e800b61a360020c1a32000276c68b8008468a80010131a2600060c150028,0x1a720020c1a6e002d869a800b699800870698800b61a5e002da5a002f8695800b694800005a86938000cf2692800600f0048,0x1,0x1,0x1,0x1a8e0020606a28008306a6003910c1ae800ffc180d140083069a003910c1ad800ffc302be003910c1b820c08ffcc2f200842ee001b55703fd10ba8006d568842c0501a860020606a080083074c03361a7e002dae8010381a7a0020c1e83361a76002dad8010702cd86f80b6e0be1e2cb1c720840e08c2c223f5e0e0,0x1ac60020606b08008306af800b61aba002dab60006d7351001014180d3c0083034d002d834b002cd24001b5cd1c004050c1af802d86a200b69e001b5ccc0405d82fe00b2fa001b5cb81060901dc2f6001b5de2cbc01c06ac8008181aae0020c1aaa002d86a9800b6a88008381a9e0020c1a9a002d86a5800b6a480087006402d805c02c5700be1ec0b09809071a210b0c2702183f7e260],
#[0x1b7a0020606dd8008306dc800b61b6e002db6a0038db6600280606d88008306d7800b61b5a002db560038db5200280c1b4e002d86d2800b6d1800e36d0800a361b3e002db3a0038db360028b86cc800e36cb800b6ca800cdb2600040181b220020c1b1e002d86c6800b6c5800e36c4800a0306c3800b61b0a002db060038db020028d86bf800b6be800e36bd800a2e1ae8038daf2002daee003335100040306ba800b61ae6002dae20038dade0028d86b6800b6b5800e36b4800a2e1ad8038dace002daca00333470004360c2802cc18038d5e028b86e0e35680b0a80cccc010b82e32702d18332e0a042c5c82103838570a042e168232cde2cb1240943c0,0x2c0606c6008181c2030181d30040602c0607a08180b130720840e0c570410b168842c4b0180b0306e6800b61b96002db180336c60040c1b92002d86e3800b7080cdc203361b8a002db8600336e08004b874c0336df800b74c03374c0040302e0b61e2cb32cd8353002db08033434012e1e83328402de8337a023609c0b460ccb812e0b378b2ccb2e098c9c0b460ccb818106041720840e0e15c2810b85a08cb378b2c490557e0,0x1,0x1,0x1,0x7a08180913e306e98008c6e8800846e78002af49134180d1400700c1a6800e54307a044b0c0af800e54302c0c09124c2f200842ee001b957044710ba8006e568842c0501e820602c8c1708c68842c0a02c0c1e83360a100b7a041c0b361e2cb3e1e2cb1c720840e08c2c22437e160,0x1e8206024678c1ac800eb4609194180d3c00e03034d002d834b002cd24001d1de8118c306be00b61a8802da78007472463d82fe00b2fa001b9cb810609185c2f6001b9de2cb01c07a08180b2302c31a210b0280b03043402d828402de821c0b82d878b2d83e1ec0b0980a81c68842c30a60218439e1e0,0x2c0606f180081805900623035b00230d64008416403116402806055030181bc2002060550384c1bbe00211bba00316ed800411b280316ec800846ca00c5b280240180b0181e820602e13035700210d5400c4d6c004105900c4d6400841640311640040302e0b61e2cb32cd8353002db08033434012e1e83328402de8337a023609c0b460ccb812e0b378b2cc91b6e1ac8010772702d18336eb8004691184041d4d5c008435500315c104164031684cb36ea800b16402491a5720,0x1,0x2cc605c231a210b124938606f7800b61bda000e8589245d81bd6000e55918123cc6f4800846f38001d157048d11bca00074568462c22c0500b0180b2305c231a210b0280b030460b60b32c1c1182d82cc91f7e1ec0cc260220711c084430230626021843de120,0xb3181708c68842c4b218162030305880c8605880c31bea00210a2400c5be6001045880c5be200211620315880500602c0602c0602c4c1c821038315c1042c5a210b12c0c0b360d7400b5880cd6201361e2cb32cb82cde2cb32cd878b2cc9296e0d7c00471cd7400b5880cd6201286e0611c778b2cc92844610108d720840e0e15c2810b85a08cb378b2c492656a0,0x1708c68842c49346ec0700800b6ff80039fcb8133cc6fe800846fd8001d75704cd11bf200075d684cddbee000e7f78b2c4b01407a08180b2305c231a210b0280931c3075c02d875402c4b008707180b60bc0b18485f87b02c2601a0711c08443023061e0218441e0e0,0x720840e0c570410b168842c4b2ec016c0319c320030c70b8008470a800c5c260010416c0317088002185b006085b00c45b00100602c0607a08180b130720840e0c570410b168842c4938c30707800b61c1a0012cf705800475c5b004dfd86ce00cdc120012c76c2004e1b87038004b1de838cd8400ccd84004d9d87b0337028004b1d181386e1c060012c72e316c03316c01366e0611d7263460cd1813644610109d720840e03057010108c168a32ccb32c49355720,0x1,0x6134c3075c02d875402c4b00495de813f4307180b60bc0b18495c93f761c42002dc3e000abf2e04f931c3a000eb4c0e08c24fbdc36000abf78b2c0701e820602c8c038230b0424f30a0184c90c1d700b61d500b12c021c1c602d82f02c6121fe1ec0b0980881c47030443023061e0218443e160,0x7180b60bc0b184f1cb03043402d828402de8337a040c0b82d878b2cc98d82702d18332e02060b1c2cde2cb32c0602c0607a08180b13068842c4b042c5a210b125110c1c602d82f02c6139f250fd86ce00b3630012e743401436e04b004b9ca100b7a0cde8142f61ec0b09804b9cb81436e0612e778b2cc942ee1c460011c72702d18332e05011184042f5a210b12c10b85a08cb378b2c493fd7e0],
#[0x75c02d875402c4b00497c94d5d81ec0b098044fcb814ccc4702110c0467570531106119d68531c6113f78b2c4b01402c060252d8c08e02306c084184f70a0184cb0c1d700b61d500b12c030707180b60bc0b18489f87b02c260220711c0844302306260218445e0e0,0x1847bc9c0b460ccb81544461010d5720840e0e15c2810b85a08cb378b2c4b12c0602c0607a081809525304702110c051d570547106147568842c49514307180b60bc0b184ebc950f61b3802cd8c004bfd0d00541b812c012ff28402de8337a053fd87b02c26012ff2e0541b8184bfde2cb3253fb818479c9c0b460ccb814e4461010cd720840e0e15c2810b85a08cb378b2c494dd6a0,0x1,0x1,0x1,0x1,0x1,0x1,0x71380018d060331002c0307128000d51832f00230cb400846a60016f81401c,0x1c5600206033300028c30714800861aa800e088c00c,0x1,0x1c66000444180c0800dce307188008c7178008471680010d814014,0x1,0x25578606d2003751871c8008c71b8008471a80014d814014,0x2559c6033700230cd400843020038181400c,0x1],
#[0x956c3071f80001b1871e8008c71d8000a584c00c,0xb061708c6884255d81400c,0x1,0x1855d8c1c8e00231c8a000295306ae00381d833f002ccf40014df8721800b72080010d70cec00013383390005bc0f0038,0x1855f8c1caa00231ca600211ca200006fd0343002cd04003755c1c9e00211c9a00231c9600004c9c920003540f0038,0x23808c1b02106156de81cba002dab800dcdc72d8008472c8008c36500028c9cae0003840f0028,0x63360bc0b18557f8734800b73380011171cca00211cc600231cc200028c9cbe0006340f0028,0x78b2ccb0c720840e0e15c2810b85a08cb378b2c4b028095f63073b8008c73a800847398002c7495ec307388003cd0c0b030257731cde00211cda0007fd5c15d447358001ff5a210b0280b130720840e0c570410b168842ce878b2ccb2e0b378b2567d86d600467de2c959547640113d720840e08c2c22561e420,0x1,0x1,0x1,0x1,0x1,0x258b8607408000e51873f8008c73e80017d673d8000e5273c80017d81401c,0x9636180d9c00377187438008c7428008474180014f814014,0x1],
#[0x11821831808c0c26258f82c00c,0x1183061708c68462c22591814014,0x1,0x18c8c0dac008c36900163d30749800b61d2200053f74780017df8746800381dd16000535c74480001b383650005340f0038,0x6188c08e02306c0841858f141d3e000ddfe1d3a0003943074d80037571d3200211d2e00231d2a000294150038,0x980b606331858bf86e200cdb7800870c380211b680231b60182610155c0f0028,0x6ea00b6030cc30cc305a9d83730033371000b076ea005a730dbc003d130c60230305a5cdb4002c1c30630c14338038230b042c496a5d81d4e000f459181694c752800c11d46000b050e05a711d42000b052c62c22c0a02c4c030c10c6031318041030c430c1030a3a0b3460cd1812e0b32cc966761b98012570c3346059551d9004954b0431808c0c222595e420,0x1,0x1,0x1,0x25c38606d200569187598008c758800847578002b944c05c1060134015a6307568008c755800847548002b949704302be003b10c04c083025bf30bc80210bb8007b55c16f442ea001ed5a210b01402c8601303061bb80230c5802104c040a02c8c1708c68842c140b360c4802c4c0be1e2cb1c720840e08c2c225afe1e0,0x25dd86075d8005711875c8003c718130176c18011005718c0bdc003c71825db0c1af800ac761d6e002dd6a0007c7130176760bf802cbe8007c72c1825d770bd8007b778b2c0700b21804c0c1813030c3160084130080a02c8c0b0c68842c140b360c4802c4c0be1e2cb1c68842c309602185b1e160,0x1,0x97f7181d8e00231d8a00211b480167525fb0603750015b6307618008c7608008475f8002bd497e7b075e8003b5625f74c0c84008431f0007c55c17cc431d0007c568462c22c0500b2180b061708c68842c0a02c8c1708c68842c140b360b32cf82cc9e0711c08443023061e02185b3e1a0,0x9837181da600231da200210d9c0059f44c060bc607678008c7668008476580059f4982e980cac0084329000ac55c181c4325000ac568607dd92000ec778b2c4b01402c8601303061bb80230c5802104c040a02c8c1708c68842c140a60d876c02dca02f82f02c6360711c08443023061e02185b5e160,0x7748008c7738008477280036b4b3181dc600231dc200210c6803131a004c6037b00230de4008406c03106c018a6076f8008476e800c5db60010477403176c800219dd00609dd00c5dd0050c605c231a210b12c86013030c76b8008437700316ee004104c0c4c5802104c0c44c0a0180b130720840e0c570410b168842c4b360986f76a800519ddd00619b86f200519c4c06331a00ccc680184ee1b580146726306c03306c0184c47640129d720840e03057010108c168a32ccb32c4983d7a0],
#[0x1,0x2c180e08c2c3099050c0776800cd8775800b13c01677263fd8373002cdc4002bdc98f4c36f000f1cc0e08c263bcdb4002b9de2cb01c02c8602c180e08c2c10b0280b2300e08c2c1098ac501858361db00b728063e0bc0b18b81c47030443023061e02185b7e120,0x30860b060b10c00c3361140b0c330c18d84502c30cc30206030e1c0c334502c30cc30083180b0c68842c4b2180b0c68842c4b042c5a210b12c06026554c1de200210110062143065311dde00148d5480840c310c193f60bc0b18621c994ee1bc80148f78b2cc993ee1b98012e74502c30cc3064b11d9004b95a210b12c1030c5a132cd140b0c24991d660,0x99ec61be80231bd80211ca019152679bb00e0400b37f0015b7267730df4008477980057157067311c7005715a19cf13c015a778b2c4b01402c860266f186fa008c6f6008472806350a0266d8c08e02306c0841862f1406160d876c02dca018f82f02c62e0711c08443023062602185b9e120,0x6060d876c02dca017f71301a0f60bc0b185fdc9a0cc4702110c05dd57067f10617756867fc6170f78b2c4b01402b08607280671186fa008c6f6008472806370a0186718c08e02306c084186371406160d876c02dca02f82f02c63e0711c08443023062602185bbe0e0,0x1dfa002ddf6000daf26b3b877c8004f1cc4802c4c0cc4c06afb86e6004f1de2cb32c30b0c0e08c2ccb378b2ccb318038230b042c4b21804c069d31dee0030477a8006654ddc0069b11ca019951303041303113028060269d4c11c0c110c06654381a6c4186654b042c49a5f60bc0b18627c9a56e1bc8014a731200b130331301a46e1b58014a778b2cc9a4447640130d2c1038310e0410b12ccb378b2c49a15720,0x4502c30cc3062e11100cde1a002d1100cd110022e0a300cde16002ca300cca300a060a30030711300cde12002d1300cd1300082981a210b1260444c0317838008444c03144c02886013030443c0317828008443c03143c0304444031781800844440314440240180b1100c315480840c310c30428c0317808008428c03128c0142e0b378b2ccb2e10f00cddfe002d0f00cd0f0022e030cd140b0c330c0810b168842c4b040c31684cb34502c3092c49ad60c0,0x1,0x1,0x1e26002185c231a26788800b787800926cd81401c,0x1,0x61b363036b00230da400c4c1e2e002d878a800b6101647e1b8802db78011c30e00c3861015740f0038,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x2e010181b820c0b061708c68842c4980301e32001018162020c1540c1832700231a28021154081400b8040606e08302c185c231a210b8ca017c02305d0084498020502cd86f80b6e0be1e2cb1c720840e08c2c226cfe020,0x1280818166020c030860b060b00c0383003018166020c0304180c18b1140b0c101c0128040606e08302c182c31a210b328030c30c7802104a010502cd86fe00b5980be1140b0c271a2108603011008861b479d0,0x1,0xb8040602c8c1708c68842c4b80301e36000806006c0188c0dec008c379001181b00c206c0205002e0080602c0c0b061708c68842583280e24008c38700210e14002805006c02d82ccb3e0b60cdd400d070c380211b680231b603c0861b4f9f0,0x2e02c605c231a210b12600c0391002c6038f00230e34004670200b7380c5ce0205002e010181b820c0b061708c68842f83281e1008c77c0210c8803c05038b003a0d878f800b78e800be1b8802db780060711c08443023063c0861b579d0,0x1,0x1e1008c77c01bb4c4980700c061c360c9802d0b006836e078360bc0b186832713311c06ed30382309c47186ddde2c98070126010181b820c0b06038230b042709ca07840231df00c10c88032014062c360c9802d0b00be0bc0b18f0711c0c110c08c18f02186d7e0e0,0xc3060e0c0020300c38d86fe00b5980cd6601361140b0c330c08180c387030cd140b0c330c343180b830c7802104a0311280a0302c0c1b820c0b0c68842c4b042c5a210b12ca605480840c310c3041280c4c7802104a031128010d878b2ccb2e1660336fe00b5980cd66008b80c334502c30cc302042c5a210b12c1030c5a132cd140b0c249c55660,0x38900230e1c0084385001bb50b80737ec0c9802d0b006ffc9ced3030e00846da006ed57073711b601bb568737c61b7f78b2c49cdc1407060070d0602c0c09ccc608e02306c0841870dca07840231df008432200a80501870d832600b42c033e0bc0b18f0711c08443023060602186d9e0e0,0x1e5600231e5200211e4e003a04e4400f82981e4a00211e46003a04e3c00f80438b003a04e3400237380cdc0802dce0317380c5ce0360c607840231df008432200e810b8020302c0c1b820c09d3cc4702110c0e815c3e01063a05a210b12e2981e5008478c03117c01041280c45d00844980e10b8090d870200b738030dce0042e1b8336f80b6e030de4200142e0b378b230dce02810b1720840e0e15c2810b85a08cb378b2c49cf5660,0x1],
#[0x2c03009806033020c0b8106038230b19e2c9d4c070018,0xb00c02c0600a80830460301823808c1b004188c0861d4c050018,0x2c0606e08302c0c09e0f181e6a00231e6600211e62001c8527810c04d007450c1b820c09dfcc7978008479680071d57077d104d0071d5a210b12c0300b0181b820c0b361e2cb32cc605c231a210b12c0c0b361be02db8336e04d878b2ccb0c720840e0e15c2810b85a08cb378b2c49d85360,0x2c06033020c0b82d878b2cc9e9f18011007491827a50c1e76002d879c800b79b80071dccc07a1d8381002cdfc0071dcb810609e8dc13c01c7778b2ccb00c02c06033020c0b82d878b2ccb3180b0c68842c49e4c3006402d805c02c5700767ccc078bd87b02c2601d9f2e0a0c68842c4b0426168789c61d9f78b2c49e253e0,0xb0305780b615a02c2a03333013609c0b460ccb812e0b378b2ccb00c055030307380b61e8a002de8600337a08004d879f800b06c03379e8004b8550336f402d540cd540a00c02c0c15e02d85680b0a80cccc04d82702d18332e04b82cde2cb32ca60720840e0c570410b168842c4b360c2802cc18038d5e028b86e0e35680b0a80cccc010b82e32702d18332e0a042c5c82103838570a042e168232cde2cb12c49eb6140,0xc20602c060263181e9008c5480840c310c080600c384c06100843180c5e90041030c552021030c430500300b0302e0b61e2cb32cd82702d18332e04b82cde2cb32ca601840210c60317a401040c315480840c310c08d82702d18332e04b82cde2cb32f82e01100c832702d183379c02e010632046100843180c57041030c5a132cd140b0c24b127d1e60,0x27ed8301c28020c1c60381823808c1b02862f02c638461d5c050018,0x33020c0b82d878b2cca01d0c07a8800b61e9e002de9a001c87330200f61e96002de92001c872e080330df4007493038230a0177a3800721de2cb32c0300b0180cc08302e0b61e2cb32cc600e08c2c10b127f50c01900b601700b15c01dc73301fc761ec0b0980771cb81fc4c4703044301e550e07f31061e5527f3c61dc778b2c49fbd3a0,0x7ba800b61ee6002dee2001b17330209f61ede002deda001b172e0827b87b58006c5de2cb32610c07b4800b61ece002deca00337b18004d87b0800b2ae00cdebe000818454031c4540337ae800b4540334540280300b0305780b615a02c2a03333013609c0b460ccb812e0b378b2ccb2981a210b1281911eb6001efd7ac800844540314540205761eae002deaa001f6f5780811b87a98007dbd5a02c2a033330203ee1b601f6f2702d18332e080f1061efd68842c4b042e168232cde2cb12c4a02e0c0,0x61fb4181c28020c1c60381823808c1b02862f02c638461d64050018,0x8e02306c084188094a0fc3006402d805c01e1582a020f761ec0785646083d311c0844301ea55c20ec4187a95a118b08b12c0300b01802a020c1182d82ccb32831c6023808c1b021061ff5282f0c01900b601700cc5700775c2a020b761ec0cc2601dd746082d311c0844301e6d5c20a441879b5a20a718775cb32c4a0a5320,0x1efe00211efa001b155c21bc47bd8006c55a210b12c0c0b0306e083028691061f35720840e0c570410b168842c4b00c02c0c0b361be02db8336e04d878b2ccb2e0b378b2cca1569811c08443020855c214c4188215a210b12851d87bc800b7bb8007e5ca13ee10b007e1dbe02db8336e084bb8187e1de2cb3284b1061f15720840e0e15c2810b85a08cb378b2c4b12841f20,0x1840210c60317a401040c315480840c310c280607ac00c11032a00c5f1e00211f1a00317c5800410ca80317c48008432a00c4ca803400c02cd82702d18332e04b82cde2cb32cb87ac0337c3800b7c2800cdf060012e1eb00cdf02002deb00cdeb00a288030c46100843180c5e90041030c552021030c430a2e0b32702d18332e04b82cde2cb32cb80c332702d183379c00810b11840210c60315c1040c31684cb34502c3092c4a1c6040,0x1900b601700b15c01e1f330225f61ec0b0980787cb8225cc4702110c07ab5708951061ead68895c61e1f78b2c4b12c0300a244181c28020c1c602d82f02c620df288fc6023808c1b021061ffd288d0c01900b601700b15c01de7330222f61ec0b0980779cb8222cc4702110c079d5708891061e7568889c61de778b2c4a225320,0x1,0x29402030126030180cc08302e04180e08c2c678b2ccb00600a50080c04980c06033020c0b8106038230b19e2cb12899470],
#[0xe4c0080c070600500600a80830460701823808c1b014189c0860412f001803930020301c1802401802a020c1182c0608e02306c09062cc9c11889b470,0x1f100b181ef008c7b40210a500c517004c6017c02305d00844980c42e0280c0b0306e08302c31c821038315c1042c5a210b12300301f100b181ef008c7b40210a500e145c028c6017c02305d00844980e10b80900c0b361be02db8336e04d878b2ccb0c720840e0e15c2810b85a08cb378b2c4b128adba0,0x70e00b181c203061f3004c602c1812809803006402d805c02c57006833301e0d87b02c2601a0cb81060a607061a0de2cb32c0301c3802c607080c31f2200211f300c5f30023180b0c31e00841280c44a02e00c01900b601700b15c01a0ccc078361ec0b09806832e0a0c68842c4b04261685831868378b2c4b128c7b20,0xb00c0708080c028fbd87cd800b7cc80087fd5e023e6e0d7c0087fd5a02c2a03333023dee04d0087fc9c0b460ccb812e0b378b2ccb3181708c68842c4b2981f2e002105500c5f2a001047080c5f2600211c2031708022981c821038315c1042c5a210b12cd830a00b30600e35780a2e1b838d5a02c2a033330042e0b8c9c0b460ccb82810b1720840e0e15c2810b85a08cb378b2c4b128ddee0,0x1f7e00231f7a00211f760021fd7c402456981f7200211f6e0021fd7bc0245447da80087f5ed008429403145c0244e981f6600211f620021fd17c0245447d780087f45d00844980c42e00806029174404f0087f5c821038315c1042c5a210b12911c607d68008c7d5800847d4800e817c403e0a607d3800847d2800e817bc03e011f46003a05ed008429403851700982981f4200211f3e003a045f00f8047ce800e8117402112603842e0343609c0b460ccb812e0b378b2ccb2e098c9c0b460ccb82e01063a05c82103838570a042e168232cde2cb12c4a3fe240,0x7fb8008c7fa800847f9800e17f8800a2981fde00211fda00385fd6002811fd200385fce00211fca00317f180010a607f0800847ef800e17ee800a047ed800e17ec800847eb800c5faa00042881fa600385fa200211f9e00317e6800411f9600317e4800847e3800e17e2800d0a607e1800847e0800e139d002811c380384e6c008439900317c40042881c20384e5c008439500317bc01047cc0317b40210a500e145c0342880b85e5008478c03117c01041280c45d00844980e10b8090b82ccc2802cc18038d5e028b86e0e35680b0a80cccc010b82e32702d18332e0a042c5c82103838570a042e168232cde2cb12c4a4664c0,0xb0ec071a00b71600cdffe0012e1660337fe800b7fd800cdc48008b80c337fc800b6ea00cde7004b80c334502c30cc30a2981e5008478c03117c01041280c45d00844980c42e008a202c5c821038315c1042c5a210b1270a2004400417940211e300c4e8c004104a0313a100210e7c00c42e018b81810dc6802dc5803357804b85980cd5a02c2a0337120022e030cc9c0b460cde7002042c46100843180c57041030c5a132cd140b0c24b1292bfe0,0x30cc02b000b00a40033009c0012e0025000cc023000b00840033007c0008b870c0330074002c01b000cc0190004b8005c00330054002c013000cc01100010a202c400f000840034003139d00104002c003139b00210e6400c400900022880007000c4e5c008439500310014001047cc031000c00210001000c51700a288030c5e5008478c0313a3001041280c4e84008439f00310b80a2e0b371a00b71600cd5e012e1660335680b0a80cdc48008b80c332702d183379c00810b11840210c60315c1040c31684cb34502c3092c4a4f6040]]
private def localWitnessWords : Array (Array ℕ) := #[
#[0xedc00be0ed4008503b300230ec40093403af002f300eb40088eac00a180ea40092403a7002ac0e9400ac6478048,0xcb8024e070b40737403c1002cefc00ac32e00cc603bd0025f00eec00410ee400a606820c1c2900cb802741caa068,0x1,0x1,0x1,0x1,0x170e06002,0x1,0x1,0x1,0x1,0x32db0a0e006,0x1b80b0986002,0x1,0x1,0x1],
#[0x6701c6002,0x1,0x1f0e06002,0x4d30018e06002,0x4e0d06002,0x5e0d06002,0x1,0x660a16002,0xcb6e0a0e006,0x5a90032c5a700260916006,0x1,0x66098e021e006,0x5ab00141706f011e006,0x5ad00260e06002,0x760e06002,0x1],
#[0x7867e0a16006,0x5b300090196c400b5af000b02838004,0x10c0916002,0x1,0x713001827110026021e006,0x1,0x13c0e06002,0x14c0c86002,0x560c86002,0x1,0x1,0x58304845b02228004,0x1,0x1,0x70b66c060e006,0x70b68c060e006],
#[0xbd002e0586002,0x1920264c021e006,0x6f0cc01d6002101d2001c0c53c02a800c,0x19c0e06002,0x1,0x1de002c1da002e0c0e006,0x1211ac0a0a006,0x1119c26f02828004,0x13181e6002c1e20011770282800c,0x1ea002e082a002,0x6636070b6cec1ab0107800c,0x7b800b6070cc0516006,0x1ac17051c3c760845260304fa00281851c01a801c,0xfe03060fe038181760050b1730022c49a00843f80704fe034043f80e149a00843f80f0317300c4506002117300c317300880340560c5d8018c5d80120ee02580cc960060c50200120ea07c149a00633f80633f80ccfe01413f80b98096038213f8002800c073460c5d803407072e1cde35cc008ec1cfa07823f8021e0fe025c1cd1c448470c7061ec0a83a0,0x1,0x1],
#[0x50a001e0986002,0x14305120021050e002302228004,0x14780084146800e0c1458003820a8004,0x52200360986002,0x70b67c050e006,0x52e002c52a0038f60149800781078004,0x144c011e002,0x14e800b045e80334080cc536002d02008502014298102016045e802110200a031020160240808813c06c0305d40380c10200206301c184e0185d40189817a00844080e14080a80466045e8021102008317500c4532002117500c3175006802407332dc1c1cb87332d63b040804fa0709c787170734711211c31c184059a8360,0x1,0x407b986002,0x4c4016081e002,0x407d986002,0x1,0x70b6cf60601ed078004,0x1,0x1],
#[0x407f986002,0x1,0x1,0x1,0x1,0x1,0x70b663d405007b22c680078087800c,0x2f400440e3014ac01c6006,0x1,0x1,0x70c12110206228004,0x1,0x1,0x602071bf0008fb00b1e002300878004,0x6020f1bf001e0f500b2200120251f0087800c,0x2c98002838c050e0cc1d80b00398004],
#[0x376800c40e3014b8330760845383149802a8014,0xde600210de2000c0c3778009820a8004,0xdf600160d837c800b37b800983b0207001d00bc05030170207002e0f0dea0020e60008,0x37e800c986002,0x780081c82400bec051b00478004,0x780083c82400bec052300478004,0xe06002a0ce0200001df60533e81401f48dfe00060ba0103002c01a801c,0x1,0x1,0x1,0x1,0x1,0x3c5002cf0c009c0a0e006,0xf2400860f1c003c0466006,0x15c08c6002,0x1],
#[0x1,0x3cf00210f3400bcc03cb00007b25170087800c,0x1,0x1,0xf5c00220c03d50018cc0f4c00843d1001f0032800c,0x3e1002183df00007db0f7400b3db001f00e0f6400001d7071e0001ee07801c,0xfac00860fa400ac3e7002cf940000dce0f8c0097071e0001f607801c,0xfdc00aa0fd400b0cc0fcc00843f100230fbc00860fb400b801a801c,0x1,0x1,0x3ff00150361c8802ccc8008d300c1240cb84903372a00b490009bfe03fd002dc9800055dcee044332480b4413d81cccb707072e1cccb73b0729e01c1878b1c8802ccc8030e1240c5c12404fe03fb0028632de13f90008e6044309104fa0709c78717073c1211c31c184085a82e0,0x107400b41b003373a0010dc1240383419002d05c00cd05400d0f6033a00b4b80cdcd80043b811900383413002d04400cd03c00483b812a00e0d03400b40b003373a00483704e0cce802d2e0337360028370760cce802d2e02a093804a80e061024008612a00870cc803373200b4a80634a80c18490306101c00861240c71240cdca802d240083a81e1108dcccb7171738811900c501400cd1900cd00c00b464008519004e604a80c5cb80334a80cdcc802d2a00852a010a1c1833600861c71cccb7147172e00844a80614a8020433600c5004008433600431c448470c70902a78640,0x1,0x1e361d2802df700cdf7004d874600b18c03318c032e1f500cdd0802df500500701cfe02480bf81c0c09202dcdcb83280cdcf802cca01361cc9202dcd8729e01e361d2802df700be1d1802c6300cd87d4028de07dc023063008472a81d080211cf802309202ca07d40210ca0231c3409202dcd8328083073440c9a8320,0x1,0x1f05fd00631810cc008c43100020111f00b8142f001429810b400080447402e050ac00a8042a402e050a40088047ec0360509c00d0a607f40020111b00b81425002a010a700b814230022011f900d81421003a0a206e05fd0088043280d8141f0032011d817f402a011c9e807ec02df900cd1f004b83280cd1d00b46c0333420022e1cca900b29c03333e004b8732480b7172a81c10d0803134200410cf803133e0030111f00c51f0090a202480c49200c0447403147401042a40312a4028e2a400c17ec0342981c530111b00c51b00410a700c4a700a18a7003027e4014321637ec02df90030d1f0050983280ccca00c347402d1b00503871c4c32a402ca700a147170432808c709039789c0],
#[0x1,0x1,0x1,0x43500007fe06002,0x1,0x1,0x1,0x1,0x1,0x10dc006c0e06002,0x10e4008c0e06002,0x43b000081e06002,0x1,0x1,0x1,0x10f4008c58110426828004],
#[0x10444c402310500436828004,0x70c1418110fc000436828004,0x441000083e06002,0x32808c5811042e828004,0x1431301110c00043e828004,0x1114006c0c0e002,0x447000081c0e002,0xca0231c110466828004,0x32808c5811124000466828004,0x453002c36114400b44f002f844d002d12c0090d86046507801c,0x19c36116400b34600cf8457002d1540050d86046d07801c,0x463002d18400cd845f0020c117400cd116c0001fc1a8014,0x1,0x1,0x1194007c0986002,0x119c008c090e002],
#[0x46b000a0f11a4007c088e006,0x411f986002,0x46d00008390e002,0x11bc00000ff81811f41e006,0x1,0x1,0x1,0x1,0x1,0x11d40000376c05011f111cc008c471001f008a800c,0x1d3802fb014f0d4042c638004,0x1d3802fb014b0d4043c638004,0x1,0x1d008c58110486828004,0x1,0x1],
#[0x1,0x47d00120d8658347b002bf011e4004d1dc00cd875200043447801c,0x12040048361960cd1802bf011fc00a3538d834a00044447801c,0x12140028360d2800125cd1800023bf0120c004d4045760d280070047801c,0x560d848f002d23400be122c00b489000436121c00046e07801c,0x499000003ac125c00047f495002d84930020c1244000204278014,0x1,0x1,0x1,0x1,0x4123c86002,0x49b000121c86002,0x412dc86002,0x1,0x1,0x1],
#[0x7c2319c046048cc28004,0x1,0x1,0x1,0x49d001e0c46002,0x1,0x1,0x1,0x1,0x1,0x49f000125c86002,0x1,0x1,0x460c86002,0x1,0x4a90023129c0010112940004b5506004444a3002312840004948a801c],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x4b100300c035200c0603520020302ac038d84af002cd480080700d38030180d380080c190e3612b400b34e00223802100e3612ac00b756002070084033b075a00b08401c361d5803403c03380c0603380203078d800200b338022380f0e361ff00b07c0081c0f0cec1d40b3c1c3601f00d09e078d87302dd0207073b032d70d874042380cb7361c7c048470c7090734412fa83a0,0x1,0x700c03c30180f048301c060718c070181c3048471501211c31c1501c06070307360cb72380f0cd87502cf0c1c0f0cec1d40b3c3360f0109e07360cb707073b032dcd872380cb7361c7c048470c70904e0d18131a8220,0x1,0x4bd000400c007c00c21812ec00e3612e400b4b7003401c0740c2181dc0e3612d400b4b300342381c1872c32d707e035600b7703361dc0100f00ce030180ce0080c1e36000802cce0088e03c38d87fc02c1f0020703c33b07502cf09c0d83480b409e078d87302dd0207073b032d9c0d813808408e032dcd871f01211c315c02418e0d18133a8320,0x1],
#[0x132400a00c007c0388604c70038d84c5002d30c00900701d0e2180d6038d84c1002d2fc00908e07360cb5c1f80d6802cd603360d600403c03380c0603380203078d800200b338022380f0e361ff00b07c0081c0f0cec1d40b3c018bd83480051e781e361cc0b74081c1cec0cb418bd81380051e380cb7361c7c1580475e008c65c02418e0d18135a82e0,0x1,0x1,0x4d1001420c007c01c0304cf001430c0741c0304cd001420c07061c3048476054132c008476200580c762006401500ce030180ce0080c1e36000802cce0088e03c38d87fc02c1f0020703c33b07502cf0066f60d2001499e078d87302dd0207073b032d066f604e001498e032dcd84607c0b0846580c65c02418e0d18137a8220,0x1,0x1,0x5c018001800420c03c0e0ec1d9800a08b01383b000600081ac070c12119c0541364008435e00580c35e0005d454070181c0c001802d87372381d9802d83c333c30703c33b03c01abd35c00b60d2001539e000600b61cdc1c1cec106af4d5002d81380054e38118335e00b618607c0b0846580c65c02418e0d18139a8220,0x1,0x1c06073b071d601cb1cac1c3048471501211c31605407430181d0203078d8743374288e06e0d800a00ccd202a01c1cec1cd072760d2032781da800155d85a8006af4dd0001531c1cec1cd070f604e0014f8e01c01abd36c00054f618607c0b0846580c64c0241960d1813ba81e0,0x2802cd20350373d80cb71ce01cb0cb72b8048470c709603c07430181d02030430360d8802d2100e82381ac0d800a00b34809401c1d83b02b402c6e001cdd83480056e781dc0d85a80b1380c401c1f83b01c2d81c7d81380054638070b6183618607c0b0846580c64c0241960d1813da8220,0x1783b04e7002d39400482ce01c3048441fd54138c008448c016031230005ec923007c00f0138400940060484001eb0c1df80015dd836200b48401e08e077e00b6002802cd202500701b80d83b02b402c6e001cfd834800576781230028361de802ddd802d00706079fb04df002d2300b604e001558e077200b76e00383618607c0b0846580c63c02419e0d1813fa81a0,0x1cb0cb727070c1211c54048470c70908143c04f100015d06048401a00c19c0d836200b484001d18e04ef00015dd84ed002d3ac00c401c06e0360ec0ad00b1b80074760d20089e04e900015dd877a00b77600c401c1b60ec070b60747604e001598e077200b76e00583618607c0b0846580c62c0241a60d18141a81a0,0x1,0x1,0x1,0x1],
#[0x1,0x1b00301dc0500301f0c607702408c05e08607703360d5802ddc0682381c1872c32db81f80d5802ddc0cd87702a00f01c060718c070181c3048471501211c31caa07360cb707073b032dcd872380cb7361c7c04844213313cc005c024134063450145a8220,0x1,0x5c00c03580100301b0e603580501301582180d603360d6802cd601208e07360cb6e07e035a00b35804c0d84f50002170f01c060718c070180d60231c11c541c10d60231caa07360cb707073b032dcd872380cb530360503407c15c011d780231821324134063450147a81e0,0x1,0x1,0x70181c8c1c30484718a016e018185b8048c16e018185b80c3003802116e0315000e00845b80c316e024054070181c6301c06070c1211c54048470c72a81d83613ec00b4f9002a01c1cec0cb4263d84f700015f8e01d02c504c0d8143a07c0b08464c031821924134038345014da81e0,0x1,0x70181c8c1c3048471ca01cb1cac1c3048471501211c31c1501c060718c070181c3048471504e0844300c143a0aa07361cdc1c1cec1cdd83619e08e01d033782003c0d8143a07c0b08464c031821b24134038345014fa81a0,0x1,0x7061cc6070c1211c728072c32dcae01211c31c2703c070181618c070181c304844301504e084140300c143d02a81cd832dc1c14c0ec070b6f83618e08e01d02c504c0d8142a07c0b08464c031821d241340783450151a8160,0x1,0x160c4e08471723070c1211ca2807061c3048473a1cb048470c70540701816c063005054006070c4e08442d954138210500c0305009b6a81cd8734b007063c0ec070cdb703600480288e01d03314130360500407c0b08464c031821f241340183450153a8220,0x1440313821050481723070c1211cb28070c1211c54048470c709c0f01c06042f9630050201812403138210500b6d504e084140300c14026faa0736070b63c01c18f03b01c2d8703619e08e04fd002de080130360500407c0b08464c0318221241340183450155a81e0,0x1,0x1d02c50098770610c6dc14023bccb71f80cb71c1211c31c2703c0701810c358c01402bb060143603138210500b7d504e084140300c140275aa06d836070b62c01c18f03b01c2d830361b608e01d02c504c0d8140d01f02c2119300c608b4904d033450169a81a0],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x580100c0570321809603361e2802c0680101c074121816361cc0b7412381cd836a00b57027e032dcd8703c04ff0028602580e361e1802c0580288e057030615c0cb0da802d5c0c7e036600b25800c8f60af00084e781e361cc0b74081c1cec0cb4325d8360084e380cb4323d85c80084df0704431f3172001712414084f450171a82a0,0x1,0x1,0x1c6738c057032c570122c073b071ac070c49402115c09501211c31c15015c0a181636163723815c0e0615c0cb15c00cdf5010002e17e057033570033bd82bc0021f9e07361cdc1c1cec10cdf78e000b8760d8021f8e0734333d85c80085df02c21183233172001752414085f450175a81e0,0x1,0x1b82c62067318096032c25804758072c72b070c1211c54048470c7054074036386050700310360df800337d414000b86381c186e0b1636c1f80de800337d40c000b8760af0008c6780dd803103616a00337cdc8002e11c1cec1cd0d6f60d8021b8e01c0337cdb8002e1d85c8008c5f02c211832531720017f2414086f450177a8220,0x14240001c6c38200b01e004837318096032c36600b25804738072c32dcae01211c31c2703c074188602580fc0d837e00b796000ce6381c18660b0e0802c07801301f80de802de4800339d82bc002339e07f03616a02c4e03900705e0ec070b60d7f60d8021d8e01c2d8339d85c8008cdf02c211832731720018124140877450179a8260,0x10e6dc2bc0023bccb72ce01c3048471501211c31c2580f01d04860438dd837e00b796000d26381180600780260b0e0802c07802e07e037a00b792000d2760af0008de7810e27616a02c4e031007060ddfb002200b5d800bff60d802218e01c2d833fd85c8008d5f02c21183293172001832414088745017ba81a0,0x484716c042cc03151f00210b300c4b30021104f03151d002113c0c53c0e0449c03151b001a0d3c030cb100b4f03c149c01208a049c0336146400b517002c351500241d8144c00b511002c379a0090b801600cde1802c05802c350f00341d81e7802cb300b0d43400080615c0c715c0f0de7802cb30070cb300681b809603336600b2580b0de6801406006800c1c01a00cde2802c0680341f80b100b4f02c349c0242e1d0cdcc0b742c350b000a00c1300c1d0a2e1f0cb100b4f01c34f0142e1d0cdcc0b74341d81cccb6c349c0140615c030715c0ccda802d5c0501c1c11c44847178115c0c525008457028c87332dc51c448470c7090e778ac0,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x52b00100c072181e98033614a400b7a6004070003801886038a00e36149c00b52500142380f40cd82d402cf40307e0523002ce2803360e2802403c074188603b038d87a200b38600508e07360cb4c1f8009802cec0cd83b0042781e361cc0b74081c1cec0cb43c1d836008f6380cb73610ef5f05210021065008c50321241408f7450185a8260,0x1,0x1,0x1c0c1d0b0c07261624c0741030720c07061c310f8445350002d1541c110f74c5330002271501d0486078d87302dd022381cd832dc7e032d0f57614c4000cce781e361cc0b74081c1cec0cb43cfd801200085e380cb43cdd852f0001997c183bd1065000cacc52d0008240b700085f450187a81e0,0x1,0x1,0x719cf301c6722c073b071ac070c7047150704440d314dc000d3454072181cd87372381cd87371f81cd3c0d826802409e07361cdc1c1cec10fc778e000b8f60d802478e0660dea801c361bc1f060efc419401c0c50323241408ff450189a81a0,0x1,0x1c673980ec0c63b011d601cb1cac0ec08c70471507043b0231c1501d010b61814f4000c07612b000fc753b0002e38e07361cdcc07e04a4003f1d4e4000b8f609a003cf9e0376000c07616a003f1cdc8002e31c1cec1cd108f60d802438e01c03f1cdb8002e3d86f07c183c11065008c503252414090f45018ba81a0],
#[0x541002d4fc00014f73980ec0c602600b3b011ce01cb0cb72b81c10ec08c709c0f01d062180ec01107612b00b02a000fce381cd832d110df812900b26801c0d826800f467811107616a02c4e003f31c1983b01c2d8427d8360091638070b61c0d86f07c183c31065008c503272414091745018da81e0,0x111a726800fb732dcb38070c7047150704445d3176003932580f01d048604459d84ac02c0a8004098e07360cb44557e04a402c9a01f03609a003db9e04453d85a80b13800fe47061107b002200b5d800c0760d802498e01c2d8f0361bc1f060f14419400c0c503292414092745018fa8160,0x1,0x5450000530c1d0fc0d81c043d64c361d0a12c07060ec08c70473a1cb1c10ec08c70540742e086026801157612b00cc0a8003ff8e07361cd11adf812900cc9a01303609a003d79e061157616a03313800ffc706983b01c33610a760d802598e01c3364c0d86181f060f1c4543002309e0032d24140967450193a81e0,0x448fdc0d80261ccb719c03b0231c11c541c10ec08c709c0f015c08602680115f612b00b02a00102e3811836070b611bdf812900b26805c0d826800f667818457d85a80b1380d401c1a60ec070b610b760d8025d8e01c2d9703618607c183c91065008c5032f2414096f450195a8160,0x54d0000ff1152c000eed3b004c3100803bb5c11c5b81104f0314f03044b40314b401044f0314f01a0d3c0f0cb100b4f01c14f03a08a04f01361cc0b7418deb800c1d8152400b4b4038d2d00a2e0e180337a200b38600e35470012076032d634f012e1cccb73786e03b03302600b3b038d2d002260ec0ccec0cc09802cec0107e02c402d3c0e34f028b874337302dd0e37ae00900c1f00c1d090b8660cb100b4f01c34f0142e1d0cdcc0b742207607332de34f0081871c7332dc1c1c11c5c10ec0c4ec0411c5c11cc87332dc51c5c10ec08c70912478a40,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1137cc4cc02110bd5788c1240c3063008449028728072c72b070c1211c54048470c7254074380c1240a20c07061c3133008444cb5400c8021131000f3cc02e0008c6a80dd8002d7d839a000f87372000b447073b07344c5d8396000896380e48003e1cdb8002d1d84bc001a37c1d821140f3cc38e00b0241640089745019ba8220],
#[0x3200844c4003ed513dc402e0008ed1211c728072c32dcae01211c31c2588f01d040c1c8301c185e0313300841c80133d5003200844c4003e7300b800239aa044e3d839a00b7b2000f9470660ec070b6132760e580022b8e039200b4bc003e5d84bc001a77c1d821140f44c38e003024164008af45019da81a0,0x5300c4cc02107200d01723049030c18c02112404b28070c12111405507b600845d80114cc5d800e249b823c055100303054f00120c01c80880618c0313300841c8013355003200844c4003d3300b800235aa044f9d839a00b7b2000f8c706138fb002200b5d800b5f60e58002298e039200b4bc003e3d84bc001a57c1d821140f4cc38e00b024164008a745019fa81e0,0x1c71ac0cc0d802dac0cdac022881c4484717046b0311137303600b6b02514a51405590000c10c00e8020c1240700c155c00504301ac020c39e00846b0316b01811ac0c4e780211ac0c5ac060304903044903118c0211240c5240c11ee803155500211ee802207a032dcdf0b803a00cd54c00b03a00cc0e800200c1700c1d010b87332dcdb0b874337302dd0107606b03303600b6b0336b004061f071ac0cc0d802dac0d01c1c11c4484717046b03139e00846b01321cccb714711211c31ac08914278640,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x580602e40120c0588c0b900c3159400842e400885007c030fc00f802867007c0c30b500841f0053954158c00847be000fbcc7be000cd65404c3b0050286b01c304844539541d20211f400fbcc7d00335aa02e402d81f02dc1c114d7b0561002c2300b60d802d38e055f002d57400b6156c009407c1d821140fbcc5033524164008f74501a9a81a0,0x1,0x1],
#[0x70c1211c5e23005030c57100210140a1ca01cf1c9c1c3048471501211c31c950130ec0140a1ac070c12111525507480847d003f131f400cdea815bc00b615b4000b57707073b04543d5ac00b615a4000a1e38159c000b4f3780b60da00207c1d821140fc4c5033724164009374501aba81e0,0x1,0x1d20211f401085458111f400d5d1119c271ca01cb1cdcae01211c31c2723c073b071ac070c121115a5507480847d0041731f400d46a81cd8737070760ec18545c2300cc0d87c2000ab63818535cde018d83680d07c1d821140fccc50339241640094f4501ada81a0,0x1,0x1c3048471588c0e88030c57f000863a200608e88008a2805b80c185b80c3003802116e00303a15f400158ec57b00211f18003f531f180033b95012c0ec0e200501ac070c1211160d507480847d003f531f400ceea815e400b615dc0014df5750003dd1c1b60ec18547d5cc00b600480024f8e0614df3780b60da02207c1d821140fd4c5033b241640093f4501afa8220,0x1c3048471723070c1211ca2803a600c183a600c3162c00843a6004c004162400159dc58700211f28003f931f280033f95016c0ec0e201501ac070c1211163d507480847d003f931f400cfea8113ef61614000f8f7c2007401c18565ec160c00b08c002d5d85810002518e01e014df37806360da02207c1d821140fdcc5033d24164009474501b1a81e0,0x1,0xe202d861836540d16d5d81855dc23000bcf05005b3b83600bcf73588e00501061cb1cdc7e058c140471c38723c07703b03880c406b01c31167c458f000477541d203047d0041131634000d36a80e202d86b0dae01c18303b06152708c02d83600b9e3818539cde02d83680f407c1d830450411309e0034d24164009674501bba82a0,0xe202d861836e40d1725d81855fc23000bdf05005c7b83600bdf7372380140b61cdc7e058c1404a8709c8f0116e7b0388015adac05e030b08461685507480847d0041531f400d3ea80e202d86b0dae01c18303b06152f08c02d83600ba6381853bcde02d83680e407c1d821141054c5034f241640096f4501bda8260,0x6150737800fb705010611765c36800fb77345d57605900261de305005cd51407051211c31c2723c045cbec0e20056f6b019e030b0846168d507480847d0041931f400d4ea80e202d86b0da601c18703b06153708c02d83600bae381853dcde02d836807407c1d821141064c50353241640097f4501bfa81e0,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1c06072305830446709c72806432c6432b06430c3d021190c540f40846430c64141ea01cb1cac1c3048471501211c311786a8165400059761fc0150f5930001631c1cec1cd176f60d8027f8e01e0150f591000163d8504c57c1d82114108cc5035b241409ff4501c3a81a0,0x1c060723070c1211c72801f033c1f032701f030c2d402107c0c540b500841f030c1f0141ea01cb1cac1c3048471501211c3117e6a81da8001036167400b59b0002871c1b83b009402d85ddd8360a238166400b597000287d8504c77c1d821141094c5035d24140a074501c5a8160,0x118aec5a500005f67318160c1119c271ca01cb1cd1876b8168c00845a10030c59f0002bf271de01cb1cac1c3048471501211c31183ea8135000bf761fc015172f4002e51c1783b069836177f60d802838e01e015172ec002e5d8504c97c1d82114109cc5035f24140a0f4501c7a81a0,0x1,0x1,0x740c0181d0500c1f0d8743374342381c1872c7370707061c6c1cdcd871de01cb1cac1c3048471501211c3118b6a801080026fd87f0054fceb80026d1c19e0ec1a60d85e1d83600a5e38078054fcea80026dd8504d17c1d8211410bcc5036524140a5f4501d3a81a0,0x1,0x1d0e0181d0100c1b0d8743374242381cd87370707261c2c1cdcd871de01cb1cac1c31c11c541c11f80c618bea801080028fd87f00551ceb80028d1c19e0ec1a60d85e3d83600a66380780551cea80028dd8504d37c1d83043b20010bcc5036724140a674501d5a8160,0x1],
#[0x42000bdf61fc015772f4002f3dd048605c361d0cdd019edf8078055dcbb000bcf70611a0dc502f5dcdc7e07371c70e1c778072c72b070c7046e0540b0c118300c618c6a8135000c1f61fc0154f2f4002ed1c19e0ec1a60d85e5d83600a6e380780553cbb000bb76141355f0760c11410ccc5036924140a6f4501d7a82a0,0x135000b3f61fc0157f2f4002f7dd048604c361d0b0d6e4001a1df8078055fcbb000bdf4699b8504dfdcdc7e06c35b700142a1c271de01cb1cac1980c2c211b60540b08461c0318633aa04d400309d87f00555cbd000bbc706783b069836179f60d8029d8e01e015572ec002efd8504d77c16d400843b20010d4c5036b24140a774501d9a8260,0x1,0x16ec00017c307410304c3e1d0a11c046ad31d8211410f546ab1140d651211c041c7048470c71ea01cb1582b06980c2c211b60540b08461c0318635aa04d4002fbd87f00557cbd000b7c706783b06983617a760d8029f8e01e0155f2ec002dfd8504d97c1d8211410dcc5036d24140a7f4501dba81e0,0x1862b0c1d01aec305c1000627d87406b7d6fc00188d1c046bb8850373448473a11adf5bd000623a8709c7780460b1960ac1a6030b0846d81502c2118700c618dea80108002b3d87f00559ceb8002b11c19e0ec1a60d85ebd83600a86380780559cea8002b1d8504db7c1d8211410e4c5036f24140a874501dda8160,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x5c7001902c5c5002d70c00028f7318160c1118cb7171ca0190cb07c0b6432b80f40846430c643099010778072c32dcae01211c31c2727811aff61fc0b36015847046bdec0782d4183760d802ab8e01e0b50561d8504e17c1d8211410fcc5037524140aaf4501e5a81e0,0x5cf00211734000fb546e71172c0008ed106e3d7240001cf32dc5cb28070c12111b7d507b600845d80116cc5d800e3c9c778072c32dcae01211c31c246d39e05d8013ff61fc0b360159c7061affb002200b5d800bf760d802af8e01e0b50567d8504e37c1d821141104c5037724140abf4501e7a81e0,0x1,0x1,0x5d70000730c1d060181d0a030700c07061c8c1c1870c1211c54048470c71ea01cb0cb4f02b8175400845d30030c5d1000d00978278186d3d87f02cd805711c186c1ec0782d4186f60d802bd8e01e0b50571d8504eb7c1d82114111cc5037d24140af74501efa8120,0x17840008ef61f9802df8800357df780180607de001bfc304dc004edd85df002d7740015cdf81f6802df5800357ced8010611c15c5db00023bccb581c0ed801060ed8007016c1f3802d370015cf61f4801901de01cb0cb46ffae05d90021137001124c4dc0037f27d20028278186d5d87f02cd805731c186c3ec1f3802d3700b60d802bf8e01e0b50573d8504ed7c1d821141124c5037f24140aff4501f1a82e0,0x1,0x5ed00290361f9802df8800421dfc80180607f2001c1c300460013bf617ac00b5e90005757e07da00b7d60010873ba001c2ee179c000fb732d60703ba004983ba001c24b07ea00b0460015d761fb802501de01cb0cb4707ae05e500044b10118003813178c0011249fb800a09e061b5f61fc0b36015d47061b17b07ea00b04600b60d802c18e01e0b50575d8504ef7c1d83043b2001124c5038124140b074501f3a82a0,0x1,0x5f90000a30c1d01c77617dc00017d930d874284b011c74c5f5002117cc00014d471b117c4000dcd1211ce84717917bc0007051211c31c7a8072c7378ae02c2118c0c658098e09e061b6761fc0ccd805771c186c7ec078335061dd83600b0e380783350577d8504f17c1d821141134c5038324140b0f4501f5a8220,0x5fd0000770c1d01caf60782d418af472db83600b377302dd0211c0472b885fb00007144844729c8502cdccb72a1c271de01182c1c2d8c2b80b084630319602638278186dbd87f02cd8057b1c186c9ec0782d4188760d802c58e01e0b5057bd8504f37c1d82114113cc5038524140b174501f7a8220,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x180c00137f6015802c1480059bdff80073b760601002d7fc000bdf05a001cd6e0048002f7dcc0b7407397e004e00b04a00166f05a00418473d71fe8004dfccb473b7602dc002f7ccb71c70e1cb78070c704472f541fd8030439801184c39800e548e6006df9e0398014076015802c148005951c141b7fb03be00b3980b60d803038e004e00b04a0016576141405f0760c1141184c5039524140c0f4501fda8360,0x3980141f6015802c1480059ddff8007477603be00b39800b3f05a001d06e0d802cfdcc0b7407457e004e00b04a00167705a001d1ee14141f32d1d1dd8140b3f32dca8709cb7806c0c2c2118733541fd80210e60046530e600397239801b86780e600503d805600b05200165c70506e1ec0ef802ce602d83600c1638013802c12800597d8505037c1d821141194c5039724140c174501ffa8320,0x1,0x1580c60f002118340095060b0021182400880c60700012d2605001881e0008,0x1,0x104ae6186c0084619002e8617002d85400382a184c0089844003c081e0008,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1c658fb00ea0108ea02f501c671ac070c4940210c82540ea02111d5cc61f00059f1500c828607361cdc8e03a80cd8494033494011f80ea0333a801d2f60f08005399e07360c83332047e073474bd80a4005398e04749dea80046dd861d001301f000100210270030309e021009005e008c0d18803bfa8160,0xf0800541ccb7172ca002408c320c105404541c1088231c2703c01502860220183618bc00b62d000208e0460d862b002d8a4009f8189c00b625000755d83c20014fe7815836188c00b0030027e0621002c1880074fd80a40053b8e01c2d874fd84e40053b7c000400c1027008c27800f2490590053bd18803c9a8120,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x28808c5811c51e2d3063f00059b118f4000bcd28801e24463b0002f35c6709c72802880cb0a2018ac0a2010c28806042880c540a200779118e4001694c2880900280719c6b01c31c11c541c111ddcc066001696a81cd8736e07e0637000757d8d40011c7618cc0010463813401d5f378011c760da004117c141d2c4631002309e0340902fc00e0d18803fba82a0,0x19c023178041c80481713047a31194400166d19c007a11001c00166d70471ca006700cf06700627019c010c19c03601193c008815019c00795119340016b4c64b0009000a01c671ac070c6e010720220541d80414077930198005adaa043036192400b304007737e0647000479d914001d5f6190c00104e381904001d5f378011e760da004137c141d344005002309e0340902fc00e0d18803fda8260,0x65b0000dd31964007804657002101320b8130655001e01194c0084051f04400700055d5c6709cb28070c320c10c8115070470c709cff01c671ac04e0307202e0107202a054050b80414077f30198005a9aa05e0d830403e0cc100e81f81be0d8775d80a4005a18e04d00759cde00473d836801055f05074f10270011bcc2780280902fc00e0d1880403a8260],
#[0x1,0x65d000053dc1832063c320207047d13141d84400500043d51f3c427801085320c10c8080411f354620108570470c700a01c65606b0050380c1c80b8041c80a8150142e010501e0cc0660016bea818e0d830402e0cc100a81f81ae0d8781d80a4005a78e04d0075dcde0047bd836801075f05075b10270011d4c27804240bf00cd188041ba81e0,0x1,0x1,0x1,0x1,0x1,0x1,0x2408c320c10540c45402130704220c4881047147e1d99400015f32dc5cb2806630023198400c1197c00454190c10a2023190c26408b780090230c830415011507042208c709c9e05b03601d802c1c8027e006e00b06a001ea760290016de380782d41ea761390016ddf0507631027008c278011fc9059005b7d188047fa82a0,0x1,0x1,0x66f0000570c0540a1808832602404a607060c828c11fc4c66d000541119ac00098509007ef119a4000985320c105401fb5306670002615c1088231cba80090230c830415011507042208c7091827818f03601d802c1c8027e006e00b06a001ec760290016f6380782d41ec761390016f5f0507671027008c2780120c9059005bdd1880483a81e0,0x1,0x61f8f61a0400b67f000791cc8080976067d002d9ec001e474809b800900058dccb48077e0679002d9dc0015777060c80803719d4000bdf673002cc8081c1c1848015c19c4000bdf32dcd872de01c30c83043204541c11c31b0261827818b03601d802c1c8027e006e00b06a001ed76029001706380782d41ecf61390016edf05076910270060c278012149059005bbd1880485a8360,0x61f9761a3c00b68d0000ddd206dd81a2c00b6890007a7c880819b800900059dda1c00b220205df81a1400b6830007a7d2066e1fe80059dccb707070104813c82dc0055fccb7361cb7802208c4e01000c00081504e0101880231bc098609e061c0d807600b07200c7e006e00b06a001edf602900170e380782d41edf613900170df05076b1027008c2780122c9059005bfd1880487a8320,0x1],
#[0x1,0x540a302208c704701401502860220c9809012981c18320a3070602408c320c105404541c108823120740a80030,0x4c3b00500c0803c00900501c8601a402d8220e300d00288e00502d878cf180081c13004002c00a3a170ce202d86207c0780010,0x1183b005031814021ae181c9802d86910004bddcdc760220cc6900cc69004b8220cc8833220cc88041d81cc140cc1404b87373737030703072e1cdcc140cc1404b8737372ce0088231c11c5581300503041a40311a40104050310502860500c08140882280140b61cdcdc760220631a40331a400898220cc8833220cc88041f816305033050081871c7373707070c704220c488104717047321cd30c140a14717042208c70920d785c0,0x709c522b6181a9c0003d76054022af6a50004bdc540476022022af6a30004bdc882702e01e8021030903309033090041d8122af6a10004bdd9c0b81c80840cc833320ccc81b01b8050840dcdcdcb873737172ca002408c320dc011a7c00c40454044c1dc011a7400c404883300469b003101719c272281cd81502f0369900290315011d80882f03697002903220c98090330307a00a40c240cc240507e06f036950029037060c83301c1c80a40cc833320a07070c488911a4c00e404240ec010c100e404c83041501f032050a40dcdfc051b9017042208c70921ff8540,0x178192e0388604b80a83605400c0c05c00cc05c001407602200c0c05400cc05400040b80903309017030130033013002101d810c0d2e0334b80040b8320ccc817030110033011001d01b81cd5c0d2e0334b80540b8736f034b80cd2e02d02a601c10240c4240410c831320c10540c4540a11071704220c48810471719c27171d81cdcdcb8150331503315033150286e0220cc8833220cc883260240e30903309033090330901206e07373737060c83870c833320ccc833320900c1c11c57010240c4240410c831320c10540c4540d0b873737370471704220c488104717373737148b34ec0,0x6c008c019002863c60018080740050050007400a39808838607a0070c06c00083381e2c1c8070c0640050ae0670101e8023072022620840780010,0x70c0270023007c009c011adc0074040bc0021302e40270046b5001d0102d001f0046b3001d01025001810f880313e20050a9801f0270046b1001d0102b001f0046af001d01023001810f780313de004c0441ab40074040f801810f580313d600410f380313ce0010e03e007040cc00c40cc00d0a9806700400d001d01029001f0043c6007404084006043da00c4f680130110388074041406043d200c4f4801043ca00c4f28004181407020310031031001607606ab002c03c00c833e200d82e002c00c833de00b3da0070c0bc00381b81aa400c833d600b3d20070c0b400d09809018c24070c0ac00b0290033027000606e014320cf3802cf2801c30250034060c81870c81c3023002c08400cc07c0008030630046740560409031090104320c4c830415031150042e170c0f802c140ccb9005011c5c108831220411c5cdcc7c0b7148fb4ec0,0x1,0x1,0x1,0x1,0x1,0x1b0c00540db0400471afc00846bd00231aec00c26b900270207801c,0x6cb0000098c1b24008c6c700211b1400047d82800c,0x1],
#[0x1,0x1,0xfa80160d803b002c0e400be00dc00b03500010f71b3400002ce0f980012381e0008,0xfa800e0d803b002c0e400be00dc00b035000a0d83e60004b607801c,0x1,0x1,0x1,0x1,0x17a020301c0606d10020c17a02d832dcff01b3c00b4c8083812820c1906018132013602b00b4a0be07c0b64336190200e000f400b5e808380e20c1601817a01360682ce2f832dcd84919df00248021023802302280013d25e808f049172600860084082008c07e0004f4d003d002d7a02d8388307344913a8220,0x1,0x700c070181c318072304847028124f6306d700231b5400846d30005ebaa05884088c701a00cb70381c0c1c0607360cb73e0cb736124b77c0092008408e008c08a00071c9c3c124a4980218021020802301f800151340cb7361c0c1f0d18915a8160,0x1,0x1,0x32dcde3ec06d9002c2680139c0723044632dc5255754004300210104008c03f0001ef209a0050038032dc0e03883070181cd81a0b38be0cb7361252f7c00c402102f008c0b4001ef270f049472601ac0210c5008c30c001e534025802d7e03360e820c18e0d18917a81a0,0x1,0x1c8c1211c0a038830496b186e900231b9c00846e50005f5141c2605884088c701a00cb5f00381b8c008306e1001500181cd81a0b38be0cb736125777c00c402102f008c0b4001ed25f8060f06252c981b7c00846dd00231b6c00056cd009600b5f80e360e820c1960d18919a8120],
#[0x1be4008c6f7001197a03097a010281c8c1c8c1211cf41c6c162102231c06805e80dc0dbd400d400e07700306f3000d001817e008d87435e80be1cd18361895fdf01bc400846ef00230fa8001cd25f808f062534981bb400846eb00230f98001cd3402580335f804d83a0c0c1960d1891ba8120,0x1,0x70f00211c340007057098111c2c00070510f035f80440ccb7171f40709002dc1c0025fd7070500211c0c008c7010001f920450019000e00cb703816c00c1bfc004801817e0343618c0b3a0dc0f86fd002c11400cd86fb000937df003100840bc02302d0007e497e030f0625449806b00843140230c30007a4d009600b5f80cd83a0c0c1a60d1891da81e0,0x1,0x1,0x1,0x49990301c84000844181c8c1c8c1211ce501d60230f408464302819026463071f00231c74008471b0001ddaa031c0211982319023d4072304847028126463004700230fc80210fb8001ddaa05884088c498fe50024802102380230228005df270f0498b26071900211c5c008c715000167340cb7361c0c12617450923a8220,0x1,0x700c073181c8c1211ce500cb008c324021128322812809a31872700231c940084723000637aa04ec02101d008c4a023d40723048470281268e3009e008c3fa00843f60018dea81621022312687940092008408e008c08a0017dc9c3c12674980218021020802301f800265340cb560d876808306261f450925a81e0,0x1,0x4c8080c073181c8c121126d794073700231cd4001965932009b12733000659ca004b0023012400844c8062a81cc4008472f0023132008f501c8c1211c0a049b18c02780230fe80210fd800659aa05884088c49afe501cb4008472b00231ca4000a0c932023c126b4980218021020802301f800283340ff800e0cff800a0d863803062627450927a81e0,0x1,0x1,0x1,0x74100231cfc008473d0000435e38c073b00231ce4008409a004e501c8c1118cb7149c3d50010c0084041002300fc00186c8268028ef01c8c1211c0a049bf8c102802310180211008006b1aa05884088c49bde5003100840bc02302d00186c9c3c126e49806b00843140230c3000aacd01c2d860d86380306262f450929a8220,0x1],
#[0x1,0x1d440001ae3004700230fc80210fb80037357006077009cd8c1d3c008c74d00211d2c001ad50a01c0c1c1872304845e0141d240026ec981d1c008474500231d0c000af7d4072304847028127363040a008c4060084402001ad6a8162102231272f9400c402102f008c0b40060d27c0f0626ec9806b00843140230c3000af4d00a600b0a200f0d86380306263745092ba82a0,0x1,0x72c32dc0e070307061c8c1cd832dcf832dcd873bc070c1211c0a049dd8c02780060330fc80210fb8002a1aa01211c3127679400c402102f00c302d00183c9bc0f0626f4981d5c0084755000300c75300027134070b6f0d86380306263f45093ba8120,0x1,0x1,0x1d74008475b00005f5c27fc404d00005f4427ff75900006bccb7172f4032dc7162102231c273bc072304847028127d63009e008c3fa00843f6001a86a8048211f08c627779400c402102f008c0b40062526f03c189bf2601ac0210c5008c30c002b934070b6f0d86380306264745093da81e0,0x1,0x4d0000430c1c0c12834c1ac002cd302231c4c1cd832d281fe1d8c00b761000901c6c0e1d7c001a47bc0088c7046c028189f78c1028023101801811008006b3aa0120c11f08c6277f9400c403040bc02302d00184c9bc0f0627049806b00c10c5008c30c002c734070b6f0d86380306264f45093fa8160,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x723044632dc5c5638c076700231d94004604f002cab00c4ab00b94075808c3d01187c0b6431640a15d5002f802102e802302d8006e92084013bc0723044632dc5285754050402113f008c4f4006e923c0a13df0105802110480231038006e9270f04a112600b200840ae008c0aa001af4d00a600b0a20018360a6020c1426e7450947a82e0,0x1,0x1,0x77f00211df40001cd70a2511dec0001cd1211c42807790020c1320306012c008c0490021132030504c80287c981ddc008477500231dcc001bf7d40723044632dc5288754050402113f008c4f4006fd24a1fdf01dc4008476f00231db4001b048ff8023c18a132600b200840ae008c0aa001b04d076b002dda400b60a6020c1426ef450949a81a0,0x1,0x1b200c0e20c128dcc78900007730223128d4b0787002de14000dcf4a33b8783000043c682ce0a31d8781000043ccb71c70e1cef002231c632dc5289f54050403044fc02313d001bcc86e00a21df010580304412008c40e001bcc9ac0f0628549802c8018102b802302a8006cb34029802c28803c360a6020c14270f450955a8220,0x1910030388304a4531e44008478f0000a35c290c478d0000a344844a43e878b00006b67360e20c128fe45095b562102231583d403e08c2c0a067346058a29d5014100844fc02313d001bdc86e00a23df0105802110480231038006f726b03c18a172600b200840ae008c0aa001b34d00a600cc28803c360a6020c142717450957a8220,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1e640080c07970020607950020c1e4c0090c00550020600530020c014400a18143008301b4020606380244c9818a0211860231820012f02a0068,0x7a50020301e8c008181e840083079f002d879d002de6c0081c005f00206005d0020c016c00b6016400b0570020e00c60083033c02d833402d47008701c402d851402c30802f80d402c6f00b60330004bc07800d0,0x72002030006e00206001a800830019800b60062002c05e0038c05a00280300056002060014800830013800b6004a002c0460038c042002806000f80083000e800b60036002c0320038c02e00280c002a002d8009800b008800e3007800a36001a002c0160038c0120028b8003800e3002800b001800a01c00008008181ffc008307fd002d87fb002dfe400e37f700280607f50020c1fcc00b61fc400b7ef0038dfb400a0307eb002d87e9002df9c00e37e50028d87e3002df8400e37df0028b87dd0038df6c00b7d900280e07d70020c1f5400b61f4c00b7d10038df3c00a0307cd002d87cb002df2400e37c70028d87c5002df0c00e37c10028b87bf0038def400b7bb00281c1ee400b61edc00b7b50038decc00a361ec400b7af0038deb400a2e1eac00e37a9002de9c00a3e1e40b21038d5828b838e3520b5428d878d30b28214715884088c709291f8cc0,0x10820301098020606480c0604220040300ee020604430181bc0406070180d08181c4c162102317104711211c05000960020600ce00c0c10a802d852402d083342020180f0c0c0092002d8023800b42600cd09801030022800b60086002d920336480cd8020800b01f800cc07a0012e108803301d800b42200100e07030065002d8063002cee0333b8040c018400b609202d10cd10cd841e00b41a00ccd3004b86f03334402dbc0a07048b60cb73736032802c320336d012e0d0cd440b3413e130b28cd212e1cccb7361634c2ca3146215884088c709293f86c0,0x1,0x1,0x1bc080c03420604a678c00a20023009e0021009a0005db050015400818014c006030051000886050c0180c06d0081818e0091526062808461808c608004c40a80010,0x1bc080c03420604a698c00a6000985230017c00818017400e03005b002d8059002c15c00a03803180380c0cf00b60cd00b51c021c07100b614500b0c20070f80d402c6f00b60330004c40780090,0x1bc080c03420607230723048471700c002b8008181960301800aa001018190c0600dc0206064313031c02119831758041190c4f408464280500ee020604430181bc0406070180d08181c4c162102317104711211c0a07030065002d8063002cee0333b8040c018400b609202d10cd10cd841e00b41a00ccd3004b86f03334402dbc0a07048b60cb73736032802c320336d012e0d0cd440b3413e130b28cd212e1cccb7361634c2ca260514a815884088c70929af83c0,0x1],
#[0x4420301cc6072304844a8905000ba001886002d800b600b20029600e200b6037803886052c00915b0368021035802303480013b02a0078,0x1c03011080c073181c8c1211c5c03012832180d40c0c0d4048604a0c0c128321812830c4ec02101d00c4cb0041128313240211281401407018110c0604410181c06070181c4c162102317104711211c0a04a08307360cb7370304433607300b3503335013609202d10cd10cb844332480b440407073602b00b4a0cd281360cb7372e1cccb73e0cb734302e1da03a0c2b00b4a0f8361ba0ccb77014531015884088c7092a3783c0,0x738c072304844abbc5000c6002d8030800b02f800e2fc00fa00b0f6002465c0f200840ee008c0ea00050483980091901e0068,0x738c0723048471730c006d002d87780c67780cbb01de03181b400c300ee002100ea0031039800411de031038800219de01827780500500d08181c06070181c0603420607130588408c5c411c448453002800de000d00300c80b60d04c0c0da000d0306700103028b614c0c0d6000d0377802c0d810200cc3f800d03283c0b835400d0373530070034800b600ce00130303280029df77802c0d853403306b0011030c804c0b80690011033438c19c000c0f80a0cc3900440ca1302e0a60110378dde00abfd8629df58ca0abf514296d5884088c7092aff82c0,0x162102317104711211c5cdd80079002c1dc00cc428030c075002101cc00c41c4004100203106f0028c0203310600b0080610080a01403b80818110c0606f010181c0603420607130588408c5c411c44844ae50a00498006400c0122002d8047800b046800d40d0c80370030045800b60112002c10e00350342e00dc0d8042800b041800f40cd300fc0b8040800f40cd100b6f03f007003f800b600fa002c0f60035030080dc0d803c800b06b003d036d03f02e01a400f40d440b343f03e07500b0e403d0348fc0b82980f40ccb4ae3d8629e74c2ca0adf51429755884088c7092b7f83c0,0x1,0x10e00818076027003007d002d807b002cd5009400e069c00c1e602d87880b01808705a0b6070b62a27e0136002c1320005db7012e0009853804a800176c0780030,0x18500180ee0206044303034c02d834402dbc0cdbc020181c0c1b40b61440b343334103048b60cb7358d84c2ca33482061c71cccb701c03b80818110c0606f010181c06034206071301211c5c11c44845e00a0698030085002d8083002c438019033b806c00c020400b601fc00b1d80640d102bef6040802c3f800aa9cd3002be6e0d5002aa734402dbc05c01c1682d81c2d99034afbd853402d4f002aa76d00af9b801802aa75102cd02be7e0282c180aa9d20af9b862aa732d2be7618a7dd30b282bcd450a61448470c7092bcf85c0,0x438027021801f400b601ec00b354028e07980b61e202c0600b01f80282c1811c120847c231b098a6701e0068,0x10200b0fe002ae7482cd6e0d5002ae732dcd62ec04c2ca334820c588408e172811e1108dcccb717014034206070181c06070180d08181d8130120847c2a05cb8046a811211bc00a0658030085002d8083002c43800ad7cd02c7c30081002d807f002c7600ad7d2c7f6040802c3f800ab1d20b1db835400ab1ccb4b1d1c1682d81c2d8ad3d2c6f614d00b53c00aafdb402c66e00600aafd440b340b19f80a0b0602abf482c66e18aafccb4b19d862a074c2ca0b1551429955884088c7092c5783c0,0x2033079002c1dc00cc42803040080c41d400840730031071001040080c41bc0010c0203310600b0080e10080c4020240181c0603b80818110c0606f010181c060342060711071588408c5c411c448471580c042802d810600b0080e3008010d8057800b0568006305580022e0ee018c152002d0c801c343200d0d8053800b0528006305180022e11063050800b42e0070d0b80242e1bc0cd07802d06803334c012e1bc0ccd100b6f01c304f8000836130b286310a0022e16310600b008070c020242e0d0cc32802c320336d012e0d0cd440b341c304e800d0b8734c2ca33484b87332d70c020042e1e34c2ca3348a0471588408e172811e1108dcccb714b374f40,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1cd832dc7e032dc7162102231c2703c0701812dae3005c8008c05b8008405a80017a428016600130030058800e01802340024f498022c00840890023021c0005a4a81c530162102231c541cd832dcf832dcd8707032dcd870304b59d1880a67a8120,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x122d832dd81f81940b2a80a81c1211c319808081a00f01c0604b858c0448009914600638006c00c018a002d8061800b060800301c025400b6017e002c17a0001dbf8093002c24400b6023c0005ac781c530048470c715048b60cb73e130b28b61c1c130b28b610c00c0176000b59d1880a69a81a0,0x1,0x69800080c0c00688008180f600b598c019e0023019a002101960001c30500f2020601602d66300648008c0990021025c00070c2814300dc00c06d0081818e0092326062808461808c6080050c0a80050,0x1,0x1c0300f0cc6043a008c43600843c101407318153008c54402112e3e28038802d80de0025be1814b00248ec0da00840d6008c0d200070c0a80010,0x700c0700c03c33180d7008c3a80843c313c080301cc6072304847172181c0c1c86070c588408c5c411c44847014070181c8c1c8c1211c5c0603c30180f0c0603c313043e008411600c4d700410f0c4ea0210f0100a070181c0607130588408c5c411c448470507360cb737360cb7372e1cccb73e0cb7372e1cccb4b9bd81120029f732d2e65462029cd5884088c7092e578340,0x4bd7e3010e802310d802115500b94054c023151008411a002e4ef400fa00b0f6002575c0f200840ee008c0ea00080c83980095d01e0068,0x54c023151008471738c035c0230ea0210f0c4f04e301c8c1211c5cbb01618a10c5884086170811611119c270140342060723054c02315100847170180f0c06009f0020603c2701304460084442008404d7008c01155008404ea0210f020281c06034206067013009d0021026c008405c8c010468021011211c140a2d858dcdbc0d853403353c02d030c80bc0b80180b40cd0ccd09c0f80a0cc182d0328bc0b86b40dcd2f876044800a85d63282f6d462029dd5884088c7092f6f8340,0x4bd9c6043a008c43600845540262807980b61e202c0603301f81940b2a809c06c8008406b8008c06a80088080b5901e0068,0x1118021110800bd55c30ac455400bd544847158dd804c2ca334820c588408e172811e1108dcccb717014034206053023054c023151008411a003405c06070180d081813065304460084442002f0570c171155002f051211c0a070180d08181304d3009d0021026c002efd70c111046800bbf44844300505a0b6070b6e834c0fd853402d4f002ee76d00c0db801802ee75102cd03037e0282c180bb9d20c0db862ee732d30376044800a87d30b28302546202a055884088c70930278240,0x738002d5f4c2ca330a3000c49101ca000b574488021047803171042b80c444dcc28400b2b8097170181c0600718008180ae0184c048802104780310a7001042b80c429400842b80c4ae0040180f0c06009f0020603c0c11012600c41c2002101be003106e80041049803106d8008412600c4498002006070180d0818130440ae031122008411e00c429c00410ae0310a500210ae0312b8090d84c2ca33484b87332dcdcb834330ca00b0c80cdb404b834335102cd0ccd0a2e1cd30b28cd212e1cccb7372e0ae0334c2ca330a3000811c4488021047803171042b80c444dcc28400b2b8094c2d4ac0,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1c0c0a2d873707028b61cd3197e15b00cd59001795c364009933855c005e50f01cc60088c7044c5f8a00b3002d80b10037021802bc0024fec0ad003040ab002302a400075ca81c5301c102231c540a2d87373e1cca2d870707328b6131343050b8fd1880a89a8160,0x28b61cd3207e02ec00cc2e400881c0b7002102d4008c1e8098087a00b750f01d83180f8230b0846318e2802cc00b602c400bc08600af000945b02b400840ab002302a4000784a81c530162102231c540a2d87373e1cca2d870707328b6131bc3050b91d1880a8ba80e0,0x1,0x1,0x132140c057401886036c00b5b1807f8008c07e8008407d80017841403c8060180580b5b8c04a802311380211128005e10a007c8008301b400c01818e0092526062808461808c608005340a80050,0x1321c0c0574032180db002de46020200098f2300f2030180580b798c04b80098f4600c30020c0cf0030d833402d470060701c4001c5d80c1002c2fc00be03500b1bc03360330005340780050],
#[0x1,0x1b800c036c007031802220023021e00210db00313414008680060180dd002d76300858008c08480084083800178c28020a002303b0081800300600cb0009276c032400840c70023031400053c0a80030,0x6e003011580070318023600230232002111580050014037c00703180334008c08b8008437c00c4ffa008a800b08980025c6b802f802102e802302d8001c524520024940780010,0x700c0700c038403318024e0023024a00210e100c4e100200c0290331804e802304d80210a40c4a40cf601dc031877006298024600210242003108f8004107700c423a000861dc01821dc034014073181c8c1211c5c8605e0c0c178321817830c45e008413200c56100411783157c021178040281c06070181c4c162102317104711211c1407700b617833384033384008d8732903329012e1cdcdcf84c93d16800ba1c77003246e1ea00ba1d7818ce10032376142e8758ca40323546202a555884088c709323782c0,0x1,0x1fc0c3015d001c01809d8008c09c80084574005021403c801c08c026e0023026a00210f200c514500266000971d809880083009780024bec096800840958008c09480007240a80010,0x1c8c1211c5cc3016500c180aa8008c0a98008459403159400883003700c8c02a20023029e002103700c43700c43016300c0c029a0020c16300c302960021029200310a38004116300c428a002116300900501cc6072304847172181783030594028605e0c3117802104c803158401045e0c55f00845e0a0281c0600dc020607130588408c5c411c44847050470360286002d5d00040d65000c0d80a0800b3c80040c370032e6e027e000ba5c27a002d6300f83e070b6040d32e6e1ea00ba5c7900b5e032df6142e9732d32dd46202a655884088c70932cf83c0,0x738c072304844ccf850118800702300b28008c0b18008446200314df400b0800b0af800257d700ae800840ad8008c0ac800074482ae00092d01e0078,0x723048471738c0723048471720c01f80c8c0344008c0cf002107e0311f80c7b007e03187e0184c02d6002102d200310d1001041f80c433c002187e01821f80d00501cc6072304847172181c0c1c86070c588408c5c411c448470281c0601f808181c4c162102317104711211c1407e02d84ce1d2fa74cdfd846200326f0b38002eb71f80336ee07a00c99c7e018c7e03f03e070ccdc032674cddb87a802eb7734cd9d850ba9d631f80334d46202a755884088c709334f8340,0x1c8c1211c5ce30161008c57c021178315e04e301c8c1211c5cd30162102385ca047844237332dc5c0501cc60723048471721817830305e0c8605e0c3117802104c803158401045e0c55f00845e0100a070181c0607130588408c5c411c44844d0f1402e2000bebd80b7800b0b6800640d781b03605202d9a019034d0db8632ef32d342fe034c00b38c00c9bd3426e1ea00bafc7900b5e0341f6142ebf32d341d46202a7d5884088c709340f82c0,0x1,0x72181c18088c4d2f49800280333c307c80cd87b80b1e80c1c03b00cd83e80b0203137e15b00b564005e370d900263ce1570017840780010,0x703072181c187061c418070307360cb7370307360cb737360cb737061c71cccb701c073181c304847172181c0c1c86070c1211c5c11c448470281c06070181c4c048471704711211bc01418b0360e500b028033b74d45d81c2d8ce5d350ee18cbfccb4d41f81c2d8c9fd34fee1ea00bc5ccb4d3dd850bb3ccb4d3b51880aa9448470c70934d782c0,0x7218136346035c008c0d5002100a00d3162807c80cd87b80b1e8031cdf81940b2a80c81c2b02119c08c020f808080b5b01e0078,0x280363c6035c008c0d5002100a00d33a2800ec03360fa02c080c6ff80bb002c2e400a81c0b7002102d4008c1e80d8087a00b5f01e0068,0x1ec03050802104f8035017370040280d40448471737600cb7370c588408e172811e1108dcccb717014073181c8c1211c5c86070307218136acc142008413e00358570da9100a00d61448470281c06070181368d30120847c0d535c368446354d121136845062c0d839402c0a00cf3d367f6070b633a74d9db86330f32d366fe070b632974d99b87a802f2f32d365f6142ee732d365546202abd5884088c70936478240],
#[0x28083060c0d81c2d8f00706cd839402c0a02f81c2db1c120847c231b098c8501e0068,0x19b0360e500b028034075e037e76070b634074df9b86333732dcdc0c1cd81e402d78335e04d832dcdc31c302231cdcccb701c0731802231c11c56c086002805400c17832181780ddb30508030413e0035951320037644028035955e0c11780b002819500181c0604ddb4c0483047c0d65420dd9118d655c11375c5062c0d839402c0a00cf7d780dd5d81c2d8cf7d3756e18cc7ccb4dd3f81c2d8ca9d3746e1ea00bcfc7900b5e0373f6142f3f32d373d46202ad5704088c70937278440,0x1c2d8cafd3876e1ea00bd5c7900b5e0cd780e19b850bd5ccb734e1911880ab9562102385ca047844237332dc5c05015c0c603e08c2c21191014e0d860028036d4305e0c8605e03824c142008413e0035a558400e07100a00d6955f00845e0381c2818db506070181382530120847c0d695c381c4635a51211381c5062c0d839402c0a00cf9d780e05d81c2d8cf9d3816e18cc9ccb4e03f81c2d8cabd3806e1ea00bd1c7900b5e037ff6142f4732d37fd46202add5884088c70937ef82c0,0x1,0x1,0x1,0x1,0x1,0x1,0x138ac307c80b61ee02c7a021c03b00b60fa02c080c6df856c02d590017cdc364009993855c005f3ef002231c11389ef400bf800b0be80025b5c0bd800c102f2002302ee00020b20ba80025b4781c5301c102231c54122d832d387fe02e6002d6b00b6169008700d3002ce300b616700333c300d9000b93d1880abba8120,0x1,0x1,0x1,0x138b70c0146001c0180dd0023036c00841460031541403c808180580b638c04a802311380211128005ed0a00c0800c0c06d0081818e0093126062808461808c6080055c0a80030,0x4e2fc300312000b7d180c38002656c1460082c03c808180580b7d8c04b8009954600c30001590c0cf00b60cd00072f0c2800055c701c402d8514001cbc3060013e03500cc6f00b603300055c0780050,0x13838c00dd0023036c008414600387c1400cb8008180394002d96300ca8008c0c9800840c880017c428031e001f03f00c680081803160009335c038c00840e10023037c0005640a80010],
#[0x138cf0c00e9000700603520023034e002103a400140050025001c0c600e70023034a002102500315e280346002703e03420028600cf80024c5c0ce800840cd8008c0cc800072c0a80010,0x1,0xa10602231c65e04580020387c307c80b61ee0331e8041c03b00b60fa0330203157e15b0063564005ed70d9002654e1570017b40780010,0x1618a1061cb1c6710601c0c03202d83433343334080c0a2d8737373616328cca081871c7373739c070c1211c5cbb0130628a0c1211c5c11611119c270281c06034206071301211c5c11c44844e4714054802d814e00349714a002ff74e45d814802c0d6b0033b70c80390ee1690033b73433340e41f81100b0338c00cedca0e43b859c00ceddcd390760364002ef778ca0e3951880acf448470c70938e78240,0xa0e7f180d68008c0d580038d5939fc87b0038d58a01f202d87b80cc7a00c777e0650332a80a81c2b02119c08c020b808080b6301e0078,0x718a2300c46a0084466007405c7c0107b007404446709c5cdd8058ca332820c588408305c10113044a37373717394072304847172ec0718a3300c46a008446600b405cbc0107b00b404446709c0a070180d08181fc04c048211f0e405cec011b90112113a345015200b6053800d23c52800bffd3a2f605200b035ac00cf3c3200e89b85a400cf3cd0ccd03a1fe04402c0ce30033cf283a26e1670033cf734e87d850bf1d63283a0546202b4d5884088c7093a0782c0,0x1ec0103053c02d80180e30d7800a070060b61b8c7b0023e198c1811c120847c231b098e2d01e0068,0x54802d814e0034b714a00301f2300ed1d814806c0d6b0034070c803b4ee169003407340c31f40331f400ec9d81101b0338c00d01ca0ed3b859c00d01d30c8c0cc8c03b26e14301f78ca3328a0c70c088c737373739c0088c704714f02ec01ec0090196d003afcc46a00c1119800e614362000ebd107b0039852301188c06088c00c00a062400603420604ebf4c0483047c0e61420ebd118e615c113aec5015200b6053800d29c52800c03c8c03adf605201b035ac00cfdc3200eb9b85a400cfdcd030c7d003ac7e04406c0ce30033f7283ae6e1670033f74c32300eb1d850c03de3283ac546202b6d704088c7093ac785c0,0x5b402d823038c8c0cc8c010d834330c80cc32012e0d0ccd030c7d00cc7d00d0d87328cca12e1cd30c8c0cc8c010b87358ca33282061c71cdcdcd3c2f4c00da800840d980023ad704711211c5cbb008c0c65b40304230310eb002108c0c48c0c108c0c43ac005062301c088c0c48c0d006070180d08181c441c448471704711211c5cd8735b40335b4012e08c0cc8c0e323033230142e0d0ccd0cc320330c804b83433343c31f40331f401a0b8737328cca12e1cdf0c8c0cc8c0d0b8735c328cca1404711211c5c113044a37373714ed54f40,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x3420604f210c03b4002764613c7c8c03c808180580b678c04a8005dd30264008409700027f0a050c01b00301b402060638024ec9818a021186030c6080057c0a80010,0x3420604f250c037600062d184f23b0372002c36e00062d0700f2020601602dfe3012e00261d18031802b003033c02d833402d47008701c402d851402c308001d3f80d402c6f00b603300057c0780090,0x1,0x342060703048b60cb4f2707003960020604d802e07300e4800262498038e002b00300e2800b60386002c3820021c03d400b6037e002c37a0001d5f80f3002c3c400b603bc0005840780070,0x1,0x162180a1061cb13cac2c01600c0c607d80c313a0210580c598a00e200b60378037021814b0024eec0da00840d600c30348001d302a0078,0x4841872c32d3cc79c07d80c313a0210580e21bd003e802c3d800967703c802103b8030c0ea00081c83980096701e0068,0x1,0x3420604f370c03ae00064d184f35b03aa002c3a600064d43800203884307c80b61ee02c7a021c03b00b60fa02c080c59f80e8800b0e780009fdc36400989380e680009fc0780050,0x46e000eb41803ea00206039c00f4f0c03e6000e491839c00f49b03e2002c3dc00392739c0341060190c0c03de002d80f6800b0dc0330dc010305bc02d81f02d90cd903d2f603d6002c3d2000d49c3ce00040603e4003d1dc0f280035270f1800b0f900020438070306d02d85102cd0ccd040c122d832dcd3d2f603c2002c3be000d49c3ba0004060e7003d1dc0f7000d49c3b6002ce700500e070180d08181c4c0484714f43103b4002bfd0ec8008439c00f3d140b202d81e0b50e49d3d07605202d9a00d49db403cfee1fa00d49d440b340f3ff81102cdc03527483cfee14352732d3cff607f002e774c2ca0f3951880aff448470c7093ce78540,0xd08181c0c122d832d3d450e013e00e230c0406002d8100800b0ff8008700fd002d80fb002d3e00c5bf80fe800b0fd8001776a03f200098720fb80017740780030,0x11b8004a5060342060703048b60cb73710601983030104800b6040e002c40400cc4040040c055802d820402d9833660636040a002c3fc00cc55800898660cd983320402d981410e01c0c1b40b61440b343334103048b60cb7358d84c2ca33482061c71cccb70381c06034206071307e01136032059836011b205c113d7c502c80b60782d439374f5dd81480b668035376d00f5bb87e8035375102cd03d6fe0440b3700d4dd20f5bb850d4dccb4f5bd81fc00ba1d30b283d5546202c0d7046608c7093d5784c0,0x16218121061cb0cb4f7b63807c80b61ee02c7a00c7b7e06502caa02a070ac08467030c0209808080b6701e0078,0x106800b105800145f484184faf711c800517ccb734c3760130b28cd2040c1211c5c11e1108dcccb71710a01c0c1b40b61440b343334103048b60cb7358d84c2ca33482061c71cccb70381c0603420605301302c2118d014f8d118f4944844f8b140b202d81e0b50e51d3e27605202d9a00d53db403e1ee1fa00d53d440b340f87f81102cdc0354f483e1ee14354f32d3e1f607f002eff4c2ca0f8151880b07448470c7093e078340,0x1],
#[0x180818197023063d44c10a800841098001934281b80c1e602d878808b05a0b60703cac301088002766c2c2118f273041e00062d02a0078,0x46e00145c180d08181c8c1c30484714fe70c0b200e7d0c1c0c0d0c0c0d040c1c0c1c0c1c3048471704711211c42807030343361440b343334080c1cd832dcdcd832dcdc1871c7332d8c00e067400603420604fc34c0b08463dad4fc11042e000d4944844fbf140b2018d81e0b50e69d3ef7605202d9a00d73cd03eeee1fa00d6dd440b340fb9f81102cdc035cf4fbbb850d6dccb4fb9d81fc00bc5ccb4fb751880b0b448470c7093ec78340,0x60206063df7302c211b0281b80c1e602d87880b01808705a0b6070b6f0f80a0b06022a198263c7c0780010,0x1806c0c606d80c2c2118c2281e602d87880b0180f07e00a0b0601070b084660c66098f2101e0068,0x73181c3048471502d7601480362d8a2d8719c7604c18a283048471704584446709c4280703028b61cdcdc0c0a2d873737b03602833060d40ca1061ec071b5037350090e063e6c181c06050054c0b08463dc55003118f4d44845001140b202d81e0cd439c74fffd81480cd9a00d7dca0ffdb87e8035f7734ffbf8110333700d77ca0ff9b850d77dcd3fdf607f002f3f78ca0fef51880b11448470c7093fbf8240,0x10c80084472001295505d111c8003ad4484715059b7007f002f574c2ca3348413c4103000af14484717047844237332dc5c42806300307980b61e202c0601d03341f00305a0b6070b6740d412760282c180fd5d21061411dc63f5732d41143818f9d06034206050434c0b08463dcd5041118f4f4484503f140b202d81e0b50e75d40f7605202d9a00d81db4040eee1fa00d81d440b34103bf81102cdc036074840eee14360732d40ef607f002f4f4c2ca103551880b13448470c70940d783c0,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1c187230484505f0500f2020601602da63012a008c44e008444a0017bc28143004c00c06d0081818e0094126062808461808c608005b40a80010,0x121061cb0cb50630700f2020601602e0e3012e00265d18031800f003033c02d833402d47008701c402d851402c308001dff80d402c6f00b60330005b40780050,0x1],
#[0xa3061c8c1119c250670500580303181f602313a0210580c5d8a00e200b6037802f021814b002506c0da00840d6008c0d200077c0a80010,0x123061c8c1118cb71506be501f602313a0210580e25bd003e802c3d800969703c802103b802303a80020520e60025a40780010,0x1,0x1210602231c632d41bd0e00080e250c1f202d87b80b1e808700ec02d83e80b0203177e15b00b564005ef70d900265ce1570017bc0780030,0x123061c8c1118cb71507362807c80b61ee02c7a00c7d7e06502caa02a070ac084670230082e020202da40780010,0x112800b111800031f484244c1108008410f80014c57108f1043a00053144423f10d800031f32dc5c563760041400b290335bc00830c70084660e17580a0464384f402364331f02d90c590237a0130b28cd2083162102385ca047844237332dc5c0a070180d081814205302d0210fc03e457107f1143e45121141fc502c80b60782d43a47507dd81480b6680369f6d0107bb87e80369f5102cd041efe0440b3700da7d2107bb850da7ccb507bd850c15d30b2841dd46202c955884088c70941df83c0,0x1,0x1808181b2303e08c2c38260660307980b61e202c06021c1682d81c2d8c3e0282c1828704838386417c0780010,0x6020606e2303e08c2c211b0281980c1e602d878808b05a0b6070300c02812c120847c231906302a0078,0x41c00031c180d0818142fd3011680084115800145d710bd1045200051744847150bb0c0b200eaf0c1c0c0d0c0c0d040c1c0c1c0c142cc41138002ae5588408c5c411c4484737a00cb7370c588408e172811e1108dcccb716e00a06880180d081814285302d0210fc03e8d7109f1143e8d1211427c502c806360782d43a8f509dd81480b6680370734109bb87e8036ef5102cd04267e0440b3700dc1d426ee1436ef32d4267614309732d425d46202cbd5884088c709424f8340,0x12180014c4180d08181c8c1c1850e70c0482002d811f800b11e80039f750e5d811d800b11c800362f6d010e3b811b800362f5102cd0ccd043876046a002c466000d8bd210e3b8118800362f32dcd4386e045e000bd5d30b28cd2081871c7332d9c0df800a0b060540d228304847170458444c0d950332dc54344281908b06034206050cf4c0b40843f00fa954334450fa5448450cb140b202d81e0b50ea5d4327605202d9a00dbddb40431ee1fa00dbdd440b3410c7f81102cdc036f748431ee1436f732d431f614309f4c2ca10c151880b31448470c709430786c0,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x7061c8c1211c0501c86050fd181248008c12380084122800191f281c8c1211caa05884088c739a00cb71c5884088c709c1e050f18c11e8023044c00841110006351411d8009a326010f00210434008c10b000273ca05884088c70d032d43b760424003c8c305300b0340100b5ba81a0,0x1,0x1c8c1119c27014073181c8c1211cca0723048472a8162102231ce680660c45400681c5884088c709c1e051098c11e8023044c00841110006571411d8009b126010f00210434008c10b000293ca05884088c70d05105c496000f35d8643b4305300b0340100b5da8160,0x1,0x1c1872c32dc870144bc3012680027ac61c6301cd832dcf832dcd8738e00cb5e071248021046c00980c1190019009c1e0511f8c11e8006013123802112280029f1411d8009dd2604860084482000c0311f800275ca012114474c117000f1f34070b69836190ef0c14c038340100b67a8120,0x1,0x1,0x1,0x1,0x1,0x4ae002c4740001375143304aa002104a600009d5c44fc412880002751113fc49e000a1bccb71737a007c0b6431c31c02119823190c26408e38032dc7162102231c27078144de30172008c16e008416a001a7c501660027d4980588021057802305680030dca0120847c2319e034070b69836190f10c14c0b8340100b6ba8260,0x1],
#[0x1,0x4ca000a1b8c048c008c48e008448a000d6551510c04740001ac307030514d3121802112080023b5c452c447e0008ed12113802804840044e63011f002304c6002104c20006a31404be0009f926012e8008412d8008c12c8000c479a00cb71c5884088c709b01e0644e630172008c16e008416a001a8c501660027e49805880210578023056800311ca0120847c2319e034070b69836190f30c14c0b8340100b6fa8360,0x4f6003f023013c800017c61258011570c04ee00005f0c1c0c125802186e04605c40113b8c04ea0009fb8c04e6000c36030400b0bf0006a7f8138800b137800cd81368000c4f8e004d6002d25802704846c0c5c40226b01e0644ee301720030305b802105a8006a7140598009fb260162008415e00c3056800313ca0134800845c40260317100880d01c2da60d8643d430133800b40100b71a81a0,0x1,0x55a00004d8c048c008c48e008448a0010f57018145753048600844820009857115b111f80026144847e00a049e0044f6301558008c154800841538001a97d015280027f5b0151800841508008c14f8000c5f9a0118349e00507060802105f80230bf007026b01e0644f630172008c16e008416a001a94501660027f49805880210578023056800317ca0120847c2319603407098349e00b6190f70c14c098340100b73a82e0,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x70602231c130145ee1805820011151815f8008c15e80060415d80019972802231c11caa0704088c72aa01cd873516df81270018c5720006517056e0009df3815a80018c77802231c1145a5e804940026cec159800c105620023055e00029bca0704088c70d0735161d8109000f270c19e02c340100c4da8160,0x88c739c0701cc60088c704732802231c11caa0704088c660aa80166800b604b4006835187f8127000103165800194dc1648002784e058e000653de0088c70451837a01250009a5b04ac00c1058a002305860005fdca06e0112c08c1411673404a4003d47060b6191630c19e02c340100c4fa8120],
#[0x1,0x1,0x1,0x1,0x1,0x16d800b605b20007e3d1e3f51a9d816b800137f16a8000bd7284694c169800010cc088c51a7c5a20002f5dcdca3802902d8643364119ff84aa009831350006777129800a09384a20019de9e00a2d873519ff81920098318e0019ddc18a002824e061800677de0088c704519b7a0133000a03b059e00360104c4008c12f00066dca0142e0112c08c141a0341ae0c182d8645a4306780e340100c5fa82e0,0x5d6002d817480003671738001f8f51b5d8172800cc5c600055dca106146cdc170800157773728e005be002d813f002c313f0011a1f813d001e0c4ec0019f4a04e400281e413700067da78028b61b0c504687e064801e0c6380067d7062800a07381860019f7781f0313a0211919d7a0133000a05b04ac00841310030c12f00066fca016e800844b030c141a0341ae0c182d8645ac306780e340100c61a8260,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1cd84102c10be0cb71c5884088c709c0f0146f61805040043fc605ee002305ea002105e60006450a05dc010ff8c05e2002305de002105da0006451402340026a498022c00840890023021c0009efa81c8c1211caa04ae008450808c042ca05884088c70d032d46df600e020c14c03c9740100c85a8160,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x7361040b042f832dc7048470c4e020200803c051d186018080044bc605fe0009ef4604d0112f8c05fa0009ef8c025400182f605f6002c5f2002f8093002c244006c0d808f00027dde070c1211caa06880840430c041328048470c70d032d471f600e020c14c03c8740100c87a80e0,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x7361cdcf87346070ac0846702300816020201400f01479718062a00230626002105040045ec2806220011178c061e0023061a00210616000667f406120009b76c060e0021060a002306060002a7ea0723048472a8162102231cca05884088c70d07351dbd80380f00c14c03ca740100c89a8120,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x170d819600b0f402f83e80b020781c2b02119c08c02058080825003c051f7c601918008c1908008418f800b28063a0023063600210632001195aa050402113f008c4f400609218b80026af781c8c1211caa04ae008450808c042ca05884088c70d032d47c7600e020c14c03d4f40100c8ba80e0,0x1,0x1,0x1,0x4c20080c04be00476f1806520023064e0021064a00116105005811b786019a0043b4612e802312d802112c80062f0a0158043b63014700230514008414300062f1418e0099b26062808461808c6080098c0a80070,0x13080203012f8011c7c60199800276ec19880044742c0160471e1813180111d1814d0009db4605e40111d8c052c00276e30197800b6052400f83196800e83e03500f83195800b603300098c0780010,0x13080160030053c0047771806920023068e0021068a001163050025004777180686002306820021067e0011630a019e80044163019d8008c19c8008419b800193c08066a00099b5c038c00840e10023037c000a040a80050,0x6d60000f103006d2002030055c00cc601b38008c1b2800844ce00c533800803007c0cc601b18008c1b0800844ca00c53280131806be002306ba0021067803119e00629806b6002106b200311ab8004113480311aa80023934801853480140140731806a6002306a2002108300c483004c601a78008c1a600846a0c5a818a601a6800841a5800c4554004108500c454c002188500608850010ca07230484717218010c312b802114203115100104043168808404080a07130588408c5c411c448451ffe8129002c68800f63d338011fbb803803d8f4ca00b20c011fbd85300f63c67802da811fb50040324d5884088c70947ef8440,0x1,0x58e3013580231a8119a82cb01c18088c520b53006de002d8159003351804587e12a8003031b680018bdc4a600276ce12880062f01e0078],
#[0x7061638c06a04b1a81866a0230c07061c18710c06a0b61cdcdcd858da8336a02061c71cdcdc0701cc6070c1211c5cc606a0c306980211a8316a0629806980211a8316a0c11a8311a6001066a03026a0d0ca070c1211c5c86070c1211c5c11c448470281c4c06e600211c5487c4117000fcd4484760e8648071a2003daf6a0486ee00e00f6bdcd4867606e2000d4dde36a0484540100c9f448470c70948478240,0x149678c015f002305740048359a8125725ec0120dc501495c606f2002306ee00210b60120dbd0087009831ba800840706a8021056c008c05e008c02518043b40780010,0x57c008c15d00120f65ec0125925ec03e0a280020583606580330f4013e0fa033020581c2b02119c08c02018080811b701e0068,0x4da004954c088c719c6728601cd8043304330408d8737370c70c088c737373701c07318142023010c1010c410231802231c11c549e69813680304163001237421277117b0048dd719c2732802231c11c5c860043300c161003045f4031015080cc010b6031010430404080a0730130120c11f0c4042330046c405c11499fa19207c68800f77d4996e00e00f71c10cc104987614c03dc77352615004032a5704088c709496f81c0,0x7160000f1c7120004a5c85004ac6e070e0004a5c106320c03320c012abb81c2800129758da8336a04aac40100caf5621020c1704044c1128dcdcdc5c05013c0c601c18008c1c0800841bf800240483002c0c601be8008c1bd800844de002405a812a3a604da008416300123b4554004a7c45ec0123b454c0046214030885000c0ca03e08c2c211890172180104a84c161002117d0048ed15100129f10b60123b5a202101040a052a14c048211f048ed7129f11923b4484529fe8648271a2003de72140129db803803de70418c83004a67614c03de758da812995004032b55884088c7094a678340,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x14a032305280c0852804af4501cd800466760732002c72e000663f81ca800b1c980045f4a07220009f19071e000641cf01c1870c52bd530059c00d836059400b5fc0117df819200b18e00198dc18a0027c4e061800641de070c52808458aa052804114a018314a008ca070470c52b3340782d4482f6071a0020c14c03caf40100d2fa80e0,0x1c8c02231c114b47d04ee00b4ea00c81704e6006044e2008c1b2008c021ae0044073c07c061f08c64b054c016700260d8165002d7f0045ffe064802c6380066170628009f3381860018ff7802231c11caa0704088c73281c1022314b0cd01e0b5120dd8169000f7b0c14c03cb740100d31a80e0,0x1,0x52d783005a011c90c07460009e3181d080044948c016046e6180668010f9184ba00180c4b600844b20018ec28056010ef8c047c0017e4c1cf800841ce8000a5c50638026849818a021186030c608009a40a80050,0x1,0x14b660c01680477c301da800cd81d9800b1d880045cc1c04d80472e18075e001127981d68002794980756001107cc07520009af4c03d40017ef6074e002c74a003c3e03cc00b0f1000303603bc0009ac0780030,0x1,0x13c0c30079200340605a0060b05a012b30b005ac00478618078e001111181e2800f0307860021078200065dca01df800c3077a0021056011657a052c009afb0776002107720030c1db8000a5c0a80030,0x660e300e900f0b07a2002ce9004adc1c016047cf1805c400c305bc008416d000c328079e002e03079a00210796001167aa00be00840ba00c302d8005f924520026840780010,0x660c3007ba001a0180fc0260b07b6002c7b200220c701780605d400c305cc00840f4012c7bd008700b60402707ae002107aa00260307a60022518043bc0780010,0x1,0x1c0c1c1872c32dd810e005ac00182304f8060c60c012b34c07d2001189d81f3800b1f28001977e07c6002c6b801173707c20009e5381ef80018ec0780010,0x1770003b3d81cc02cd40ccd404d832dcdc185871cccb73710600d40c8c0d40c18350303035038d81cc02cd40ccd40a3607300b35033350381835031c350331cc02cd404831c07061c18710c07360cb737360cb737061c71cccb73381c304847172180d404be4c1f7800844c600490535012f7107da000fd954a0210d40202814be5301b600844d0124154bdc461400fd9448452f5e81e0b51227d4bcee07d6000d6dc7300b35012f1d8678035b732d4bc540100d57448470c7094baf84c0,0x580c1fc0d81d02c50f810e007fe00160cc0ac08467012b51407fa00118bd81fd800b1fc80019afe07ee002c7ea001175a81f9800278c87e200064b01e0078,0x1cd861c02dc40cdc404d832dcdcc0b8142d0332dcdc4180710333071030c710303071038d861c02dc40cdc40a3618700b7103371038987103b03203800d40d8700b7100a0c701c187061c4301cd832dcdcd832dcdc187b01c14350332dcce0710231c11c5c860710133b3080a00124510806000fe95c404cdc41b20049057101811c40a02814ced301b60060417e00490553391185003fa57045335e81e0b5122bd4ccee0802000d73d8700b7101331d8678035cf32d4cc540100d5b5c11c408c7094caf8440],
#[0x7702305327b0740b143843806b82304f80c318300840204b0fd04ee00b4ea00681704e600844e200c306c801b0086b8010f901e0078,0x77003014310060504d86c1d02c504ba68e00080e0d819600b0f4033e0fa02c0816070ac08467030c02018080811b901e0078,0x1770004b1d8208800b20780021d753b9d8206800b2058004d7770614ed5c2048004c8f32dcdca1807360cb737360cb7370c70c70c737332dcc701c187061c4301cd832dcd4e4760740b14134ddc18538d70504c3732dcce070c70471721814e04c2c30464cfd537f1192fd5c11c0a053794c06d803044d0124954ddc461400fdd5c114dcfa0782d448c75371b803803f4732d4dbf619e00d77ccb536d50040359570470c7094d978440,0x5401d8209800b1790004b1d4fff60740b14135fd4ff6e05e4000ecf32dcdca1807360cb737360cb737221e1108dcccb71731407061c18710c053dfd81d02c504e5753ddd81d02c504d3f70614f65c14130fccb733814f54c2c21193895c86053d1308b00842240134154f3c464bfd1211c0a053cb4c060802105f80124b54f24461400feb448453c7e81e0b51233d4f16e00e00fd3ccb53c3d8678035e732d4f0540100d67448470c7094eef83c0,0x662301430c4e0841410506cd81c2db3e0740b14270b0846c30508992d701e0068,0x5441c4082a000517448471543dd81e0b51255d50eee05ec0039f732dcd50dee19e00d8bccb737221e1108dcccb71731407061c1854254300504f9760740b14139bd508f60740b141355dc18541f70504c5732ddc0ce064f8cc2c21193995c860541930b08464d4d5417119313448470281504d301b600844d0125155044461400fed4484540fe81e0b5124fd5036e00e00fe3ccb540bd86780361f32d502540100d85448470c709500f82c0,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x35014458c13e02318300840204b57d04ee00b4ea00881704e600844e2008c1b2008c021ae00440f3c054451820d8008c20c80084234012d5bd013d802d3c802207060802105f80230bf008c025fc01103de072304845443aa017d0021082e002303d00b280b40843f023144b7cd01e0b51257d81690020c14c03df740100d8da80e0,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1083070602231511c4c016046ee180668010fb184ba008c4b6006044b20018e428056010fb8c051c008c14500181050c0018e4506380269c9818a030461808c608009dc0a80050,0x1,0x108307061cb0cb544b07005811cd8604c60044a46053400279d181790044a63014b0009e78c0710018176052400b20e800be03500b1bc01b0360330009dc0780030,0x108307360cb545107006e8011cf86021880044ac1021780027a428085a00112b02021580027a450214800181f6084e002c84a002f8211800b2108006c0d820f80009e40780010,0x1,0x7230088c71951542c0160478f180876002308720030419a0045dc2813e8011138c086e0023086a00181086600065bf4032c0026d5b00c9003040c700230314000a8c0a80030,0x88c718cb545b07005811f5c60171002305bc00c105b4004ca02208008c21f800c1087a00118daa00be00c102e802302d800605245200269c0780010,0x1,0x703070602231c632d517f1c0160380613602305812b95300886001e0d8159002d4601177f84aa00b13500065b71298009e9384a20018e40780030,0x70307061cb0cb5467c7013a00e0181ba00c080f4012b94500892001e0d8223800b22280045e7e04f400b13b00065f281390009e7904dc0018f40780010,0x70602231c632d6c0c70058144318175002305cc00c103d004b2ef4021c02d8100881c1aa00c1056c008c05e007c02518043ec0780010,0x1083070602231c632d51d68e00080e0d819600b0f402f83e80b020581c2b0304670230080e0202046ec0780010],
#[0x22680012ef61040b0433041360cb7354a730896000527302231cdcccb7372860190cd81cc02cd40ccd404d81f02d90cd90c3190c319823190cd90cc7c0b642428e01cd84102c10cc104d832dcdc31c302231cdcccb733802231c11c5c860041489308b004f5442240138554201487108d004e150430404080a054894c0b404f5443f013854214871144e157045485e81e0b5126fd520ee00e01011d040b041481d85301011ccb5481500403785704088c70951ef84c0,0x22c8000417608ae002c8aa000877c10535f608a6002c8a2000877dc1871c7332dcdca1803d0336089e002d4a03352804d82d402cf40ccf40c083d0313d01870f40ccb500b3d0084f4050a2807361040b0433041360cb7370c70c70c737332dcce05f00c4e808466405c8600414b9305f400842240138941052dc42340138754a0210102028152e5302b0210fc04e2554b71144e1d3d021152d7a0782d449c754b3b80380404f4102c1052c7614c0404f32d52c540100de34f408470c70952af83c0,0x1,0x6e2180b600c0617d008c2d803010b600200a06308c1f08c6301198141b8d81be008301c18b1b811f08c6512c0a80010,0x7c231a30046528d7218010542cc17f0003b3108c600132354201509108c2001323410c1010c410a0181542d3022f8000ecc422e8004c8d085424422d8004c8d70471703070300420c1540444fe00333570408c4210471704728a01cd84102c10cc104d832dcdc31c302231cdcccb5703381f08c67c01194935c8600414e7308b004fac42240139f542014e5108d004e7d0430404080a054e74c0b404fac43f0139f4214e51144e7d70454e3e81e0b51285d5386e00e01021d040b0414dfd85301021ccb54df5004037a5704088c70953678640,0x6e2180b600c0617d0030082d800802818c2307c0c02198141b8d81be00b2d80be070b670287c3891944701e0078,0x236800149d7218010c04010c41020181c020715539d8235800b23480049575537b8233800362f4102c10cc1054cee08ca000d8bccb7372e1cccb71728a01cd84102c10cc104d832dcdc31c3022319c0da10332d5487381f08c68c01194975c86004151d308b004fb44224013a55420151b108d004e950430404080a0551d4c0b404fb443f013a542151b1144e957045519e81e0b51289d545ee00e01027d040b041515d85301027ccb55155004037b5704088c709543f82c0,0x1ac31817d008c2d803010b603402818c2307c2318c04670f406f802cb60385c19811f08c6e09944901e0078,0x23c8008c23b80021dc4652a5558fa6017f0004b1108ea00087542158d108e60008755c11c5c06055874c070803042388004d7508561442378004d757047173b071955f5104fe00340570408c4210471719c2728a01cd873737361cdcdec031b500c088c5563d94f5dcd557f381f08c68c011949b5c860555b308b004fd44224013ad421559108d004eb5704702815555302d013f110fc04ea508554c4513a95c115547a078335128dd553ee00e0102fdcd552f614c040977355475004037c5704088c709550785c0,0x90e0023090a000105109060004bb556f69808b005004424080012c5508056ec423f80012c50430404310415b7a602d01401108fa0004b14215bb108f60004b15c11c556de8813f800d2d5c1023108411c5cdcccb71728a01cc0d81be00b2d80b40c10bc0d81c2dad0355a731952b3022315697653df32d568f381f08c68c011949d5c86004159f308b004fdc4224013af5420159d108d004ebd0430404080a0559f4c0b404fdc43f013af42159d1144ebd704559be81e0b51291d5666e00e01031d040b041597d85301031ccb55975004037cd704088c70956478540,0x1,0x1,0xba020c012008180480e060be0080300be01218010c180438314180210ba0312e8050060723078314080210120310480a03070300420c1c3048471704711211e30a00ba020c012008180480e2c1c600b2f80201c02f80486004306010e0c50600842e80100a072307831408021012008141cd84102c10be0cb71c1211c31c255bfe420,0x1,0x420c1cd832dcdc0301c86004326010c301020181ccc1c31c0c1cd84102c10cc104d832dcdc984b036140ccb730e00108307061cb0cb701c07218010c180430c0430404280a0723070c70470507361040b042f832dc71c11980c1430995c3e3e0,0x248800cd8247800b2468003c6f041661d8245800b2448003c6f72e1cccb73700c07218010c0c010406070181cd832dcdcb804334102c10cc1022e1cccb7372e1cccb73728601cd84102c10cc104d832dcdc1871c7332dcdcc6070c1211c5c8600430c6880840431043040431688084043104140181c4c048471704711211c5cd832dcdcb804334102c10cc1022e1cccb73704711211c5c11e1108dcccb71560d4ac0],
#[0x5681b061400b3ac01605d600c0731801059e4c183002104300582d041318159e4c50a00847f80582d5677a602c21195fd559d441415d94459c76575f32dc5cc2800420c1c18566db061400b3ac015ed0701c860043060105994c18300210430057cc281c8c15994c50a00847f8057cc505663d8181002c4100be0740b143870b0846b80c1430995c7e3a0,0x1cb1c656d3c6024d8000c0309320021092e0008d75ca6050e008404310416cd1092a000f1b5a2021010c410a298138211c55b3442498003c6d1211c55b268819653448471704584446709c5ca180736010cc10cc102361cdcdc1856b370eb0058cf737373181c3061c0084717218010c31438021010c4105a84410c016415a2021010c4101006071304e0847156a111fe016414484717361cdcd5a5ee0410058b704330433041691b814162ddcdcd5a4446588d1211c5c113044a373737156834a40,0x6601800401a0c607e03144802100100c40100e82981a2021010c4103c01145803124e8008451600c545801902980484714f004004031512008400403100401102881c448471730040040315120084004031004035027600cb7372e010cd040b04330408b87332dcdc1871c7332dcdca601211c5c11c4484717218010c1010c5a2021010c410c1010c5a2021010c410900607110711211c5c11c44847172e1cccb7372e010cd040b04330408b87332dcdc11c4484717047844237332dc5c55b66ec0,0x1fe0181810c0167db062c00b51e00580f2508005cc70c048181040168130624008451a00580d24f8005cc6ec01d02c50580f0fc0173130b0846580d57311050576d1172fd95dbc72802c3f009572fc28051a00a0307f80c1810c0166bb062c00b51e0057ac1c051e00221814181040166d30624008451a0057ac2815cb630141667314280211fe015f11419667d8181002c4100e3e0740b14270b08460c030508995cbe3a0,0x575dd825a800b25980023df2e805d6f60962002c95e0008f7c120175bb82568003c771c600b2f80ccbe017579d80255800b25480023df575bb817b000f1dd040b0433041757b82538003c7732dcdc887844237332dc5c5ca180574bd8252800b10c016abcba01743d8251800b7f805aaf04802060120174770eb00590f1c600b2f80ccbe01431815d24c18700210eb005aed2f80486004174731438021041005aed04174510430058d550600842e80c4ba02401815d1d304e0841416bb55d1447f8058d550200840480c4120173bd81c2d96abd5d0ee04100590f4102c10cc105cfee050590f32dcd5cfc4658d51211c5c11e1108dcccb71573349c0,0x32dcdcd8266800b1d200cc74801360996002c7380331ce005dfee099200170bc98e002c7680331da00909d8020402d98336605dfee098a00170bc986002c7580331d6005dd6e098200170bc97e002d8900cd8900a261890030c77803325e800b1de00cc77800a09d8032dcd5dfee043005c2f25d800b2e80ccba01775b87f805c2f25c800b0480cc120281804803070be0331c600b2f80ccbe03429815df4425b8005c751de005de443ac0171d4be02c041da00c4768002086004177b1041005c75042c041d600c475801042e80c4ba03041d200c47480120060577b440505c756c0462403162401040480c41203041ce00c473801767b865c2f32dcdcb804334102c10cc1022e1cccb7370471704660c59810471737332dc5c55d7ef40,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0xd808c6c084c1cd81a0b38be0cb71c70e1603c02a040603883070602231c1163280634008c0b03045220020503c30980f0c104580230f04ea00d808c6c3042a0205070981c102231cca07810360231b020d032dcd8388307345787a81a0,0x1902305c0842a04f40cb71705884088c709b803c04180880181c0c178060f8230b0846283280644008c18f00211488010503c309810f802104580230f0ba806408c170210a81050709816210223130ca000c0210360231b0a0d032dcd8703073457a3a81a0],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1211c141cd81a0b38be0cb4f02a08f0098093e039003c070180e20c1c18700c072307360682ce2f832dcd873781c3048470507098048470c7328048470c70d032dcd83883073457b9a8120,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x18b008c1e2000404c1a82d87373e15fdf268800e4070ac0ec0380205e7c3c02a040607230088c70458ca02678008c52600c1064c0023d06a0c6c1a83044d6008c6a04ea00d808c6c3042a0205070981c102231cca04c040d808c6c28341cda82d8703073457e1a8160,0x2718008c2708008426f8006407a0580bc9ba001101c26d80084752008c26c8004c023b403d003c04180480181582303e08c2c211820ca026b8008c26a800841930013d06a0c6c09a6002113580231a82ea01902305c0842a04141c2605884088c4c32800300840d808c6c28341cda82d8703073457fda8160],
#[0x1,0x1,0x1,0x62c023078803b013052a005e87609e2002c9de002f8276800b275800f81c2b03b00e00817a10f00a82c60088c70458ca02748008c195003042738004aa00580c109ca002301600820580cde00d808c6c3042a0205070981c102231cca05810360231b0434079802c1602d838830734580da8120,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x9ea001c01809e60020c05a01406048400ec023007a802a00607680830160b8061f6030c4e80841605e3f28160c5b0211b04141c2601211c3160740a80050,0x1,0x5a02600601f2008303a4033607b802c5a007001c0199002806027b800830197001c26136017c50301c4c1cd81a0b38be0cb78d86607c0780030,0x1c060388307360cb73700c070180e20c1c0c1c0301c0c1cd81a0b38cce1360cb7372e1cccb71ce01c1870307360682ce33384d832dcdc1871c7332dcce070c1211c5c0c1c0c0e20c1c3048471704711211caa01211c5c11c448473a0cb7372e0e331a0b384d87332dc51c448470c70960af8240,0x9fe002c6027e800e2c27d800b27c8005f2c1c01ea00b181f6030c4e8084160604f28161fcc3bc02105e02aa02c211983050c2660840780010],
#[0x1b0b181cb1c6700c06c2c6070c1211c5cc6070c5b0211b0c5b04a601211c5c11611119c271ca01e061b062ac3019b001853d83862bf2818006147384d858afca02001851dc1871c737373381e0c5b0211b0c5b0a03070303883070c1211c5c11c448472a8138211c5624c4178060e55b0211b050e87373588db801401841ce3338622760506107735889519839448470c709620f81c0,0x1,0x6c10180e20c1c1872c32d632dce018b00e0c1e2005f15300204c0d81f600b3b402f83e80b0203c070ac0bc0380205e3c0780010,0xa1a000521186c18fd0c14b8003b5d8285800b284800528f3863ff60a0e002ca0a0014a3dc1858fd714c7732dcdc7180640c0610a0280c190cd80ac02d28334a04d81f02d90cd90c186431c64331f02d909073804c061b0a0307360682ce33384d832dcdc1871c7332dcce078316c0846c316c280c1c0c0e20c1c3048471704711211ac0aa04e08414250158db105e0184556c0846c3b03a070b6626758d9b801401857c682ce18d7d8141857ccb58d7519845448470c70963478540,0x160180e20c19c0d81d02c50633dee00a2a00210a260017c91413e0130360a22002ca1e002f80fb002d3e01702a008270093e0179101e0078,0x59390c14b8004b3d828f800b28e80021a73864df60a36002c6740021a75937b828c800528f32dcdc7980660c31983030660cd828b800b074033074013608100b660cd983261982b0319700250320402d98241ce01c1870307360682ce33384d832dcdc186b01c14250332dcce06608c70471703070303883070c6f0044d80a405982b0046a405c116456a813818af10664006145660644c4178061457045911e81c2d989dd643ee0050061771a0b3864376050617732d64354661257046608c709641f8440,0x1b04060014032306f02c1d02c506335ce00808030c1fe00841fa00b40f407d802ced00bc05c070802114c8030c2dc0070080817ab01e0078,0x1c186c2c60596f7068400148732dcdc718070c5b0211b0c5b04a601211c5c11e1108dcccb7158728078186c080c13c0d819f002c0500240ce0b0360740b1409037061654dc1418f7ccb733819c030ef008417806405b020307030388305f00c2c211990159491198e744845947aa04e0841418b1565144178061355b0211b064ffa070b662875943b801401863c682ce1941d8141863ccb594151984d448470c70964ef81c0,0x5973d8296800b29580012cf38663760a52002c6940012cf598db81a50003b5ccb735f0286017407c0d8293800b29280064b71a3001987d8291800b5460064b75d023022151801d0163c01985d518018f5d50802d740457407c07280141d0061b05c00c17c0d819f002c050064b738661f60740b14192ddc185985705063d732d660f3818d00d40314f802114e80192354d8023003069400c0e20c16604c2d0210fc0648d5d0197f1198e94484597faa02908008463401853574065dc41780614d5b0211b065e7a070b6628f597db80140185fc682ce197bd814185fccb597b519853448470c70965d783c0,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1ab002c601a90023069c00846540181705007a802a00607680830160b8061f602313a0210581793ca02998008c29880084297800608450598f26064c021191008c158060840a80050,0xa8e002c606540242c2a2800b2a1800b007006b400900602a080083029f800b0181605f1c0c058818c0a7a0004360a76002ca72002f829b800b29a80030d8518060840780010,0x16033d8079802c160330580200c070180e20c1c0c1c0301603005804d81a0b38632a98002360cb58c16012e1cccb59a973802a88008c2a7800842a680062c50580669e9806c400841af00184d4a960019a1114a80184d4a920008c160331e600b0580c416019a1ca0202008c1fe00841fa0062c5703070303883059a330ac084670184d5c6684402061351211caa0588408c5c411c448473a079802c1600c3058010b838cc682ce1361cccb714715884088c709664f8140,0x6ac00b1806a4008c1a7002206654026026540205007a80220060160982307d808c4e8084160d40ca01b7002306d400841b3001829f416645b02ac800842ab8008c2aa80060a40a80050,0x260b181c8c1211c5600c02604060723072304847158c601902305c0842a0c498080607130588408c5c411c448459d572802af8008c2ae800842ad8006285260673e9806c400841af0018a15c673c452a006285108dcccb7159cfca0202008c1fe00841fa00618d260a0307030703059c93070802114c8018635c671c42dc0186344845b02a80828021081803a04640f8041780e81170210a8243a0cb7372e1cccb7361cccb430146e815884088c70966df82c0,0x1,0xa82c60088c718cb59e5738062c0230788017c74c0081303607d802ced00be0fa02c081301c2b02b00e008179301e0078,0xaca002c602b18008c2b0800218cb584838019e57280202008c1fe00841fa00a40f407d802ced00ac05c070802114c80230b7003c020205eb40780010,0x2c48008c2c3800842c280014852606806980b0600210b020005215c680442bf800148511a01cafa0000b1ccb717159ff71802bd8008c2bc800842bb800658554a0067e69806f400841bb0019615d6019f9106e40065853d008d90cc7c0b64316419f972802ba8008c2b9800842b8800658526067e6980ade00210ada0019615c67e442b58006585108dcccb7159f9ca02b48008c53e008453a006535260203070303883059f530b40843f0194d5c67cc45194d448459f3aa020a008420600669519019ed105e019a545c0842a0b83a0ace002c83803a0d2c0b83a0140c682ce070361850332d67bd4666955884088c70967af8540,0x1,0x1,0x1,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x168140c021200680180db008303d80d806154802315380210f60178780a0008,0x5a070300f10060180b160020c17100c183d805ee6118014,0x1,0x5a09030084801200603d80d8230552008c54e00843d805f8602801c,0x5a0b0300848018c60552008c54e00843d806036028014,0x1,0x5a0d8300b360020c0b320008182cb8008c2ca8005f06098014,0x1,0x1c060388307061c8c1211683e02801c,0x70181c8c1c8c12116856028014,0x388307061c8c1211686e028014,0x1,0x6e0180e820c1b8d81c2d9a0fce02d18008c2d08005f053065c01b036070c00b1c1002f82cf800b65c01301c2ce8009c03865c0178701e0078,0x6e0180e838ec070b66847380b5200230b4e00210b4a0017bdf4070c00b1c10017fd5c1248021046c008c11900260265c017a301e0068],
#[0xe820c1b8d81c2d9a1347015580130360b6a002cb66002f82d8800b556005c070b5e00210b5a00230b5600270095580178d01e0068,0x3e08c2c211b0506cd86302ce82f81c2db1c120847c231b099a0501e0058,0x72304847173b032dcdc4c162102385ca047844237332dc5c0501c060703070305a4dc601cd0023072c00841c90018c95692c305dc019b30c1c0c1691cc1c7002107140061cd71a4511770061cd1211c0501c0c1cd832dcdcd832dcdcb87332dcae0588408c5c411c448473a0cb7372e1cccb7361cccb714715884088c709687f80c0,0x1cd81a0b38cce1360cb7370c588408e172811e1108dcccb71701407300180e820c1ad00305a89c601cd0023072c00841c90018c756a1c305dc019b50c0e20c16a14c1c7002107140061d571a8311770061d51211c0501c0c1cd81a0b38cce1360cb7372e1cccb72b8162102317104711211ce832dcdcb838cc682ce1361cccb714715884088c709699780c0,0x1,0x1,0x16a6c0c055a00f801807c8020c0e900c80605a0360b07b802c5a0178980e0008,0x1,0x5a9d03005a03600601f2008303a402d81ee00b16805f8e03801c,0x1,0x5a9f8300b760020c0b72003201855a00d82c2db800b55a005f9603801c,0x16a860c01f2008303a402d81ee00b1680603e038014,0x1,0x580605420c0a1061cb16a8e058014,0x908304841872c32d6aa6038014,0x1],
#[0x1b806018808305a0b60706a8f5808f005c030744008455e005c014066c00b60b7e0020c0b7a001102c1cf002108f005f8cc23c0178902a0068,0x1b806018808305a0b6070b66a97b80744008455e006004502e3800b60b8a002cb86002f812d002c45400582a08f004808b820017b901e0078,0x18808305a0b6070b66a9d1c02e9800b60ba2002cb9e002f82e6800b2e58005efdc1cf002108f005ffcc55e008808b920017bf01e0068,0x1b0c2c2119a9f1406a02d80e80b1980be0440b3701a0770b0846c319a9b251a0701e0058,0x1c30484715ae70c08202d83080696d9506b7f61940696d8a283048471704584446709c0501c0605420c0a2d873735ad5c604d019dd185ad30c075c00b6075400cc74c0061e7541acfd84f600cd3c801879ca10616b45c5fc01879dcdc0701c0c0840b60e3354335408d87328cca12e1cdcdcae01211c5c11c448473a1cc840cc8404b838cce0c35414361cd30ca2851c448470c7096ab781c0,0x8202d83080b11401a93c906c4761940b2a806a4f48a0c1211c5c116111b0fc081a93ccb7170140670018062020c1682d81c2da1035b0bc604d019df185b090c075c00b6075400b1d300187dc906c17613d802d3c80187dd210616c1dc5fc0187dccb701c07030560b61482d50cc904d84c2ca33484b87332dcae01211c5c11c448473a1e40b2100c356010b83830d482d5010d84c34c2ca2851c448470c7096bb781c0,0x1,0x1,0x1,0x5b330300f601a6906036c020c0f601a230c0f06cc40c016069a4181da020c0581a230c16cc7181588023076c00841d900188f56cbc301580665c30388305b2d31930084644018315c6cac4158060c51211c0280700c03c301817820c0f0cd87502cf0201c070180e20c1cd832dcce0723048470507360682ce2f832dc7162102231c25b19e3a0,0x16d2c0c03d806bcc181158020c053c00b60baa002cf601ab3cf06d240c01606bcc180858020c0df00b602500b1606acf5b49c605e4019bd185b470c15b802d856a00b5660060c7241b43d821c02d810060c7484185b45714601831ccb700e01c0300f0c060244020c00700b61d40b3c101c0701809083048b60cb73381c304847e01403c0b60340b0702f80a0b060c81c1211c31b8099b1be4a0,0x2f28002d441809083048b60cb73700c02ac030180bc60020c055c00b6013c00b2ac0332ac008030190c06057a008305bc02d81f02d90cd90c03002100c0c0bc2002d82ef800b2ee800ccbb600136067802cbb200332eb8004b808403375a00b08403308402400c0701809083048b60cb73700c03c30300580b6077400b57600cc91004d857200b6a0cc07004b83c337502cf0ccf0a00c07030560b61482d50cc904d84c2ca33484b87332dcdca60588408c5c411c4484717361e40b21038d5828b838e3520b543324042e1e34c2ca3348a0471588408e172811e1108dcccb715b4d4cc0,0x2f380030e418077c002d1c181c0300f0c0603c30180f0200c070181c06073181c8c1211c5c0607130588408c5c411c448471700c070181c0c122d832dcdc0300f0c0c00700b61d40b3c333c33615c802da83301c012e0f0cdd40b3c333c1400c0703048b60cb73736130b28cd212e1cccb737298162102317104711211c5cd84c2ca33484b87332dcdcb858d30b28cd2360118101588408e172811e1108dcccb715b714840,0x1,0x720c0244020c00700b61d40b3c333c120c02420c122d832dcd6ef50c01eb002d81e9002c79c00623f241bb9d81e5002c78c00623f486ee4c1aa0066f4c088c5bbbc78400623f32dc0380700c03c30180910083001c02d87502cf040701c0602420c122d832dcce0088c7045baf1403c0b60340b0702f80a0b060a81c120c11f08c698099b21e420,0x2f78008302f6800b60bd6002cbd2000efddc8300910083001c02d87502cf0ccf0483009083048b60cb73584301582d8520b543324136130b28cd2081871c7332dcdc0301c0602420c122d832dcdc0300f0c0c01602d81dd002d5d8033244013615c802da83301c012e0f0cdd40b3c333c280301c0c1582d8520b543324136130b28cd212e1cccb737298048471704711211c56f3f600b00b02401b85d581bc7b83a06e17520b5433241bc5b866e174c2ca33486f14466d751211c5c11e1108dcccb715bc34b40],
#[0x1,0x701815083028b61c65c0971803e08c2c2119bbf5701c302080b60c201a236541c05d86501a236287014c2b02119c06acd71c0310081ab34446709c0280700c0701815083028b61cdc0701c0605420c0a2d8735bf5ce03e08c2c2119bb31403c0b60340cc1c04f80a0cc182a07048211f08c6b8099b23e360,0x1715c301ed000b490c0e20c1c0c1c7180723048471703070303883070c588408c5c411c448471700c070180e20c1cd832dcdc0301c0c1cd81a0b38cce1360cb7372e1cccb73700c070307360682ce33384d832dcdcb87332dcd708698048211f06f7571c1f119bdd4484715c1dd802c02c09006e3f5c1bb83a06e2f1a0b38cce1c17b866e2f32dcd705c466d8d588408e172811e1108dcccb715c0f4740,0x1608020c15f802d82b402c6e01c0dd718e86008202d83080b11401a69c90718761940b2a8069a7487184c2b02119c06bcd71c5f10081af344717f02069a732dc5c0280700c05c5b0605820083057e00b60ad00b1b806ffc1c05c5906018808305a0b6070b66fe7380f8230b08466ed4500f02d80d02c1c0be0282c182207048211f08c698099b27e360,0xf8230b08466f055c6b0c03c0b60340b0701b33c9071a760282c181b33d21c693048211f06d2d71c67119b4b44719f66ccf32dc5c02804c00c01b807174181608020c15f802d82b402c6e01c0107019c5d06018808305a0b6070b67007380f8230b08466edc500f02d80d02c1c0be0282c182207048211f08c698099b29e320,0xbee00210bea000efd5c726442f98003bf51211c5725f60be2000b4762102d838619502361618a1c91119b6f562102185c204584446709c5c0301c0605420c0a2d87373700c03c1c830c083802d81f300331f1001c3fd5d801c81d81ef00334de0070ff6a07206e06e01c3fcf0ccf0ccf0a00c05c830c03c0b60340cc1c070ff541c81d80a0cc181c3fca1c81b8670ff73735c7da60120847c1be35c71ec466f8d1211c571e7600b00cc09006e572101c77b83a06e5738635433541c71b866e5758ca332871c4466da5588408305c10113044a37373715c6d48c0,0xc1200210c0e0017195c733443028005c651211c5c0c0860180c1638020c08602c042180c4c0600210c0200312ff800410860312fe800842180c48601a00301c0c16360bf6002d63803358e004d858600b2180cc860060b82180cd61802c8603321808800c03c3361d40b3c333c32e178331e402d78335e022e0f0cdd40b3c333c060b858a00ccbf2002d62803358a00e800c07360cb7372e0e331a0b38cce08b87332dcd182e08603358600b2180cc8600a0a2071588408c5c411c44847172e1cccb7372e0e331a0b38cce08b87332dcdc11c562102385ca047844237332dc5c5726ef40,0xc26002cc22000c39d581cebb830780030e7520b5433241ce9b830680030e74c2ca334873a443058002d45588408e172811e1108dcccb7171700c05ce306018808305a0b6070b6722f700c03c1cdf0c083802d81f3002c7c400710f24401cddd81ef002d37801c43c07007376e06e01c43dd40b3c333c080301737c300f02d80d02c1c0710f241cddd80a0b060710f487376e19c43ccb735cdba60120847c1be55c7364466f951211c5735f600b00b02401b99d581cd3b83a06e67520b5433241cd1b866e674c2ca33487344466dad588408e172811e1108dcccb715ccf48c0,0x1,0x1,0x1745c0c059200e400601680fc08c0c3a00230c36002105a01ab7574540c016069b4181da0180c0581a270c1744f180c3200230c2e00210c2a00183957444301580666c3070305d0d31930084644018355c742c4158060d51211c0280700c070181c8c1c8c1211c0501c06070307360cb73381c8c1211c141cd832dcf832dc7162102231c25cefe420,0x1,0x700c073181c8c1211c574dc0c021a0069c6180c56002d821a0068bd974d7180c5200230c4e00210c4a001895574cdd808700666d8a1d3130c4600210c420018395c74bc430f80060e51119c2700a01c0301c060723072304847014070181c0c0a2d87373380e408c4e084705028b61cd1c0f80a0cc1808717c0844b0230506099cf5e3e0,0x700c0700c073181c8c1211c5c030128321812830304a0cc6032c0230c900844a0c528321812830c4ec02101d00c4cb004112831324021128314a00800c070181c06073181c8c1211c5c0607130588408c5c411c448471700c0703073602b00b4a0cd281360cb7372e1cccb737298162102317104711211c5cd832dcd752ee0c5a001b85c2b00b4a0cd281d47b84d01b85ccb735d471146dfd588408e172811e1108dcccb715d3f4740,0x1,0x70181c8c0e408c4e084715d977180390231382105074e55d950c08202d8308068bd9764f61940689d8a1d9130ac0846701ab75c763c40206add1119c2700a01c0301c060723039023138211c0501c060703028b61cd75ff380e408c4e0841438141682d81c3361c0f80a0cc18041c5f02112c08c140c099cfbe3a0],
#[0x31b8008c31a800843198003bbd7018177b53031880084317800593d71deb1067400593d1211c5c718072304847170307030703070c588408c5c411c448471700c070181c06073181c8c1211c5c0607130588408c5c411c448471700c070307360cb737360cb7372e1cccb735db5a605f02112c0759d71db31050759d1211c576c760282c181d5dd76bee19d59ccb735dabb84d01b9fccb735da71146e2d588408e172811e1108dcccb715d9f4940,0x5e05c60390231382105076755e037180390231382105074ed5e0176031f800b1f5001a2bd21dff30c7a00210c76001ab95c77f4431c8006ae511dfdced0068af32dc5c0280580301c0605df58c0e408c4e084141d8b0501c0605df10c1682d81c2d9d83ce0390231382105030141682d81c2d8b03e0282c18041c5f02112c08c140c099cffe360,0xe408c4e084715e4fa60321800843208003bbd71e4d1077c003bbd1211c5c718072304847171d81618a10c5884086170811611119c271700c070181c06073180e408c4e084717018178c5305f02112c0774571e2f105077451211c5c0301c0c0a2d873735e25d80a0cc181dc1ca1e23b86770773735e1fa605f02112c075b571e1d105075b51211c5786f6028330e401d5dca1e19b82980757773735e15b84d01ba5d6328cca1e0d1146e3d588408305c10113044a37373715e0948c0,0x5e078c0e408c4e084141d9b5797686008202d83080b11401a71d796f61940b2a8069b7487964c2b02119c06bd571e5710081af544795f02069b732dc5c02805e550300502018177e630390231382105076241405e53060677cc305a0b6070b67617380e408c4e0841418141682d81c2d8b03e0282c1808717c0844b0230506099d01e360,0xe408c4e084141d3d43f00798c305a0b6070b674f75e63d80a0b060745f596007984c5f02112c0745d71e611050745d11e61d9d17c72802c3f009700a01797c0c0141dfb060141e558c0e408c4e084141d8d05019e55060677ec305a0b6070b67637380e408c4e084142141682d81c2d8b03e0282c182717c0844b023050899d09e320,0x5f02112c075f571e97105075f51211c57a55b80c8e000c39d30b28cd21e8f10c8a000b47562102385ca047844237332dc5c5c0301c060701817a17180e408c4e084141e3b5c0605e814c17c0844b01dd75c79fc4141dd7448471700c05e7b0c1682d81c2d9e39d79e760282c181dd5d21e77b86775732dcd79d69817c0844b01d735c79cc4141d734484715e71d80a0b06075c74879bee19d71ccb735e6db84d01babd30b28cd21e671146ea5588408e172811e1108dcccb715e654740,0x1,0x1,0x1,0x1,0x1,0x5e998300c9e0020c0c9a003a0183258008c59a00f818c92002d6680178b80e0008,0x5e9b8300caa0020c0ca6003201859200d82c328800b592005f9e03801c,0x1,0x15083028418088c7197a76058014,0x2420c1210602231c632d7a8603801c],
#[0x1,0x19806018808305a0b60707a775807ec008c32f8005f9c41f90025005032e800b60cb60020c0cb20017bdb12480170041f700230cae0017e502a0068,0x66018062020c1682d81c2d9e9fce01fb001803081f900220140cd6002d8334800b333800be0cca002ccc60017c1281f700180190cc20017c101e0078,0x1f08c6c119e991406a02d80e80b1980be0440b3701a0d70b40c10fc08c51a9f251a0d01e0058,0x2231c11c57b44302080b60c201a636541ecdd86501a636287b34c2b03046701ae9421ecf10081ae95c6709c85015083028b61cdcd7b150c033b800b60cea00333398006307541ec1d8338800cccde0018c1ca1ec130608019e33022317b0f336800630773701c070302102d838cd50cd502361cca33284b8737372b81c1023108411c5c117ab7a19900cc88801d39c8407aaee087801d39ce38d507a976164074e778ca1ea55146efd704088c7097a978140,0x1,0x1,0x1,0x17bce0c033f8008303c401a33183c401a75180b01ef10300581a75060768083016068cc305ef1c60562006244c33e8008433d80061050b01eed0c0560199f0c0e20c17bbcc64c0211910061055eed10560183d4484700a01620c033c8008300b010602c062c22a00b0b0080701c060388307360cb73381e0c22600840b008141cd81a0b38be0cb71c1211c31c25ed7e3a0,0x5f078300804008301ff00390060f100ec0b07f400b3c401abdc2c07c140c0160ec00602160083037c02d809402c581abdd7c1718179006704602c07c0c3056e00b615a802d5980183dc907c07608700b6040183dd210617c0dc518060f732dc0380588301688020c1678010602c0cb08a802c2c040701c0602420c122d832dcce070c22600840b03e01403c0b60340b0702f80a0b060e81c1211c31d8099ed9e4a0,0x1,0x5f278300804008301ff002d81fd002cf1007ac75f2503013603b00180d260020c0d22002d8347800b4d806b075f23e603468006714c5f210c0d16002d8344800b3438006107241f1dd8342800b3418006107484985f1fcd02001841ccb700e01620c02420c121061cb0cb701c0701809083048b60cb73381c31c119c01403c0b60340b0702f80a0b06084071c11380c6d8099edbe460,0x5f378300d4e0020c0d4a002d8351800b212007acf0b01f358300d420020c033400b6039c00b7d807acf5f354300d3e002d834e800b34d8006247241f33d834c800b34b8006247487cce20178019c1447cc734a800624732dc5c0280588301688020c1678010602c0cb08a802c2c040701c0602420c122d832dcce0660319b008469808c01403c0b60340b0702f80a0b06084070b0846980c698099ee1e420,0x365800830364800b60d8e002cd8a0008cddc8300d860020c0d82002d835f800b22e00cc8b80120c02050020c055802d820402d9833660610c035e800b60d76002cd72003335b8004d835a800b359800ccd62000898674033674033357800b67403367401420c02420c122d832dcd610c0195002d8356800b20300335a2004d8355800b52600cd678008180b031c0b03322a00b0b0330b0280301c0c1582d8520b543324136130b28cd212e1cccb73729817d1443548006f5d67401f431169801bd742c0c108b803122e007cff619900b2220075375607cf6e087801d4dd482d50cc907ceee164075374c2ca33487cec451bd75c119831660411c5cdcccb715f394ac0,0x1,0x1508302841872c7197dadc6013e030c60c0210081eb157da4302080b60c201a336541f65d86501a336287d94c2b02119c06b055f6710081abd4446709c0280588301508302841872c73701c0701815083028b61cd5c0ce06580c66c0211a602700500f02d80d03307013e0283306084070b0846980c698099ee3e360],
#[0x7030388307061c1871c601c3048471703070303883070c1211c5c11c448471720c0388307360cb73710c07360682ce33384d832dcdc1871c7332dcdc0301c0c1cd81a0b38cce1360cb7372e1cccb737f02980b0846e4057e1c45a6006fad1211c57e0f619900b2220075b75f81b821e00759f1a0b38cce1f7db85901d67ccb735f7d1146f751211c5c11e1108dcccb715f7146c0,0x16c8020c16b801f6f185fd5b16a802da601f6fd7f4e86008202d83080b11401a75c907f3f61940b2a8069d7487f3cc2b02119c06bf55fd110081af9447f3702069d732dc5c02805fcb83016c8020c16b801f5f185fc9b16a802da601f5f07017f1c18062020c1682d81c2d9b03381960319b008469809c01403c0b60340b0702f80a0b06074070b0846980c678099ee7e3a0,0x1860319b008469807c9d0b01fdd0c03c0b60340b0701ef3c907f6f60282c181ef3d21fdb30b08467c9d5fdd119f07447f6767bcf32dc5c02805fd783016c8020c16b801f611869807f2ec5aa00b69807d841c067f2c18062020c1682d81c2da703381960319b008469809c01403c0b60340b0702f80a0b06094070b0846d80c678099ee9e320,0xdba00210db60008cd58034436c8003bf522600840b0310b02007d866401d7d62102d838306540436130628800c436b8003bf51211c5c11611119c271720c05420c0a2d873735ff94300daa002d8369800ccda2001fa7c80c007fd760d9e00333668007e9f526004180b01ff771a601fa7c2c0cc2c0cc2c0a00c05ff70c03c0b60340cc1c07e9f541ff5d80a0cc181fa7ca1ff5b867e9f73735ff1a602c2119f5157fbc45a6006fc522600840b0310b01fe9d86640332220075df2101fedb821e0075df3830d50cd507f8ee164075df4c328cca1fe31146fc51211c5c113044a37373715fdf4840,0x1,0x1,0x1,0x1,0x1,0x1c0605420c0a3061c8c1119c2600f80a0008,0x1c060388307061c8c1211805602801c,0x15083028c187230446709806e02801c,0x1,0x6e01801c0830060b61b8da00fce0232008c7607a7d301a80b603a038c66028f811038cdc0683dc2d01aa53851a0f01e0078,0x1b806007020c01838f8680473808c80231d821147a74501a80e3e066020c0dc06845c2d0210fc08c51aa302a0068,0x7020c0182d86e36804d1c01a80b603a038c66028f811038cdc0684dc2d0210fc08c51aa7251a1301e0068],
#[0x1,0x1,0x1,0x1c060388307061c8c1211c580f40c016069e4181da020c0581a370c180ef181588023076c00841d90018b7580e430158066ac3038830603731930084644018675c80d441580619d1211c828070180e20c1c1872304847014070180e20c1cd832dcce0723048470507360682ce2f832dc7162102231c2601fe420,0x70180e20c1c18706181a40c0160cc00602160083037c033602500b1606b1f6067c605e4019d71860650c15b8033615a802d5980186bce2063d821c02d810061af70618185c5180619f32dc838070180e20c1c1870c1211c0501c060388307360cb73381c3048470507360682ce2f832dc7048470c4b009a021e420,0x1,0x70181c8c1c8c1211c582640c037403f00180dc60018ec0dd0068ed9825f1806dc008c1b5002106cc0062ed6095ec13e8019ad660934c0dc200210dbe00186b5c823c44fa0061ad1119c2720a01c06070307061c8c1211c0501c06070307361cdcce0723048470507361cdcf8735301c120847c2318f009a023e3e0,0x73181c8c1211c582e40c03cc03f03d80dd6002cf300690760b7c603748008c3738008437280062f560b5a601bd002106ec0061b5720b1106e40061b5120b1d46019abccb71720a01c060388307061c8c1211c0501c060388307360cb73381c8c1211c1414c0d86302ce82f81c2d9f01c120847c2318f009a025e3a0,0x1,0x3883070602231c3183660c02160083037c033602500b1607ae760d743007ac00cd81e9002c79c0062ef3883576079400b1e30018bbd8354c1aa00675cc088c60d3c7840062df32dc838070180e20c1c18088c7047014070180e20c1cd832dcce0088c7047601419303618c0b3a0be070b66c070483047c2318f009a027e3e0,0x1,0x70180e20c1c1872304847160f571804f808c60c0210081eb9583cc302080e360c201a3b63883c76194068ed983c4c2b02119c06b1d720ed10081ac74446709c828070180e20c1c1872304847014070180e20c1cd873760ce03e08c2c211be01418f03618c0cce813e070cd9b01c120847c23193009a029e3e0,0xe1200230e0e00210e0a000f17584cc301ed000c3f0c0e20c1c3162102317104711211c5c718075808c3d021190c590c0c190c0c12820c190c30c70084660c5d6010464313d021190c590907180723048471703070303883070c588408c5c411c448471700c070307360682ce33384d832dcdcb87332dcd843e980b40843f01f8d5c8434451f8d448471610bd81d402c3900789f6109b8298076e71a0b38cce2105b851db9ccb7361051147095588408e172811e1108dcccb7160fd49c0,0x1c0607230723048471614b71800fd00230e26002103b007aed6149ec0e22002ce1e001a3fd851d30386800843858006b2572143103b006b2512143c081a37ccb71720a01c06070307061c8c1211c0501c06070306135d81c2dbe0ce03e08c2c211be01418b03618c0b3a0cf81c2d9f01c120847c23193009a02be3a0,0x3908008c38f8008438e80023d57018186353038d8008438c800594d7218b10e2e00165344847171c6004e802304d80210a40c4a40cec0a40c6290184c0e2a002103fc00c44e801042903113600218a40608a40c4a40d0718072304847170307030703070c588408c5c411c448471700c070302902d87373736185bf37402117ca4085b6e1a117dcdcd85a6980b40843f01f915c859c451f914484716165d81d401e29c7d40077072902163b8298077077373615fb851dbdd6329033290215711470a5588408305c10113044a3737371615348c0,0x72304847161b7a60396800843958003bc5721b510e52000ef144847171c6008f802308e80211a40c5a40e2980e4e00210e4a003123e00411a40c48e8028da40cc8d802da406169031690241c601c8c1211c5c0c1c0c0e20c1c3162102317104711211c5c0301868c303cc02119d80e80b1980640d6d801b0360440b370190369021a1b86846732dcd867e980b40843f01f935c8674451f93448471619bd8391800b2080770f6902195b82980770f1a0b38e35b600864ee14770f32de3690219311470ad588408e172811e1108dcccb7161914840],
#[0xe20c1c1872304847161c9a1802080cd83080b11401a7dce21c7d86502caa01a7dd871cc2b02119c06c05721c310081b0144870f02069e732dc5c828070180e20c1c1872304847014061bb0603a0830684e76070b6f83380f8230b0846f805062c0d86302ce82f81c2da301c120847c23193009a02de3a0,0x1,0x6872c180e820c1a14dd81c2da0f7d877f180f8230b0836cc61dd0c18303618c0b3a0826f38876f6070b6826f61db3048206b3022318767680ff32dc838070180e20c1c18088c7044e00501a1bd0603a0830684ef6070b6d83380f8230b0c11be01418b03618c0b3a0be070b67c070483047c23193009a02fe3a0,0x188b43039f8003bc760e7a002ce76001653ce222bd839c800b39b800594f622bb8684bf32dcdcc607061888f60e6a002ce66000eefd8886e0e6200164fc682ce33388876e0e5e00164fccb737061c71cccb7371c601c3048471703070303883070c1211c5c11c448471700c061ff0c19b03618c0b3a085f73887f76070b685f761fdb86848732dcd87e6980b40843f01fb3587dc451faf44847161f3d81d402c3900790f61f1b8298077771a0b38cce21edb851dddccb7361ed11471251211c5c11e1108dcccb7161e14ac0,0x1a1cd0603a0853fb01c2da0f9d88f7180f8230b08468375623bec18c0b3a0827762394c048211f081b57223511a06d4488d76810732dc5c828070181c0c188bc60f8230b0846580140686fc180e83030684f76070b6d83380f8230b08460c01418703618c0b3a0cf81c2d9f01c120847c23197009a031e360,0x189dfb80e86000c3fccb736273a602d0210fc07f15722711147f151211c589be880e82000b49562102385ca047844237332dc5c5c71807230484717030703038830625d3048211f088357225b11a20d448471700c062570c19703618c0b3a0860f3889576070b6860f6255b86849732dcd8946980b40843f01fb75c893c451fb7448471624dd81d402c39007917624bb82980778f1a0b38cce2247b851de3ccb7362471147135588408e172811e1108dcccb71623f4740,0xe820c1a151d81c2da0fbd8a050c06f83618c0b3a0827f3889ff6070b6827f627f3048211f081bd7227b11a06f4489ef6810f32dc5c828062790603a0830688cc60f8230b084658014068704180e820c1a141d81c2db60ce03e08c2c21183005061c0d86302ce82f81c2da301c120847c23197009a033e360,0x686e760e9e002c41c0023d7388b1760e9a002ce960008f5d8b16e0e92000f17ccb7362c13b007500b0e401e51d8afee0e8e000eefc682ce33388aeee0e8a000eefccb7370c70c088c737332dcdc7180088c7047162ab0c1a2630c0e20c18aa4c120c11f08845088a9c46884570471700c062a10c19703618c0b3a0861f388a7f6070b6861f629fb8684a732dcd8a6e980b40c10fc07eed088a64451fbb5c11c58a57607500b0e401e49d8a4ee0a601de7c682ce33388a3ee14779f32dcd8a3c451c515c1023108411c5cdcccb7162834a40,0x1,0x10830060108100c070181603048418088c718cb62c700e0028,0x7018108188c0f7008c3d402110831420a00c070181e030420c0c10828c6072304847170307030703070c588408c5c411c448471720601c06042062303dc0230f50084420c508280301c060780c10833614900b420cd08043181c8c1211c5c0c1cd832dcdcd832dcdc3162102385ca047844237332dc58b3d660,0x701810818060420200c063350c0f300b60eae002c86801cc3d8ccf6039400b37401cbfd0a80232fb816072ff52402d0833420200c06331d83aa800b3a980072ff488cbee14b801cbfccb7372e1cd30b28cd212e1cccb7371c601c8c1211c5c060420e13020f0021083400c4f70041108313d402110831420500301c0c122d832dcd30d83a8800b20b003342a004b8420cd4900b420cd0814298162102317104711211c5cd84c2ca33484b87332dcdcb878d30b28cd22811c562102385ca047844237332dc5c58c06ac0,0x700601c03018ce618090803060f8230b0461d02c50c5a2cb00a0028,0x1cc603ec0230f9008471700c072180a2d8719cc6039023138211c58d9dd802822f56288d94c5f02112c08be57236310508be51119c271720601c06072303ec0230f9008471700c070181c0c0a2d8737373180e408c4e08471703028b61cdcd8d176028330608b77288d0cc5f02112c08b8d7233f10508b8d1233fda2dddcdc58cfd620,0x21b00230864008421700172758f2e98085400842130016ff5c8f2442110016ff448471700c072181c0c1ca60588408c5c411c448471721818ee441a1001cbf562102317104711211c5c718072304847170181c4c162102317104711211c5c0301c0c1cd832dcdcd832dcdcb87332dcdca60588408c5c411c4484717360cb7372e1cccb736385b8142319ccb73638111a313562102385ca047844237332dc5c58ddea40,0x1c8c1211c570a6022100210d603121f001047703121d00211dc0c5dc09003019800c07701a0a60588408c5c411c4484714702881dc0c488400843580c487c00411dc0c48740084770317700d01a60162102317104711211c5c060711071588408c5c411c448471700c0736130b28cd212e1cccb7372e1cd30b28cd212e1cccb7372881c562102317104711211c5cb8734c2ca33484b87332dcdcb878d30b28cd22811c562102385ca047844237332dc5c58f36e40],
#[0x642fc603ec0230f9008403402375508242d718039023138210508dd5642d7600a0b0608bef4890acc5f02112c08bfd7242910508bfd12429da2fbccb7171588180701810824218c0fb008c3e402100d008d7d420200c070181907c30225002d8223002c91802355d08241bc6039023138210508d7d641d0c1682d81c2da355d906f60282c1822e5d22419317c0844b022e95c905c41422e944905f68b9732dc5905d5e0,0xe408c4e084716465a603b3800843b28005c9d3dc0246310ec60017274f50084420c508246169803b0800843af8005c9d7246310eba00172744847171d81618a245b104500730d5884086170811611119c27171c600e408c4e08471701810824514c16f802116e8023b14f70091244034023b14f50084420c5081400c0703028b61cdcd912f60eb600333ac8008e8720b002445b8246008e87420cd083342091069817c0844b023b15c912441423b14484716447d80a0cc1823a1ca2445b868e8773736441b8142323d6328cca243911a31d5621020c1704044c1128dcdcdc5c590ce9c0,0x588408c5c411c44847172980efe00210efa00313bd800410fd00c4ef200210fd00c4fd0021a6013b008407403132c01044a0c4c900844a0c52832180ff00922443bb80090253ba800843b9800c4ee2001043fc0313b7800843fc0313fc00206980588408c5c411c448471701810824894400d00902520f0021083400c4f70041108313d402110831420500301cd832dcd9216e0eda0023f7ced6002cff00ccff0091eee0918023f7d4900b420cd0832e0fd00cced2002cfd00ccfd0091d6880509025588408c5c411c448471647fb868fdf32dcdcb84a0cc2b00b4a0cd2808b87332dcdc11c562102385ca047844237332dc5c591a6f40,0x64318c0fb008c3e402100d008dbd67c024a3a1805a0b6070b68dbf64a3d80a0b0608bf72290024a1316f802116e8022fd5c92844034022fd44928768bf7227002d9f00971649f818003400806064258c0fb008c3e402100d008d5d67c00803019274181a4210c089400b6088c00b246008d7767c0249bc6039023138210508d75649b0c1682d81c2da357d926760282c1822e7c8a400925cc5be00845ba008b9d72497100d008b9d12497da2e7c89c00b67c025925d5e0,0x1,0x1,0x1,0x1,0x2420c123061c8c1118cb7164a580a0008,0x1,0x1a4a506022b0020c0b202d81e0b5201bce0232008c7607a8d301a80b603a02c6602f81102cdc0686dc2d01aab3851a1b01e0078,0x1a4a706022b0020c0b202d81e080775808c80231d821147a84501a80b603a020c04406876c2d0210fc08c51aa902a0068,0x1,0x1,0x1,0x1],
#[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1f8203009810180e20c1c1872304847158018022d00203015280101812820c190c1875808c3d02119080a01f8203009810180e20c1c1872304847805002202c6007808c0680842502ca01902305c0842a020507360682ce2f832dc7162102231c264a9e1e0,0xc080c06c10180e20c1c1870616006000c080c06c10180e20c1c1872c32d600e000c080c06c10180e20c1c1870c1211c05003e02c6044383047008403028ca078316c0846c08141cd81a0b38be0cb71c1211c311809a4abe160,0x1,0x1f8203009810181c8c1c8c1211c5e00600f060020300f020008060290188c04e802304d80118a40c2290202807e080c026020181c0c1c1872304847e005011e02c6046808c4580846b80b2811202310e0211aa0320140a40b61cdcf8570337400a07048211f08c63809a4ade1a0,0x7e080c0260b181c8c1211c56006008c40080c022f002c6023e008c23a004623600b69031690202807e080c02604060388307061c8c12114c005011e02c6046808c4580846b80b2811202310e0211aa00e0140f300640d80e80b1980be0440b3702e07048211f08c63809a4afe160,0x1,0x4780b1811a02311600d00c2500f031811202310e00d00c2a0700c19c3618c0b3a0683387836070b66835300c12034030223193e7692df32d600e0094080c02a040603883070602231c115c005011e02c6046808c4580c11ae0132811202310e03046a80240141ac3618c0b3a0be070b6781c120c11f08c65809a4b1e320],
#[0x3e02c60440c0600c010c604c061b0a0307360682ce33384d832dcdc1871c7332dcdc03003e02c6044383047008403031030043181e0c5b0211b0c5b0a03070303883070c1211c5c11c44847173181c30f0a002103e0310f804a605380844431442c040303111c02100c0c40c0282980484716c046c315b0211b0c5b0d0d832dcdcb838cc682ce333822e1cccb73704711211c5c11e1108dcccb7164fd4640,0x4780b1811a0231160211ae024d55f8253fc6044808c4380846a80935526094ffb06302ce824e7d950d30120847c24d55c94fc4693551253fda4b9ccb71653f028024c02030106024f50607030653b183e08c2c2119b001404780b1811a0231160211ae02ca044808c4380846a801401419c3618c0b3a0cf81c2d9e07048211f08c67809a4b3e360,0xf2e002c603ca8008c3c9800843c880074048c4007c0c603c78008c3c6800843c580074048bc007c0a603c4800843c380074048f801f0043cc01d0123a00236903323600b69031690316901b000c04780b1811a0231160211ae01d017e07c0c6044808c4380846a80740498080c1c0c0e20c18c03048211f07405c7c0119d011211c5e3181a9008c69c0211a500c422012981a3008468403107804100c0c41a0210940e17e010a6000c0210360311901046c31170210a838498243608d802da4030da4010b838cc682ce0c35b60050b87332d30da40a0471588408e172811e1108dcccb7165454740,0x1,0x1,0x1,0x3020301b0c0602420c121061cb0cb73700600f3200203010a0301815e8020c16f004186432c1f02d904038003020301b0c0602420c121061cb0cb701c00f80b18110c3047008403013281c316c0846c255d1406a02d80e80b1980be0440b37024bb7048470c655b2524bbe1e0,0x1,0x11080c0701809083048b60cb73700600a202030198180602050020c055801261983188100b660200e011080c0580602420c121061cb0cb701c073180a2023110c11104ca06608c704656d1406a02d80e80b1980be0440b37024bd71f011360231a55d2524bde1a0,0x720c02420c122d832dcdc01805d01883008d4008302330012618f00c654200b5d0115d0100a01c0301b0c0602420c121061cb0cb7c01c03ce800b180f3600231ab008440400e0ca06340020314f802114e80256f1406a02d80e80b1980be0440b37024c370b40843f006031a55f2524c3e160,0x1,0x24a00b1807602c0c6ac02110100a810303c3181ac0c3bc02105e02a05b09654301a80b603a024d56542593d811024d5628980c2c211aa057c01195011119c2700a000c080c06c30181508302841872c736c01c024a00b1807602c0c6ac0211010090ca06b030ef0084178095cc501a80b603a018c66008f811018cdc0932dc2c2118e031a5612524cbe360,0x24a00b0e606ac021101001405101c0e603bc02105e00501659f0c06a02d80e80b1980934f24259dd81102cdc0934f48ac088694044966f524d3ccb71700a011080c05c018062020c1680406130b070b6b007009280331807601c0c6ac0211010050ca067030ef0084178095dc501a80b603a02c6602f81102cdc09335c2c2118e031a5632524cde320,0x18f00845d0315d025bf4300f4e002d83d2800b3d180094e72350025b9d83d0800b3cf80094e72330008885d03163c025bbd8b0094e754200b5d0115d0185740500301b0b181c1873181c186c25bb0c06a02d80e80b198094e72425b9d81102cdc094e74841865bb71494e732dcd631817404316c0846c1854d8008a601211615d0104711211c5629818f00845d01857402046c315b0211b03054d8024361e40b2100c356010b83830d482d50cc9050b84c34c2ca33481011c44844c15d02811e1108dcccb7165a14540,0x1,0x1c01804420301601809083048418088c718cb65c300e0028],
#[0x1c01804420301c0605420c0a0c060f8230b01064c09a5c300a0028,0x11080c070180e20c1c0c197d40c05c200cc6023f002308f4008423b00251751097cf1818d008c239002108dc00945d65f30c058254d0c0e20c197c4c1ba00844d809425725ef105825094484717006011080c070180e20c1cd832dcdc0301cc6003c02314e021110c5104c6072304847170307360682ce33384d832dcdc3162102385ca047844237332dc59745660,0x4420301c0602420c122d832dcd986c0c0243000c31809040096ac611098671805825ab1866190c08202d83080b11402509c90985761940b2a80942748418661770082509ccb737006011080c0701809083048b60cb73700c07318110c314e021110c51023181c30484715f00300f02d80d02c1c0340c903c0d80a0b060340d228304847170458442c0d8d0332dc597ed660,0x700c04420301991c3065402d83d8800b3d780072c7242645d83d6800b4be0072c7489916e0f601cb1ccb73700c064300c0658080c06430306902d83d5800b3d4800cd5e80136041400b290335bc012e190cc7c0b6433640400c0700c04420301c0c1582d8520b543324136130b28cd212e1cccb7373181c8c1211c5ca6024e0084220c40f0041110c54e021110c5102298162102317104711211c5cd87902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c598869c0,0x700c04420301c06070181c0301cc6003c02314e021110c5104c6072304847170181c4c162102317104711211c5c0301c03011080c0703048b60cb73736130b28cd212e1cccb7373181c8c1211c5ca6024e0084220c40f0041110c54e021110c5102298162102317104711211c5cd84c2ca33484b87332dcdcb858d30b28cd2070046340562102385ca047844237332dc5c5992e6c0,0x1c0180668b830062020c16838183e08c2c2861c2db85a5c700a0028,0x720c02420c122d832dcd9acf8c03e08008c3df80096d4c66b14300f7a002d83dd800b3dc800945f2426add83db800b3da800945f489ab4c2b025ab3022319abf3d9800945f32dcdc0180700c0701809083048b60cb73700c0731802231c11c5cc60088c7047166950c03c0b60340b07025e1c909a4760282c1825e1d2269130483047c260742269311a60759a4f6978732dc59a3d620,0x19b9d0c03ee800b60fb6002cfb2001723c909b9760fae002cfaa001723d226e5b83e98005c8f32dcdce3010a030610a0184300fa2002d83e7800b3e6800ccf96001360f92002cf8e00333e280020610a031c4280ccf86002d0a0334280500301c0301c0301c0c1582d8520b543324136130b28cd212e1cccb7373181c3091400844280c50a01298048471704711211c5ca601211c59b1c41ad002633491400844280c50a026c3d802c02c090099875609afee0e82661d482d50cc909af6e1a661d30b28cd226bd11a6334484717047844237332dc5c59ae68c0,0x2420c122d832dcd9bf68600fde002d83f6800b3f580094672426fbd83f4800b3f38009467489becc3f2800843f180096cd726f910fc20025b3449be73ef800946732dc5c5c01804420301c0602420c122d832dcdc03019bbf181af008c6b4021076026a15109bb7180f8230b08469a8566ed0c03c0b60340b07025e3c909baf60282c1825e3d226eb3048211f0982d726e911a60b449ba76978f32dc59ba55e0,0x560b61482d50cc904d84c2ca33484b87332dcde2860100a002d8401800b400800ccffe001360ffa002cff600333fc800a0c124030c3fb8008c1240331240333fa800b12403312400400c0700c04420301c0c1582d8520b543324136130b28cd212e1cccb737b03180fe600231708026d510fe200263744900cc0a605c600c1097803901220ec0109680390144181091c00c491c00ac0a60120c109580390108ec0109480390158104900c449009c27600b00b02402665d582707b83a09997520b5433242705b8699974c2ca33489c144698dd70408c4210471737332dc5c59c06840,0x1d8080c069a3418062020c16838183e08c2c2861c2db85a5c900a0028,0x69bff181af008c6b4021076026b55109cdf180f8230b08469ad567370c03c0b6034097dd9509cd7602825f76289cd4c120847c261d5c9ccc4698751119c2717006011080c0701815083028b61cdcdbc00301a6f3c606bc0231ad00841d809a95442727c603e08c2c211a6a559c9c300f02d80d03307025e7d509c97602833060979f289c94c120847c260f5c9c8446983d12721da5e7dcdc59c855e0,0x3e08c2c211a71f59db69810220021101e00172340f009dac44068005c8d5380844431442769a60405800844048005c8d7276b1100e0017234484717030703038830676511970072c5588408c5c411c448471700c0700c04420301c0c1cd81a0b38cce1360cb7372e1cccb737703180f8230b0846c4059d369817180210188026db40f009d2c41d809b6d5380844431442749a60120847c26db5c9d2c469b6d1211c59d27600b00b0240266fd9d1ee0e8266bc682ce33389d0ee1a66bccb73674311a63d562102385ca047844237332dc5c59ce6a40,0x1af008c6b4021076026b759e0d0c00f02d80d02c1c097e7242781d80a0b06097e7489e04c120847c261f5c9dfc46987d1277fda5f9ccb7171700601c03019de418062020c1682d81c2da72fd9ddc0c069bd7181af008c6b4021076026a959dd7180f8230b08469a9d67730c03c0b60340b07025ebc909dc760282c1825ebd227713048211f098457276f11a611449dbf697af32dc59dbd5a0,0x2c02c09009a275609e8ee0e82689d482d50cc909e86e1a689d30b28cd227a111a649562102385ca047844237332dc5c5c0301c03011080c07b00300f02d80d02c1c0d40c90dc0d80a0b060d40d23702e1b50332dcd9e57180f8230b08469c656793a605c60084062009b8503c027911076026e154e021110c5109e3e98048211f09b857279111a6e1448471678fd802c02c090099cf5609e2ee0e82673d482d50cc909e26e1a673d30b28cd2278911a641562102385ca047844237332dc5c59e166c0,0x1],
#[0x58018025020300a810181603048418088c718cb67a700e0028,0x1b0018024c020301060140181c0c0a0c060f8230b01064c09a7a700a0028,0x7e080c02604060723072304847167d5030170802c6023f002308f4008423b00250f5f827cfc6063402308e4008423700250f49827cf0c05825510c1c0c19f44c1ba00844d80943d727cf1058250f4484715801807e080c0260406072307230484716c00c00880b1801e02301a0210940e17e0a31806408c170210a8384980200c1cd832dcdcd832dcdc3162102385ca047844237332dc59ed56e0,0x3020301b04060723070619fec0c0243002c602410025ad1803027f7c6016096b461b09fdc302080b60c202c4500944f67f9d86502caa0250fd210619fddc020943f32dcd6006000c080c06c10181c8c1c3048471700c00f80b18110e0c11c02100c0c40c010c6078316c0846c316c280c122d832dcd5c0d80a0b060140d228304847170458440c0d850332dc59f6d5e0,0x416800b181056002310520021104e001cb95f8281dc604128008c4118008459a0072e52604060681f4c10420021103e001cb95ca0744168072e51211c5600c040e800b181036002310320021102e003122d00131817408c40a80084409800c552800806064313031c02119831758041190c4f40846431640803002202c6007808c068084250317e04c601902305c0842a0c498080607130588408c5c411c4484716813c60262008c5d600845d20099550880a02698173802109780265541e02809109680265541a0210940e17e0a00e9817280210958026554640a0244252009955170210a8384983436130b28cd212e1cccb7372e1634c2ca3348a014452655562102385ca047844237332dc5c5a006e40,0x1a0840600930080c04180a21816838183e08c2c2861c2db85a7ab00a0028,0x7e080c0260b181c8c1211c5a0ec0c041f800b18107a00231076002110720025135f82837c6041b8008c41a80084419800944d260a0ddd8194095458a2839310620021105e0025135ca0dc421a00944d1119c2715801807e080c026040607230723048471682f03011e02c6046808c4580846b80e405f83b031811202310e0211aa03901260500c0a2d873736829d80a0cc1827c3ca28273048211f0e405cec011b90112823da7c3dcdc5a08d6a0,0x42b800b1810aa002310a6002110a20016f35f8285bc6021b0023086400842170016f3498285ba602150021084c005bcd7285b10844005bcd1211c5600c0427800b18109a002310960021109200314238004c601a30023108a002110860031420800221812830c4ec02101d00c4cb004112831324021128314a0200c00880b1801e02301a0210940c5f8131806408c170210a83126020181c4c162102317104711211c5a147180988023175802117480265b42202847a605ce008425e00996d0780a11c425a00996d068084250385f82841a605ca008425600996d1902847109480265b45c0842a0e1260d0d832dcdec0b87680d40c2b00b4a0cd283302e1b50332dcda12445265b562102385ca047844237332dc5c5a0fedc0,0x930080c041809eb4181a8210c16838183e08c2c2861c2db85a7ad00a0028,0x11e02c6046808c45809ff4c2502871c6044808c43809ff4c2a0ac00c1682d81c2dad036873d80a0b0609f5f48a1bcc1209ff4c088c6871da7d7ccb7358018025020300a810181c8c02231c11c5a1940c04780b1811a02311603046b809fb52502861c6044808c4380c11aa027ed4a82300305a0b6070b6940da18f60282c1827c9d2285f30483047c27ed42286111a7ed5a18769f2732dc5a1755a0,0x262009a24603e02c6044381803028c6078186c289dd842e800b42d8005bcf48a286e10b20016f3ccb73689fb823c01cb9d30b28cd2081871c7332dcdc03003e02c604418304700840303103028c6058316c0846c316c0806071301211c5c11c4484716889c6026200c3175802117480267f43e02887a605ce008425e0099fd4428871096802679447008403031030287fa605ca00842560099fd6887109480267956c0846c316c170360282c182103488c0b86840ccb736883b86a05f4c2ca3348a1e44526794484717047844237332dc5c5a1d6840,0x11e02c6046808c4580846b809ffd7e0a2c71811202310e0211aa027ff49828b17600a0b0609f6748a2ccc120847c27ff5ca2c4469ffd128b1da7d9ccb717168af018024c020301060286b06068ad8c0f8230b0846a1ad68ab03011e02c6046808c4580846b809fc57e0a2971811202310e0211aa027f149828a50c1682d81c2da833da2a760282c1827cbd228a73048211f09fc5728a511a7f144a29769f2f32dc5a2955e0,0x1,0x25402018025020300a8301809083048418088c718cb7370030025402018025020300a8301809083048418088c718cb7168b54b0,0x9240080600930080c04180500605420c0a1c060f8230b05065c098417c00300249002018024c0203010602401815083028b0183e08c2c2419cd705a8b74b0,0x6e4020301b700b181b5008c6cc02109500c5b100403002202c6007808c068084250317e04c601902305c0842a0c498280c1c0c0e20c1c3162102317104711211c53001806e4020301b700b181b5008c6cc02109500e16c402803002202c6007808c068084250385f828c601902305c0842a0e1260900c1cd81a0b38cce1360cb7370c588408e172811e1108dcccb717168c9ea0],
#[0x177802030176802c606480c1826600403003e02c604430600c04c607061b0980300f02d80d02c1c0683241e0d80a0b06068348418660719a0ccb7370060177802030176802c606480c310be0021099803126600200c00f80b18110c304700840303103008c6070c5b0211b0c5b0b80300f02d80d02c1c0683241e0d80a0b06068348a0c1211c5c11611160d9a0ccb717168e3da0,0x1c0300338020300f0c0301920100c0700c04420301a4676093400b45a008f87560a45ee092c008f87520b5433242915b815808f874c2ca33484b87332dcdc0301cc604358008c434800840ce00c4338013180d7008c3a80843c313c329810ce002110ca003143180041192031430800846480c5920043181c8c1211c5ca6024e0084220c40f0041110c54e021110c5102298162102317104711211c5cd87902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5a3e67c0,0x457800b18115a00231156002111520023e15b900a4d718114e0023114a002111460023e15b700a4d69811420021113e0023e15b500a4d4444e8008f856cc02109500c5b100a4cf181136002311320021112e0023e142202935a6044a800844498008f850780a4d444488008f85068084250317e0a4ce98111e0021111a0023e14640a4d444458008f85170210a83126020181a4dd1051808f85588408c5c411c4484715b000c0444800b18110e0023110a002111060005016e400703181102002310fe002110fa0005016dc007029810f6002110f20005016d400700443b8001405b300842540385b100d831810ea002310e6002110e200050108801c0a604378008443680014041e00700440400501068084250385f8360a6020a00842060014046401c0105e00501170210a8384983436130b28cd212e1cccb7372e1634c2ca3348f8046140562102385ca047844237332dc5c5a47f240,0x491800b1812420023123e0021123a003852360028c6048c8008c48b8008448a800e1489800a29812220021121e0038521a002811216003852120021120e003148280010c604818008c4808008447f800e147e800a29811f6002111f2003851ee0028111ea003851e6002111e2003147780010a6047680084475800e1474800a04473800e147280084471800c51c2000428811be003851ba002111b6003146c8004111ae003146a80084469800e1468800d0c604678008c46680084465800e1464800a298118e0021118a0038518600281177803851820021117e00316e4004298117a0021117600385172002811768038516e0021116a00316dc00428819203851660021116200316d4010426600c5b300842540385b100d0a6026e008426a00e16a4028103e0385a70084694031088010a2044385a3008468403107804100c0c41a0210940e17e0d0a207840300840d80c4640411b0c45c0842a0e126090b8737902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5a4e79c0,0x1c01803c2018070ec07902c840cd5812e0e33520b54332408b8734c2ca33484b87332dcdcc601902305c0842a0c4981298162102317104711211c5ca604938008418d0031191001040b03118f0021148803149280022880f0c50f8021045803135c01043c313a80843c313c28a6000c0210360311901046c31170210a83126022881c562102317104711211c5ca205840300840d80c4640411b0c45c0842a0e126062e1b437902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5a52edc0,0x1,0x700601c0300a8301809083048418088c718cb73700300700601c0300a8301809083048418088c718cb7169754b0,0x1c8300e20c1c0c1c0300982c6072304847178c601902305c0842a0c498280c1c0c0e20c1c3162102317104711211c5c0180720c0388307360cb73700c0260b181c8c1211c530c601902305c0842a0e1260900c1cd81a0b38cce1360cb7370c588408e172811e1108dcccb71716989e20,0x69ef4301266002d8498800b497800903f2429edd8496800b495800903f48a7b6e125200240fccb73700c0700c0700c069e5d824d002d168023e9d5829e3b824b0023e9d482d50cc90a786e056023e9d30b28cd212e1cccb73700601c4301582d8520b543324136130b28cd212e1cccb7373181c8c1211c5ca60588408c5c411c4484717298162102317104711211c5cd87902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5a6e69c0,0x1a7de060106010181788020c090803060f8230b0461d02c50c5a9855c00c01c018069f1030106010181788020c090803060f8230b0461d02c50c5a97b4b0,0x2420c122d832dcda84dc6009d802309c8029b530a82a110c03c0b60340b07029b1c90a83f60282c1829b1d22a0f317c0a6d4c088c6a11da9b1ccb73700601c83009083048b60cb73700c02a0b1802231c11c5a8071809d802309c803045e600a67d2a0a7fc300f02d80d02c1c0a66f2429fdd80a0b060a66f48a7f4c5f03044b0299f4229ff1050a67d69ffda99bccb717169f9de0,0x1582d8520b543324136130b28cd212e1cccb7371c601c186c2a41d849f800b49e800903f560a8fee127600240fd482d50cc90a8f6e127200240fd30b28cd2081871c7332dcdc0180710c0560b61482d50cc904d84c2ca33484b87332dcdcc6070c5b0211b0c5b04a601211c5c11c4484716a27a6020a008420600a7556a25105e029d156c0846c316c2a21d849b800b49a800a76f560a876e00500a76f520b5433242a1bb81429dbd30b28cd22a1b11a9d14484717047844237332dc5c5a85e940,0x7902c840cd5812e0e33520b54332408b8734c2ca33484b87332dcdc81806580cd84ac800b4ab800cd32012e0d40cd2aa002d2a600334a880022e1960334a7800b4a6800cd2960012e1960334a4800b6580cd9600400601c3b01e40b210335604b838cd482d50cc9022e1cd30b28cd212e1cccb737298162102317104711211c5a97e88128e00296f528a00210a20314a1800411960314a0800846580c59602a59a204d0296f562102317104711211c5a966e14a5877902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5a92ef40,0x276008c27200845e600a6dd260aa04300f02d80d02c1c0a6df24f002a81d80a0b060a6df59600aa04c5f02112c0a6dd72a811050a6dd12a81da9b7c72802c3f00971700601a9f60c05e20083024200b60740b142a0bc3f00a9ec0c04180b180f8230b0846a82d6a7bc60276008c27200845e600a68d260a9e4300f02d80d02c1c0a68f24f002a79d80a0b060a68f59600a9e4c5f02112c0a68d72a791050a68d12a79da9a3c72802c3f009716a77da0,0x6a83006002,0x6ec010060094080c02a0c0602420c1210602231c632dcd6003006ec010060094080c02a0c0602420c1210602231c632dc5c5aa16d0],
#[0x17a8020c1240c0c10300c03002202c6007808c068084250317e04c601902305c0842a0c498280c1c0c0e20c1c3162102317104711211c5cc1805ea0083049033612b6002d0300cd0300c03002202c6007808c068084250385f828c601902305c0842a0e1260900c1cd81a0b38cce1360cb7370c588408e172811e1108dcccb71716a93da0,0x60e00b6182802d818033602004d85fe00b5fa00cd7d8012e10300cd7c802d7b80336ec00400c0700c04420301cd87902c840cd5812e0e33520b54332408b8734c2ca33484b87332dcdb0a18060e00b6182802d818038d808028d85fe00b5fa00e35f600a2e10300e35f200b5ee00cdbb00283181c8c1211c5ca6024e0084220c40f0041110c54e021110c5102298162102317104711211c5cd87902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5aab68c0,0x729809b802109a80316a401040f80c5a7008469403108802288110c5a3008468403107804100c0c41a0210940c5f828a207100c0210360311901046c31170210a83126022881c562102317104711211c5c9d807902c840cd5812e0e33520b54332408b8734c2ca33484b87332dcdca6026e008426a00e16a4028103e0385a70084694031088010a2044385a3008468403107804100c0c41a0210940e17e0d0a207840300840d80c4640411b0c45c0842a0e126090b8737902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5ab46f40,0x734cd800b4cc800e34cb800a2e132a0038d326002d32200334c780010b84c6800e34c5800b4c4800cd30e0012e130a00334c1800b4c0800e34bf800d09b806438d2fa002d2f600334bc8004b84bb800cd2ea002d2e60038d2e200042e12de00334b6800b4b5800e34b4800a2e12ce0038d2ca002d2c600334b08000826e01e34af800b4ae800cd838012e17a803360a00b60600e36020010b8490335fe00b5fa00e35f600a2e10300e35f200b5ee00cdbb00d0a207126e008426a00e16a4028103e0385a70084694031088010a2044385a3008468403107804100c0c41a0210940e17e0d0a207840300840d80c4640411b0c45c0842a0e126090b8737902c840e3560a2e0e38d482d50cc9010b878d30b28cd22811c562102385ca047844237332dc5c5abdf040]]
private def checkBridge (i : ℕ) : Bool :=
  witnessCheck 10 22 (masks10[i]?.getD 0) table11
    (decodeWitnesses 11 permutationTable.word (wordAt bridgeWitnessWords i))
private def checkLocal (i : ℕ) : Bool :=
  witnessCheck 11 26 (table11.word i) table12
    (decodeWitnesses 13 permutationTable.word (wordAt localWitnessWords i))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock0 : checksTree (fun i => checkBridge i = true) 0 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock8 : checksTree (fun i => checkBridge i = true) 8 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock16 : checksTree (fun i => checkBridge i = true) 16 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock24 : checksTree (fun i => checkBridge i = true) 24 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock32 : checksTree (fun i => checkBridge i = true) 32 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock40 : checksTree (fun i => checkBridge i = true) 40 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock48 : checksTree (fun i => checkBridge i = true) 48 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock56 : checksTree (fun i => checkBridge i = true) 56 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock64 : checksTree (fun i => checkBridge i = true) 64 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock72 : checksTree (fun i => checkBridge i = true) 72 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock80 : checksTree (fun i => checkBridge i = true) 80 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock88 : checksTree (fun i => checkBridge i = true) 88 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock96 : checksTree (fun i => checkBridge i = true) 96 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock104 : checksTree (fun i => checkBridge i = true) 104 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock112 : checksTree (fun i => checkBridge i = true) 112 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock120 : checksTree (fun i => checkBridge i = true) 120 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock128 : checksTree (fun i => checkBridge i = true) 128 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock136 : checksTree (fun i => checkBridge i = true) 136 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock144 : checksTree (fun i => checkBridge i = true) 144 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock152 : checksTree (fun i => checkBridge i = true) 152 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock160 : checksTree (fun i => checkBridge i = true) 160 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock168 : checksTree (fun i => checkBridge i = true) 168 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock176 : checksTree (fun i => checkBridge i = true) 176 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock184 : checksTree (fun i => checkBridge i = true) 184 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock192 : checksTree (fun i => checkBridge i = true) 192 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock200 : checksTree (fun i => checkBridge i = true) 200 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock208 : checksTree (fun i => checkBridge i = true) 208 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock216 : checksTree (fun i => checkBridge i = true) 216 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock224 : checksTree (fun i => checkBridge i = true) 224 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock232 : checksTree (fun i => checkBridge i = true) 232 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock240 : checksTree (fun i => checkBridge i = true) 240 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock248 : checksTree (fun i => checkBridge i = true) 248 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem bridgeUpTo256 : checksTree (fun i => checkBridge i = true) 0 8 :=
  ⟨⟨⟨⟨⟨bridgeBlock0, bridgeBlock8⟩, ⟨bridgeBlock16, bridgeBlock24⟩⟩, ⟨⟨bridgeBlock32, bridgeBlock40⟩, ⟨bridgeBlock48, bridgeBlock56⟩⟩⟩, ⟨⟨⟨bridgeBlock64, bridgeBlock72⟩, ⟨bridgeBlock80, bridgeBlock88⟩⟩, ⟨⟨bridgeBlock96, bridgeBlock104⟩, ⟨bridgeBlock112, bridgeBlock120⟩⟩⟩⟩, ⟨⟨⟨⟨bridgeBlock128, bridgeBlock136⟩, ⟨bridgeBlock144, bridgeBlock152⟩⟩, ⟨⟨bridgeBlock160, bridgeBlock168⟩, ⟨bridgeBlock176, bridgeBlock184⟩⟩⟩, ⟨⟨⟨bridgeBlock192, bridgeBlock200⟩, ⟨bridgeBlock208, bridgeBlock216⟩⟩, ⟨⟨bridgeBlock224, bridgeBlock232⟩, ⟨bridgeBlock240, bridgeBlock248⟩⟩⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock256 : checksTree (fun i => checkBridge i = true) 256 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock264 : checksTree (fun i => checkBridge i = true) 264 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock272 : checksTree (fun i => checkBridge i = true) 272 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock280 : checksTree (fun i => checkBridge i = true) 280 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock288 : checksTree (fun i => checkBridge i = true) 288 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock296 : checksTree (fun i => checkBridge i = true) 296 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock304 : checksTree (fun i => checkBridge i = true) 304 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock312 : checksTree (fun i => checkBridge i = true) 312 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock320 : checksTree (fun i => checkBridge i = true) 320 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock328 : checksTree (fun i => checkBridge i = true) 328 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock336 : checksTree (fun i => checkBridge i = true) 336 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock344 : checksTree (fun i => checkBridge i = true) 344 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock352 : checksTree (fun i => checkBridge i = true) 352 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock360 : checksTree (fun i => checkBridge i = true) 360 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock368 : checksTree (fun i => checkBridge i = true) 368 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock376 : checksTree (fun i => checkBridge i = true) 376 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem bridgeUpTo384 : checksTree (fun i => checkBridge i = true) 256 7 :=
  ⟨⟨⟨⟨bridgeBlock256, bridgeBlock264⟩, ⟨bridgeBlock272, bridgeBlock280⟩⟩, ⟨⟨bridgeBlock288, bridgeBlock296⟩, ⟨bridgeBlock304, bridgeBlock312⟩⟩⟩, ⟨⟨⟨bridgeBlock320, bridgeBlock328⟩, ⟨bridgeBlock336, bridgeBlock344⟩⟩, ⟨⟨bridgeBlock352, bridgeBlock360⟩, ⟨bridgeBlock368, bridgeBlock376⟩⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock384 : checksTree (fun i => checkBridge i = true) 384 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock392 : checksTree (fun i => checkBridge i = true) 392 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock400 : checksTree (fun i => checkBridge i = true) 400 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock408 : checksTree (fun i => checkBridge i = true) 408 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem bridgeUpTo416 : checksTree (fun i => checkBridge i = true) 384 5 :=
  ⟨⟨bridgeBlock384, bridgeBlock392⟩, ⟨bridgeBlock400, bridgeBlock408⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bridgeBlock416 : checksTree (fun i => checkBridge i = true) 416 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem bridgeUpTo424 : checksTree (fun i => checkBridge i = true) 416 3 :=
  bridgeBlock416
private theorem bridgeChecked (i : ℕ) (hi : i < 424) : checkBridge i = true := by

  by_cases within256 : i < 256
  · exact checksTree_at bridgeUpTo256 (by omega) (by omega)

  by_cases within384 : i < 384
  · exact checksTree_at bridgeUpTo384 (by omega) (by omega)

  by_cases within416 : i < 416
  · exact checksTree_at bridgeUpTo416 (by omega) (by omega)

  exact checksTree_at bridgeUpTo424 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock0 : checksTree (fun i => checkLocal i = true) 0 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock8 : checksTree (fun i => checkLocal i = true) 8 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock16 : checksTree (fun i => checkLocal i = true) 16 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock24 : checksTree (fun i => checkLocal i = true) 24 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock32 : checksTree (fun i => checkLocal i = true) 32 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock40 : checksTree (fun i => checkLocal i = true) 40 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock48 : checksTree (fun i => checkLocal i = true) 48 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock56 : checksTree (fun i => checkLocal i = true) 56 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock64 : checksTree (fun i => checkLocal i = true) 64 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock72 : checksTree (fun i => checkLocal i = true) 72 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock80 : checksTree (fun i => checkLocal i = true) 80 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock88 : checksTree (fun i => checkLocal i = true) 88 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock96 : checksTree (fun i => checkLocal i = true) 96 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock104 : checksTree (fun i => checkLocal i = true) 104 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock112 : checksTree (fun i => checkLocal i = true) 112 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock120 : checksTree (fun i => checkLocal i = true) 120 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock128 : checksTree (fun i => checkLocal i = true) 128 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock136 : checksTree (fun i => checkLocal i = true) 136 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock144 : checksTree (fun i => checkLocal i = true) 144 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock152 : checksTree (fun i => checkLocal i = true) 152 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock160 : checksTree (fun i => checkLocal i = true) 160 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock168 : checksTree (fun i => checkLocal i = true) 168 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock176 : checksTree (fun i => checkLocal i = true) 176 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock184 : checksTree (fun i => checkLocal i = true) 184 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock192 : checksTree (fun i => checkLocal i = true) 192 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock200 : checksTree (fun i => checkLocal i = true) 200 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock208 : checksTree (fun i => checkLocal i = true) 208 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock216 : checksTree (fun i => checkLocal i = true) 216 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock224 : checksTree (fun i => checkLocal i = true) 224 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock232 : checksTree (fun i => checkLocal i = true) 232 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock240 : checksTree (fun i => checkLocal i = true) 240 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock248 : checksTree (fun i => checkLocal i = true) 248 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock256 : checksTree (fun i => checkLocal i = true) 256 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock264 : checksTree (fun i => checkLocal i = true) 264 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock272 : checksTree (fun i => checkLocal i = true) 272 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock280 : checksTree (fun i => checkLocal i = true) 280 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock288 : checksTree (fun i => checkLocal i = true) 288 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock296 : checksTree (fun i => checkLocal i = true) 296 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock304 : checksTree (fun i => checkLocal i = true) 304 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock312 : checksTree (fun i => checkLocal i = true) 312 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock320 : checksTree (fun i => checkLocal i = true) 320 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock328 : checksTree (fun i => checkLocal i = true) 328 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock336 : checksTree (fun i => checkLocal i = true) 336 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock344 : checksTree (fun i => checkLocal i = true) 344 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock352 : checksTree (fun i => checkLocal i = true) 352 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock360 : checksTree (fun i => checkLocal i = true) 360 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock368 : checksTree (fun i => checkLocal i = true) 368 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock376 : checksTree (fun i => checkLocal i = true) 376 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock384 : checksTree (fun i => checkLocal i = true) 384 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock392 : checksTree (fun i => checkLocal i = true) 392 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock400 : checksTree (fun i => checkLocal i = true) 400 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock408 : checksTree (fun i => checkLocal i = true) 408 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock416 : checksTree (fun i => checkLocal i = true) 416 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock424 : checksTree (fun i => checkLocal i = true) 424 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock432 : checksTree (fun i => checkLocal i = true) 432 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock440 : checksTree (fun i => checkLocal i = true) 440 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock448 : checksTree (fun i => checkLocal i = true) 448 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock456 : checksTree (fun i => checkLocal i = true) 456 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock464 : checksTree (fun i => checkLocal i = true) 464 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock472 : checksTree (fun i => checkLocal i = true) 472 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock480 : checksTree (fun i => checkLocal i = true) 480 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock488 : checksTree (fun i => checkLocal i = true) 488 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock496 : checksTree (fun i => checkLocal i = true) 496 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock504 : checksTree (fun i => checkLocal i = true) 504 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock512 : checksTree (fun i => checkLocal i = true) 512 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock520 : checksTree (fun i => checkLocal i = true) 520 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock528 : checksTree (fun i => checkLocal i = true) 528 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock536 : checksTree (fun i => checkLocal i = true) 536 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock544 : checksTree (fun i => checkLocal i = true) 544 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock552 : checksTree (fun i => checkLocal i = true) 552 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock560 : checksTree (fun i => checkLocal i = true) 560 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock568 : checksTree (fun i => checkLocal i = true) 568 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock576 : checksTree (fun i => checkLocal i = true) 576 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock584 : checksTree (fun i => checkLocal i = true) 584 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock592 : checksTree (fun i => checkLocal i = true) 592 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock600 : checksTree (fun i => checkLocal i = true) 600 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock608 : checksTree (fun i => checkLocal i = true) 608 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock616 : checksTree (fun i => checkLocal i = true) 616 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock624 : checksTree (fun i => checkLocal i = true) 624 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock632 : checksTree (fun i => checkLocal i = true) 632 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock640 : checksTree (fun i => checkLocal i = true) 640 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock648 : checksTree (fun i => checkLocal i = true) 648 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock656 : checksTree (fun i => checkLocal i = true) 656 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock664 : checksTree (fun i => checkLocal i = true) 664 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock672 : checksTree (fun i => checkLocal i = true) 672 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock680 : checksTree (fun i => checkLocal i = true) 680 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock688 : checksTree (fun i => checkLocal i = true) 688 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock696 : checksTree (fun i => checkLocal i = true) 696 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock704 : checksTree (fun i => checkLocal i = true) 704 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock712 : checksTree (fun i => checkLocal i = true) 712 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock720 : checksTree (fun i => checkLocal i = true) 720 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock728 : checksTree (fun i => checkLocal i = true) 728 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock736 : checksTree (fun i => checkLocal i = true) 736 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock744 : checksTree (fun i => checkLocal i = true) 744 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock752 : checksTree (fun i => checkLocal i = true) 752 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock760 : checksTree (fun i => checkLocal i = true) 760 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock768 : checksTree (fun i => checkLocal i = true) 768 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock776 : checksTree (fun i => checkLocal i = true) 776 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock784 : checksTree (fun i => checkLocal i = true) 784 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock792 : checksTree (fun i => checkLocal i = true) 792 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock800 : checksTree (fun i => checkLocal i = true) 800 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock808 : checksTree (fun i => checkLocal i = true) 808 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock816 : checksTree (fun i => checkLocal i = true) 816 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock824 : checksTree (fun i => checkLocal i = true) 824 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock832 : checksTree (fun i => checkLocal i = true) 832 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock840 : checksTree (fun i => checkLocal i = true) 840 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock848 : checksTree (fun i => checkLocal i = true) 848 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock856 : checksTree (fun i => checkLocal i = true) 856 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock864 : checksTree (fun i => checkLocal i = true) 864 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock872 : checksTree (fun i => checkLocal i = true) 872 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock880 : checksTree (fun i => checkLocal i = true) 880 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock888 : checksTree (fun i => checkLocal i = true) 888 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock896 : checksTree (fun i => checkLocal i = true) 896 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock904 : checksTree (fun i => checkLocal i = true) 904 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock912 : checksTree (fun i => checkLocal i = true) 912 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock920 : checksTree (fun i => checkLocal i = true) 920 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock928 : checksTree (fun i => checkLocal i = true) 928 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock936 : checksTree (fun i => checkLocal i = true) 936 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock944 : checksTree (fun i => checkLocal i = true) 944 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock952 : checksTree (fun i => checkLocal i = true) 952 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock960 : checksTree (fun i => checkLocal i = true) 960 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock968 : checksTree (fun i => checkLocal i = true) 968 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock976 : checksTree (fun i => checkLocal i = true) 976 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock984 : checksTree (fun i => checkLocal i = true) 984 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock992 : checksTree (fun i => checkLocal i = true) 992 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1000 : checksTree (fun i => checkLocal i = true) 1000 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1008 : checksTree (fun i => checkLocal i = true) 1008 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1016 : checksTree (fun i => checkLocal i = true) 1016 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem localUpTo1024 : checksTree (fun i => checkLocal i = true) 0 10 :=
  ⟨⟨⟨⟨⟨⟨⟨localBlock0, localBlock8⟩, ⟨localBlock16, localBlock24⟩⟩, ⟨⟨localBlock32, localBlock40⟩, ⟨localBlock48, localBlock56⟩⟩⟩, ⟨⟨⟨localBlock64, localBlock72⟩, ⟨localBlock80, localBlock88⟩⟩, ⟨⟨localBlock96, localBlock104⟩, ⟨localBlock112, localBlock120⟩⟩⟩⟩, ⟨⟨⟨⟨localBlock128, localBlock136⟩, ⟨localBlock144, localBlock152⟩⟩, ⟨⟨localBlock160, localBlock168⟩, ⟨localBlock176, localBlock184⟩⟩⟩, ⟨⟨⟨localBlock192, localBlock200⟩, ⟨localBlock208, localBlock216⟩⟩, ⟨⟨localBlock224, localBlock232⟩, ⟨localBlock240, localBlock248⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨localBlock256, localBlock264⟩, ⟨localBlock272, localBlock280⟩⟩, ⟨⟨localBlock288, localBlock296⟩, ⟨localBlock304, localBlock312⟩⟩⟩, ⟨⟨⟨localBlock320, localBlock328⟩, ⟨localBlock336, localBlock344⟩⟩, ⟨⟨localBlock352, localBlock360⟩, ⟨localBlock368, localBlock376⟩⟩⟩⟩, ⟨⟨⟨⟨localBlock384, localBlock392⟩, ⟨localBlock400, localBlock408⟩⟩, ⟨⟨localBlock416, localBlock424⟩, ⟨localBlock432, localBlock440⟩⟩⟩, ⟨⟨⟨localBlock448, localBlock456⟩, ⟨localBlock464, localBlock472⟩⟩, ⟨⟨localBlock480, localBlock488⟩, ⟨localBlock496, localBlock504⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨localBlock512, localBlock520⟩, ⟨localBlock528, localBlock536⟩⟩, ⟨⟨localBlock544, localBlock552⟩, ⟨localBlock560, localBlock568⟩⟩⟩, ⟨⟨⟨localBlock576, localBlock584⟩, ⟨localBlock592, localBlock600⟩⟩, ⟨⟨localBlock608, localBlock616⟩, ⟨localBlock624, localBlock632⟩⟩⟩⟩, ⟨⟨⟨⟨localBlock640, localBlock648⟩, ⟨localBlock656, localBlock664⟩⟩, ⟨⟨localBlock672, localBlock680⟩, ⟨localBlock688, localBlock696⟩⟩⟩, ⟨⟨⟨localBlock704, localBlock712⟩, ⟨localBlock720, localBlock728⟩⟩, ⟨⟨localBlock736, localBlock744⟩, ⟨localBlock752, localBlock760⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨localBlock768, localBlock776⟩, ⟨localBlock784, localBlock792⟩⟩, ⟨⟨localBlock800, localBlock808⟩, ⟨localBlock816, localBlock824⟩⟩⟩, ⟨⟨⟨localBlock832, localBlock840⟩, ⟨localBlock848, localBlock856⟩⟩, ⟨⟨localBlock864, localBlock872⟩, ⟨localBlock880, localBlock888⟩⟩⟩⟩, ⟨⟨⟨⟨localBlock896, localBlock904⟩, ⟨localBlock912, localBlock920⟩⟩, ⟨⟨localBlock928, localBlock936⟩, ⟨localBlock944, localBlock952⟩⟩⟩, ⟨⟨⟨localBlock960, localBlock968⟩, ⟨localBlock976, localBlock984⟩⟩, ⟨⟨localBlock992, localBlock1000⟩, ⟨localBlock1008, localBlock1016⟩⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1024 : checksTree (fun i => checkLocal i = true) 1024 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1032 : checksTree (fun i => checkLocal i = true) 1032 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1040 : checksTree (fun i => checkLocal i = true) 1040 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1048 : checksTree (fun i => checkLocal i = true) 1048 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1056 : checksTree (fun i => checkLocal i = true) 1056 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1064 : checksTree (fun i => checkLocal i = true) 1064 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1072 : checksTree (fun i => checkLocal i = true) 1072 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1080 : checksTree (fun i => checkLocal i = true) 1080 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1088 : checksTree (fun i => checkLocal i = true) 1088 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1096 : checksTree (fun i => checkLocal i = true) 1096 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1104 : checksTree (fun i => checkLocal i = true) 1104 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1112 : checksTree (fun i => checkLocal i = true) 1112 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1120 : checksTree (fun i => checkLocal i = true) 1120 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1128 : checksTree (fun i => checkLocal i = true) 1128 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1136 : checksTree (fun i => checkLocal i = true) 1136 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1144 : checksTree (fun i => checkLocal i = true) 1144 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem localUpTo1152 : checksTree (fun i => checkLocal i = true) 1024 7 :=
  ⟨⟨⟨⟨localBlock1024, localBlock1032⟩, ⟨localBlock1040, localBlock1048⟩⟩, ⟨⟨localBlock1056, localBlock1064⟩, ⟨localBlock1072, localBlock1080⟩⟩⟩, ⟨⟨⟨localBlock1088, localBlock1096⟩, ⟨localBlock1104, localBlock1112⟩⟩, ⟨⟨localBlock1120, localBlock1128⟩, ⟨localBlock1136, localBlock1144⟩⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1152 : checksTree (fun i => checkLocal i = true) 1152 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1160 : checksTree (fun i => checkLocal i = true) 1160 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1168 : checksTree (fun i => checkLocal i = true) 1168 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1176 : checksTree (fun i => checkLocal i = true) 1176 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem localUpTo1184 : checksTree (fun i => checkLocal i = true) 1152 5 :=
  ⟨⟨localBlock1152, localBlock1160⟩, ⟨localBlock1168, localBlock1176⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localBlock1184 : checksTree (fun i => checkLocal i = true) 1184 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals decide +kernel
private theorem localUpTo1188 : checksTree (fun i => checkLocal i = true) 1184 2 :=
  localBlock1184
private theorem localChecked (i : ℕ) (hi : i < 1188) : checkLocal i = true := by

  by_cases within1024 : i < 1024
  · exact checksTree_at localUpTo1024 (by omega) (by omega)

  by_cases within1152 : i < 1152
  · exact checksTree_at localUpTo1152 (by omega) (by omega)

  by_cases within1184 : i < 1184
  · exact checksTree_at localUpTo1184 (by omega) (by omega)

  exact checksTree_at localUpTo1188 (by omega) (by omega)
set_option maxRecDepth 8192 in
theorem covered11 : Covers 11 22 masks11.toList := by
  apply checked_layer_sound (by decide : 1 ≤ 10) covered10
  intro word hw
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  have size10 : masks10.size = 424 := rfl
  have lt : i < 424 := by simpa only [size10] using hi
  refine ⟨decodeWitnesses 11 permutationTable.word (wordAt bridgeWitnessWords i), ?_⟩
  apply witnessCheck_sound (target := table11)
  have checked := bridgeChecked i lt
  simpa only [checkBridge,
    Array.getElem?_eq_getElem hi, Option.getD_some] using checked
set_option maxRecDepth 8192 in
theorem covered12 : Covers 12 26 masks12.toList := by
  apply checked_layer_sound (by decide : 1 ≤ 11) covered11
  intro word hw
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  have lt : i < 1188 := by simpa only [masks11, GraphWordTable.size_maskArray, show table11.count = 1188 by rfl] using hi
  refine ⟨decodeWitnesses 13 permutationTable.word (wordAt localWitnessWords i), ?_⟩
  apply witnessCheck_sound (target := table12)
  have checked := localChecked i lt
  simpa only [checkLocal,
    masks11, GraphWordTable.word_eq_getElem] using checked

end Erdos23Residual25D12

end

/- CompactCuts -/
section

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
private def cutWordDictionary : Array (Array ℕ) := #[
#[0x1067411,0x101a711,0x106a711,0x105a711,0x1017411,0x1066711,0x1027411,0x105b411,0x103b411,0x1037411,0x103a711,0x104f411,0x1072711,0x1057411,0x1047411,0x104a711],
#[0x100f411,0x102a711,0x100a70103741a,0x1032711,0x1046711,0x1026711,0x100740103a71a,0x1067401000d0a,0x107a711,0x102740101a71a,0x1077411,0x102a70101741a,0x101b411,0x102f411,0x1007411,0x107a701000d0a],
#[0x107b411,0x1052711,0x106f411,0x106a701000d0a,0x101f411,0x101a70102741a,0x101270102f41a,0x100670103b41a,0x1062711,0x104a701000d0a,0x104a70100060a,0x104740100080a,0x100740105a71a,0x102270101f41a,0x102670101b41a,0x101740102a71a],
#[0x1027401000d0a,0x100a711,0x102740100080a,0x101a70100090a,0x101a701000a0a,0x101270104f41a,0x103270100f41a,0x103270100060a,0x1047401000d0a,0x1077401000d0a,0x104670100060a,0x104270101f41a,0x102740100040a,0x1017401000d0a,0x105a701000d0a,0x1006709],
#[0x1046701000d0a,0x101740100070a,0x101a70100060a,0x104740100040a,0x100740100070a,0x2007401000701000401000314,0x100a70100060a,0x2007401000801000701000414,0x1027409,0x102740100070a,0x100270107b41a,0x200670103b422,0x102670100020a,0x105f411,0x108270101f41a,0x1062701000d0a],
#[0x1032701000d0a,0x1052701000d0a,0x104740101a71a,0x104740100070a,0x200a701000601000501000214,0x100a70100050a,0x1007409,0x100470103d41a,0x108470105940100091b,0x104270103b41a,0x104670100080a,0x102670100060a,0x1026701000d0a,0x100740100070100030b,0x106270100060a,0x103270100f40100081b],
#[0x100f40103271a,0x200740301a732,0x101a701000d0a,0x104a70100090a,0x101740100080a,0x100740100080a,0x2047401000801000701000414,0x1007401000801000701000401000305,0x1064711,0x108270103b41a,0x1026701000b0a,0x108670101b41a,0x101b40102671a,0x104670100050a,0x102270105b41a,0x101a709],
#[0x100a70106741a,0x100740107a71a,0x103f411,0x105270100060a,0x1052701000a0a,0x201270102f422,0x100a709,0x101340106671a,0x108b40104671a,0x102670100080a,0x1066701000d0a,0x100740100070100040b,0x300740206a701000803000734,0x104740103a71a,0x100270103f41a,0x1032701000b0a],
#[0x100f403032732,0x1067409,0x104a70101741a,0x200a703017432,0x1017409,0x300740401a762,0x106740100080a,0x100740100040a,0x1073411,0x105a701000c0a,0x1046709,0x104670100020a,0x102670101b401000a1b,0x102670103b401000b1b,0x101b40100040a,0x1026709],
#[0x105b401000c0a,0x101270106741a,0x107740105271a,0x103270104741a,0x1062701000c0a,0x1062709,0x100270105f41a,0x102270100050a,0x100f40100090a,0x103270100050a,0x101270100020a,0x105270100f40100081b,0x103270102f41a,0x300740205a701000803000734,0x202740101a722,0x300740203a703000801000734],
#[0x100740205a722,0x300740206a703000401000334,0x104a70105741a,0x100a70100090a,0x200a701000901000601000514,0x100270107741a,0x200a701000901000501000214,0x102740100a71a,0x204a701000601000501000214,0x100740106a71a,0x1017401000a0a,0x102a70100060a,0x106a701000c0a,0x101740100040a,0x109940104471a,0x10c4601039401000b13],
#[0x104940101d41a,0x1027e0100871a,0x1046701000c0a,0x101b40106671a,0x1017402066702000823,0x102670101b40100071b,0x104670101b41a,0x10a270101b41a,0x200670301b402000a33,0x200b403026732,0x10c270101b41a,0x1013402026722,0x204270305b402000833,0x101b402026701000923,0x102670100050a,0x101b401000d0a],
#[0x104270102741a,0x108270102741a,0x108a70102740100071b,0x108a70102741a,0x106a70100741a,0x3007402072701000403000334,0x104a70104f41a,0x107f401000d0a,0x1002709,0x104270100060a,0x202270101f422,0x1022709,0x103f40103271a,0x105270104f41a,0x100740107271a,0x100270304f432],
#[0x103270100f401000a1b,0x200f403032702000a02000834,0x200270300f432,0x101270100f41a,0x206270300f402000702000434,0x1032709,0x101270100050a,0x1012709,0x2012701000601000501000214,0x105270100050a,0x109270100f401000a1b,0x101d70107271a,0x109270100f41a,0x309270200f44a,0x108270100f41a,0x102740107271a],
#[0x100f401052701000a1b,0x104f40203272a,0x100740105a701000813,0x106a70106741a,0x108740101a71a,0x104740105a70100091b,0x101a70100050a,0x1027401000b0a,0x101a70100020a,0x106740100030a,0x100a703067432,0x100740203a722,0x20ca701007422,0x102a70104741a,0x204a703007402000333,0x101740206a72a],
#[0x100970103741a,0x104a70100050a,0x200a701037422,0x300a704017462,0x104a701057401000b13,0x101740304a732,0x100a70100020a,0x100a703057432,0x100a70105741a,0x106a70100050a,0x102a70100090a,0x106a70100060a,0x100540103a71a,0x103a70100741a,0x104740105a71a,0x2047401000701000401000314],
#[0x103a701000b0a,0x106740100070a,0x103940101641a,0x108a401017701000a13,0x108a40101771a,0x102a401017701000a1b,0x1042c0306a402000c33,0x2084701079402000223,0x100a70103d41a,0x1055401024701000c01000714,0x2089702048703075453,0x2083f01079422,0x104470103d40100051b,0x106a70209540405d402000a54,0x108540106471a,0x60997050454040347b3],
#[0x4087e03079403000d0200084c,0x106a70103941a,0x208860206a70303d453,0x209540108470203d402000a02000835,0x108870106a71a,0x2015403044702000833,0x1091402044722,0x105540203d401000a01000824,0x103940104470100091b,0x2043f03039402000233,0x105540103d401000a1b,0x101740108460203d433,0x104860103d40100081b,0x104470103940100051b,0x20c4601039422,0x10b740102470100061b],
#[0x109940102471a,0x20c9403024702000502000234,0x10d140102471a,0x100d40102871a,0x2095403049d02024753,0x108270201d401000923,0x10a270301d401000833,0x102870101d40100081b,0x108470201d401000823,0x10a270201d401000b23,0x2099401024722,0x101d40102870100081b,0x1037e0202872a,0x10cad0101d401028723,0x208a703068702035453,0x108a70106870103d423],
#[0x2019401064722,0x10c5402004701000723,0x20c9403004702000533,0x20c9403004701000501000234,0x106840100470105d423,0x2067403008701000801000703000635,0x108470105940100021b,0x10e7e0100c71a,0x1099701065402028733,0x106740102871a,0x3065402084703059463,0x2027f0209a70305d453,0x109a70105d401000913,0x2099703008702067453,0x108470106540100061b,0x2099701084701059401000d34],
#[0x10197010e9401004723,0x2061403004702000633,0x20c9403004702000233,0x20d1403004702000233,0x100470205d401000501000224,0x106540205d42a,0x105940101c71a,0x305940108470501c76b,0x305940102470501c76b,0x109970105941a,0x109c70105d41a,0x105a70100020a,0x2067403066701000243,0x200270107b422,0x1001d0103b41a,0x204270103b422],
#[0x1006701041b0103b423,0x1033403046732,0x300670103b432,0x200670301b402000733,0x202270301b401000a01000934,0x204b403066702000c02000934,0x102670205b42a,0x2003403026732,0x104670105b40100061b,0x200270109340203b433,0x1013402046722,0x1033402046701000c23,0x100670101b41a,0x200270301b432,0x104a40106671a,0x108670201b401000a01000724],
#[0x100b40102671a,0x200b403026702000733,0x202670301b401000803000734,0x109940102671a,0x108b401026701000b13,0x1099401026701000b13,0x102670101b401000b01000814,0x208670101b422,0x104b401066701000c1b,0x1041d0105b41a,0x1059401066701000c1b,0x104a70206672a,0x104a702066701000623,0x304a70405b402000c01000644,0x101f00106670100081b,0x202270301b402000433],
#[0x100c001066701000901000614,0x101b00106671a,0x106270105b40100091b,0x2097003066702000d02000834,0x2017003066702000833,0x107b40106670100061b,0x302a404066702000b01000944,0x105740106671a,0x308670201b44a,0x108670101b401000a1b,0x1013402066701000401000324,0x1013402066702000b23,0x108670101b40100081b,0x1086701017402066733,0x101b002066701000c01000b24,0x208670101b40306674b],
#[0x101b202066701000c01000b24,0x208670101f00306674b,0x204270301b402000433,0x101b402066702000b23,0x101b20106671a,0x102a40203b42a,0x102270103b402000613,0x2093403046702000a02000834,0x1013401046701000a01000714,0x2089403046702000633,0x101b40104670100081b,0x100b40104671a,0x104670101b401000a1b,0x103b402026702000b23,0x100670105b41a,0x1053402026701000823],
#[0x102670103b40100091b,0x109940104671a,0x108270101b41a,0x101b40104670100071b,0x104670101b40100071b,0x104670105b40100081b,0x104670105b401000c1b,0x104b401066702000c13,0x101b40100030a,0x101940106671a,0x1025f0205b401000c23,0x101b40100090a,0x106670100020a,0x1066709,0x2082701067422,0x304a704027403000b0200084c],
#[0x105270102741a,0x20c2701027422,0x102740205a701000b01000824,0x106f40105a701000c01000a14,0x203340305a703000c01000b34,0x400ee0208270302f45b,0x10aee0108a71a,0x108a70102f41a,0x108a70102740100081b,0x108a70205272a,0x10c2701027401000801000714,0x104a70102740100071b,0x103540105a71a,0x10c270102741a,0x102740205a72a,0x200a70302f432],
#[0x100a70102741a,0x10a700105271a,0x2062703007432,0x102e70200f401000823,0x202a703007401000801000734,0x10d740107270100061b,0x102e70100f41a,0x1007401072701000401000314,0x3007402072703000401000334,0x100740106a701000801000714,0x300740206a703000801000734,0x101340107a701000713,0x10a270104741a,0x2022703047432,0x1022703047432,0x10a2703047401000433],
#[0x205340303a704000c33,0x102a703047401000833,0x101740103a71a,0x100f40100040a,0x108ee0100f41a,0x108ee0107270100091b,0x300740308ee02072763,0x608a7050074040727b3,0x308ee02072703000d01000934,0x308ee03007402072763,0x30314010d2702007443,0x1017401072701000a1b,0x103140101741a,0x100740206a701000801000724,0x103150203272a,0x1047401032701000b1b],
#[0x104720103271a,0x1032702047402000423,0x2047401032702000423,0x1082702047401000823,0x1032702047402000323,0x104f60203a701000c01000624,0x30ca704027405032793,0x3027402032702000b02000a34,0x704a705087406032702000acc,0x1032703047402000333,0x2042703047402000933,0x104a70100740203a733,0x1042709,0x100270101f41a,0x304270201f44a,0x304270201f402000d3b],
#[0x2062701000601000501000214,0x102270100060a,0x2022701000601000501000214,0x2022701000b01000501000214,0x200270301f432,0x102270204f42a,0x2087403032702000d01000a01000835,0x103270100f40100091b,0x100f403072701000a01000834,0x103270100f401000a01000814,0x209270300f402000902000834,0x104340200f42a,0x10a270100f41a,0x10a270100f401000913,0x109270100f401000913,0x203270300f403000901000834],
#[0x20a270100f422,0x103270100f401000b1b,0x107270104f401000a01000914,0x2043403072732,0x204f401000901000801000714,0x106270104f41a,0x103270104f41a,0x107270100f41a,0x202270300f402000933,0x101d402072702000923,0x10a270100f401000901000714,0x106270100f41a,0x201270300f402000833,0x2047403072704000733,0x2007403032732,0x101d70104f41a],
#[0x101270304f401000833,0x203270100f422,0x100f402072701000c01000424,0x1012701000a0a,0x101270100060a,0x2012701000a01000501000214,0x102f40105271a,0x100f403052732,0x201570302f403000901000834,0x101d70102f41a,0x105270100020a,0x2027403072702000c02000734,0x200270304f432,0x100f00107271a,0x106f40107271a,0x100f002072701000b01000324],
#[0x109270304f401000d01000834,0x101f201072701000701000414,0x1092703072702000d01000c2c,0x109270100f40100081b,0x100d402072702000b23,0x109270207272a,0x100d402072701000b01000324,0x100740105271a,0x102340200f42a,0x105f40105271a,0x105270100f401000a1b,0x202270302f432,0x200f4020a2703052753,0x2003403052732,0x205270300f402000c02000834,0x108b40105271a],
#[0x102270104f41a,0x2032701000a01000601000514,0x102f402032722,0x1032701000a0a,0x10ab40101570104f401000824,0x108540105a701000d01000814,0x101a703027401000733,0x300d40205a704000833,0x105a70102741a,0x202a703067403000c01000634,0x101a70206742a,0x202a703067404000633,0x308740201a74a,0x109740101a602067433,0x108740101a70100091b,0x1017402067401000801000424],
#[0x109740206742a,0x102340105a71a,0x202340303a732,0x101a70104740100081b,0x301700205a704000833,0x102a702047401000c23,0x101f00103a71a,0x104740100030a,0x1032702067402000723,0x204740305a702000c02000734,0x102540205a701000b23,0x106740105a701000c1b,0x1032702067402000b23,0x204a703067404000933,0x100740203a701000723,0x103a70102740100071b],
#[0x102740105a71a,0x100740205a701000723,0x105a70100060a,0x106740100040a,0x500740403a703000803000764,0x101a703047401000733,0x204740103a702000723,0x100740201a722,0x102740201a701000b23,0x301700203a704000833,0x101a703047401000833,0x100740305a732,0x101740105a71a,0x100a702027422,0x104a70102741a,0x109a70100741a],
#[0x103a70100090a,0x104740203a72a,0x101a70104741a,0x206a701007422,0x204a703007432,0x100a703047432,0x108a70204742a,0x201a70306a701000901000644,0x208a703007402000833,0x102a70100741a,0x101740107a701000401000314,0x2017401000801000401000314,0x101740100030a,0x202a703007402000333,0x300740206a701000403000334,0x106a70100090a],
#[0x204a701017422,0x200a703057402000d3b,0x100740202a722,0x108740202a701000d23,0x105740104a71a,0x3019702037401000a03000934,0x204a701000901000601000514,0x100a701037401000913,0x104a701000c0a,0x104a709,0x200a701000901000601000214,0x203740300a732,0x104a70100020a,0x103740102a71a,0x108a70101741a,0x202a701017422],
#[0x101740106a71a,0x102a70100050a,0x102a701000b0a,0x2017401000701000401000314,0x106a709,0x108a70206a72a,0x106a70107741a,0x100740101a71a,0x300a704027402000c53,0x3012704027403000d02000c3c,0x208740101a722,0x2007401000801000401000314,0x100740100030a,0x100340103a71a,0x1047409,0x201a701000601000501000214],
#[0x105a701000a0a,0x2027401000801000701000414,0x105a70100090a,0x105a709,0x201a701000a01000901000614,0x1067401000b0a]]
private def cutWordIndices : GraphWordTable := ⟨5511, 10, #[
 0x4c12f4b92d4b12b4a9294a12749925490b048cb0489214811f4791d2bcaf4711b4691946117458ae2b9154511344911440681a06843d0e4350c0085715d0b15c57429094208815c5741d064150440d02,0x120490c03052c8900c480c03200c0300c3000001000000000000000000010d00000034529495205816147518b12c54551143509415013f4f858160584f53c4ed3a4e538161374d9354d1334c9311a068,0x1282008020080201283f0fc080201405014050140500802008020080200802008020592c8b209c20080200804a1283f0fc4a0fc8853005000022200202402008020080200802008020080200c0300c03,0x501416459544590503a540270202709c270201402014164140501405008020080200809c0809d4f05014050080200802008020080200805014050691a4691a469538201282008020080201283f0814d,0x7005014050141c0140501405014050701c0700701c0701c0701c1505415054150540701c0701c0701c6a01c0701c0701c0701c1505415054150540701c0701c0701c071a814548140e8140e85909c14,0x141c07005014050140501405014050141c0140507005014050701c0701c014771dc050155555005015531acb4014b3014050701c0b805014050140507005014050141c01405014050141c0701c0701c,0xe84b0204b09c2756408050080503a0503a0200809c0809c0802008050080501405008020080200802008020080200809c200802008020080200803f0fc075600701d571b0075586c014050140501405,0x2008020080200802008020080201402014050140501402008020080200802008080200802008020080202286d02008020080208a1b440020081684010008050080503a0503a020080202712d5a12c14,
 0x9c0805014050081685a0200809c140206d0506d0506d020080200809c4b56c4b0501412c080202709c08020140201405014050080200809c0809c080201402014020140501405014020080200802008,0x70050701c014055795d014055708c2d005070b5014050141c0140501405014050141c0701c22c3a1000802008020080200802008020080208a22c3a1004002008168401000805008050141685a02008,0x5c4055c16f0b8050142e5b82e014050701c0702e0140501405070050140501405014050701c0700501405014050701c5b56c5ad6a5a56859cb82306b2dc8c598b55956458d622d9615815f0140501405,0x1405014050700501405014050141c01405014050701c0717201c0701cb92e4071b00701c0701c0701c1501c150540701c0701c0701c0705407054150540501405014050140501405014050140501405,0x1c0701c1501c1501c1516c5b01c0701c0701c1501c0701c151b815054150541501c0701c0701c070540701c070546e0545b0545b5d57401477015730b82e2dc772e005014050142e01405014050141c,0x1b98c0b98b628786258861d866148d0158401405014b660cba01405609816017f5f97d5f17b5e9791ad781b8bb01cbb01c6c0b977014052e805015760b81601c0701c0701c1501c1501c1501c0701c07,0x1405014050148e0708e0201422c140200809c0802014020140500802008020080200801c07054071300701c07054072f85b2f996654bd2f0bd2f06c651931e078649911e1902348d01d8f1b98e01d8d,0x1c07054791e45b1ad9901405014050b805014050140501405071980b8b30146b01405015970b8050140501405014050141c0141c0148e0140501405014050700501405070050000501405014050141c,
 0x1c1501c0701c0701c0701c070540701c0701c07054150540701c0701c1501c0701c151a86a0541501c071a815054070559a01c0701c0701405070050140501c0701c070540701c4c1300701c0701c15,0x2fc1c0140701c0701c0701c8f23c4c1e45c1705c05490240072400701c071708f1300701c0701c791705c0540701c07054070541501c0701c0701c0701c070544c054150540701c070544c01c0705415,0x6c1af6b803304036b406018036b1ab00daa018060180630892249a96a1a730cc3309a6695a468cc000da200cc1684c001806018066819f018060199e00070000911c0911bd9d670bf1e99b1e87a1e805,0x701bf059be05816059bd24dbc1f40e0380e0380a028160280a1f07c1f07c6edba6e441314c56e1b76d9b56d1b306018060710605d06018060181c418311b2078181c418060710607b1745d0787b249b1,0x138940a04e1384e1384e778287744d0a0721c9dc324721c8721f87e1f8c91f8c7320c831cc676dda765d875dd6319d5751d3749d1741cf739cd731cb729c9721c7719c5711c324c930580e0380a709c1,0x32c971344d25de125895179e00b42d1784f0904f0ec280a028090240b42d2502809024090240ec280ec280a0ca0a0280a024090240b4940a024090240902409024090240903b0a1df0a0280a0280a04e,0x1cc1d0741d02c0b02de6334cc331e504c0b02c0b02c0b02c0b0b42d0b4951784f13c24090240903b2545e0ec3b13cca7905e0ec3b13c2d0b42d0b44f0b4240b42d1783b1344d135e325896135e232c97,0x400c0400c0300c030100400c0401004010040100400c040cf0300c0300c0300c040100400c0300c0300c03010040100300c040100401004010040980409804010338100300c030261d0730982609821,
 0x181f504c0b02c0b02c0b02c0b02c0b02c3504c1304c0b04c1302c0b02c0b02c0b7d1f37c9f13405f7c1ef17dee7b5ec17cd17acd10300c031ea7a40c7a00c79c5f0305f3400c17c10030100300c0300c,0x300c0300c0300c040100400c030100400c0301004010040100400c0400c0300c0300c0300c040100300c040100400c0400c0300c0300c03010040100300c040100401026010338100300c04c0c02ccd,0x2c0b02c0b02c0b02c0b04c0b02c1304c1304c0b04c1304c1304c1302c1304c7f04c7f04c0b02c0b02c3502c1304c3502c0b04c0c0300c0300c040100300c0300c040100400c03010040100400c0400c,0x2c1302c0b02c0b02c0b02c1304c0b02c1304c1304c1304c1304c0b02c0b02c1304c0b7f40c031fc7ec0c7e836031f90300c7e0367dc0c0d8360d80c0d8100401004010030107d8cf02c0b02c1304c0b,0x8000b04c0b04c0b02c0b02c0b04c0b02c0b04c3704c0b04c130dc1304c3504c7f04c3704c3502c3502c1304c0b04c0b0300c04c0c7fc370dc3504c3702c0b02c0b7f80b02c60180601806004c0b02c0b,0x140d5264500dc5004c0b02c0b02c0b02c0b1fc5004c5002c0b02c1302c0b04c1302c0b02c370dc1304c1304c0b02c1304c0b352020300c3500c34a0134c0c0300c34836030360d80c0d8100401003010,0x8a0608822088220882208a0508822088d835c9a358220889a81022088220882208822360d726822088d680c22088220841d0742107422088220881d0840b02c0b02c0b1400b02c0b02c99354991400b,0x741d0741d8201d0842107421084210841d0741d07474084740841d0741d0741d0742609826074210841d0741d074210842681c751d421084731d47508426074261d41d074260982108426098211cc1d,
 0x844dd370db36a1083c800d60e0320d030808320b0320a36451364511cc1d07451824260981d0985114426074511441d08421084210741d0747408474074210741d0741d0742609826074260742608421,0xb02c00c030182c1242c00c060d4803843502e243840b02e2304c3788a212001304c3502c130de203821f3809b3789b87a1d8709c86cdf2709c37e1a8649b370de862170da168561436e1336a12374d3,0x180300c0300c0300c061244900c2c00c03018060b23400c328cce48c89d2749d00c328c4498c0e338e2f8ba2d8b0008ac008a852000000000000229148018a0e20b00300c03018e201a2700c0689a25,0x7c1f110430580a0284310c0e10c2b10c160280a0280e10c00000191481900401004010000e0ac0a0ac160280a03800000000000000400000000000000042108030180300c0300c0300c03018030b003,0x280a0280a0280a0280a058160580a0580e0380e0280a038188d40a0280e0280a0380e0380e0280e0380e0280a0280a0280a0280a0280a0280a0580a028160380e0380a0580e0280e0281f07c1f1141f,0x4420040100401000000040100000000000023a8e40300c0000ce500ce50940300c0300c0300e3814819004010040100637028530e038028168d81602838028380280e02843038430380a0280e0380e,0x4010040100401004000000000401004000000000000000000000000401000000000000001000010040100401004010000000401000008ec00000000000000000000000040100000000000000100000,0x1000000040000401000000000100001004010040100401004000000000401000000000000000000000000000001004010000000001004000000000001000011084200401,
 0x40100000000000024000000000000000000000000030180600c0600000000000000600e3f8fa3d18452000000000000019000000663c06419000000640000419064011840100400000000040100000,0xc0300c03018320180301832018030180300c060180300c06000000000000000000000040100400000010040100401000000040100000000000000000000000000040100000108e6004010040100000,0x180600c0300c0600c3c0183c018320f00601806018030180300c0600c0301806018060180300c06184912789e000000000000061000000001906400004190040100000064010000300c0300c0301806,0x400000000040000019000010040100401000000041900c030180600c0300c03018030180600c030940300c0300c0300c030180600c3c01806018030180300c060180300c0600c0300c0300c0300c03,0x1a4100c0300c030180301806064030940309400000000000100001000000000000000000000000000001000000000100401004340043400401000000000000033004010040000001000000000100001,0x2240300c0300c031203c0c0320c00600c0300c030c00600c0600c060180300c0300c0300c0300c0600c030f0060f006018060180600c0300c0600c0300c0339c3c018060180600c0300c060180600c03,0x5c6f188e805c1705c1700034188620041700001004e905c1705c0105c170040005ce80040105c17000010040105c000040300c1900c0300c0300c0300c480f0480f0300c0490c006224039080300c30,0xac0a0380e0ae49028160380a0280a0380e0ac0a92000000e43a81991c0000000004013a80100401004000000114e4614c9f27e450280e0ac2b0280e0ac0a0ac9f02a440380a0280a0382b028813a643,
 0xc000000000001000010040000000000000040100000000011c070004010040000433004330040100401004000000000033004011c0010000000c0600c03028160380a0280a0380a0ac169280a0380e,0x400000000040000001000010cc011080100400000010040000000000030180600c0300c0300c0300c0600c0301806018060180600c060180300c2c0b00300c06018060180600c2c018eb,0x4000000100400000a0280259380300c0300c2509403000a0018069340600c2509403930030940600c2c018000000000001004000000000400004010040000433004010040100000004010000092c00,0x284ee974a19725b96a59962573ba563ae55060181c418060c4060181ee540605d3b2530605d0781e0787b078180787d3b47d1f40e0380e02a529440a0280a0380e9400a3b4ec93c00000000000100001,0x340d0340d034110440d0340d03411046610080206c8300882208023bc1b06c1b00a6006c0206c04010040101b010040080201004010040100497c02208a20080200802008020080d0080203402978a1,0x480f03c2a03c090a80f0a80903c2a03c6303c2a0240f0480904812048120241299409024090480f03c2a03c090240918c0f03c099901a03c0f0241a0681a0680d0340d98ca228a620bc2f0bc2f0442f,0x24090241203c120480f0681a0681a068540681a068761185429476118a5294a40681a0c4310681a0c41a0c44628c460240903c0903c09048090480f0241203c1218c0f0aa679981204812048f004809,0x480904812048120681a068a60681a0681a0681a1501a0681a1d8551d85515055298460681a2901a0681a0c41a06854068461540903c090240f03c0918c0f03c09024090240902409024090266803c0f,
 0x48120a40f02429024090480f2a0090a4120681a0a41229ca703c090240f03c090246303c0f02409024090240902409024090241202409024120481203c0f024090240f0481203c0f0240903c0903c12,0x10040100201004010a906c2a3c8f20a4290481204812048290a42a024120a42a2a009024090240902409026690a82903c090240902409024630a4090240f024f12a0090a8090a40f048090481204809,0x6c020080200802008040100200804008020080401004010040100400802008aa01004010a9010042a402008020080400804008040081b008040100401002010f3008020100201004008040080400804,0x100206c1b0081b06c1b0080200802008020100401002008020080401002008040080200804010040106401064010040080201004010040100201004008020080200802010040081b008040081b01004,0x80206c1b0101b008020101b00804010020340206c020340d0081b06c020080200802008040080400802008040100200804008020100401004010040100200804010040100201004010023d00200802,0x68310683128c46024090240f03c09048090480f0241203c0f0482a0a80f03c0903c0904812048093c012024090241203c2a03c0f0240f03c093d41a03c090681a008020088320802008ef06c1b0081b,0x240903c0f03c120480f03c090240f03c0903c120480904812048120e4390e4540e439068763d8469a839068a40e4390e4310e4540e4f60681a068310c41a068a606831068550c45528c550681a0c41a,0x3c090481204809048120a4090a40f0a4090241203c2902429048f50680f0680f04a6b29c090240f0240f0a80f0240903c0f0a80f03c09024090240902409024090241202409024120481203c0f03c09,
 0x100400804010040101b0440d044110341103411034110441104411034f8044110340d0442f00802008020100201002008040080401004008040100206cf700802008020080200a6c024f10a42a02429,0x100200802008020080401002008040081b0100406c0d044110340d0440d04411044110bc0d3e0110bc020080201002010020081b00804010040081b00802008020100201004008020101b0080401004,0x10020080201004010041900401004008020100401004008040100400802008020080201004008020101b0081b010f300802008020080200804010020080201004190041900401002008040100400804,0x440d0340d044110440d0340d044110440d034110341103411034110bc119b4f4008020340d0082f06c1106cf908c2308c2308c040102308c0201004010230080408c040100200802008020080201004,0x340d0442f9c0839bc020080220e6e008020080206c1b0080206c04010040080206c0406c02010040080d0080d034020bc1b06c0d0340d034110440d0340d0440d0340d044ab0440d044fa044ab04411,0x8020100200804010040080200802010040080201004010040100206c1b00811034110340d0340d0340d034110440d0340d2ae710441104411044110340d03411044110340d03411044110340d0440d,0x804010020100200802008040100200804008020081b008020100401004010020080406c1b0101b00802010020440d034110340d0340d0340d044110440d03672044110340d0340d3e8110340d04411,0x8020083d210419cc841043d010ac00802008841043d01064008020f40400804008020080201004008020080400802008020080400802008040104101004010410100400802008aa010410100401004,
 0x8ad0f4aa0f40408c230f404008043e42308c2301023010230082308c04104ad010230080401004010230100401002010f708c23010230081b08c1b06c0206c04008020080200802008ac008020f4ac,0x38160380a038160581607c1f0781f060180601e07818078471940e0280a0380a03816028160280e0381605818060180781807865060449da75034020341b0bc1b0be743ec233ec2308c3d210ad08c23,0x419000010040100400000009dc00214852146719c1f07c5d0781f07c1e0781f0386607cfd3f40a0382b0380a0ac0e0380a038160280a058fc0580a0280a0380e0ac0e0380a0280a3f00e,0x6400064030180600c0600c03018060180600c0300c06018060b0250942c01803018000040100061064190641705c010040100486004011481705c5200c173f81906403018fe094069e0000000000419,0xc030180300c0300c06018060c8060180300c0300c0339c06018320b0060182c0186100000000010040000000004010d001004000cc0100000004010000000001004000000100000004010040100401,0x5c1705c010001905c00064190000100000000010040100000000010040100401004340040100401000000040100000000010040000001064000000100401004010641900400064000040300c0601803,0xc030641909419064250640300c030180600c0300c03018060c8060c8060180300c0301806018030180600c0600c0600c03094069e42500c06094032181705c010041705c00004010040105c0000401,0x380a0280e0280e03816028160580a0380e058160580e05818060180781e06018078180601e1101e1941e0604411c180601e0780a0380a03a7a05c17278170641905c17064010640105c170041900c17,
 0x28160e00e058163fc0a0e00e0581605816038160381607c1f1141f07c1815a7c21e7b07c4411c180781f07c1e07c181141f0604421c45078470601f0601806045060180605621c4515818110470601e,0xe00e058160280a1980e028160581603816058670781f07c18078650781f194470601e07818078670286603816038161981f0e0670586707816028533fc0a14c380380a0580a02a7d05816028380380a,0x6419000190280a9f8531980e0280a029000280a029000ac0a028380380a0281f1585607c1f194470601e1141f07c18158871145607c4411c180780a0280a14c660380a0280a0280a0282b05816,0x4000648505c00000190000000001004010000000001000000000100433004010d001004000cc01000000040100c060180300c060180300c03018060180600c0301806018030942500c250000100400,0xf81906419064814041705c622181705c001bce69fc421880105c3418817000010050105c170040105c170000105c17000010cc010cc01004010040100417000010041705c0105c00064170000106419,0xa10170000100430a0e820f83e00c481268101a80120320f83e0c00600c06004012181705c00004010d001004170cc0105c0000401018060f83e00c06018060f825094030940105c00064000641900c3e,0x812046f1be8505c34], none⟩
private def cutArgs_12 (i : ℕ) : ℤ × List (Row 12 × ℕ) :=
  unpackCutCertificate 12 (wordAt cutWordDictionary (cutWordIndices.word i))
private def cutOK (i : ℕ) : Bool :=
  forceNat (table12.word i) fun word =>
  forceNat (wordAt cutWordDictionary (cutWordIndices.word i)) fun certificate =>
    let args := unpackCutCertificate 12 certificate
    verifiesTwelve 0 117 12 26 word args.2 args.1
private def checkCut (block : ℕ) : Bool :=
  (List.range' (16 * block) 16).all fun i =>
    decide (5511 ≤ i) || verifiesTwelve 0 117 12 26
      (table12.word i) (cutArgs_12 i).2 (cutArgs_12 i).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock0 : checksTree (fun i => checkCut i = true) 0 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock8 : checksTree (fun i => checkCut i = true) 8 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock16 : checksTree (fun i => checkCut i = true) 16 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock24 : checksTree (fun i => checkCut i = true) 24 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock32 : checksTree (fun i => checkCut i = true) 32 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock40 : checksTree (fun i => checkCut i = true) 40 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock48 : checksTree (fun i => checkCut i = true) 48 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock56 : checksTree (fun i => checkCut i = true) 56 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock64 : checksTree (fun i => checkCut i = true) 64 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock72 : checksTree (fun i => checkCut i = true) 72 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock80 : checksTree (fun i => checkCut i = true) 80 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock88 : checksTree (fun i => checkCut i = true) 88 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock96 : checksTree (fun i => checkCut i = true) 96 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock104 : checksTree (fun i => checkCut i = true) 104 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock112 : checksTree (fun i => checkCut i = true) 112 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock120 : checksTree (fun i => checkCut i = true) 120 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock128 : checksTree (fun i => checkCut i = true) 128 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock136 : checksTree (fun i => checkCut i = true) 136 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock144 : checksTree (fun i => checkCut i = true) 144 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock152 : checksTree (fun i => checkCut i = true) 152 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock160 : checksTree (fun i => checkCut i = true) 160 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock168 : checksTree (fun i => checkCut i = true) 168 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock176 : checksTree (fun i => checkCut i = true) 176 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock184 : checksTree (fun i => checkCut i = true) 184 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock192 : checksTree (fun i => checkCut i = true) 192 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock200 : checksTree (fun i => checkCut i = true) 200 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock208 : checksTree (fun i => checkCut i = true) 208 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock216 : checksTree (fun i => checkCut i = true) 216 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock224 : checksTree (fun i => checkCut i = true) 224 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock232 : checksTree (fun i => checkCut i = true) 232 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock240 : checksTree (fun i => checkCut i = true) 240 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock248 : checksTree (fun i => checkCut i = true) 248 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem cutUpTo256 : checksTree (fun i => checkCut i = true) 0 8 :=
  ⟨⟨⟨⟨⟨cutBlock0, cutBlock8⟩, ⟨cutBlock16, cutBlock24⟩⟩, ⟨⟨cutBlock32, cutBlock40⟩, ⟨cutBlock48, cutBlock56⟩⟩⟩, ⟨⟨⟨cutBlock64, cutBlock72⟩, ⟨cutBlock80, cutBlock88⟩⟩, ⟨⟨cutBlock96, cutBlock104⟩, ⟨cutBlock112, cutBlock120⟩⟩⟩⟩, ⟨⟨⟨⟨cutBlock128, cutBlock136⟩, ⟨cutBlock144, cutBlock152⟩⟩, ⟨⟨cutBlock160, cutBlock168⟩, ⟨cutBlock176, cutBlock184⟩⟩⟩, ⟨⟨⟨cutBlock192, cutBlock200⟩, ⟨cutBlock208, cutBlock216⟩⟩, ⟨⟨cutBlock224, cutBlock232⟩, ⟨cutBlock240, cutBlock248⟩⟩⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock256 : checksTree (fun i => checkCut i = true) 256 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock264 : checksTree (fun i => checkCut i = true) 264 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock272 : checksTree (fun i => checkCut i = true) 272 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock280 : checksTree (fun i => checkCut i = true) 280 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock288 : checksTree (fun i => checkCut i = true) 288 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock296 : checksTree (fun i => checkCut i = true) 296 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock304 : checksTree (fun i => checkCut i = true) 304 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock312 : checksTree (fun i => checkCut i = true) 312 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem cutUpTo320 : checksTree (fun i => checkCut i = true) 256 6 :=
  ⟨⟨⟨cutBlock256, cutBlock264⟩, ⟨cutBlock272, cutBlock280⟩⟩, ⟨⟨cutBlock288, cutBlock296⟩, ⟨cutBlock304, cutBlock312⟩⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock320 : checksTree (fun i => checkCut i = true) 320 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock328 : checksTree (fun i => checkCut i = true) 328 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem cutUpTo336 : checksTree (fun i => checkCut i = true) 320 4 :=
  ⟨cutBlock320, cutBlock328⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock336 : checksTree (fun i => checkCut i = true) 336 3 := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals decide +kernel
private theorem cutUpTo344 : checksTree (fun i => checkCut i = true) 336 3 :=
  cutBlock336
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutBlock344 : checksTree (fun i => checkCut i = true) 344 0 := by
  decide +kernel
private theorem cutUpTo345 : checksTree (fun i => checkCut i = true) 344 0 :=
  cutBlock344
private theorem cutChecked (i : ℕ) (hi : i < 345) : checkCut i = true := by

  by_cases within256 : i < 256
  · exact checksTree_at cutUpTo256 (by omega) (by omega)

  by_cases within320 : i < 320
  · exact checksTree_at cutUpTo320 (by omega) (by omega)

  by_cases within336 : i < 336
  · exact checksTree_at cutUpTo336 (by omega) (by omega)

  by_cases within344 : i < 344
  · exact checksTree_at cutUpTo344 (by omega) (by omega)

  exact checksTree_at cutUpTo345 (by omega) (by omega)
set_option maxRecDepth 8192 in
theorem verified (word : ℕ) (h : word ∈ masks12.toList) :
    ∃ rows : List (Row 12 × ℕ), ∃ lower, verifies 0 117 12 26 word rows lower := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
  have count : table12.count = 5511 := rfl
  have lt : i < 5511 := by
    simpa only [masks12, GraphWordTable.size_maskArray, count] using hi
  have block : i / 16 < 345 := by omega
  have checked := cutChecked (i / 16) block
  have mem : i ∈ List.range' (16 * (i / 16)) 16 := List.mem_range'_1.2 (by omega)
  have good := List.all_eq_true.1 checked i mem
  simp only [decide_eq_false (Nat.not_le.2 lt), Bool.false_or, cutOK, forceNat_eq] at good
  simpa only [masks12, GraphWordTable.word_eq_getElem] using
    (show ∃ rows : List (Row 12 × ℕ), ∃ lower, verifies 0 117 12 26 (table12.word i) rows lower from
      ⟨_, _, verifies_of_verifiesTwelve good⟩)

end Erdos23Residual25D12

end

/- LargeMaximumDegree -/
section

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical
theorem cut_of_max_degree_twelve (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 117) (hmax : ∀ x, G.degree x ≤ 12)
    (v : V) (hv : G.degree v = 12) : ∃ c, loss G c univ ≤ 50 :=
  cut_of_verified_residual G ht v (by decide) hv hmax (Nat.zero_le _) hE
    Erdos23Residual25D12.masks12.toList Erdos23Residual25D12.covered12
    Erdos23Residual25D12.verified

end N5Reduction

namespace N5Reduction
open Finset SimpleGraph Erdos23Enumeration
open scoped Classical
private theorem lossBool (G : SimpleGraph V) (c : V → Bool) :
    loss G (fun i => if c i then 1 else 0) univ =
      ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
  unfold loss total
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : c i <;> cases hj : c j <;> simp [mono, w, hi, hj]

/-- The certificate checks each triangle-free residual graph on eleven vertices. -/
theorem cut_of_max_degree_thirteen (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 117) (hmax : ∀ x, G.degree x ≤ 13)
    (v : V) (hv : G.degree v = 13) : ∃ c, loss G c univ ≤ 50 :=
  cut_of_verified_residual G ht v (by decide) hv hmax (Nat.zero_le _) hE
    Erdos23Residual25D13.masks11.toList Erdos23Residual25D13.covered11
    Erdos23Residual25D13.verified

/-- The degree-at-least-twelve branch, in the Boolean form used by reduction R3.H2.R2. -/
theorem cut_of_large_max_degree (G : SimpleGraph (Fin 25)) (x : Fin 25)
    (ht : G.CliqueFree 3) (large : 12 ≤ G.degree x) (maximum : ∀ v, G.degree v ≤ G.degree x) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  suffices ∃ c, loss G c univ ≤ 50 by
    obtain ⟨c, bound⟩ := this
    refine ⟨fun i => decide (c i = 1), ?_⟩
    rw [← lossBool]
    have color : (fun i => if decide (c i = 1) then (1 : Fin 2) else 0) = c := by
      funext i
      have hi : c i = 0 ∨ c i = 1 := by
        have h := (c i).isLt
        have h' : (c i).val = 0 ∨ (c i).val = 1 := by omega
        exact h'.imp Fin.ext Fin.ext
      rcases hi with hi | hi <;> simp [hi]
    rwa [color]
  by_cases dense : 118 ≤ G.edgeFinset.card
  · exact Erdos23Dense.dense_cut_118 G ht dense
  by_cases fourteen : 14 ≤ G.degree x
  · exact cut_of_degree_ge_fourteen G ht x fourteen
  by_cases thirteen : G.degree x = 13
  · exact cut_of_max_degree_thirteen G ht (by omega)
      (fun v => (maximum v).trans_eq thirteen) x thirteen
  have twelve : G.degree x = 12 := by omega
  exact cut_of_max_degree_twelve G ht (by omega)
    (fun v => (maximum v).trans_eq twelve) x twelve

end N5Reduction

end
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H1 := by
  exact N5Reduction.cut_of_large_max_degree

/- Constructive high-degree case of the 25-vertex triangle-free cut problem.
   Credit: @JLawTOAO
   The degree-12 result is Split11.degreeTwelve25.
   The list and independent color extension are Split11.basic and Split11.paint.
   Earlier public work uses related cuts and weighted extensions at this order.
   See the accompanying comparison for attribution and scope. -/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

abbrev V := Fin 25

abbrev Graph := SimpleGraph V

abbrev Bag := Finset V

def S (G : Graph) (x : V) := G.neighborFinset x

def R (G : Graph) (x : V) := (univ.erase x) \ S G x

def row (G : Graph) (B : Bag) (s : V) := B.filter (G.Adj s)

def red (T : Bag) (v : V) : Bool := decide (v ∈ T)

def loss (J T : Bag) (b : Bool) : ℕ :=
  (if b = false then 1 else 0) + ∑ v ∈ J, if red T v = b then 1 else 0

def h (J T : Bag) := min (loss J T true) (loss J T false)

def choose (J T : Bag) := decide (loss J T true ≤ loss J T false)

def paint (G : Graph) (x : V) (T : Bag) (v : V) : Bool :=
  if v ∈ S G x then choose (row G (R G x) v) T else if v = x then false else red T v

def mono (G : Graph) (f : V → Bool) (u v : V) : ℕ :=
  if G.Adj u v ∧ f u = f v then 1 else 0

def inside (G : Graph) (B T : Bag) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, if u < v then mono G (red T) u v else 0

def cost (G : Graph) (x : V) (T : Bag) :=
  inside G (R G x) T + ∑ s ∈ S G x, h (row G (R G x) s) T

def merit (G : Graph) (B J : Bag) := ∑ v ∈ B, h J (row G B v)

lemma inS (G : Graph) (x v : V) : v ∈ S G x ↔ G.Adj x v := by
  simp [S]

lemma inR (G : Graph) (x v : V) : v ∈ R G x ↔ v ≠ x ∧ v ∉ S G x := by
  simp [R]

lemma sep (G : Graph) (x : V) (f : V → ℕ) :
    ∑ v, f v = (∑ v ∈ R G x, f v) + (∑ v ∈ S G x, f v) + f x := by
  have hs : S G x ⊆ univ.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨((inS G x v).mp hv).ne.symm, mem_univ _⟩
  rw [R, sum_sdiff hs, sum_erase_add _ _ (mem_univ x)]

lemma noTriangle (G : Graph) (ht : G.CliqueFree 3) {s u v : V}
    (hu : G.Adj s u) (hv : G.Adj s v) : ¬ G.Adj u v := by
  intro he
  exact (SimpleGraph.isIndepSet_neighborSet_of_triangleFree G ht s) hu hv he.ne he

lemma isBest (J T : Bag) : loss J T (choose J T) = h J T := by
  by_cases H : loss J T true ≤ loss J T false
  · simp [choose, H, h]
  · simp [choose, H, h, min_eq_right (le_of_not_ge H)]

lemma monoSym (G : Graph) (f : V → Bool) (u v : V) :
    mono G f u v = mono G f v u := by
  unfold mono
  simp only [G.adj_comm u v, eq_comm (a := f u)]

lemma twice (B : Bag) (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (hd : ∀ u, w u u = 0) :
    (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * ∑ u ∈ B, ∑ v ∈ B, if u < v then w u v else 0 := by
  let a := fun u v => if u < v then w u v else 0
  have H (u v : V) : w u v = a u v + a v u := by
    rcases lt_trichotomy u v with h | h | h
    · simp [a, h, not_lt_of_ge h.le]
    · subst v
      simp [a, hd]
    · simp [a, h, not_lt_of_ge h.le, hw u v]
  change _ = 2 * ∑ u ∈ B, ∑ v ∈ B, a u v
  have hh : (∑ u ∈ B, ∑ v ∈ B, a v u) = ∑ u ∈ B, ∑ v ∈ B, a u v :=
    Finset.sum_comm
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (a u v + a v u) :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => H u v))
    _ = _ := by simp only [sum_add_distrib, hh, two_mul]

theorem exactCost (G : Graph) (x : V) (ht : G.CliqueFree 3) (T : Bag) :
    (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0)
      = 2 * cost G x T := by
  let A := S G x
  let B := R G x
  let f := paint G x T
  let w := mono G f
  have fx : f x = false := by simp [f, paint, inS]
  have fr (v : V) (hv : v ∈ B) : f v = red T v := by
    obtain ⟨h₁,h₂⟩ := (inR G x v).mp hv
    simp [f, paint, h₁, h₂]
  have fs (s : V) (hs : s ∈ A) : f s = choose (row G B s) T := by
    change s ∈ S G x at hs
    simp [f, paint, hs, B]
  have wx (v : V) (hv : v ∈ B) : w x v = 0 := by
    have hh : ¬ G.Adj x v := fun h => ((inR G x v).mp hv).2 ((inS G x v).mpr h)
    simp [w, mono, hh]
  have wa (s t : V) (hs : s ∈ A) (ht' : t ∈ A) : w s t = 0 := by
    have hn := noTriangle G ht ((inS G x s).mp hs) ((inS G x t).mp ht')
    simp [w, mono, hn]
  have wr : (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * inside G B T := by
    have hr : (∑ u ∈ B, ∑ v ∈ B, w u v) = ∑ u ∈ B, ∑ v ∈ B, mono G (red T) u v := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      simp only [w, mono, fr u hu, fr v hv]
    rw [hr]
    exact twice B _ (monoSym G _) (by intro u; simp [mono])
  have ws (s : V) (hs : s ∈ A) :
      w s x + (∑ v ∈ B, w s v) = h (row G B s) T := by
    rw [← isBest, ← fs s hs]
    have adj := ((inS G x s).mp hs).symm
    simp only [w, mono, fx, adj, true_and, loss, row, sum_filter]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [fr v hv]
    by_cases e : G.Adj s v <;> simp [e, eq_comm]
  have sym (u v : V) : w u v = w v u := monoSym G f u v
  have hm : (∑ u ∈ B, ∑ s ∈ A, w u s) = ∑ s ∈ A, ∑ u ∈ B, w s u := by
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_congr rfl (fun u _ => sym u s))
  have w1 : (∑ v ∈ B, w x v) = 0 := sum_eq_zero wx
  have w2 : (∑ v ∈ B, w v x) = 0 := sum_eq_zero (fun v hv => (sym v x).trans (wx v hv))
  have w3 : (∑ s ∈ A, ∑ t ∈ A, w s t) = 0 :=
    sum_eq_zero (fun s hs => sum_eq_zero (fun t ht' => wa s t hs ht'))
  have w4 : (∑ s ∈ A, w x s) = ∑ s ∈ A, w s x :=
    sum_congr rfl (fun s _ => sym x s)
  have w5 : w x x = 0 := by simp [w, mono]
  have w6 : (∑ s ∈ A, w s x) + (∑ s ∈ A, ∑ v ∈ B, w s v) =
      ∑ s ∈ A, h (row G B s) T := by
    rw [← sum_add_distrib]
    exact sum_congr rfl ws
  change (∑ u, ∑ v, w u v) = 2 * (inside G B T + ∑ s ∈ A, h (row G B s) T)
  have spl (q : V → ℕ) : (∑ u, q u) = (∑ u ∈ B, q u) + (∑ u ∈ A, q u) + q x :=
    sep G x q
  rw [spl]
  have inn (u : V) := spl (w u)
  simp only [inn, sum_add_distrib, w1, w2, w3, w4, w5, hm, wr]
  omega

def ind (G : Graph) (J : Bag) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

def d (G : Graph) (B : Bag) (v : V) := (row G B v).card

def a (G : Graph) (u v : V) : ℕ := if G.Adj u v then 1 else 0

def vol (G : Graph) (B J : Bag) := ∑ v ∈ J, d G B v

def edges (G : Graph) (B : Bag) := inside G B ∅

lemma indRow (G : Graph) (ht : G.CliqueFree 3) (B : Bag) (s : V) : ind G (row G B s) :=
  fun _ hu _ hv => noTriangle G ht (mem_filter.mp hu).2 (mem_filter.mp hv).2

lemma rowSub (G : Graph) (B : Bag) (v : V) : row G B v ⊆ B := filter_subset _ _

lemma adeg (G : Graph) (B : Bag) (u : V) : (∑ v ∈ B, a G u v) = d G B u := by
  simp [a, d, row, ← sum_filter]

lemma aSym (G : Graph) (u v : V) : a G u v = a G v u := by
  simp only [a, G.adj_comm u v]

lemma sumdeg (G : Graph) (B : Bag) : vol G B B = 2 * edges G B := by
  have m (u v : V) : mono G (red ∅) u v = a G u v := by simp [mono, a, red]
  unfold vol edges inside
  simp only [← adeg, m]
  exact twice B _ (aSym G) (by intro v; simp [a])

lemma totaldeg (G : Graph) (x v : V) :
    G.degree v = d G (R G x) v + d G (S G x) v + a G v x := by
  have hh : row G univ v = G.neighborFinset v := by ext; simp [row]
  have H := sep G x (a G v)
  simp only [adeg] at H
  simpa only [d, hh, SimpleGraph.degree] using H

lemma independentCut (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    inside G B J + vol G B J = edges G B := by
  let t := fun u v => if u ∈ J then a G u v else 0
  have hh (u v : V) : a G u v = mono G (red J) u v + t u v + t v u := by
    by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · have hn := hi u hu v hv
      simp [mono, a, t, hn, G.adj_comm v u]
    all_goals simp [mono, a, red, hu, hv, t, G.adj_comm v u]
  have hv : (∑ u ∈ B, ∑ v ∈ B, t u v) = vol G B J := by
    have hu (u : V) : (∑ v ∈ B, t u v) = if u ∈ J then d G B u else 0 := by
      by_cases he : u ∈ J <;> simp [t, he, adeg]
    have hset : B.filter (fun u => u ∈ J) = J := by
      ext v
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    simp only [hu, ← sum_filter, hset, vol]
  have hw : (∑ u ∈ B, ∑ v ∈ B, t v u) = vol G B J := by rw [sum_comm, hv]
  have hr : (∑ u ∈ B, ∑ v ∈ B, mono G (red J) u v) = 2 * inside G B J :=
    twice B _ (monoSym G _) (by intro v; simp [mono])
  have H : (∑ u ∈ B, ∑ v ∈ B, a G u v) =
      ∑ u ∈ B, ∑ v ∈ B, (mono G (red J) u v + t u v + t v u) :=
    sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => hh u v))
  simp only [adeg, sum_add_distrib, hr, hv, hw] at H
  change vol G B B = _ at H
  rw [sumdeg] at H
  omega

lemma lossTrue (J T : Bag) : loss J T true = (J ∩ T).card := by
  simp [loss, red]

lemma lossFalse (J T : Bag) : loss J T false = 1 + (J \ T).card := by
  have he : J.filter (fun v => v ∉ T) = J \ T := by ext; simp
  have hh : (∑ v ∈ J, if v ∉ T then 1 else 0) = (J \ T).card := by
    rw [← sum_filter, he]
    simp
  simpa [loss, red] using hh

lemma hEq (J T : Bag) : h J T = min (J ∩ T).card (1 + (J \ T).card) := by
  rw [h, lossTrue, lossFalse]

lemma hle (J T : Bag) : h J T ≤ (J.card + 1) / 2 := by
  rw [hEq]
  have he := card_sdiff_add_card_inter J T
  omega

lemma hit (G : Graph) (B J : Bag) (sub : J ⊆ B) (v : V) :
    J ∩ row G B v = row G J v := by
  ext w
  simp only [mem_inter, row, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,sub h.1,h.2⟩⟩

lemma zeroHit (G : Graph) (B J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    h J (row G B v) = 0 := by
  have hz : J ∩ row G B v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hi v hv u (mem_inter.mp hu).1 (mem_filter.mp (mem_inter.mp hu).2).2
  simp [hEq, hz]

lemma meritBound (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    merit G B J ≤ (B.card - J.card) * ((J.card + 1) / 2) := by
  have hs : (∑ v ∈ J, h J (row G B v)) = 0 := sum_eq_zero (zeroHit G B J hi)
  unfold merit
  rw [← sum_sdiff sub, hs, add_zero, ← card_sdiff_of_subset sub]
  calc
    _ ≤ ∑ _v ∈ B \ J, ((J.card + 1) / 2) := sum_le_sum (fun v _ => hle J _)
    _ = _ := by simp

lemma volSym (G : Graph) (B J : Bag) : vol G B J = vol G J B := by
  simp only [vol, ← adeg]
  rw [sum_comm]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => aSym G v u))

lemma squareSum (G : Graph) (B : Bag) :
    (∑ v ∈ B, vol G B (row G B v)) = ∑ v ∈ B, d G B v * d G B v := by
  simp only [vol, row, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm _ v, ← sum_filter]
  simp [d, row]

structure TinyBad (G : Graph) (x : V) (I : Bag) : Prop where
  zero : 26 ≤ cost G x ∅
  one : ∀ v ∈ R G x, 26 ≤ cost G x {v}
  near : ∀ v ∈ R G x, 26 ≤ cost G x (row G (R G x) v)
  atI : edges G (R G x) = 26 → 26 ≤ cost G x I

def pen (n : ℕ) := n*n+20-9*n

def variance (G : Graph) (B : Bag) := ∑ v ∈ B, pen (d G B v)

lemma penId (n : ℕ) : pen n + 9*n = n*n+20 := by
  have h : 9*n ≤ n*n+20 := by
    rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h <;> nlinarith
  unfold pen
  omega

lemma penLow (n : ℕ) : 8 ≤ pen n + 2*n := by
  have := penId n
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h <;> nlinarith

lemma scale {α : Type} [DecidableEq α] (b : Finset α) (c : ℕ) (f : α → ℕ) :
    (∑ v ∈ b, c * f v) = c * ∑ v ∈ b, f v := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert v b hv ih => rw [sum_insert hv, sum_insert hv, ih, Nat.mul_add]

lemma lowV (G : Graph) (B J : Bag) (sub : J ⊆ B) :
    8*J.card ≤ variance G B + 2*vol G B J := by
  have H : (∑ _v ∈ J, 8) ≤ ∑ v ∈ J, (pen (d G B v) + 2 * d G B v) :=
    sum_le_sum (fun v _ => penLow _)
  have hh : (∑ v ∈ J, pen (d G B v)) ≤ variance G B := sum_le_sum_of_subset sub
  simp only [sum_add_distrib, scale, sum_const, nsmul_eq_mul, Nat.cast_id] at H
  unfold vol
  omega

lemma atEmpty (G : Graph) (x : V) : cost G x ∅ = edges G (R G x) := by
  simp [cost, hEq, edges]

lemma atSingle (G : Graph) (x v : V) (hv : v ∈ R G x) :
    cost G x {v} + d G (R G x) v = edges G (R G x) + d G (S G x) v := by
  have he := independentCut G (R G x) {v} (by simpa) (by simp [ind])
  simp only [vol, sum_singleton] at he
  have hj (s : V) : h (row G (R G x) s) {v} = a G v s := by
    rw [hEq]
    by_cases hvs : G.Adj v s
    · have hin : v ∈ row G (R G x) s := mem_filter.mpr ⟨hv,hvs.symm⟩
      have hi : row G (R G x) s ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hin)
      simp [hi,a,hvs]
    · have hout : v ∉ row G (R G x) s := fun h => hvs (mem_filter.mp h).2.symm
      have hi : row G (R G x) s ∩ {v} = ∅ := by ext u; simp; rintro h rfl; exact hout h
      simp [hi,a,hvs]
  simp only [cost,hj,adeg]
  omega

lemma failN (G : Graph) (x : V) (I : Bag) (ht : G.CliqueFree 3)
    (fail : TinyBad G x I) (v : V) (hv : v ∈ R G x) :
    26 + vol G (R G x) (row G (R G x) v) ≤
      edges G (R G x) + ∑ s ∈ S G x, h (row G (R G x) s) (row G (R G x) v) := by
  have hh := independentCut G (R G x) (row G (R G x) v) (rowSub ..) (indRow G ht _ _)
  have hc := fail.near v hv
  unfold cost at hc
  omega

def small (G : Graph) (B I : Bag) := (B \ I).filter (fun v => 2 * d G I v ≤ I.card)

def big (G : Graph) (B I : Bag) := (B \ I) \ small G B I

lemma smallSub (G : Graph) (B I : Bag) : small G B I ⊆ B \ I := filter_subset _ _

lemma pieces (G : Graph) (B I : Bag) (sub : I ⊆ B) (f : V → ℕ) :
    (∑ v ∈ big G B I, f v) + (∑ v ∈ small G B I, f v) + (∑ v ∈ I, f v) =
      ∑ v ∈ B, f v := by
  rw [big, sum_sdiff (smallSub G B I), sum_sdiff sub]

lemma inBig (G : Graph) (B I : Bag) (v : V) (hv : v ∈ big G B I) :
    v ∈ B \ I ∧ I.card < 2*d G I v := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
  exact ⟨h₁, by by_contra hh; exact h₂ (mem_filter.mpr ⟨h₁,by omega⟩)⟩

lemma across (G : Graph) (ht : G.CliqueFree 3) (J : Bag) {v w : V}
    (hadj : G.Adj v w) : d G J v + d G J w ≤ J.card := by
  have H : Disjoint (row G J v) (row G J w) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact noTriangle G ht (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hadj
  unfold d
  rw [← card_union_of_disjoint H]
  exact card_le_card (union_subset (rowSub ..) (rowSub ..))

lemma bigInd (G : Graph) (ht : G.CliqueFree 3) (B I : Bag) : ind G (big G B I) := by
  intro u hu v hv he
  have := across G ht I he
  have := (inBig G B I u hu).2
  have := (inBig G B I v hv).2
  omega

lemma selfZero (G : Graph) (J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    d G J v = 0 := by
  rw [← adeg]
  exact sum_eq_zero (fun u hu => by simp [a, hi v hv u hu])

lemma volZero (G : Graph) (J : Bag) (hi : ind G J) : vol G J J = 0 :=
  sum_eq_zero (selfZero G J hi)

lemma scoreHit (G : Graph) (B I : Bag) (sub : I ⊆ B) (v : V) :
    h I (row G B v) = min (d G I v) (1 + I.card - d G I v) := by
  rw [hEq,hit G B I sub]
  have hh := card_sdiff_add_card_inter I (row G B v)
  rw [hit G B I sub] at hh
  unfold d
  omega

lemma vols (G : Graph) (B I X : Bag) (sub : I ⊆ B) :
    vol G X (big G B I) + vol G X (small G B I) + vol G X I = vol G X B :=
  pieces G B I sub (d G X)

lemma crossing (G : Graph) (B I : Bag) (ht : G.CliqueFree 3) (sub : I ⊆ B)
    (hi : ind G I) :
    edges G B ≤ vol G B (small G B I) + vol G I (big G B I) := by
  let L := small G B I
  let Y := big G B I
  have H (X : Bag) : vol G X Y + vol G X L + vol G X I = vol G B X :=
    (vols G B I X sub).trans (volSym ..)
  have a := H B
  have b := H I
  have c := H Y
  have d := H L
  rw [sumdeg] at a
  rw [volZero _ _ hi] at b
  rw [volZero _ _ (bigInd G ht B I), volSym G Y I, volSym G Y L] at c
  rw [volSym G L I] at d
  change edges G B ≤ vol G B L + vol G I Y
  omega

lemma levelSums (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    let L := small G B I
    let Y := big G B I
    merit G B I + vol G I Y = vol G I L + Y.card * (I.card + 1) ∧
      vol G I L ≤ L.card * (I.card / 2) ∧
      Y.card * (I.card / 2 + 1) ≤ vol G I Y := by
  let L := small G B I
  let Y := big G B I
  let f := fun v => h I (row G B v)
  have hi₀ : (∑ v ∈ I, f v) = 0 := sum_eq_zero (zeroHit G B I hi)
  have hl (v : V) (hv : v ∈ L) : 2 * d G I v ≤ I.card := (mem_filter.mp hv).2
  have hy (v : V) (hv : v ∈ Y) : I.card < 2*d G I v := (inBig G B I v hv).2
  have hf (v : V) : f v = min (d G I v) (1 + I.card - d G I v) := scoreHit G B I sub v
  have ha : (∑ v ∈ L, f v) = vol G I L := by
    apply sum_congr rfl
    intro v hv
    have := hl v hv
    rw [hf]
    omega
  have hb : (∑ v ∈ Y, f v) + vol G I Y = Y.card * (I.card+1) := by
    have hh : (∑ v ∈ Y, (f v + d G I v)) = ∑ _v ∈ Y, (I.card+1) := by
      apply sum_congr rfl
      intro v hv
      have := hy v hv
      have hd : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [hf]
      omega
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,vol, Nat.mul_add] using hh
  have htot : (∑ v ∈ Y, f v) + (∑ v ∈ L, f v) + (∑ v ∈ I, f v) = merit G B I :=
    pieces G B I sub f
  dsimp only
  constructor
  · change _ + vol G I Y = vol G I L + Y.card * _
    omega
  constructor
  · calc
      _ ≤ ∑ _v ∈ L, I.card / 2 := sum_le_sum (fun v hv => by have := hl v hv; omega)
      _ = _ := by simp [L]
  · have H : (∑ _v ∈ Y, (I.card / 2 + 1)) ≤ vol G I Y :=
      sum_le_sum (fun v hv => by have := hy v hv; omega)
    simpa [Y] using H

lemma onlyOutside (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    (∑ v ∈ B \ I, h I (row G B v)) = merit G B I := by
  have hm := sum_eq_zero (zeroHit G B I hi)
  unfold merit
  rw [← sum_sdiff sub,hm,add_zero]

lemma diffVol (G : Graph) (B I J : Bag) (sub : I ⊆ B) :
    vol G (B \ I) J + vol G I J = vol G B J := by
  rw [volSym G (B \ I) J, volSym G I J, volSym G B J]
  exact sum_sdiff sub

lemma outsideCap (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    merit G B I + vol G B I ≤ (B.card-I.card)*(1+I.card) := by
  have hs : vol G I (B \ I) = vol G B I := by
    have h := diffVol G B I I sub
    rw [volZero G I hi,volSym G (B \ I) I] at h
    exact h
  rw [← onlyOutside G B I sub hi,← hs,vol,← sum_add_distrib]
  calc
    _ ≤ ∑ _v ∈ B \ I, (1+I.card) := by
      apply sum_le_sum
      intro v _
      have cap : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [scoreHit G B I sub]
      omega
    _ = _ := by simp [card_sdiff_of_subset sub]

def basic (G : Graph) (B : Bag) : List Bag :=
  [∅] ++ B.toList.map (fun v => {v}) ++ B.toList.map (row G B)

lemma largeNumerals (n k : ℕ) (hn : n ≤ 11) (hk : k ≤ n) :
    (24-n)*((n-k)*((k+1)/2))+20*n < 468 := by
  have h : ∀ u v : Fin 12, v.val ≤ u.val →
      (24-u.val)*((u.val-v.val)*((v.val+1)/2))+20*u.val < 468 := by decide +kernel
  exact h ⟨n,by omega⟩ ⟨k,by omega⟩ hk

lemma twelveOptions (k f : ℕ) (hk : k ≤ 12) (lo : 19 ≤ f)
    (hi : f ≤ (12-k)*((k+1)/2)) : k=5 ∨ (k=7 ∧ f ≤ 20) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨
    k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 by omega) with
    h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> omega

lemma twelveBound (G : Graph) (B I : Bag) (hc : B.card=12) (ht : G.CliqueFree 3)
    (sub : I ⊆ B) (hi : ind G I) (he : 26 ≤ edges G B)
    (hd : ∀ v ∈ B, 2*d G B v+14 ≤ edges G B)
    (hm : 72+6*edges G B+variance G B ≤ 12*merit G B I) : False := by
  have hb := meritBound G B I sub hi
  rw [hc] at hb
  have hk := card_le_card sub
  rcases twelveOptions I.card (merit G B I) (by omega) (by omega) hb with k|⟨k,lim⟩
  swap
  · have hl := lowV G B I sub
    have hu := outsideCap G B I sub hi
    rw [hc,k] at hu
    omega
  let L := small G B I
  let Y := big G B I
  have sz : Y.card+L.card+I.card=12 := by simpa [Y,L,hc] using pieces G B I sub (fun _ => 1)
  have ht' : edges G B ≤ vol G B L + vol G I Y := crossing G B I ht sub hi
  have hcap : 2*vol G B L + L.card*14 ≤ L.card*edges G B := by
    have H := sum_le_sum (s := L) (fun v hv => hd v (sdiff_subset (smallSub G B I hv)))
    simpa only [vol,sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] using H
  have hs := levelSums G B I sub hi
  rw [k] at hs
  change merit G B I + vol G I Y = vol G I L + Y.card*6 ∧
    vol G I L ≤ L.card*2 ∧ Y.card*3 ≤ vol G I Y at hs
  have big : L.card=2 := by
    by_contra hn
    rcases (show L.card=0 ∨ L.card=1 by omega) with h|h <;> rw [h] at hcap <;> omega
  have hvol : vol G I Y + vol G I L = vol G B I := by
    have H := vols G B I I sub
    rw [volZero G I hi,volSym G I B, add_zero] at H
    exact H
  have lv := lowV G B I sub
  omega

lemma largeImpossible (G : Graph) (x : V) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x)
    (bad : ∀ T ∈ basic G (R G x), 26 ≤ cost G x T) : False := by
  let B := R G x
  let A := S G x
  have ha : A.card = G.degree x := rfl
  have hc : B.card + A.card = 24 := by
    have h := sep G x (fun _ => 1)
    simp at h
    unfold B A
    omega
  obtain ⟨i,hi,hp⟩ := exists_max_image A (fun s => merit G B (row G B s)) (card_pos.mp (by omega))
  let I := row G B i
  have sub : I ⊆ B := rowSub ..
  have indI : ind G I := indRow G ht B i
  have fail : TinyBad G x ∅ := by
    refine ⟨bad ∅ (by simp [basic]),?_,?_,fun _ => bad ∅ (by simp [basic])⟩
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inr ⟨v,hv,rfl⟩)
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inr ⟨v,hv,rfl⟩
  have he : 26 ≤ edges G B := by simpa only [atEmpty] using fail.zero
  let sq := ∑ v ∈ B, d G B v * d G B v
  have eq : variance G B + 18*edges G B = sq+20*B.card := by
    have h := sum_congr (s₁ := B) rfl (fun v _ => penId (d G B v))
    simp only [sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change variance G B + 9*vol G B B = sq+B.card*20 at h
    rw [sumdeg] at h
    omega
  have lower : B.card*26+sq ≤ B.card*edges G B + ∑ s ∈ A, merit G B (row G B s) := by
    have hh := sum_le_sum (failN G x ∅ ht fail)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,squareSum] at hh
    unfold merit
    rw [sum_comm]
    exact hh
  have upper : (∑ s ∈ A, merit G B (row G B s)) ≤ A.card*merit G B I := by
    simpa [I] using sum_le_sum hp
  by_cases h₁ : B.card=12
  · have h₂ : A.card=12 := by omega
    rw [h₁] at lower eq
    rw [h₂] at upper
    apply twelveBound G B I h₁ ht sub indI he _ (by omega)
    intro v hv
    have hh := fail.one v hv
    have h₃ : cost G x {v} + d G B v = edges G B + d G A v := atSingle G x v hv
    have h₄ : G.degree v = d G B v + d G A v + a G v x := totaldeg G x v
    have := mx v
    omega
  have num := largeNumerals B.card I.card (by omega) (card_le_card sub)
  have prod := Nat.mul_le_mul_left A.card (meritBound G B I sub indI)
  have hh : 24 - B.card = A.card := by omega
  rw [hh] at num
  have e₁ : 468+B.card*edges G B ≤ 18*edges G B + B.card*26 := by
    have h₂ : B.card ≤ 18 := by omega
    nlinarith only [h₂,he]
  omega

theorem highDegree25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) := by
  constructor
  · have h := sep G x (fun _ => 1)
    have ha : (S G x).card = G.degree x := rfl
    simp [ha] at h
    simp [basic]
    omega
  by_contra hn
  apply largeImpossible G x ht hx mx
  intro T hT
  by_contra low
  apply hn
  refine ⟨T,hT,?_⟩
  rw [exactCost G x ht]
  omega

/-- For any maximum-degree root of degree exactly 12, one of the 25 basic
trials leaves at most 25 undirected monochromatic edges. Each such edge
contributes twice to the sum in the conclusion. -/
theorem degreeTwelve25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : G.degree x = 12) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) :=
  highDegree25 G x ht (by omega) mx

end Split11

end

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H1 := by
  intro G x triangleFree rootDegree maximal
  obtain ⟨_, T, _, good⟩ := Split11.highDegree25 G x triangleFree rootDegree maximal
  exact ⟨Split11.paint G x T, good⟩
