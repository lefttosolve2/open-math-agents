import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-! # Elementary proof of Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H1.R1.H2

Every triangle-free graph `K` on `Fin 21` having a vertex `v` of degree 11
admits a 2-coloring with at most 16 monochromatic edges (32 ordered pairs).

Let `N = N(v)` (independent, size 11) and `R = (insert v N)^c` (size 9),
and let `H = K[R]` be the 9-vertex triangle-free graph induced on `R`.
1. If `e(H) ≤ 16`, color `N` true and `R ∪ {v}` false: monochromatic edges = `e(H) ≤ 16`.
2. If `e(H) ≥ 17` and `H` is bipartite with parts `A, B`, then `|A||B| - e(H) ≤ 3`, so every
   independent set `S ⊆ R` satisfies `|S ∩ A| * |S ∩ B| ≤ 3`. Averaging the two greedy
   extensions of `(A → false, B → true, v → false/true)` gives total cost `≤ 33`, hence `≤ 16`.
3. If `e(H) ≥ 17` and `H` is non-bipartite, a max-degree neighborhood split forces a 5-cycle
   in `H`, and edge-counting (`5 + 8 + 4 = 17`) forces `H` to be a complete blow-up of `C_5`
   with 17 edges. Averaging the 10 greedy extensions of the five canonical `C_5` cuts (paired
   with `v → false/true`) gives total cost `≤ 34 + 11 * 11 = 155 < 170`, hence `≤ 15 ≤ 16`.
-/

namespace OMA.P_Erdos23_n5_21_deg11

open Finset SimpleGraph
open scoped Classical BigOperators

private noncomputable def ordLoss {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0

private lemma mantel_le_four {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (hcard : Fintype.card V ≤ 4) :
    G.edgeFinset.card ≤ 4 := by
  have hb := CliqueFree.card_edgeFinset_le (r := 2) tri
  have hcalc : ∀ n : ℕ, n ≤ 4 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 4 := by
    intro n hn; interval_cases n <;> decide
  exact hb.trans (hcalc _ hcard)

private lemma ordSum_eq_twice_edges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i : V, ∑ j : V, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  have row (i : V) : (∑ j : V, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  simp_rw [row]
  exact G.sum_degrees_eq_twice_card_edges

private lemma ordSum_subset_le_eight (H : SimpleGraph (Fin 9)) (tri : H.CliqueFree 3)
    (S : Finset (Fin 9)) (hS : S.card ≤ 4) :
    (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) ≤ 8 := by
  let inc : ↥S ↪ Fin 9 := Function.Embedding.subtype fun x => x ∈ S
  let HS : SimpleGraph ↥S := H.comap inc
  have htriS : HS.CliqueFree 3 := tri.comap (Embedding.comap inc H).isContained
  have hcS : Fintype.card ↥S ≤ 4 := by simpa [Fintype.card_coe] using hS
  have hm := mantel_le_four HS htriS hcS
  have hsum : (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) = 2 * HS.edgeFinset.card := by
    rw [← ordSum_eq_twice_edges HS, ← sum_coe_sort S]
    apply sum_congr rfl; intro x _
    rw [← sum_coe_sort S]; rfl
  omega

/-- Greedy extension of a coloring `(cR, cv)` on `R ∪ {v}` to the independent neighborhood `N(v)`. -/
private lemma greedy_extend (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (v : Fin 21) (e : Fin 9 ≃ ↥((insert v (K.neighborFinset v))ᶜ : Finset (Fin 21)))
    (H : SimpleGraph (Fin 9)) (hH : ∀ x y, H.Adj x y ↔ K.Adj (e x).1 (e y).1)
    (cR : Fin 9 → Bool) (cv : Bool) :
    ∃ c : Fin 21 → Bool,
      ordLoss K c = ordLoss H cR +
        2 * ∑ u ∈ K.neighborFinset v,
          min ((if cv = false then 1 else 0) +
                (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = false).card)
              ((if cv = true then 1 else 0) +
                (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = true).card) := by
  let N := K.neighborFinset v
  let R : Finset (Fin 21) := (insert v N)ᶜ
  let n0 (u : Fin 21) : ℕ :=
    (if cv = false then 1 else 0) +
      (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = false).card
  let n1 (u : Fin 21) : ℕ :=
    (if cv = true then 1 else 0) +
      (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = true).card
  let c : Fin 21 → Bool := fun x =>
    if hx : x ∈ R then cR (e.symm ⟨x, hx⟩)
    else if x = v then cv
    else decide (n1 x < n0 x)
  have hvNotN : v ∉ N := by simp [N]
  have hvNotR : v ∉ R := by simp [R]
  have hNR : Disjoint N R := disjoint_left.mpr fun x hx hxr =>
    (mem_compl.mp hxr) (mem_insert_of_mem hx)
  have hcR : ∀ x : Fin 9, c (e x).1 = cR x := by
    intro x
    have hx : (e x).1 ∈ R := (e x).2
    simp only [c, dif_pos hx]
    exact congrArg cR (e.symm_apply_apply x)
  have hcv : c v = cv := by simp only [c, dif_neg hvNotR, ite_true]
  have hcN : ∀ u ∈ N, c u = decide (n1 u < n0 u) := by
    intro u hu
    have huR : u ∉ R := disjoint_left.mp hNR hu
    have huv : u ≠ v := fun h => hvNotN (h ▸ hu)
    simp only [c, dif_neg huR, if_neg huv]
  have hNindep : ∀ u ∈ N, ∀ w ∈ N, ¬ K.Adj u w := by
    intro u hu w hw hadj
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨(K.mem_neighborFinset v u).mp hu, (K.mem_neighborFinset v w).mp hw, hadj⟩)
  have hvNoR : ∀ x ∈ R, ¬ K.Adj v x := by
    intro x hx hadj
    exact (mem_compl.mp hx) (mem_insert_of_mem ((K.mem_neighborFinset v x).mpr hadj))
  let term (i j : Fin 21) : ℕ := if K.Adj i j ∧ c i = c j then 1 else 0
  have hterm_symm (i j : Fin 21) : term i j = term j i := by
    by_cases h : K.Adj i j ∧ c i = c j
    · have h' : K.Adj j i ∧ c j = c i := ⟨h.1.symm, h.2.symm⟩
      simp only [term, if_pos h, if_pos h']
    · have h' : ¬ (K.Adj j i ∧ c j = c i) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp only [term, if_neg h, if_neg h']
  have huniv : (univ : Finset (Fin 21)) = R ∪ (insert v N) := by
    ext x; simp only [mem_univ, mem_union, mem_compl, true_iff, R]
    exact (Classical.em (x ∈ insert v N)).symm
  have hdisj1 : Disjoint R (insert v N) := disjoint_compl_left
  have hrow_v : ∑ j : Fin 21, term v j = ∑ u ∈ N, term v u := by
    rw [huniv, sum_union hdisj1, sum_insert hvNotN]
    have hR0 : ∑ j ∈ R, term v j = 0 := sum_eq_zero fun j hj => by
      simp only [term, hvNoR j hj, false_and, ite_false]
    have hv0 : term v v = 0 := by simp only [term, K.loopless.irrefl, false_and, ite_false]
    omega
  have hrow_R (x : Fin 21) (hx : x ∈ R) :
      ∑ j : Fin 21, term x j = (∑ y ∈ R, term x y) + ∑ u ∈ N, term x u := by
    rw [huniv, sum_union hdisj1, sum_insert hvNotN]
    have hxv : term x v = 0 := by
      have : ¬ K.Adj x v := fun h => hvNoR x hx h.symm
      simp only [term, this, false_and, ite_false]
    omega
  have hrow_N (u : Fin 21) (hu : u ∈ N) :
      ∑ j : Fin 21, term u j = term u v + ∑ x ∈ R, term u x := by
    rw [huniv, sum_union hdisj1, sum_insert hvNotN]
    have hN0 : ∑ w ∈ N, term u w = 0 := sum_eq_zero fun w hw => by
      simp only [term, hNindep u hu w hw, false_and, ite_false]
    omega
  have hRR : (∑ x ∈ R, ∑ y ∈ R, term x y) = ordLoss H cR := by
    rw [← sum_coe_sort R, ← Equiv.sum_comp e]
    unfold ordLoss
    apply sum_congr rfl; intro x _
    rw [← sum_coe_sort R, ← Equiv.sum_comp e]
    apply sum_congr rfl; intro y _
    simp only [term, hcR, hH]
  have hNu (u : Fin 21) (hu : u ∈ N) :
      term u v + ∑ x ∈ R, term u x = min (n0 u) (n1 u) := by
    have huv : K.Adj u v := ((K.mem_neighborFinset v u).mp hu).symm
    have hRsum (b : Bool) :
        (∑ x ∈ R, if K.Adj u x ∧ b = c x then (1 : ℕ) else 0) =
          (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = b).card := by
      rw [← sum_coe_sort R, ← Equiv.sum_comp e, card_filter]
      apply sum_congr rfl; intro x _
      rw [hcR x]
      by_cases ha : K.Adj u (e x).1
      · cases b <;> cases cR x <;> simp [ha]
      · simp [ha]
    have hcu := hcN u hu
    by_cases hlt : n1 u < n0 u
    · have hcu' : c u = true := by rw [hcu, decide_eq_true hlt]
      have h1 : term u v = if cv = true then 1 else 0 := by
        simp only [term, huv, hcu', hcv, true_and]
        cases cv <;> rfl
      have h2 : (∑ x ∈ R, term u x) =
          (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = true).card := by
        rw [← hRsum true]
        exact sum_congr rfl fun x _ => by simp only [term, hcu']
      rw [h1, h2]
      change n1 u = min (n0 u) (n1 u)
      omega
    · have hcu' : c u = false := by rw [hcu, decide_eq_false hlt]
      have h1 : term u v = if cv = false then 1 else 0 := by
        simp only [term, huv, hcu', hcv, true_and]
        cases cv <;> rfl
      have h2 : (∑ x ∈ R, term u x) =
          (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR x = false).card := by
        rw [← hRsum false]
        exact sum_congr rfl fun x _ => by simp only [term, hcu']
      rw [h1, h2]
      change n0 u = min (n0 u) (n1 u)
      omega
  refine ⟨c, ?_⟩
  let rowSum (i : Fin 21) : ℕ := ∑ j : Fin 21, term i j
  change (∑ i : Fin 21, rowSum i) = _
  rw [huniv, sum_union hdisj1, sum_insert hvNotN]
  have hA : (∑ x ∈ R, rowSum x) =
      (∑ x ∈ R, ∑ y ∈ R, term x y) + ∑ x ∈ R, ∑ u ∈ N, term x u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => hrow_R x hx
  have hB : (∑ u ∈ N, rowSum u) =
      (∑ u ∈ N, term u v) + ∑ u ∈ N, ∑ x ∈ R, term u x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u hu => hrow_N u hu
  have hcomm1 : (∑ x ∈ R, ∑ u ∈ N, term x u) = ∑ u ∈ N, ∑ x ∈ R, term u x := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => hterm_symm x u
  have hcomm2 : (∑ u ∈ N, term v u) = ∑ u ∈ N, term u v :=
    sum_congr rfl fun u _ => hterm_symm v u
  have hNsum : (∑ u ∈ N, term u v) + (∑ u ∈ N, ∑ x ∈ R, term u x) =
      ∑ u ∈ N, min (n0 u) (n1 u) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u hu => hNu u hu
  have hrv : rowSum v = ∑ u ∈ N, term v u := hrow_v
  rw [hA, hrv, hB, hRR, hcomm1, hcomm2]
  change _ = ordLoss H cR + 2 * ∑ u ∈ N, min (n0 u) (n1 u)
  omega

/-- Arithmetic bound for the bipartite case. -/
private lemma min_pair_le_three (a b : ℕ) (h : a * b ≤ 3) :
    min (1 + a) b + min a (1 + b) ≤ 3 := by
  by_cases ha : a ≤ 1
  · omega
  · by_cases hb : b ≤ 1
    · omega
    · nlinarith

/-- Bipartite `H` on 9 vertices with at least 17 edges gives a cut of ordered loss `≤ 32`. -/
private lemma case_bipartite (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (v : Fin 21) (hv : K.degree v = 11)
    (e : Fin 9 ≃ ↥((insert v (K.neighborFinset v))ᶜ : Finset (Fin 21)))
    (H : SimpleGraph (Fin 9)) (hH : ∀ x y, H.Adj x y ↔ K.Adj (e x).1 (e y).1)
    (he : 34 ≤ ∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0)
    (f : Fin 9 → Bool) (hf : ∀ x y, H.Adj x y → f x ≠ f y) :
    ∃ c : Fin 21 → Bool, ordLoss K c ≤ 32 := by
  let N := K.neighborFinset v
  have hNcard : N.card = 11 := by simp [N, hv]
  have hlossH : ordLoss H f = 0 := by
    unfold ordLoss
    apply sum_eq_zero; intro x _
    apply sum_eq_zero; intro y _
    by_cases hadj : H.Adj x y
    · simp only [hadj, hf x y hadj, and_false, ite_false]
    · simp only [hadj, false_and, ite_false]
  let A := univ.filter fun x : Fin 9 => f x = false
  let B := univ.filter fun x : Fin 9 => f x = true
  have hABdisj : Disjoint A B := disjoint_left.mpr fun x ha hb => by
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    exact Bool.false_ne_true (h1.symm.trans h2)
  have hABunion : A ∪ B = univ := by
    ext x; cases hx : f x <;> simp [A, B, hx]
  have hABcard : A.card + B.card = 9 := by
    rw [← card_union_of_disjoint hABdisj, hABunion]; simp
  have hABprod : A.card * B.card ≤ 20 := by
    have ha9 : A.card ≤ 9 := by omega
    interval_cases hA : A.card <;> omega
  have hedgeAB : 17 ≤ ∑ x ∈ A, ∑ y ∈ B, if H.Adj x y then (1 : ℕ) else 0 := by
    have hrowA (x : Fin 9) (hx : x ∈ A) :
        (∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
          ∑ y ∈ B, if H.Adj x y then (1 : ℕ) else 0 := by
      rw [← hABunion, sum_union hABdisj]
      have hAA : ∑ y ∈ A, (if H.Adj x y then (1 : ℕ) else 0) = 0 := sum_eq_zero fun y hy => by
        have : ¬ H.Adj x y := fun h =>
          hf x y h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        simp only [if_neg this]
      omega
    have hrowB (x : Fin 9) (hx : x ∈ B) :
        (∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
          ∑ y ∈ A, if H.Adj x y then (1 : ℕ) else 0 := by
      rw [← hABunion, sum_union hABdisj]
      have hBB : ∑ y ∈ B, (if H.Adj x y then (1 : ℕ) else 0) = 0 := sum_eq_zero fun y hy => by
        have : ¬ H.Adj x y := fun h =>
          hf x y h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        simp only [if_neg this]
      omega
    have hsplit : (∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
        (∑ x ∈ A, ∑ y ∈ B, if H.Adj x y then (1 : ℕ) else 0) +
        (∑ x ∈ B, ∑ y ∈ A, if H.Adj x y then (1 : ℕ) else 0) := by
      let rH (x : Fin 9) := ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0
      change (∑ x : Fin 9, rH x) = _
      rw [← hABunion, sum_union hABdisj]
      exact congrArg₂ (· + ·) (sum_congr rfl hrowA) (sum_congr rfl hrowB)
    have hcomm : (∑ x ∈ B, ∑ y ∈ A, if H.Adj x y then (1 : ℕ) else 0) =
        ∑ x ∈ A, ∑ y ∈ B, if H.Adj x y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [H.adj_comm]
    omega
  have hnonedges : ((A ×ˢ B).filter fun p => ¬ H.Adj p.1 p.2).card ≤ 3 := by
    have htot := card_filter_add_card_filter_not (s := A ×ˢ B) (p := fun p => H.Adj p.1 p.2)
    have hyes : ((A ×ˢ B).filter fun p => H.Adj p.1 p.2).card =
        ∑ x ∈ A, ∑ y ∈ B, if H.Adj x y then (1 : ℕ) else 0 := by
      rw [card_filter, sum_product]
    rw [card_product] at htot
    omega
  obtain ⟨c0, hc0⟩ := greedy_extend K tri v e H hH f false
  obtain ⟨c1, hc1⟩ := greedy_extend K tri v e H hH f true
  rw [hlossH, zero_add] at hc0 hc1
  let a (u : Fin 21) := (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ f x = false).card
  let b (u : Fin 21) := (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ f x = true).card
  have hu_bound (u : Fin 21) : min (1 + a u) (b u) + min (a u) (1 + b u) ≤ 3 := by
    apply min_pair_le_three
    let SA := univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ f x = false
    let SB := univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ f x = true
    have hsub : SA ×ˢ SB ⊆ (A ×ˢ B).filter fun p => ¬ H.Adj p.1 p.2 := by
      intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'.2⟩,
        mem_filter.mpr ⟨mem_univ _, h2'.2⟩⟩, fun hadj => ?_⟩
      exact tri _ (is3Clique_triple_iff.mpr ⟨h1'.1, h2'.1, (hH _ _).mp hadj⟩)
    calc a u * b u = (SA ×ˢ SB).card := (card_product SA SB).symm
      _ ≤ ((A ×ˢ B).filter fun p => ¬ H.Adj p.1 p.2).card := card_le_card hsub
      _ ≤ 3 := hnonedges
  have hsum : (∑ u ∈ N, min (1 + a u) (b u)) + (∑ u ∈ N, min (a u) (1 + b u)) ≤ 33 := by
    rw [← sum_add_distrib]
    calc ∑ u ∈ N, (min (1 + a u) (b u) + min (a u) (1 + b u))
        ≤ ∑ _u ∈ N, (3 : ℕ) := sum_le_sum fun u _ => hu_bound u
      _ = 33 := by simp [hNcard]
  have hc0' : ordLoss K c0 = 2 * ∑ u ∈ N, min (1 + a u) (b u) := by
    simpa [a, b, N] using hc0
  have hc1' : ordLoss K c1 = 2 * ∑ u ∈ N, min (a u) (1 + b u) := by
    simpa [a, b, N] using hc1
  by_cases hle : (∑ u ∈ N, min (1 + a u) (b u)) ≤ 16
  · exact ⟨c0, by omega⟩
  · exact ⟨c1, by omega⟩

/-- Every non-bipartite triangle-free graph on 9 vertices with at least 17 edges contains a `C_5`. -/
private lemma exists_c5_of_nonbip_nine (H : SimpleGraph (Fin 9)) (tri : H.CliqueFree 3)
    (he : 34 ≤ ∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0)
    (hnb : ¬ ∃ f : Fin 9 → Bool, ∀ x y, H.Adj x y → f x ≠ f y) :
    ∃ w : Fin 5 → Fin 9, ∀ i : Fin 5, H.Adj (w i) (w (i + 1)) := by
  by_contra hno5
  obtain ⟨r, _, hrmax⟩ := exists_max_image (univ : Finset (Fin 9)) (fun x => H.degree x) univ_nonempty
  have hd4 : 4 ≤ H.degree r := by
    by_contra hd3
    have hsum : ∑ x : Fin 9, H.degree x ≤ 27 := by
      calc ∑ x : Fin 9, H.degree x ≤ ∑ _x : Fin 9, 3 :=
            sum_le_sum fun x _ => by have := hrmax x (mem_univ x); omega
        _ = 27 := by simp
    have h2e := ordSum_eq_twice_edges H
    have hdeg := H.sum_degrees_eq_twice_card_edges
    omega
  let L1 := H.neighborFinset r
  let L2 := (insert r L1)ᶜ
  let Z := L2.filter fun z => ∀ a ∈ L1, ¬ H.Adj z a
  let M := L2 \ Z
  have hrNotL1 : r ∉ L1 := by simp [L1]
  have hL1card : L1.card = H.degree r := H.card_neighborFinset_eq_degree r
  have hL2card : L2.card + H.degree r = 8 := by
    have h1 := card_compl_add_card (insert r L1)
    rw [card_insert_of_notMem hrNotL1, hL1card] at h1
    simp only [Fintype.card_fin] at h1
    change L2.card + (H.degree r + 1) = 9 at h1
    omega
  have hL1indep : ∀ a ∈ L1, ∀ b ∈ L1, ¬ H.Adj a b := fun a ha b hb hab =>
    tri _ (is3Clique_triple_iff.mpr
      ⟨(H.mem_neighborFinset r a).mp ha, (H.mem_neighborFinset r b).mp hb, hab⟩)
  have hMindep : ∀ x ∈ M, ∀ y ∈ M, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hxL2 : x ∈ L2 := (mem_sdiff.mp hx).1
    have hyL2 : y ∈ L2 := (mem_sdiff.mp hy).1
    have hxNotZ : x ∉ Z := (mem_sdiff.mp hx).2
    have hyNotZ : y ∉ Z := (mem_sdiff.mp hy).2
    simp only [Z, mem_filter, hxL2, true_and, not_forall, Classical.not_not] at hxNotZ
    simp only [Z, mem_filter, hyL2, true_and, not_forall, Classical.not_not] at hyNotZ
    obtain ⟨a, ha, hxa⟩ := hxNotZ
    obtain ⟨b, hb, hyb⟩ := hyNotZ
    apply hno5
    refine ⟨![r, a, x, y, b], fun i => ?_⟩
    fin_cases i
    · exact (H.mem_neighborFinset r a).mp ha
    · exact hxa.symm
    · exact hxy
    · exact hyb
    · exact ((H.mem_neighborFinset r b).mp hb).symm
  have hZedge : ∃ x ∈ Z, ∃ y ∈ Z, H.Adj x y := by
    by_contra hZindep
    push Not at hZindep
    apply hnb
    refine ⟨fun u => decide (u ∈ L1 ∪ Z), fun x y hxy hcol => ?_⟩
    have heq : (x ∈ L1 ∪ Z) ↔ (y ∈ L1 ∪ Z) := decide_eq_decide.mp hcol
    by_cases hx : x ∈ L1 ∪ Z
    · have hy : y ∈ L1 ∪ Z := heq.mp hx
      rcases mem_union.mp hx with hx1 | hxZ <;> rcases mem_union.mp hy with hy1 | hyZ
      · exact hL1indep x hx1 y hy1 hxy
      · exact (mem_filter.mp hyZ).2 x hx1 hxy.symm
      · exact (mem_filter.mp hxZ).2 y hy1 hxy
      · exact hZindep x hxZ y hyZ hxy
    · have hy : y ∉ L1 ∪ Z := fun h => hx (heq.mpr h)
      have hmemM (u : Fin 9) (hu : u ∉ L1 ∪ Z) : u = r ∨ u ∈ M := by
        simp only [mem_union, not_or] at hu
        by_cases hur : u = r
        · exact Or.inl hur
        · right
          refine mem_sdiff.mpr ⟨?_, hu.2⟩
          simp [L2, hur, hu.1]
      rcases hmemM x hx with hxr | hxM <;> rcases hmemM y hy with hyr | hyM
      · exact H.irrefl (hxr ▸ hyr ▸ hxy)
      · exact (mem_compl.mp (mem_sdiff.mp hyM).1)
          (mem_insert_of_mem ((H.mem_neighborFinset r y).mpr (hxr ▸ hxy)))
      · exact (mem_compl.mp (mem_sdiff.mp hxM).1)
          (mem_insert_of_mem ((H.mem_neighborFinset r x).mpr (hyr ▸ hxy.symm)))
      · exact hMindep x hxM y hyM hxy
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := hZedge
  have hZcard : 2 ≤ Z.card := by
    have hne : z1 ≠ z2 := fun h => H.irrefl (h ▸ hz12)
    have hsub : ({z1, z2} : Finset (Fin 9)) ⊆ Z := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    have := card_le_card hsub
    simpa [card_pair hne] using this
  have hZsub : Z ⊆ L2 := filter_subset _ _
  have hMcard : M.card + Z.card = L2.card := by
    simpa [M] using card_sdiff_add_card_eq_card hZsub
  have hL2edges : (∑ x ∈ L2, ∑ y ∈ L2, if H.Adj x y then (1 : ℕ) else 0) ≤ 8 :=
    ordSum_subset_le_eight H tri L2 (by omega)
  have hML1 : (∑ x ∈ M, ∑ y ∈ L1, if H.Adj x y then (1 : ℕ) else 0) ≤ M.card * L1.card := by
    calc (∑ x ∈ M, ∑ y ∈ L1, if H.Adj x y then (1 : ℕ) else 0)
        ≤ ∑ _x ∈ M, ∑ _y ∈ L1, (1 : ℕ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = M.card * L1.card := by simp
  have hdisj : Disjoint (insert r L1) L2 := disjoint_compl_right
  have huniv : (univ : Finset (Fin 9)) = insert r L1 ∪ L2 := by
    simpa [L2] using (union_compl (insert r L1)).symm
  have hL2split : L2 = M ∪ Z := (sdiff_union_of_subset hZsub).symm
  have hMZdisj : Disjoint M Z := sdiff_disjoint
  have htotal : (∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
      2 * H.degree r + 2 * (∑ x ∈ M, ∑ y ∈ L1, if H.Adj x y then (1 : ℕ) else 0) +
        (∑ x ∈ L2, ∑ y ∈ L2, if H.Adj x y then (1 : ℕ) else 0) := by
    have h0L2r : ∀ x ∈ L2, ¬ H.Adj x r := fun x hx h =>
      (mem_compl.mp hx) (mem_insert_of_mem ((H.mem_neighborFinset r x).mpr h.symm))
    have h0ZL1 : ∀ z ∈ Z, ∀ a ∈ L1, ¬ H.Adj z a := fun z hz a ha => (mem_filter.mp hz).2 a ha
    have h1 : (∑ y : Fin 9, if H.Adj r y then (1 : ℕ) else 0) = H.degree r := by
      rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    have h2 : (∑ a ∈ L1, ∑ y : Fin 9, if H.Adj a y then (1 : ℕ) else 0) =
        H.degree r + ∑ a ∈ L1, ∑ x ∈ M, if H.Adj a x then (1 : ℕ) else 0 := by
      have hrow (a : Fin 9) (ha : a ∈ L1) :
          (∑ y : Fin 9, if H.Adj a y then (1 : ℕ) else 0) =
            1 + ∑ x ∈ M, if H.Adj a x then (1 : ℕ) else 0 := by
        rw [huniv, sum_union hdisj, sum_insert hrNotL1, hL2split, sum_union hMZdisj]
        have har : H.Adj a r := ((H.mem_neighborFinset r a).mp ha).symm
        have haL1 : ∑ b ∈ L1, (if H.Adj a b then (1 : ℕ) else 0) = 0 :=
          sum_eq_zero fun b hb => by simp [hL1indep a ha b hb]
        have haZ : ∑ z ∈ Z, (if H.Adj a z then (1 : ℕ) else 0) = 0 :=
          sum_eq_zero fun z hz => by
            have : ¬ H.Adj a z := fun h => h0ZL1 z hz a ha h.symm
            simp only [if_neg this]
        simp [har, haL1, haZ]
      rw [sum_congr rfl hrow, sum_add_distrib]
      simp [hL1card]
    have h3 : (∑ x ∈ L2, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
        (∑ x ∈ M, ∑ a ∈ L1, if H.Adj x a then (1 : ℕ) else 0) +
          (∑ x ∈ L2, ∑ y ∈ L2, if H.Adj x y then (1 : ℕ) else 0) := by
      have hrow (x : Fin 9) (hx : x ∈ L2) :
          (∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
            (∑ a ∈ L1, if H.Adj x a then (1 : ℕ) else 0) +
              (∑ y ∈ L2, if H.Adj x y then (1 : ℕ) else 0) := by
        rw [huniv, sum_union hdisj, sum_insert hrNotL1]
        simp [h0L2r x hx]
      rw [sum_congr rfl hrow, sum_add_distrib]
      congr 1
      rw [hL2split, sum_union hMZdisj]
      have hZ0 : ∑ z ∈ Z, ∑ a ∈ L1, (if H.Adj z a then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun z hz => sum_eq_zero fun a ha => by simp [h0ZL1 z hz a ha]
      omega
    have hcomm : (∑ a ∈ L1, ∑ x ∈ M, if H.Adj a x then (1 : ℕ) else 0) =
        ∑ x ∈ M, ∑ a ∈ L1, if H.Adj x a then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp only [H.adj_comm]
    let rH (x : Fin 9) := ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0
    change (∑ x : Fin 9, rH x) = _
    rw [huniv, sum_union hdisj, sum_insert hrNotL1]
    change rH r + (∑ x ∈ L1, rH x) + (∑ x ∈ L2, rH x) = _
    dsimp only [rH]
    rw [h1, h2, h3, hcomm]
    omega
  have hd_le6 : H.degree r ≤ 6 := by omega
  have hM_le : M.card ≤ 6 - H.degree r := by omega
  have hprod : M.card * L1.card ≤ (6 - H.degree r) * H.degree r := by
    rw [hL1card]; exact Nat.mul_le_mul_right _ hM_le
  have hquad : H.degree r + (6 - H.degree r) * H.degree r ≤ 12 := by
    interval_cases hdv : H.degree r <;> omega
  omega

/-- Finite checks on `Fin 5` for the `C_5` blow-up case. -/
private lemma fin5_indep_le_two (b : Fin 5 → Bool)
    (h : ∀ i : Fin 5, ¬ (b i = true ∧ b (i + 1) = true)) :
    (∑ i : Fin 5, if b i = true then (1 : ℕ) else 0) ≤ 2 := by
  have hvec : ∀ b0 b1 b2 b3 b4 : Bool,
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (∀ i : Fin 5, ¬ (f i = true ∧ f (i + 1) = true)) →
      (∑ i : Fin 5, if f i = true then (1 : ℕ) else 0) ≤ 2 := by decide +kernel
  have heq : b = ![b 0, b 1, b 2, b 3, b 4] := by funext i; fin_cases i <;> rfl
  rw [heq] at h ⊢
  exact hvec _ _ _ _ _ h

private lemma fin5_indep_eq_two (b : Fin 5 → Bool)
    (h : ∀ i : Fin 5, ¬ (b i = true ∧ b (i + 1) = true))
    (h2 : (∑ i : Fin 5, if b i = true then (1 : ℕ) else 0) = 2) :
    ∃ c : Fin 5, b (c + 1) = true ∧ b (c + 4) = true := by
  have hvec : ∀ b0 b1 b2 b3 b4 : Bool,
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (∀ i : Fin 5, ¬ (f i = true ∧ f (i + 1) = true)) →
      (∑ i : Fin 5, if f i = true then (1 : ℕ) else 0) = 2 →
      ∃ c : Fin 5, f (c + 1) = true ∧ f (c + 4) = true := by decide +kernel
  have heq : b = ![b 0, b 1, b 2, b 3, b 4] := by funext i; fin_cases i <;> rfl
  rw [heq] at h h2 ⊢
  exact hvec _ _ _ _ _ h h2

private lemma fin5_indep_subset_pair (b : Fin 5 → Bool)
    (h : ∀ i : Fin 5, ¬ (b i = true ∧ b (i + 1) = true)) :
    ∃ i : Fin 5, ∀ j : Fin 5, b j = true → j = i ∨ j = i + 2 := by
  have hvec : ∀ b0 b1 b2 b3 b4 : Bool,
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (∀ i : Fin 5, ¬ (f i = true ∧ f (i + 1) = true)) →
      ∃ i : Fin 5, ∀ j : Fin 5, f j = true → j = i ∨ j = i + 2 := by decide +kernel
  have heq : b = ![b 0, b 1, b 2, b 3, b 4] := by funext i; fin_cases i <;> rfl
  rw [heq] at h ⊢
  exact hvec _ _ _ _ _ h

private lemma fin5_nonadj_common :
    ∀ a b : Fin 5, ¬ (a + 1 = b ∨ b + 1 = a) →
      ∃ k : Fin 5, (k = a + 1 ∨ k = a + 4) ∧ (k = b + 1 ∨ k = b + 4) := by
  decide +kernel

private lemma fin5_cut_edge_count :
    ∀ a b : Fin 5, (a + 1 = b ∨ b + 1 = a) →
      (∑ k : Fin 5,
        if decide (a = k ∨ a = k + 1 ∨ a = k + 3) = decide (b = k ∨ b = k + 1 ∨ b = k + 3)
        then (1 : ℕ) else 0) = 1 := by
  decide +kernel

private lemma fin5_step_indicator :
    ∀ a b : Fin 5,
      (∑ i : Fin 5, if a = i ∧ b = i + 1 then (1 : ℕ) else 0) =
        if a + 1 = b then 1 else 0 := by
  decide +kernel

private lemma fin5_adj_disj :
    ∀ a b : Fin 5,
      (if a + 1 = b ∨ b + 1 = a then (1 : ℕ) else 0) =
        (if a + 1 = b then 1 else 0) + (if b + 1 = a then 1 else 0) := by
  decide +kernel

private lemma fin5_cut_nonadj_sum (i : Fin 5) (a b : ℕ) :
    (∑ k : Fin 5,
      let p (j : Fin 5) := decide (j = k ∨ j = k + 1 ∨ j = k + 3)
      let x0 := (if p i = false then a else 0) + (if p (i + 2) = false then b else 0)
      let x1 := (if p i = true then a else 0) + (if p (i + 2) = true then b else 0)
      min (1 + x0) x1 + min x0 (1 + x1)) ≤
    3 + 2 * (min (1 + a) b + min a (1 + b)) := by
  fin_cases i <;> simp [Fin.sum_univ_five] <;> omega

set_option maxHeartbeats 800000 in
private lemma blowup9_profile (s : Fin 5 → ℕ)
    (hpos : ∀ i, 1 ≤ s i) (hsum : ∑ i : Fin 5, s i = 9)
    (h17 : 17 ≤ ∑ i : Fin 5, s i * s (i + 1)) :
    (∑ i : Fin 5, s i * s (i + 1)) = 17 ∧
      ∀ i : Fin 5, min (1 + s i) (s (i + 2)) + min (s i) (1 + s (i + 2)) ≤ 4 := by
  have hdec : ∀ a0 a1 a2 a3 : Fin 5,
      let s0 := a0.val + 1; let s1 := a1.val + 1; let s2 := a2.val + 1; let s3 := a3.val + 1
      s0 + s1 + s2 + s3 < 9 →
      let s4 := 9 - (s0 + s1 + s2 + s3)
      17 ≤ s0 * s1 + s1 * s2 + s2 * s3 + s3 * s4 + s4 * s0 →
      s0 * s1 + s1 * s2 + s2 * s3 + s3 * s4 + s4 * s0 = 17 ∧
        min (1 + s0) s2 + min s0 (1 + s2) ≤ 4 ∧
        min (1 + s1) s3 + min s1 (1 + s3) ≤ 4 ∧
        min (1 + s2) s4 + min s2 (1 + s4) ≤ 4 ∧
        min (1 + s3) s0 + min s3 (1 + s0) ≤ 4 ∧
        min (1 + s4) s1 + min s4 (1 + s1) ≤ 4 := by decide +kernel
  rw [Fin.sum_univ_five] at hsum h17 ⊢
  have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3; have hp4 := hpos 4
  have hlt0 : s 0 - 1 < 5 := by omega
  have hlt1 : s 1 - 1 < 5 := by omega
  have hlt2 : s 2 - 1 < 5 := by omega
  have hlt3 : s 3 - 1 < 5 := by omega
  have hlt9 : (s 0 - 1 + 1) + (s 1 - 1 + 1) + (s 2 - 1 + 1) + (s 3 - 1 + 1) < 9 := by omega
  have hs0 : s 0 - 1 + 1 = s 0 := Nat.sub_add_cancel hp0
  have hs1 : s 1 - 1 + 1 = s 1 := Nat.sub_add_cancel hp1
  have hs2 : s 2 - 1 + 1 = s 2 := Nat.sub_add_cancel hp2
  have hs3 : s 3 - 1 + 1 = s 3 := Nat.sub_add_cancel hp3
  have hs4 : 9 - (s 0 + s 1 + s 2 + s 3) = s 4 := by omega
  have hres := hdec ⟨s 0 - 1, hlt0⟩ ⟨s 1 - 1, hlt1⟩ ⟨s 2 - 1, hlt2⟩ ⟨s 3 - 1, hlt3⟩ hlt9
  simp only [hs0, hs1, hs2, hs3, hs4] at hres
  obtain ⟨heq, b0, b1, b2, b3, b4⟩ := hres h17
  refine ⟨heq, fun i => ?_⟩
  fin_cases i <;> assumption

private lemma sum_c5_blowup_edges (g : Fin 9 → Fin 5) :
    (∑ x : Fin 9, ∑ y : Fin 9, if g x + 1 = g y ∨ g y + 1 = g x then (1 : ℕ) else 0) =
      2 * ∑ i : Fin 5,
        (univ.filter fun x : Fin 9 => g x = i).card *
        (univ.filter fun y : Fin 9 => g y = i + 1).card := by
  simp_rw [fin5_adj_disj, sum_add_distrib]
  have hpart : (∑ x : Fin 9, ∑ y : Fin 9, if g x + 1 = g y then (1 : ℕ) else 0) =
      ∑ i : Fin 5,
        (univ.filter fun x : Fin 9 => g x = i).card *
        (univ.filter fun y : Fin 9 => g y = i + 1).card := by
    have h1 : (∑ i : Fin 5, ∑ x : Fin 9, ∑ y : Fin 9,
        if g x = i ∧ g y = i + 1 then (1 : ℕ) else 0) =
        ∑ x : Fin 9, ∑ y : Fin 9, if g x + 1 = g y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      exact fin5_step_indicator (g x) (g y)
    rw [← h1]
    apply sum_congr rfl; intro i _
    have hmul : (∑ x : Fin 9, ∑ y : Fin 9, if g x = i ∧ g y = i + 1 then (1 : ℕ) else 0) =
        (∑ x : Fin 9, if g x = i then (1 : ℕ) else 0) *
        (∑ y : Fin 9, if g y = i + 1 then (1 : ℕ) else 0) := by
      rw [sum_mul]
      apply sum_congr rfl; intro x _
      rw [mul_sum]
      apply sum_congr rfl; intro y _
      by_cases hx : g x = i <;> by_cases hy : g y = i + 1 <;> simp [hx, hy]
    rw [hmul, card_filter, card_filter]
  have hpart2 : (∑ x : Fin 9, ∑ y : Fin 9, if g y + 1 = g x then (1 : ℕ) else 0) =
      ∑ x : Fin 9, ∑ y : Fin 9, if g x + 1 = g y then (1 : ℕ) else 0 := sum_comm
  rw [hpart2, hpart]; omega

set_option maxHeartbeats 600000 in
/-- Non-bipartite `H` on 9 vertices with at least 17 edges gives a cut of ordered loss `≤ 32`. -/
private lemma case_nonbipartite (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (v : Fin 21) (hv : K.degree v = 11)
    (e : Fin 9 ≃ ↥((insert v (K.neighborFinset v))ᶜ : Finset (Fin 21)))
    (H : SimpleGraph (Fin 9)) (hH : ∀ x y, H.Adj x y ↔ K.Adj (e x).1 (e y).1)
    (htriH : H.CliqueFree 3)
    (he : 34 ≤ ∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0)
    (hnb : ¬ ∃ f : Fin 9 → Bool, ∀ x y, H.Adj x y → f x ≠ f y) :
    ∃ c : Fin 21 → Bool, ordLoss K c ≤ 32 := by
  let N := K.neighborFinset v
  have hNcard : N.card = 11 := by simp [N, hv]
  obtain ⟨w, hw⟩ := exists_c5_of_nonbip_nine H htriH he hnb
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hcases : ∀ a b : Fin 5, a ≠ b →
        a + 1 = b ∨ b + 1 = a ∨ a + 2 = b ∨ b + 2 = a := by decide +kernel
    rcases hcases i j hne with h | h | h | h
    · exact H.irrefl (hij ▸ h ▸ hw i)
    · exact H.irrefl (hij ▸ h ▸ hw j)
    · subst h
      have h23 : H.Adj (w (i + 2)) (w (i + 3)) := by
        have := hw (i + 2); rwa [add_assoc] at this
      have h34 : H.Adj (w (i + 3)) (w (i + 4)) := by
        have := hw (i + 3); rwa [add_assoc] at this
      have h40 : H.Adj (w (i + 4)) (w i) := by
        have := hw (i + 4); simpa [add_assoc] using this
      exact htriH _ (is3Clique_triple_iff.mpr ⟨hij ▸ h23, h40.symm, h34⟩)
    · subst h
      have h23 : H.Adj (w (j + 2)) (w (j + 3)) := by
        have := hw (j + 2); rwa [add_assoc] at this
      have h34 : H.Adj (w (j + 3)) (w (j + 4)) := by
        have := hw (j + 3); rwa [add_assoc] at this
      have h40 : H.Adj (w (j + 4)) (w j) := by
        have := hw (j + 4); simpa [add_assoc] using this
      exact htriH _ (is3Clique_triple_iff.mpr ⟨hij.symm ▸ h23, h40.symm, h34⟩)
  let C : Finset (Fin 9) := univ.image w
  let O : Finset (Fin 9) := Cᶜ
  have hCcard : C.card = 5 := by rw [card_image_of_injective _ hw_inj]; simp
  have hOcard : O.card = 4 := by
    have h1 := card_compl_add_card C
    change O.card + C.card = Fintype.card (Fin 9) at h1
    rw [Fintype.card_fin] at h1
    omega
  have hw_adj_iff (i j : Fin 5) : H.Adj (w i) (w j) ↔ i + 1 = j ∨ j + 1 = i := by
    constructor
    · intro hadj
      by_contra hnot
      have hcases : ∀ a b : Fin 5, ¬ (a + 1 = b ∨ b + 1 = a) →
          a = b ∨ a + 2 = b ∨ b + 2 = a := by decide +kernel
      rcases hcases i j hnot with rfl | h | h
      · exact H.irrefl hadj
      · subst h
        have h12 : H.Adj (w (i + 1)) (w (i + 2)) := by
          have := hw (i + 1); rwa [add_assoc] at this
        exact htriH _ (is3Clique_triple_iff.mpr ⟨hw i, hadj, h12⟩)
      · subst h
        have h12 : H.Adj (w (j + 1)) (w (j + 2)) := by
          have := hw (j + 1); rwa [add_assoc] at this
        exact htriH _ (is3Clique_triple_iff.mpr ⟨hw j, hadj.symm, h12⟩)
    · rintro (rfl | rfl)
      · exact hw i
      · exact (hw j).symm
  have hCC : (∑ x ∈ C, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) = 10 := by
    simp only [C, sum_image (fun a _ b _ hab => hw_inj hab)]
    have hrew : (∑ i : Fin 5, ∑ j : Fin 5, if H.Adj (w i) (w j) then (1 : ℕ) else 0) =
        ∑ i : Fin 5, ∑ j : Fin 5, if i + 1 = j ∨ j + 1 = i then (1 : ℕ) else 0 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [hw_adj_iff]
    rw [hrew]; decide
  have hdegC (x : Fin 9) : (∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0) ≤ 2 := by
    have := fin5_indep_le_two (fun i => decide (H.Adj x (w i))) (fun i ⟨a, b⟩ =>
      htriH _ (is3Clique_triple_iff.mpr ⟨of_decide_eq_true a, of_decide_eq_true b, hw i⟩))
    simpa using this
  have hOC_le : (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) ≤ 8 := by
    calc (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0)
        = ∑ x ∈ O, ∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0 :=
          sum_congr rfl fun x _ => sum_image (fun a _ b _ hab => hw_inj hab)
      _ ≤ ∑ _x ∈ O, (2 : ℕ) := sum_le_sum fun x _ => hdegC x
      _ = 8 := by simp [hOcard]
  have hOO_le : (∑ x ∈ O, ∑ y ∈ O, if H.Adj x y then (1 : ℕ) else 0) ≤ 8 :=
    ordSum_subset_le_eight H htriH O (by omega)
  have huniv : (univ : Finset (Fin 9)) = C ∪ O := by
    ext x; simp only [mem_univ, mem_union, mem_compl, true_iff, O]
    exact Classical.em (x ∈ C)
  have hCOdisj : Disjoint C O := disjoint_compl_right
  have hdecomp : (∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) =
      (∑ x ∈ C, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) +
      2 * (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ O, ∑ y ∈ O, if H.Adj x y then (1 : ℕ) else 0) := by
    rw [huniv, sum_union hCOdisj]
    have h1 : (∑ x ∈ C, ∑ y ∈ C ∪ O, if H.Adj x y then (1 : ℕ) else 0) =
        (∑ x ∈ C, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) +
        (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) := by
      simp_rw [sum_union hCOdisj, sum_add_distrib]
      congr 1; rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [H.adj_comm]
    have h2 : (∑ x ∈ O, ∑ y ∈ C ∪ O, if H.Adj x y then (1 : ℕ) else 0) =
        (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) +
        (∑ x ∈ O, ∑ y ∈ O, if H.Adj x y then (1 : ℕ) else 0) := by
      simp_rw [sum_union hCOdisj, sum_add_distrib]
    omega
  have he34 : (∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0) = 34 := by omega
  have hOC8 : (∑ x ∈ O, ∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0) = 8 := by
    have : (∑ x ∈ O, ∑ y ∈ C, if H.Adj x y then (1 : ℕ) else 0) =
        ∑ x ∈ O, ∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0 :=
      sum_congr rfl fun x _ => sum_image (fun a _ b _ hab => hw_inj hab)
    omega
  have hdegC_eq2 (x : Fin 9) : (∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0) = 2 := by
    by_cases hxC : x ∈ C
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hxC
      have hrew : (∑ i : Fin 5, if H.Adj (w j) (w i) then (1 : ℕ) else 0) =
          ∑ i : Fin 5, if j + 1 = i ∨ i + 1 = j then (1 : ℕ) else 0 :=
        sum_congr rfl fun i _ => by simp [hw_adj_iff]
      rw [hrew]; fin_cases j <;> decide
    · have hxO : x ∈ O := mem_compl.mpr hxC
      by_contra hne
      have hlt : (∑ i : Fin 5, if H.Adj x (w i) then (1 : ℕ) else 0) ≤ 1 := by
        have := hdegC x; omega
      have hsum_lt : (∑ y ∈ O, ∑ i : Fin 5, if H.Adj y (w i) then (1 : ℕ) else 0) ≤ 7 := by
        rw [← sum_erase_add _ _ hxO]
        have hrest : (∑ y ∈ O.erase x, ∑ i : Fin 5, if H.Adj y (w i) then (1 : ℕ) else 0) ≤
            (O.erase x).card * 2 := by
          calc _ ≤ ∑ _y ∈ O.erase x, (2 : ℕ) := sum_le_sum fun y _ => hdegC y
            _ = (O.erase x).card * 2 := by simp
        rw [card_erase_of_mem hxO, hOcard] at hrest
        omega
      omega
  have htype_ex (x : Fin 9) : ∃ t : Fin 5, H.Adj x (w (t + 1)) ∧ H.Adj x (w (t + 4)) := by
    have := fin5_indep_eq_two (fun i => decide (H.Adj x (w i)))
      (fun i ⟨a, b⟩ => htriH _ (is3Clique_triple_iff.mpr ⟨of_decide_eq_true a, of_decide_eq_true b, hw i⟩))
      (by simpa using hdegC_eq2 x)
    obtain ⟨t, ht1, ht2⟩ := this
    exact ⟨t, of_decide_eq_true ht1, of_decide_eq_true ht2⟩
  choose g hg1 hg4 using htype_ex
  have hhom (x y : Fin 9) (hadj : H.Adj x y) : g x + 1 = g y ∨ g y + 1 = g x := by
    by_contra hnot
    obtain ⟨k, hk1, hk2⟩ := fin5_nonadj_common (g x) (g y) hnot
    have hxk : H.Adj x (w k) := hk1.elim (fun h => h ▸ hg1 x) (fun h => h ▸ hg4 x)
    have hyk : H.Adj y (w k) := hk2.elim (fun h => h ▸ hg1 y) (fun h => h ▸ hg4 y)
    exact htriH _ (is3Clique_triple_iff.mpr ⟨hadj, hxk, hyk⟩)
  let s (i : Fin 5) : ℕ := (univ.filter fun x : Fin 9 => g x = i).card
  have hgw (i : Fin 5) : g (w i) = i := by
    have h2 := (hw_adj_iff i (g (w i) + 1)).mp (hg1 (w i))
    have h3 := (hw_adj_iff i (g (w i) + 4)).mp (hg4 (w i))
    have hfin : ∀ a b : Fin 5, (a + 1 = b + 1 ∨ b + 1 + 1 = a) →
        (a + 1 = b + 4 ∨ b + 4 + 1 = a) → a = b := by decide +kernel
    exact (hfin i (g (w i)) h2 h3).symm
  have hs_pos (i : Fin 5) : 1 ≤ s i :=
    card_pos.mpr ⟨w i, mem_filter.mpr ⟨mem_univ _, hgw i⟩⟩
  have hs_sum : ∑ i : Fin 5, s i = 9 := by
    have : ∑ i : Fin 5, s i = ∑ i : Fin 5, ∑ x : Fin 9, if g x = i then (1 : ℕ) else 0 :=
      sum_congr rfl fun i _ => by simp only [s, card_filter]
    rw [this, sum_comm]
    simp
  have hblow_eq := sum_c5_blowup_edges g
  have hblow_le : 34 ≤ 2 * ∑ i : Fin 5, s i * s (i + 1) := by
    rw [← he34, ← hblow_eq]
    apply sum_le_sum; intro x _
    apply sum_le_sum; intro y _
    by_cases h : H.Adj x y
    · simp only [h, hhom x y h, ite_true, le_refl]
    · simp only [if_neg h, Nat.zero_le]
  obtain ⟨hblow17, hs_pair⟩ := blowup9_profile s hs_pos hs_sum (by omega)
  have hcomplete (x y : Fin 9) (hadj : g x + 1 = g y ∨ g y + 1 = g x) : H.Adj x y := by
    by_contra hnot
    have hdiff : (∑ a : Fin 9, ∑ b : Fin 9, if H.Adj a b then (1 : ℕ) else 0) <
        ∑ a : Fin 9, ∑ b : Fin 9, if g a + 1 = g b ∨ g b + 1 = g a then (1 : ℕ) else 0 := by
      apply Finset.sum_lt_sum
      · intro a _
        apply sum_le_sum; intro b _
        by_cases h : H.Adj a b
        · simp only [h, hhom a b h, ite_true, le_refl]
        · simp only [if_neg h, Nat.zero_le]
      · refine ⟨x, mem_univ x, ?_⟩
        apply Finset.sum_lt_sum
        · intro b _
          by_cases h : H.Adj x b
          · simp only [h, hhom x b h, ite_true, le_refl]
          · simp only [if_neg h, Nat.zero_le]
        · exact ⟨y, mem_univ y, by simp [hnot, hadj]⟩
    rw [hblow_eq] at hdiff
    change _ < 2 * ∑ i : Fin 5, s i * s (i + 1) at hdiff
    omega
  -- Average the 10 greedy extensions of the 5 canonical C_5 cuts
  let cR (k : Fin 5) (x : Fin 9) : Bool := decide (g x = k ∨ g x = k + 1 ∨ g x = k + 3)
  let pen (k : Fin 5) (cv : Bool) (u : Fin 21) : ℕ :=
    min ((if cv = false then 1 else 0) +
          (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR k x = false).card)
        ((if cv = true then 1 else 0) +
          (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR k x = true).card)
  have hsum_H : (∑ k : Fin 5, ordLoss H (cR k)) = 34 := by
    unfold ordLoss
    rw [sum_comm]
    have hinner : (∑ x : Fin 9, ∑ k : Fin 5, ∑ y : Fin 9,
        if H.Adj x y ∧ cR k x = cR k y then (1 : ℕ) else 0) =
        ∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0 := by
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      by_cases hadj : H.Adj x y
      · simp only [hadj, true_and, ite_true]
        exact fin5_cut_edge_count (g x) (g y) (hhom x y hadj)
      · simp [hadj]
    rw [hinner, he34]
  have hu_sum (u : Fin 21) : (∑ k : Fin 5, (pen k false u + pen k true u)) ≤ 11 := by
    let occ (j : Fin 5) : Bool := decide (∃ x : Fin 9, K.Adj u (e x).1 ∧ g x = j)
    have hocc_ind : ∀ j : Fin 5, ¬ (occ j = true ∧ occ (j + 1) = true) := by
      rintro j ⟨h1, h2⟩
      obtain ⟨x, hux, hgx⟩ := of_decide_eq_true h1
      obtain ⟨y, huy, hgy⟩ := of_decide_eq_true h2
      have hxy : H.Adj x y := hcomplete x y (Or.inl (by rw [hgx, hgy]))
      exact tri _ (is3Clique_triple_iff.mpr ⟨hux, huy, (hH x y).mp hxy⟩)
    obtain ⟨i, hi⟩ := fin5_indep_subset_pair occ hocc_ind
    let a := (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ g x = i).card
    let b := (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ g x = i + 2).card
    have ha_le : a ≤ s i := card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    have hb_le : b ≤ s (i + 2) := card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    have hcount (k : Fin 5) (col : Bool) :
        (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR k x = col).card =
          (if decide (i = k ∨ i = k + 1 ∨ i = k + 3) = col then a else 0) +
          (if decide (i + 2 = k ∨ i + 2 = k + 1 ∨ i + 2 = k + 3) = col then b else 0) := by
      let S := univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR k x = col
      let S1 := univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ g x = i
      let S2 := univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ g x = i + 2
      have h12 : Disjoint S1 S2 := disjoint_left.mpr fun x h1 h2 => by
        have e1 := (mem_filter.mp h1).2.2
        have e2 := (mem_filter.mp h2).2.2
        have hne : i ≠ i + 2 := by fin_cases i <;> decide
        exact hne (e1.symm.trans e2)
      have hSsub : ∀ x ∈ S, x ∈ S1 ∨ x ∈ S2 := by
        intro x hx
        have hux := (mem_filter.mp hx).2.1
        have hgx : occ (g x) = true := decide_eq_true ⟨x, hux, rfl⟩
        rcases hi (g x) hgx with h | h
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hux, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hux, h⟩)
      have hS_eq : S = (if decide (i = k ∨ i = k + 1 ∨ i = k + 3) = col then S1 else ∅) ∪
          (if decide (i + 2 = k ∨ i + 2 = k + 1 ∨ i + 2 = k + 3) = col then S2 else ∅) := by
        ext x
        simp only [mem_union]
        constructor
        · intro hx
          have hc := (mem_filter.mp hx).2.2
          rcases hSsub x hx with h1 | h2
          · have hgx := (mem_filter.mp h1).2.2
            have hp : decide (i = k ∨ i = k + 1 ∨ i = k + 3) = col := by simpa [cR, hgx] using hc
            exact Or.inl (by simp [hp, h1])
          · have hgx := (mem_filter.mp h2).2.2
            have hp : decide (i + 2 = k ∨ i + 2 = k + 1 ∨ i + 2 = k + 3) = col := by
              simpa [cR, hgx] using hc
            exact Or.inr (by simp [hp, h2])
        · rintro (h1 | h2)
          · split_ifs at h1 with hp
            · have hx' := (mem_filter.mp h1).2
              exact mem_filter.mpr ⟨mem_univ _, hx'.1, by simpa [cR, hx'.2] using hp⟩
            · simp at h1
          · split_ifs at h2 with hp
            · have hx' := (mem_filter.mp h2).2
              exact mem_filter.mpr ⟨mem_univ _, hx'.1, by simpa [cR, hx'.2] using hp⟩
            · simp at h2
      have hdisj' : Disjoint
          (if decide (i = k ∨ i = k + 1 ∨ i = k + 3) = col then S1 else ∅)
          (if decide (i + 2 = k ∨ i + 2 = k + 1 ∨ i + 2 = k + 3) = col then S2 else ∅) := by
        split_ifs <;> simp [h12]
      rw [show (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ cR k x = col).card = S.card from rfl,
        hS_eq, card_union_of_disjoint hdisj']
      split_ifs <;> simp [a, b, S1, S2]
    have hterm_eq (k : Fin 5) :
        pen k false u + pen k true u =
          let p (j : Fin 5) := decide (j = k ∨ j = k + 1 ∨ j = k + 3)
          let x0 := (if p i = false then a else 0) + (if p (i + 2) = false then b else 0)
          let x1 := (if p i = true then a else 0) + (if p (i + 2) = true then b else 0)
          min (1 + x0) x1 + min x0 (1 + x1) := by
      simp [pen, hcount k false, hcount k true]
    have hsum_eq : (∑ k : Fin 5, (pen k false u + pen k true u)) =
        ∑ k : Fin 5,
          let p (j : Fin 5) := decide (j = k ∨ j = k + 1 ∨ j = k + 3)
          let x0 := (if p i = false then a else 0) + (if p (i + 2) = false then b else 0)
          let x1 := (if p i = true then a else 0) + (if p (i + 2) = true then b else 0)
          min (1 + x0) x1 + min x0 (1 + x1) :=
      sum_congr rfl fun k _ => hterm_eq k
    rw [hsum_eq]
    have hfin := fin5_cut_nonadj_sum i a b
    have hmono : min (1 + a) b + min a (1 + b) ≤
        min (1 + s i) (s (i + 2)) + min (s i) (1 + s (i + 2)) := by omega
    have hpair := hs_pair i
    omega
  have htotal : (∑ k : Fin 5, ((ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k false u) +
      (ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k true u))) ≤ 310 := by
    have hstep (k : Fin 5) :
        (ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k false u) +
          (ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k true u) =
        2 * ordLoss H (cR k) + 2 * ∑ u ∈ N, (pen k false u + pen k true u) := by
      rw [sum_add_distrib]; omega
    have hswap : (∑ k : Fin 5, ∑ u ∈ N, (pen k false u + pen k true u)) =
        ∑ u ∈ N, ∑ k : Fin 5, (pen k false u + pen k true u) := sum_comm
    have h1 : (∑ k : Fin 5, ((ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k false u) +
        (ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k true u))) =
        2 * (∑ k : Fin 5, ordLoss H (cR k)) +
          2 * ∑ u ∈ N, ∑ k : Fin 5, (pen k false u + pen k true u) := by
      rw [sum_congr rfl fun k _ => hstep k, sum_add_distrib, ← mul_sum, ← mul_sum, hswap]
    rw [h1, hsum_H]
    have hNsum : (∑ u ∈ N, ∑ k : Fin 5, (pen k false u + pen k true u)) ≤ 121 := by
      calc _ ≤ ∑ _u ∈ N, (11 : ℕ) := sum_le_sum fun u _ => hu_sum u
        _ = 121 := by simp [hNcard]
    omega
  have hex : ∃ k : Fin 5, ∃ cv : Bool, ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k cv u ≤ 32 := by
    by_contra hnone
    push Not at hnone
    have hge : 330 ≤ ∑ k : Fin 5, ((ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k false u) +
        (ordLoss H (cR k) + 2 * ∑ u ∈ N, pen k true u)) := by
      calc 330 = ∑ _k : Fin 5, (66 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun k _ => by
          have h0 := hnone k false
          have h1 := hnone k true
          omega
    omega
  obtain ⟨k, cv, hkc⟩ := hex
  obtain ⟨c, hc⟩ := greedy_extend K tri v e H hH (cR k) cv
  exact ⟨c, by simpa [pen, N] using hc.le.trans hkc⟩

private theorem degree_eleven_cut (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (v : Fin 21) (hv : K.degree v = 11) :
    ∃ c : Fin 21 → Bool, ordLoss K c ≤ 32 := by
  let N := K.neighborFinset v
  let R : Finset (Fin 21) := (insert v N)ᶜ
  have hvNotN : v ∉ N := by simp [N]
  have hRcard : R.card = 9 := by
    have h1 := card_compl_add_card (insert v N)
    change R.card + (insert v N).card = Fintype.card (Fin 21) at h1
    rw [card_insert_of_notMem hvNotN, K.card_neighborFinset_eq_degree, hv, Fintype.card_fin] at h1
    omega
  let e : Fin 9 ≃ ↥R := (Fintype.equivFinOfCardEq (by simpa using hRcard)).symm
  let inc : Fin 9 ↪ Fin 21 := e.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ R)
  let H : SimpleGraph (Fin 9) := K.comap inc
  have hH : ∀ x y, H.Adj x y ↔ K.Adj (e x).1 (e y).1 := fun _ _ => Iff.rfl
  have htriH : H.CliqueFree 3 := tri.comap (Embedding.comap inc K).isContained
  let vol := ∑ x : Fin 9, ∑ y : Fin 9, if H.Adj x y then (1 : ℕ) else 0
  have hvol_even : vol = 2 * H.edgeFinset.card := ordSum_eq_twice_edges H
  by_cases hsparse : vol ≤ 32
  · obtain ⟨c, hc⟩ := greedy_extend K tri v e H hH (fun _ => false) false
    have hHloss : ordLoss H (fun _ => false) = vol := by
      simp [ordLoss, vol]
    have hN0 : (∑ u ∈ N,
        min ((if false = false then 1 else 0) +
              (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ false = false).card)
            ((if false = true then 1 else 0) +
              (univ.filter fun x : Fin 9 => K.Adj u (e x).1 ∧ false = true).card)) = 0 := by
      apply sum_eq_zero; intro u _; simp
    rw [hHloss, hN0] at hc
    exact ⟨c, by omega⟩
  · have hge34 : 34 ≤ vol := by omega
    by_cases hbip : ∃ f : Fin 9 → Bool, ∀ x y, H.Adj x y → f x ≠ f y
    · obtain ⟨f, hf⟩ := hbip
      exact case_bipartite K tri v hv e H hH hge34 f hf
    · exact case_nonbipartite K tri v hv e H hH htriH hge34 hbip

end OMA.P_Erdos23_n5_21_deg11

theorem OMA.solution :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro K hmax
  dsimp only
  intro _ _ _ _ _ _ _ ⟨v, hv⟩
  exact OMA.P_Erdos23_n5_21_deg11.degree_eleven_cut K hmax.1 v hv
