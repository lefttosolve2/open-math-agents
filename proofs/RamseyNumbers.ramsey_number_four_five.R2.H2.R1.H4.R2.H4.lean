import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2

-- Step RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R2.H4: hypothesis H4 of reduction RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R2
-- Credit: @seionwon

/-!
Extremal book edge in Ramsey (4, 5)-graphs on 25 vertices

Proves `OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2.H4` by pure elementary
double counting:
1. Basic Ramsey bounds `R(3,3) = 6`, `R(3,4) = 9`, `R(4,4) = 18` give `7 ≤ deg v ≤ 13` and
   `deg u - 9 ≤ |N(u) ∩ N(v)| ≤ 4` for every edge `u ~ v`.
2. Double counting non-edges between `N(b)` and `M(b)` rules out any vertex of degree `13`.
3. For every non-neighborhood `M(v)` (a `(4,4)`-graph of size `24 - deg v`), we prove
   `T6(M(v)) - 2 * E2(M(v)) ≥ deg v * W (deg v)`, with strict inequality when `deg v = 12`
   (equality forces a diamond-free graph on `12` vertices with `α ≤ 3`, impossible by
   `R(diamond, K3) ≤ 7` and `R(3,3) = 6`).
4. Comparing the sum of vertex lower bounds with the exact global double-counting identity for
   `2 * ∑ T6(M(v)) - 4 * ∑ E2(M(v))` over oriented edges yields a contradiction.
-/

namespace R45H4Proof

open Finset SimpleGraph
open scoped BigOperators

section BasicGraph

def nbr {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : Finset V :=
  s.filter (G.Adj v)

def nonNbr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) : Finset V :=
  (s.erase v).filter (fun w => ¬ G.Adj v w)

def deg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : ℕ :=
  (nbr G s v).card

def E2 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  ∑ v ∈ s, deg G s v

def T6 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  ∑ v ∈ s, E2 G (nbr G s v)

def CF {V : Type*} (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∀ t ⊆ s, ¬ G.IsNClique k t

lemma mem_nbr {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} {v w : V} :
    w ∈ nbr G s v ↔ w ∈ s ∧ G.Adj v w := by
  simp [nbr]

lemma mem_nonNbr {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} {v w : V} :
    w ∈ nonNbr G s v ↔ w ≠ v ∧ w ∈ s ∧ ¬ G.Adj v w := by
  simp [nonNbr, and_assoc]

lemma nbr_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) :
    nbr G s v ⊆ s := filter_subset _ _

lemma nonNbr_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) :
    nonNbr G s v ⊆ s := fun _ h => (mem_nonNbr.mp h).2.1

lemma notMem_nbr {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) :
    v ∉ nbr G s v := fun h => (mem_nbr.mp h).2.ne rfl

lemma notMem_nonNbr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) :
    v ∉ nonNbr G s v := fun h => (mem_nonNbr.mp h).1 rfl

lemma card_nbr_add_card_nonNbr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} {v : V} (hv : v ∈ s) :
    (nbr G s v).card + (nonNbr G s v).card + 1 = s.card := by
  have h := card_filter_add_card_filter_not (s := s.erase v) (G.Adj v)
  have he : (s.erase v).filter (G.Adj v) = nbr G s v := by
    ext w
    simp only [mem_filter, mem_erase, mem_nbr]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  rw [he, card_erase_of_mem hv] at h
  have hpos : 1 ≤ s.card := card_pos.mpr ⟨v, hv⟩
  change (nbr G s v).card + (nonNbr G s v).card = s.card - 1 at h
  omega

lemma nbr_compl_eq_nonNbr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (s : Finset V) (v : V) :
    nbr Gᶜ s v = nonNbr G s v := by
  ext w
  simp only [mem_nbr, mem_nonNbr, compl_adj]
  exact ⟨fun ⟨hw, hne, hna⟩ => ⟨hne.symm, hw, hna⟩, fun ⟨hne, hw, hna⟩ => ⟨hw, hne.symm, hna⟩⟩

lemma E2_add_E2_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (s : Finset V) :
    E2 G s + E2 Gᶜ s = s.card * (s.card - 1) := by
  unfold E2 deg
  rw [← sum_add_distrib]
  have h : ∀ v ∈ s, (nbr G s v).card + (nbr Gᶜ s v).card = s.card - 1 := by
    intro v hv
    rw [nbr_compl_eq_nonNbr]
    have hc := card_nbr_add_card_nonNbr G hv
    omega
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

lemma E2_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} {v : V} (hv : v ∈ s) :
    E2 G s = E2 G (s.erase v) + 2 * deg G s v := by
  unfold E2 deg
  rw [← add_sum_erase _ _ hv]
  have hdeg : ∀ u ∈ s.erase v,
      (nbr G s u).card = (nbr G (s.erase v) u).card + (if G.Adj v u then 1 else 0) := by
    intro u hu
    by_cases huv : G.Adj v u
    · have h1 : nbr G s u = insert v (nbr G (s.erase v) u) := by
        ext w
        simp only [mem_nbr, mem_insert, mem_erase]
        constructor
        · rintro ⟨hw, hau⟩
          by_cases hwv : w = v
          · exact Or.inl hwv
          · exact Or.inr ⟨⟨hwv, hw⟩, hau⟩
        · rintro (rfl | ⟨⟨_, hw⟩, hau⟩)
          · exact ⟨hv, huv.symm⟩
          · exact ⟨hw, hau⟩
      have hnv : v ∉ nbr G (s.erase v) u := fun h => (mem_erase.mp (mem_nbr.mp h).1).1 rfl
      rw [h1, card_insert_of_notMem hnv, if_pos huv]
    · have h1 : nbr G s u = nbr G (s.erase v) u := by
        ext w
        simp only [mem_nbr, mem_erase]
        exact ⟨fun ⟨hw, hau⟩ => ⟨⟨fun h => huv (h ▸ hau.symm), hw⟩, hau⟩,
          fun ⟨⟨_, hw⟩, hau⟩ => ⟨hw, hau⟩⟩
      rw [h1, if_neg huv, add_zero]
  rw [sum_congr rfl hdeg, sum_add_distrib]
  have hsum : ∑ u ∈ s.erase v, (if G.Adj v u then 1 else 0) = (nbr G s v).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext w
    simp only [mem_filter, mem_erase, mem_nbr]
    exact ⟨fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩, fun ⟨hw, ha⟩ => ⟨⟨ha.ne.symm, hw⟩, ha⟩⟩
  rw [hsum]
  omega

lemma even_E2 {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Even (E2 G s) := by
  let P := (s ×ˢ s).filter (fun p : V × V => G.Adj p.1 p.2)
  have hE2 : E2 G s = P.card := by
    unfold E2 deg
    rw [← Finset.card_sigma]
    refine Finset.card_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_sigma.mp hp
      obtain ⟨h2s, hadj⟩ := mem_nbr.mp h2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2s⟩, hadj⟩
    · intro p _ q _ h
      cases p; cases q
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro p hp
      obtain ⟨hps, hadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hps
      exact ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨h1, mem_nbr.mpr ⟨h2, hadj⟩⟩, rfl⟩
  let L := P.filter (fun p => p.1 < p.2)
  let R := P.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hl hr
    exact lt_asymm (mem_filter.mp hl).2 (mem_filter.mp hr).2
  have hunion : L ∪ R = P := by
    ext p
    simp only [L, R, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_or_gt_of_ne (mem_filter.mp hp).2.ne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hLR : L.card = R.card := by
    refine Finset.card_nbij Prod.swap ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hlt⟩ := mem_filter.mp hp
      obtain ⟨hps, hadj⟩ := mem_filter.mp hpP
      obtain ⟨h1, h2⟩ := mem_product.mp hps
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩, hlt⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      obtain ⟨hpP, hlt⟩ := mem_filter.mp hp
      obtain ⟨hps, hadj⟩ := mem_filter.mp hpP
      obtain ⟨h1, h2⟩ := mem_product.mp hps
      exact ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm⟩, hlt⟩,
        Prod.swap_swap p⟩
  rw [hE2, ← hunion, card_union_of_disjoint hdisj, hLR]
  exact ⟨R.card, rfl⟩

lemma CF_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : G.CliqueFree k) (s : Finset V) :
    CF G s k := fun t _ ht => h t ht

lemma CF_mono {V : Type*} {G : SimpleGraph V} {s t : Finset V} {k : ℕ}
    (hst : s ⊆ t) (h : CF G t k) : CF G s k := fun u hu => h u (hu.trans hst)

lemma CF_nbr {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} {v : V} {k : ℕ} (hv : v ∈ s) (h : CF G s (k + 1)) : CF G (nbr G s v) k := by
  intro t ht hcl
  apply h (insert v t) (insert_subset hv (ht.trans (nbr_subset G s v)))
  exact hcl.insert fun w hw => (mem_nbr.mp (ht hw)).2

lemma CF_compl_nonNbr {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} {v : V} {k : ℕ} (hv : v ∈ s) (h : CF Gᶜ s (k + 1)) :
    CF Gᶜ (nonNbr G s v) k := by
  intro t ht hcl
  apply h (insert v t) (insert_subset hv (ht.trans (nonNbr_subset G s v)))
  apply hcl.insert
  intro w hw
  obtain ⟨hne, _, hna⟩ := mem_nonNbr.mp (ht hw)
  exact (G.compl_adj v w).mpr ⟨hne.symm, hna⟩

lemma card_lt_of_CF_two {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V} {k : ℕ}
    (h2 : CF G s 2) (hk : CF Gᶜ s k) : s.card < k := by
  by_contra! hle
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hle
  apply hk t hts
  refine ⟨?_, htc⟩
  intro x hx y hy hne
  refine (G.compl_adj x y).mpr ⟨hne, fun hadj => ?_⟩
  apply h2 {x, y}
  · exact insert_subset (hts hx) (singleton_subset_iff.mpr (hts hy))
  · exact ⟨by simpa [isClique_pair, hne] using hadj, card_pair hne⟩

lemma ramsey_3_3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} (hs : 6 ≤ s.card) (h3 : CF G s 3) (h3c : CF Gᶜ s 3) : False := by
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < s.card)
  have hA : (nbr G s v).card < 3 :=
    card_lt_of_CF_two (CF_nbr hv h3) (CF_mono (nbr_subset G s v) h3c)
  have hB : (nonNbr G s v).card < 3 := by
    have hc : CF Gᶜᶜ (nonNbr G s v) 3 := by
      simpa only [compl_compl] using CF_mono (nonNbr_subset G s v) h3
    exact card_lt_of_CF_two (CF_compl_nonNbr hv h3c) hc
  have htot := card_nbr_add_card_nonNbr G hv
  omega

lemma ramsey_3_4 {V : Type*} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} (hs : 9 ≤ s.card) (h3 : CF G s 3) (h4c : CF Gᶜ s 4) : False := by
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hs
  have ht3 : CF G t 3 := CF_mono hts h3
  have ht4c : CF Gᶜ t 4 := CF_mono hts h4c
  have hdeg : ∀ v ∈ t, deg G t v = 3 := by
    intro v hv
    have hhi : (nbr G t v).card < 4 :=
      card_lt_of_CF_two (CF_nbr hv ht3) (CF_mono (nbr_subset G t v) ht4c)
    have hlo : (nonNbr G t v).card < 6 := by
      by_contra! h6
      exact ramsey_3_3 h6 (CF_mono (nonNbr_subset G t v) ht3) (CF_compl_nonNbr hv ht4c)
    have htot := card_nbr_add_card_nonNbr G hv
    unfold deg
    omega
  have heven := even_E2 G t
  have hval : E2 G t = 27 := by
    unfold E2
    rw [sum_congr rfl hdeg, sum_const, htc]
    rfl
  rw [hval] at heven
  obtain ⟨k, hk⟩ := heven
  omega

lemma ramsey_4_4 {V : Type*} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} (hs : 18 ≤ s.card) (h4 : CF G s 4) (h4c : CF Gᶜ s 4) : False := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < s.card)
  have hA : (nbr G s v).card < 9 := by
    by_contra! h9
    exact ramsey_3_4 h9 (CF_nbr hv h4) (CF_mono (nbr_subset G s v) h4c)
  have hB : (nonNbr G s v).card < 9 := by
    by_contra! h9
    have hc : CF Gᶜᶜ (nonNbr G s v) 4 := by
      simpa only [compl_compl] using CF_mono (nonNbr_subset G s v) h4
    exact ramsey_3_4 h9 (CF_compl_nonNbr hv h4c) hc
  have htot := card_nbr_add_card_nonNbr G hv
  omega

end BasicGraph

section NoDeg13

variable (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]

lemma nbr_univ_eq (v : Fin 25) : nbr G univ v = G.neighborFinset v := by
  ext w
  simp [nbr, SimpleGraph.mem_neighborFinset]

lemma deg_univ_eq (v : Fin 25) : deg G univ v = G.degree v := by
  rw [deg, nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree]

lemma common_le_four (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5)
    {u v : Fin 25} (huv : G.Adj u v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 4 := by
  have hu3 : CF G (nbr G univ u) 3 := CF_nbr (mem_univ u) (CF_of_cliqueFree h4 univ)
  have hsub : G.neighborFinset u ∩ G.neighborFinset v = nbr G (nbr G univ u) v := by
    ext w
    simp [mem_nbr, SimpleGraph.mem_neighborFinset]
  have hvmem : v ∈ nbr G univ u := mem_nbr.mpr ⟨mem_univ v, huv⟩
  have h2 : CF G (nbr G (nbr G univ u) v) 2 := CF_nbr hvmem hu3
  have h5' : CF Gᶜ (nbr G (nbr G univ u) v) 5 := CF_of_cliqueFree h5 _
  have hlt := card_lt_of_CF_two h2 h5'
  rw [hsub]
  omega

lemma common_ge_deg_sub_nine (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5)
    {u v : Fin 25} (huv : G.Adj u v) :
    G.degree u ≤ (G.neighborFinset u ∩ G.neighborFinset v).card + 9 := by
  have hu3 : CF G (nbr G univ u) 3 := CF_nbr (mem_univ u) (CF_of_cliqueFree h4 univ)
  have hu5 : CF Gᶜ (nbr G univ u) 5 := CF_of_cliqueFree h5 _
  have hvmem : v ∈ nbr G univ u := mem_nbr.mpr ⟨mem_univ v, huv⟩
  have hnon : (nonNbr G (nbr G univ u) v).card < 9 := by
    by_contra! h9
    exact ramsey_3_4 h9 (CF_mono (nonNbr_subset _ _ _) hu3) (CF_compl_nonNbr hvmem hu5)
  have htot := card_nbr_add_card_nonNbr G hvmem
  have hsub : nbr G (nbr G univ u) v = G.neighborFinset u ∩ G.neighborFinset v := by
    ext w
    simp [mem_nbr, SimpleGraph.mem_neighborFinset]
  have hdeg : (nbr G univ u).card = G.degree u := by
    rw [nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hsub, hdeg] at htot
  omega

lemma deg_le_thirteen (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5) (v : Fin 25) :
    G.degree v ≤ 13 := by
  by_contra! h14
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have hlo := common_ge_deg_sub_nine G h4 h5 hvu
  have hhi := common_le_four G h4 h5 hvu
  omega

lemma deg_ge_seven (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5) (v : Fin 25) :
    7 ≤ G.degree v := by
  have h4' : CF G (nonNbr G univ v) 4 := CF_of_cliqueFree h4 _
  have h4c' : CF Gᶜ (nonNbr G univ v) 4 := CF_compl_nonNbr (mem_univ v) (CF_of_cliqueFree h5 univ)
  have hlt : (nonNbr G univ v).card < 18 := by
    by_contra! h18
    exact ramsey_4_4 h18 h4' h4c'
  have htot := card_nbr_add_card_nonNbr G (mem_univ v)
  rw [nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at htot
  omega

lemma no_deg_thirteen (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5)
    (h12 : ∀ c d, G.Adj c d → 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card →
      12 ≤ G.degree c ∧ 12 ≤ G.degree d)
    (b : Fin 25) : G.degree b ≤ 12 := by
  have hb13 := deg_le_thirteen G h4 h5 b
  by_contra! hgt
  have hdb : G.degree b = 13 := by omega
  let B := G.neighborFinset b
  let M := nonNbr G univ b
  have hBcard : B.card = 13 := by simp [B, SimpleGraph.card_neighborFinset_eq_degree, hdb]
  have hMcard : M.card = 11 := by
    have htot := card_nbr_add_card_nonNbr G (mem_univ b)
    rw [nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree, hdb, card_univ, Fintype.card_fin] at htot
    change 13 + M.card + 1 = 25 at htot
    omega
  have hcommon_b : ∀ u ∈ B, (B ∩ G.neighborFinset u).card = 4 := by
    intro u hu
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
    have hlo := common_ge_deg_sub_nine G h4 h5 hbu
    have hhi := common_le_four G h4 h5 hbu
    change (B ∩ G.neighborFinset u).card ≤ 4 at hhi
    change G.degree b ≤ (B ∩ G.neighborFinset u).card + 9 at hlo
    omega
  have hdeg_B : ∀ u ∈ B, 12 ≤ G.degree u := by
    intro u hu
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
    exact (h12 b u hbu (by rw [hcommon_b u hu])).2
  have hpart : ∀ u ∈ B, G.degree u = 5 + (M ∩ G.neighborFinset u).card := by
    intro u hu
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
    have hnu : G.neighborFinset u = insert b ((B ∩ G.neighborFinset u) ∪ (M ∩ G.neighborFinset u)) := by
      ext w
      simp only [mem_insert, mem_union, mem_inter, SimpleGraph.mem_neighborFinset, B, M, mem_nonNbr]
      constructor
      · intro huw
        by_cases hwb : w = b
        · exact Or.inl hwb
        · by_cases hbw : G.Adj b w
          · exact Or.inr (Or.inl ⟨hbw, huw⟩)
          · exact Or.inr (Or.inr ⟨⟨hwb, mem_univ w, hbw⟩, huw⟩)
      · rintro (rfl | ⟨_, huw⟩ | ⟨_, huw⟩)
        · exact hbu.symm
        · exact huw
        · exact huw
    have hbnot : b ∉ (B ∩ G.neighborFinset u) ∪ (M ∩ G.neighborFinset u) := by
      simp [B, M, SimpleGraph.mem_neighborFinset, mem_nonNbr]
    have hdisj : Disjoint (B ∩ G.neighborFinset u) (M ∩ G.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (mem_nonNbr.mp (mem_inter.mp h2).1).2.2 ((G.mem_neighborFinset b w).mp (mem_inter.mp h1).1)
    have hcard : (G.neighborFinset u).card =
        (insert b ((B ∩ G.neighborFinset u) ∪ (M ∩ G.neighborFinset u))).card :=
      congrArg Finset.card hnu
    rw [SimpleGraph.card_neighborFinset_eq_degree, card_insert_of_notMem hbnot,
      card_union_of_disjoint hdisj, hcommon_b u hu] at hcard
    omega
  have hMge7 : ∀ u ∈ B, 7 ≤ (M ∩ G.neighborFinset u).card := by
    intro u hu
    have h1 := hdeg_B u hu
    have h2 := hpart u hu
    omega
  have hMinter_le3 : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v →
      ((M ∩ G.neighborFinset u) ∩ (M ∩ G.neighborFinset v)).card ≤ 3 := by
    intro u hu v hv huv
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
    have hbv : G.Adj b v := (G.mem_neighborFinset b v).mp hv
    have hsub : insert b ((M ∩ G.neighborFinset u) ∩ (M ∩ G.neighborFinset v)) ⊆
        G.neighborFinset u ∩ G.neighborFinset v := by
      intro w hw
      rcases mem_insert.mp hw with hwb | hw
      · rw [hwb]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hbu.symm,
          (G.mem_neighborFinset v b).mpr hbv.symm⟩
      · obtain ⟨h1, h2⟩ := mem_inter.mp hw
        exact mem_inter.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2⟩
    have hbnot : b ∉ (M ∩ G.neighborFinset u) ∩ (M ∩ G.neighborFinset v) := by
      intro h
      exact (mem_nonNbr.mp (mem_inter.mp (mem_inter.mp h).1).1).1 rfl
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hbnot] at hcard
    have h4' := common_le_four G h4 h5 huv
    omega
  have hMeq7 : ∀ u ∈ B, (M ∩ G.neighborFinset u).card = 7 := by
    intro u hu
    have hge := hMge7 u hu
    by_contra! hne
    have hge8 : 8 ≤ (M ∩ G.neighborFinset u).card := by omega
    have hpos : 0 < (B ∩ G.neighborFinset u).card := by rw [hcommon_b u hu]; omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    obtain ⟨hvB, hvu⟩ := mem_inter.mp hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvu
    have hv7 := hMge7 v hvB
    have hle3 := hMinter_le3 u hu v hvB huv
    have hunion : ((M ∩ G.neighborFinset u) ∪ (M ∩ G.neighborFinset v)).card ≤ M.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    have hie := card_union_add_card_inter (M ∩ G.neighborFinset u) (M ∩ G.neighborFinset v)
    omega
  have hS_le3 : ∀ w ∈ M, (B.filter (fun u => ¬ G.Adj u w)).card ≤ 3 := by
    intro w hw
    let S := B.filter (fun u => ¬ G.Adj u w)
    have hind : CF G S 2 := by
      intro t ht hcl
      obtain ⟨u, v, hne, rfl⟩ := card_eq_two.mp hcl.card_eq
      have huS : u ∈ S := ht (mem_insert_self u {v})
      have hvS : v ∈ S := ht (mem_insert_of_mem (mem_singleton_self v))
      have huv : G.Adj u v := hcl.isClique (mem_insert_self u {v})
        (mem_insert_of_mem (mem_singleton_self v)) hne
      obtain ⟨huB, hnuw⟩ := mem_filter.mp huS
      obtain ⟨hvB, hnvw⟩ := mem_filter.mp hvS
      have hsubu : M ∩ G.neighborFinset u ⊆ M.erase w := by
        intro z hz
        obtain ⟨hzM, huz⟩ := mem_inter.mp hz
        refine mem_erase.mpr ⟨?_, hzM⟩
        rintro rfl
        exact hnuw ((G.mem_neighborFinset u z).mp huz)
      have hsubv : M ∩ G.neighborFinset v ⊆ M.erase w := by
        intro z hz
        obtain ⟨hzM, hvz⟩ := mem_inter.mp hz
        refine mem_erase.mpr ⟨?_, hzM⟩
        rintro rfl
        exact hnvw ((G.mem_neighborFinset v z).mp hvz)
      have hunion : ((M ∩ G.neighborFinset u) ∪ (M ∩ G.neighborFinset v)).card ≤ (M.erase w).card :=
        card_le_card (union_subset hsubu hsubv)
      rw [card_erase_of_mem hw, hMcard] at hunion
      have hie := card_union_add_card_inter (M ∩ G.neighborFinset u) (M ∩ G.neighborFinset v)
      have hu7 := hMeq7 u huB
      have hv7 := hMeq7 v hvB
      have hle3 := hMinter_le3 u huB v hvB huv
      omega
    have hw_not_S : w ∉ S := by
      intro h
      have hwB := (mem_filter.mp h).1
      exact (mem_nonNbr.mp hw).2.2 ((G.mem_neighborFinset b w).mp hwB)
    have h4c : CF Gᶜ S 4 := by
      intro t ht hcl
      apply h5 (insert w t)
      apply hcl.insert
      intro u hu
      obtain ⟨huB, hnuw⟩ := mem_filter.mp (ht hu)
      refine (G.compl_adj w u).mpr ⟨fun h => hw_not_S (h ▸ ht hu), fun h => hnuw h.symm⟩
    have hlt := card_lt_of_CF_two hind h4c
    change S.card ≤ 3
    omega
  have hdouble := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B) (t := M) (fun u w => ¬ G.Adj u w)
  have hLHS : ∑ u ∈ B, (M.filter (fun w => ¬ G.Adj u w)).card = 52 := by
    have heq : ∀ u ∈ B, (M.filter (fun w => ¬ G.Adj u w)).card = 4 := by
      intro u hu
      have hc := card_filter_add_card_filter_not (s := M) (fun w => G.Adj u w)
      have hm : M.filter (fun w => G.Adj u w) = M ∩ G.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hm, hMeq7 u hu, hMcard] at hc
      omega
    rw [sum_congr rfl heq, sum_const, hBcard]
    rfl
  have hRHS : ∑ w ∈ M, (B.filter (fun u => ¬ G.Adj u w)).card ≤ 33 := by
    calc ∑ w ∈ M, (B.filter (fun u => ¬ G.Adj u w)).card
        ≤ ∑ _w ∈ M, 3 := sum_le_sum hS_le3
      _ = 33 := by rw [sum_const, hMcard]; rfl
  change ∑ u ∈ B, (M.filter (fun w => ¬ G.Adj u w)).card =
      ∑ w ∈ M, (B.filter (fun u => ¬ G.Adj u w)).card at hdouble
  omega

end NoDeg13

section LocalFourFour

lemma E2_ge_two_card_sub_six {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4c : CF Gᶜ s 4) : 2 * s.card ≤ E2 G s + 6 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h3 : n ≤ 3
    · omega
    · have h4 : 4 ≤ s.card := by omega
      have hnot2 : ¬ CF G s 2 := fun h2 => absurd (card_lt_of_CF_two h2 h4c) (by omega)
      unfold CF at hnot2
      push Not at hnot2
      obtain ⟨t, hts, hcl⟩ := hnot2
      obtain ⟨u, v, hne, rfl⟩ := card_eq_two.mp hcl.card_eq
      have hu : u ∈ s := hts (mem_insert_self u {v})
      have hv : v ∈ s := hts (mem_insert_of_mem (mem_singleton_self v))
      have huv : G.Adj u v :=
        hcl.isClique (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v)) hne
      have hdeg1 : 1 ≤ deg G s u := card_pos.mpr ⟨v, mem_nbr.mpr ⟨hv, huv⟩⟩
      have her : (s.erase u).card = n - 1 := by rw [card_erase_of_mem hu, hn]
      have hih := ih (n - 1) (by omega) (CF_mono (erase_subset u s) h4c) her
      have hE := E2_erase G hu
      omega

lemma E2_gt_of_deg_ge_two {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4c : CF Gᶜ s 4) {v : V} (hv : v ∈ s) (hd : 2 ≤ deg G s v) :
    2 * s.card < E2 G s + 6 := by
  have h1 := E2_ge_two_card_sub_six G (CF_mono (erase_subset v s) h4c)
  have h2 := E2_erase G hv
  have h3 : (s.erase v).card + 1 = s.card := by
    rw [card_erase_of_mem hv]
    have := card_pos.mpr ⟨v, hv⟩
    omega
  omega

def DiamondFree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ nbr G s u, deg G (nbr G s u) v ≤ 1

lemma diamondFree_mono {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : Finset V} (hst : s ⊆ t) (h : DiamondFree G t) : DiamondFree G s := by
  intro u hu v hv
  have hu' : u ∈ t := hst hu
  have hv' : v ∈ nbr G t u := mem_nbr.mpr ⟨hst (mem_nbr.mp hv).1, (mem_nbr.mp hv).2⟩
  have hsub : nbr G (nbr G s u) v ⊆ nbr G (nbr G t u) v := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_nbr.mp hw
    obtain ⟨hws, huw⟩ := mem_nbr.mp hw1
    exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hst hws, huw⟩, hw2⟩
  exact (card_le_card hsub).trans (h u hu' v hv')

lemma indep_of_maxDeg_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    : ∀ (k : ℕ) {s : Finset V}, (∀ u ∈ s, deg G s u ≤ 1) → CF Gᶜ s (k + 1) → s.card ≤ 2 * k
  | 0, s, _, h1 => by
    by_contra! hpos
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < s.card)
    exact h1 {u} (singleton_subset_iff.mpr hu) (by simp [SimpleGraph.isNClique_iff])
  | k + 1, s, hdeg, hk => by
    by_cases hempty : s = ∅
    · simp [hempty]
    · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hempty
      let r := nonNbr G s u
      have hrsub : r ⊆ s := nonNbr_subset G s u
      have hrdeg : ∀ x ∈ r, deg G r x ≤ 1 := by
        intro x hx
        have hsub : nbr G r x ⊆ nbr G s x := fun w hw =>
          mem_nbr.mpr ⟨hrsub (mem_nbr.mp hw).1, (mem_nbr.mp hw).2⟩
        exact (card_le_card hsub).trans (hdeg x (hrsub hx))
      have hrcf : CF Gᶜ r (k + 1) := CF_compl_nonNbr hu hk
      have hih := indep_of_maxDeg_le_one G k hrdeg hrcf
      change (nonNbr G s u).card ≤ 2 * k at hih
      have htot := card_nbr_add_card_nonNbr G hu
      have hdu := hdeg u hu
      unfold deg at hdu
      omega

lemma ramsey_diamond_3 {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (hs : 7 ≤ s.card) (hdf : DiamondFree G s) (h3c : CF Gᶜ s 3) : False := by
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hs
  have htdf : DiamondFree G t := diamondFree_mono hts hdf
  have ht3c : CF Gᶜ t 3 := CF_mono hts h3c
  have hdeg_le4 : ∀ v ∈ t, deg G t v ≤ 4 := by
    intro v hv
    have hmax : ∀ u ∈ nbr G t v, deg G (nbr G t v) u ≤ 1 := fun u hu => htdf v hv u hu
    have hcf : CF Gᶜ (nbr G t v) 3 := CF_mono (nbr_subset G t v) ht3c
    exact indep_of_maxDeg_le_one G 2 hmax hcf
  have hdeg_ge3 : ∀ v ∈ t, 3 ≤ deg G t v := by
    intro v hv
    have hRle3 : (nonNbr G t v).card ≤ 3 := by
      by_contra! h4
      obtain ⟨q, hqR, hqc⟩ := exists_subset_card_eq h4
      have hqcl : ∀ x ∈ q, ∀ y ∈ q, x ≠ y → G.Adj x y := by
        intro x hx y hy hne
        by_contra hna
        have h2c : CF Gᶜ (nonNbr G t v) 2 := CF_compl_nonNbr hv ht3c
        refine h2c {x, y} (insert_subset (hqR hx) (singleton_subset_iff.mpr (hqR hy))) ⟨?_, card_pair hne⟩
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with hax | hay <;> rcases hb with hbx | hby
        · exact absurd (hax.trans hbx.symm) hab
        · rw [hax, hby]; exact (G.compl_adj x y).mpr ⟨hne, hna⟩
        · rw [hay, hbx]; exact (G.compl_adj y x).mpr ⟨hne.symm, fun h => hna h.symm⟩
        · exact absurd (hay.trans hby.symm) hab
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < q.card)
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha, hqc]; omega : 0 < (q.erase a).card)
      obtain ⟨hne_ba, hb_q⟩ := mem_erase.mp hb
      have hab : G.Adj a b := hqcl a ha b hb_q hne_ba.symm
      have hsub : (q.erase a).erase b ⊆ nbr G (nbr G t a) b := by
        intro z hz
        obtain ⟨hne_zb, hz1⟩ := mem_erase.mp hz
        obtain ⟨hne_za, hz_q⟩ := mem_erase.mp hz1
        have hzt : z ∈ t := nonNbr_subset G t v (hqR hz_q)
        exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hzt, hqcl a ha z hz_q hne_za.symm⟩,
          hqcl b hb_q z hz_q hne_zb.symm⟩
      have h2le : 2 ≤ deg G (nbr G t a) b := by
        have hcard := card_le_card hsub
        rw [card_erase_of_mem hb, card_erase_of_mem ha, hqc] at hcard
        exact hcard
      have hat : a ∈ t := nonNbr_subset G t v (hqR ha)
      have hbt : b ∈ nbr G t a := mem_nbr.mpr ⟨nonNbr_subset G t v (hqR hb_q), hab⟩
      have hle1 := htdf a hat b hbt
      omega
    have htot := card_nbr_add_card_nonNbr G hv
    unfold deg
    omega
  have hdeg_eq3 : ∀ v ∈ t, deg G t v = 3 := by
    intro v hv
    have hlo := hdeg_ge3 v hv
    have hhi := hdeg_le4 v hv
    by_contra hne3
    have hd4 : deg G t v = 4 := by omega
    let A := nbr G t v
    have hAc : A.card = 4 := hd4
    have hAmax : ∀ u ∈ A, deg G A u ≤ 1 := fun u hu => htdf v hv u hu
    have hAdeg1 : ∀ u ∈ A, deg G A u = 1 := by
      intro u hu
      have hle1 := hAmax u hu
      by_contra hne1
      have h0 : deg G A u = 0 := by omega
      have htot := card_nbr_add_card_nonNbr G hu
      have hr3 : (nonNbr G A u).card = 3 := by unfold deg at h0; omega
      have hrmax : ∀ x ∈ nonNbr G A u, deg G (nonNbr G A u) x ≤ 1 := by
        intro x hx
        have hsub : nbr G (nonNbr G A u) x ⊆ nbr G A x := fun w hw =>
          mem_nbr.mpr ⟨nonNbr_subset G A u (mem_nbr.mp hw).1, (mem_nbr.mp hw).2⟩
        exact (card_le_card hsub).trans (hAmax x (nonNbr_subset G A u hx))
      have hrcf : CF Gᶜ (nonNbr G A u) 2 := CF_compl_nonNbr hu (CF_mono (nbr_subset G t v) ht3c)
      have hle2 := indep_of_maxDeg_le_one G 1 hrmax hrcf
      omega
    obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hbna⟩ := card_pos.mp (by rw [← deg, hAdeg1 a haA]; omega : 0 < (nbr G A a).card)
    obtain ⟨hbA, hab⟩ := mem_nbr.mp hbna
    have hne_ab : a ≠ b := hab.ne
    have hrem_pos : 0 < ((A.erase a).erase b).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne_ab.symm, hbA⟩), card_erase_of_mem haA, hAc]
      omega
    obtain ⟨c, hc⟩ := card_pos.mp hrem_pos
    obtain ⟨hne_cb, hc1⟩ := mem_erase.mp hc
    obtain ⟨hne_ca, hcA⟩ := mem_erase.mp hc1
    obtain ⟨d, hdnc⟩ := card_pos.mp (by rw [← deg, hAdeg1 c hcA]; omega : 0 < (nbr G A c).card)
    obtain ⟨hdA, hcd⟩ := mem_nbr.mp hdnc
    have hna_uniq : ∀ u ∈ A, ∀ w ∈ A, ∀ z ∈ A, G.Adj u w → G.Adj u z → w = z := by
      intro u hu w hw z hz huw huz
      by_contra hne
      have h2 : 2 ≤ deg G A u := by
        have hsub : ({w, z} : Finset V) ⊆ nbr G A u :=
          insert_subset (mem_nbr.mpr ⟨hw, huw⟩) (singleton_subset_iff.mpr (mem_nbr.mpr ⟨hz, huz⟩))
        have hc := card_le_card hsub
        rw [card_pair hne] at hc
        exact hc
      have := hAmax u hu
      omega
    have hnac : ¬ G.Adj a c := fun h => hne_cb (hna_uniq a haA c hcA b hbA h hab)
    have hnbc : ¬ G.Adj b c := fun h => hne_ca (hna_uniq b hbA c hcA a haA h hab.symm)
    have hnad : ¬ G.Adj a d := fun h => by
      have hdb : d = b := hna_uniq a haA d hdA b hbA h hab
      exact hnbc (hdb ▸ hcd.symm)
    have hnbd : ¬ G.Adj b d := fun h => by
      have hda : d = a := hna_uniq b hbA d hdA a haA h hab.symm
      exact hnac (hda ▸ hcd.symm)
    have hne_da : d ≠ a := fun h => hnac (h ▸ hcd.symm)
    have hne_db : d ≠ b := fun h => hnbc (h ▸ hcd.symm)
    have hRpos : 0 < (nonNbr G t v).card := by
      have htot := card_nbr_add_card_nonNbr G hv
      unfold deg at hd4
      omega
    obtain ⟨x, hxR⟩ := card_pos.mp hRpos
    obtain ⟨hne_xv, hxt, hnxv⟩ := mem_nonNbr.mp hxR
    have hnot_both_ab : ¬ (G.Adj x a ∧ G.Adj x b) := by
      rintro ⟨hxa, hxb⟩
      have hat : a ∈ t := nbr_subset G t v haA
      have hbt : b ∈ nbr G t a := mem_nbr.mpr ⟨nbr_subset G t v hbA, hab⟩
      have hsub : ({v, x} : Finset V) ⊆ nbr G (nbr G t a) b := by
        refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
        · exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hv, (mem_nbr.mp haA).2.symm⟩, (mem_nbr.mp hbA).2.symm⟩
        · exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hxt, hxa.symm⟩, hxb.symm⟩
      have h2 : 2 ≤ deg G (nbr G t a) b := by
        have hc := card_le_card hsub
        rw [card_pair hne_xv.symm] at hc
        exact hc
      have := htdf a hat b hbt
      omega
    have hnot_both_cd : ¬ (G.Adj x c ∧ G.Adj x d) := by
      rintro ⟨hxc, hxd⟩
      have hct : c ∈ t := nbr_subset G t v hcA
      have hdt : d ∈ nbr G t c := mem_nbr.mpr ⟨nbr_subset G t v hdA, hcd⟩
      have hsub : ({v, x} : Finset V) ⊆ nbr G (nbr G t c) d := by
        refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
        · exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hv, (mem_nbr.mp hcA).2.symm⟩, (mem_nbr.mp hdA).2.symm⟩
        · exact mem_nbr.mpr ⟨mem_nbr.mpr ⟨hxt, hxc.symm⟩, hxd.symm⟩
      have h2 : 2 ≤ deg G (nbr G t c) d := by
        have hc := card_le_card hsub
        rw [card_pair hne_xv.symm] at hc
        exact hc
      have := htdf c hct d hdt
      omega
    have hp : ∃ p, (p = a ∨ p = b) ∧ ¬ G.Adj x p := by
      by_cases hxa : G.Adj x a
      · exact ⟨b, Or.inr rfl, fun hxb => hnot_both_ab ⟨hxa, hxb⟩⟩
      · exact ⟨a, Or.inl rfl, hxa⟩
    have hq : ∃ q, (q = c ∨ q = d) ∧ ¬ G.Adj x q := by
      by_cases hxc : G.Adj x c
      · exact ⟨d, Or.inr rfl, fun hxd => hnot_both_cd ⟨hxc, hxd⟩⟩
      · exact ⟨c, Or.inl rfl, hxc⟩
    obtain ⟨p, hpab, hnxp⟩ := hp
    obtain ⟨q, hqcd, hnxq⟩ := hq
    have hpA : p ∈ A := by rcases hpab with rfl | rfl <;> assumption
    have hqA : q ∈ A := by rcases hqcd with rfl | rfl <;> assumption
    have hpt : p ∈ t := nbr_subset G t v hpA
    have hqt : q ∈ t := nbr_subset G t v hqA
    have hnpq : ¬ G.Adj p q := by
      rcases hpab with rfl | rfl <;> rcases hqcd with rfl | rfl <;> assumption
    have hne_pq : p ≠ q := by
      rcases hpab with rfl | rfl <;> rcases hqcd with rfl | rfl
      · exact hne_ca.symm
      · exact hne_da.symm
      · exact hne_cb.symm
      · exact hne_db.symm
    have hne_xp : x ≠ p := fun h => hnxv (h ▸ (mem_nbr.mp hpA).2)
    have hne_xq : x ≠ q := fun h => hnxv (h ▸ (mem_nbr.mp hqA).2)
    apply ht3c {x, p, q} (insert_subset hxt (insert_subset hpt (singleton_subset_iff.mpr hqt)))
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨(G.compl_adj x p).mpr ⟨hne_xp, hnxp⟩,
      (G.compl_adj x q).mpr ⟨hne_xq, hnxq⟩,
      (G.compl_adj p q).mpr ⟨hne_pq, hnpq⟩⟩
  have heven := even_E2 G t
  have hval : E2 G t = 21 := by
    unfold E2
    rw [sum_congr rfl hdeg_eq3, sum_const, htc]
    rfl
  rw [hval] at heven
  obtain ⟨k, hk⟩ := heven
  omega

lemma diamond_free_12_impossible {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (hs : s.card = 12) (hdf : DiamondFree G s) (h4c : CF Gᶜ s 4) : False := by
  have hdeg_ge5 : ∀ v ∈ s, 5 ≤ deg G s v := by
    intro v hv
    have hRle6 : (nonNbr G s v).card ≤ 6 := by
      by_contra! h7
      exact ramsey_diamond_3 G h7 (diamondFree_mono (nonNbr_subset G s v) hdf)
        (CF_compl_nonNbr hv h4c)
    have htot := card_nbr_add_card_nonNbr G hv
    unfold deg
    omega
  have htri_dom : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Adj x y → G.Adj x z → G.Adj y z →
      deg G s x = 5 ∧ nbr G s x ∪ nbr G s y ∪ nbr G s z = s := by
    intro x hx y hy z hz hxy hxz hyz
    have hinter_xy : nbr G s x ∩ nbr G s y = {z} := by
      have hsub : ({z} : Finset V) ⊆ nbr G s x ∩ nbr G s y :=
        singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr ⟨hz, hxz⟩, mem_nbr.mpr ⟨hz, hyz⟩⟩)
      have hle : (nbr G s x ∩ nbr G s y).card ≤ 1 := by
        have heq : nbr G s x ∩ nbr G s y = nbr G (nbr G s x) y := by
          ext w; simp only [mem_inter, mem_nbr]; tauto
        rw [heq]
        exact hdf x hx y (mem_nbr.mpr ⟨hy, hxy⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
    have hinter_xz : nbr G s x ∩ nbr G s z = {y} := by
      have hsub : ({y} : Finset V) ⊆ nbr G s x ∩ nbr G s z :=
        singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr ⟨hy, hxy⟩, mem_nbr.mpr ⟨hy, hyz.symm⟩⟩)
      have hle : (nbr G s x ∩ nbr G s z).card ≤ 1 := by
        have heq : nbr G s x ∩ nbr G s z = nbr G (nbr G s x) z := by
          ext w; simp only [mem_inter, mem_nbr]; tauto
        rw [heq]
        exact hdf x hx z (mem_nbr.mpr ⟨hz, hxz⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
    have hinter_yz : nbr G s y ∩ nbr G s z = {x} := by
      have hsub : ({x} : Finset V) ⊆ nbr G s y ∩ nbr G s z :=
        singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr ⟨hx, hxy.symm⟩, mem_nbr.mpr ⟨hx, hxz.symm⟩⟩)
      have hle : (nbr G s y ∩ nbr G s z).card ≤ 1 := by
        have heq : nbr G s y ∩ nbr G s z = nbr G (nbr G s y) z := by
          ext w; simp only [mem_inter, mem_nbr]; tauto
        rw [heq]
        exact hdf y hy z (mem_nbr.mpr ⟨hz, hyz⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
    have hdisj : Disjoint (nbr G s x ∩ nbr G s z) (nbr G s y ∩ nbr G s z) := by
      rw [hinter_xz, hinter_yz, Finset.disjoint_singleton]
      exact hxy.ne.symm
    have hdist : (nbr G s x ∪ nbr G s y) ∩ nbr G s z =
        (nbr G s x ∩ nbr G s z) ∪ (nbr G s y ∩ nbr G s z) := union_inter_distrib_right _ _ _
    have h1 := card_union_add_card_inter (nbr G s x ∪ nbr G s y) (nbr G s z)
    have h2 := card_union_add_card_inter (nbr G s x) (nbr G s y)
    rw [hdist, card_union_of_disjoint hdisj, hinter_xz, hinter_yz, card_singleton, card_singleton] at h1
    rw [hinter_xy, card_singleton] at h2
    have hsubU : nbr G s x ∪ nbr G s y ∪ nbr G s z ⊆ s :=
      union_subset (union_subset (nbr_subset G s x) (nbr_subset G s y)) (nbr_subset G s z)
    have hUle : (nbr G s x ∪ nbr G s y ∪ nbr G s z).card ≤ 12 := by
      rw [← hs]; exact card_le_card hsubU
    have hdx := hdeg_ge5 x hx
    have hdy := hdeg_ge5 y hy
    have hdz := hdeg_ge5 z hz
    unfold deg at hdx hdy hdz
    refine ⟨by unfold deg; omega, Finset.eq_of_subset_of_card_le hsubU (by omega)⟩
  have hnot3 : ¬ CF G s 3 := fun h3 => ramsey_3_4 (by omega) h3 h4c
  unfold CF at hnot3
  push Not at hnot3
  obtain ⟨t, hts, hcl⟩ := hnot3
  obtain ⟨x, y, z, hne_xy, hne_xz, hne_yz, rfl⟩ := Finset.card_eq_three.mp hcl.card_eq
  have hxs : x ∈ s := hts (by simp)
  have hys : y ∈ s := hts (by simp)
  have hzs : z ∈ s := hts (by simp)
  have htri := SimpleGraph.is3Clique_triple_iff.mp hcl
  have hdx5 : deg G s x = 5 := (htri_dom x hxs y hys z hzs htri.1 htri.2.1 htri.2.2).1
  let R := nonNbr G s x
  have hRcard : R.card = 6 := by
    have htot := card_nbr_add_card_nonNbr G hxs
    change deg G s x + R.card + 1 = s.card at htot
    omega
  have hR3c : CF Gᶜ R 3 := CF_compl_nonNbr hxs h4c
  have hR3 : CF G R 3 := by
    intro q hqR hqcl
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hqcl.card_eq
    have haR : a ∈ R := hqR (by simp)
    have hbR : b ∈ R := hqR (by simp)
    have hcR : c ∈ R := hqR (by simp)
    have hqtri := SimpleGraph.is3Clique_triple_iff.mp hqcl
    have hdom := (htri_dom a (nonNbr_subset G s x haR) b (nonNbr_subset G s x hbR)
      c (nonNbr_subset G s x hcR) hqtri.1 hqtri.2.1 hqtri.2.2).2
    have hxU : x ∈ nbr G s a ∪ nbr G s b ∪ nbr G s c := by rw [hdom]; exact hxs
    simp only [mem_union, mem_nbr] at hxU
    rcases hxU with (⟨_, hax⟩ | ⟨_, hbx⟩) | ⟨_, hcx⟩
    · exact (mem_nonNbr.mp haR).2.2 hax.symm
    · exact (mem_nonNbr.mp hbR).2.2 hbx.symm
    · exact (mem_nonNbr.mp hcR).2.2 hcx.symm
  exact ramsey_3_3 (by omega) hR3 hR3c

lemma T6_sub_two_E2_formulaA {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4c : CF Gᶜ s 4) :
    (2 * E2 G s : ℤ) ≤ (T6 G s : ℤ) + 6 * (s.card : ℤ) := by
  have hsum : ∑ v ∈ s, (2 * deg G s v) ≤ ∑ v ∈ s, (E2 G (nbr G s v) + 6) := by
    refine sum_le_sum fun v hv => ?_
    exact E2_ge_two_card_sub_six G (CF_mono (nbr_subset G s v) h4c)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hsum
  change 2 * E2 G s ≤ T6 G s + s.card * 6 at hsum
  omega

lemma T6_sub_two_E2_twelve_strict {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s : Finset V} (hs : s.card = 12) (h4c : CF Gᶜ s 4) :
    (2 * E2 G s : ℤ) < (T6 G s : ℤ) + 72 := by
  have hnotdf : ¬ DiamondFree G s := fun hdf => diamond_free_12_impossible G hs hdf h4c
  unfold DiamondFree at hnotdf
  push Not at hnotdf
  obtain ⟨u, hu, v, hv, hd2⟩ := hnotdf
  have hstrict : 2 * deg G s u < E2 G (nbr G s u) + 6 :=
    E2_gt_of_deg_ge_two G (CF_mono (nbr_subset G s u) h4c) hv hd2
  have hle : ∀ w ∈ s, 2 * deg G s w ≤ E2 G (nbr G s w) + 6 := fun w _ =>
    E2_ge_two_card_sub_six G (CF_mono (nbr_subset G s w) h4c)
  have hsum : ∑ w ∈ s, (2 * deg G s w) < ∑ w ∈ s, (E2 G (nbr G s w) + 6) :=
    Finset.sum_lt_sum hle ⟨u, hu, hstrict⟩
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hs] at hsum
  change 2 * E2 G s < T6 G s + 12 * 6 at hsum
  omega

lemma sum_E2_nonNbr_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    ∑ w ∈ s, E2 G (nonNbr G s w) + 2 * ∑ w ∈ s, (deg G s w) ^ 2 = s.card * E2 G s + T6 G s := by
  have hLHS1 : ∑ w ∈ s, E2 G (nonNbr G s w) =
      ∑ u ∈ s, ∑ v ∈ nbr G s u, (s \ (nbr G s u ∪ nbr G s v)).card := by
    have h1' : ∑ w ∈ s, E2 G (nonNbr G s w) =
        ∑ w ∈ s, ∑ u ∈ s, ∑ v ∈ s,
          if (u ∈ nonNbr G s w ∧ v ∈ nonNbr G s w ∧ G.Adj u v) then 1 else 0 := by
      refine sum_congr rfl fun w _ => ?_
      unfold E2 deg
      have hsub : nonNbr G s w ⊆ s := nonNbr_subset G s w
      have hstepA : ∑ u ∈ nonNbr G s w, (nbr G (nonNbr G s w) u).card =
          ∑ u ∈ nonNbr G s w, ∑ v ∈ s,
            if (u ∈ nonNbr G s w ∧ v ∈ nonNbr G s w ∧ G.Adj u v) then 1 else 0 := by
        refine sum_congr rfl fun u hu => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext v
        simp only [mem_filter, mem_nbr]
        exact ⟨fun ⟨hv, ha⟩ => ⟨hsub hv, hu, hv, ha⟩, fun ⟨_, _, hv, ha⟩ => ⟨hv, ha⟩⟩
      rw [hstepA]
      refine Finset.sum_subset hsub fun u _ hu => ?_
      refine Finset.sum_eq_zero fun v _ => by simp [hu]
    rw [h1']
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ v ∈ s,
        (∑ w ∈ s, if (u ∈ nonNbr G s w ∧ v ∈ nonNbr G s w ∧ G.Adj u v) then 1 else 0) =
          if G.Adj u v then (s \ (nbr G s u ∪ nbr G s v)).card else 0 := by
      intro v hv
      by_cases huv : G.Adj u v
      · simp only [huv, and_true, if_true]
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext w
        simp only [mem_filter, mem_sdiff, mem_union, mem_nbr, mem_nonNbr, not_or, not_and]
        constructor
        · rintro ⟨hw, ⟨_, _, hnwu⟩, ⟨_, _, hnwv⟩⟩
          exact ⟨hw, fun _ h => hnwu h.symm, fun _ h => hnwv h.symm⟩
        · rintro ⟨hw, hnu, hnv⟩
          have hwu : u ≠ w := fun h => hnv hw (h ▸ huv.symm)
          have hwv : v ≠ w := fun h => hnu hw (h ▸ huv)
          exact ⟨hw, ⟨hwu, hu, fun h => hnu hw h.symm⟩, ⟨hwv, hv, fun h => hnv hw h.symm⟩⟩
      · simp [huv]
    rw [sum_congr rfl h2, ← sum_filter]
    rfl
  have hpoint : ∀ u ∈ s, ∀ v ∈ nbr G s u,
      (s \ (nbr G s u ∪ nbr G s v)).card + deg G s u + deg G s v =
        s.card + (nbr G (nbr G s u) v).card := by
    intro u _ v _
    have hsubU : nbr G s u ∪ nbr G s v ⊆ s := union_subset (nbr_subset G s u) (nbr_subset G s v)
    have h1 := card_sdiff_add_card_eq_card hsubU
    have h2 := card_union_add_card_inter (nbr G s u) (nbr G s v)
    have hinter : nbr G s u ∩ nbr G s v = nbr G (nbr G s u) v := by
      ext w; simp only [mem_inter, mem_nbr]; tauto
    rw [hinter] at h2
    unfold deg
    omega
  have hsum_all :
      (∑ u ∈ s, ∑ v ∈ nbr G s u, (s \ (nbr G s u ∪ nbr G s v)).card) +
      (∑ u ∈ s, ∑ v ∈ nbr G s u, deg G s u) +
      (∑ u ∈ s, ∑ v ∈ nbr G s u, deg G s v) =
      (∑ u ∈ s, ∑ v ∈ nbr G s u, s.card) +
      (∑ u ∈ s, ∑ v ∈ nbr G s u, (nbr G (nbr G s u) v).card) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => hpoint u hu v hv
  have hdeg1 : ∑ u ∈ s, ∑ _v ∈ nbr G s u, deg G s u = ∑ u ∈ s, (deg G s u) ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul, deg, sq]
  have hdeg2 : ∑ u ∈ s, ∑ v ∈ nbr G s u, deg G s v = ∑ v ∈ s, (deg G s v) ^ 2 := by
    have hrew : ∑ u ∈ s, ∑ v ∈ nbr G s u, deg G s v =
        ∑ u ∈ s, ∑ v ∈ s, if G.Adj u v then deg G s v else 0 := by
      refine sum_congr rfl fun u _ => by rw [nbr, sum_filter]
    rw [hrew, Finset.sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hsymm : ∑ u ∈ s, (if G.Adj u v then deg G s v else 0) =
        ∑ u ∈ s, if G.Adj v u then deg G s v else 0 :=
      sum_congr rfl fun u _ => if_congr (G.adj_comm u v) rfl rfl
    rw [hsymm, ← sum_filter]
    change ∑ _u ∈ nbr G s v, deg G s v = (deg G s v) ^ 2
    rw [sum_const, smul_eq_mul, deg, sq]
  have hcard : ∑ u ∈ s, ∑ _v ∈ nbr G s u, s.card = s.card * E2 G s := by
    have h1 : ∑ u ∈ s, ∑ _v ∈ nbr G s u, s.card = ∑ u ∈ s, deg G s u * s.card := by
      refine sum_congr rfl fun u _ => by rw [sum_const, smul_eq_mul, deg]
    rw [h1, ← sum_mul, mul_comm]
    rfl
  have hT6 : ∑ u ∈ s, ∑ v ∈ nbr G s u, (nbr G (nbr G s u) v).card = T6 G s := rfl
  rw [← hLHS1, hdeg1, hdeg2, hcard, hT6] at hsum_all
  omega

lemma E2_nonNbr_lower {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4 : CF G s 4) (h4c : CF Gᶜ s 4) {w : V} (hw : w ∈ s) :
    let k := (nonNbr G s w).card
    k * (k - 1) ≤ E2 G (nonNbr G s w) + 2 * (3 * k / 2) := by
  classical
  intro k
  let R := nonNbr G s w
  have hR4 : CF G R 4 := CF_mono (nonNbr_subset G s w) h4
  have hR3c : CF Gᶜ R 3 := CF_compl_nonNbr hw h4c
  have hdegc : ∀ u ∈ R, deg Gᶜ R u ≤ 3 := by
    intro u hu
    have h2c : CF Gᶜ (nbr Gᶜ R u) 2 := CF_nbr hu hR3c
    have h4cc : CF Gᶜᶜ (nbr Gᶜ R u) 4 := by
      simpa only [compl_compl] using CF_mono (nbr_subset Gᶜ R u) hR4
    have hlt := card_lt_of_CF_two h2c h4cc
    unfold deg
    omega
  have hE2c_le : E2 Gᶜ R ≤ 3 * R.card := by
    calc E2 Gᶜ R = ∑ u ∈ R, deg Gᶜ R u := rfl
      _ ≤ ∑ _u ∈ R, 3 := sum_le_sum hdegc
      _ = 3 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have heven := even_E2 Gᶜ R
  obtain ⟨q, hq⟩ := heven
  have hE2c_even : E2 Gᶜ R ≤ 2 * (3 * R.card / 2) := by omega
  have hsum := E2_add_E2_compl G R
  change R.card * (R.card - 1) ≤ E2 G R + 2 * (3 * R.card / 2)
  omega

def weight (d : ℕ) : ℤ :=
  match d with
  | 7 => 18
  | 8 => 8
  | 9 => 1
  | 10 => -3
  | 11 => -8
  | 12 => -6
  | _ => 0

def fBMin (d : ℕ) : ℤ :=
  match d with
  | 7 => 8
  | 8 => 4
  | 9 => 1
  | 10 => -2
  | _ => 0

lemma local_bound_formulaB {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4 : CF G s 4) (h4c : CF Gᶜ s 4) {d : ℕ}
    (hdlo : 7 ≤ d) (hdhi : d ≤ 10) (hs : s.card = 24 - d) :
    (d : ℤ) * weight d ≤ (T6 G s : ℤ) - 2 * (E2 G s : ℤ) := by
  have hid := sum_E2_nonNbr_eq G s
  have hdw_bounds : ∀ w ∈ s, s.card - 9 ≤ deg G s w ∧ deg G s w ≤ 8 := by
    intro w hw
    have hA : (nbr G s w).card < 9 := by
      by_contra! h9
      exact ramsey_3_4 h9 (CF_nbr hw h4) (CF_mono (nbr_subset G s w) h4c)
    have hB : (nonNbr G s w).card < 9 := by
      by_contra! h9
      have hc : CF Gᶜᶜ (nonNbr G s w) 4 := by
        simpa only [compl_compl] using CF_mono (nonNbr_subset G s w) h4
      exact ramsey_3_4 h9 (CF_compl_nonNbr hw h4c) hc
    have htot := card_nbr_add_card_nonNbr G hw
    unfold deg
    omega
  have hmin : ∀ w ∈ s,
      fBMin d ≤
        (E2 G (nonNbr G s w) : ℤ) + 2 * (deg G s w : ℤ) ^ 2 - ((s.card + 2 : ℕ) : ℤ) * (deg G s w : ℤ) := by
    intro w hw
    have h1 := E2_nonNbr_lower G h4 h4c hw
    have htot := card_nbr_add_card_nonNbr G hw
    obtain ⟨hlo, hhi⟩ := hdw_bounds w hw
    set dw := deg G s w
    set k := (nonNbr G s w).card
    have hk : dw + k + 1 = s.card := htot
    change k * (k - 1) ≤ E2 G (nonNbr G s w) + 2 * (3 * k / 2) at h1
    have hkle : k ≤ 8 := by omega
    interval_cases d <;> (rw [hs] at hk hlo ⊢; interval_cases dw <;>
      (interval_cases k <;> norm_num [fBMin] at h1 ⊢ <;> omega))
  have hsum := Finset.sum_le_sum hmin
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hRHS : (∑ w ∈ s, ((E2 G (nonNbr G s w) : ℤ) + 2 * (deg G s w : ℤ) ^ 2 -
        ((s.card + 2 : ℕ) : ℤ) * (deg G s w : ℤ))) = (T6 G s : ℤ) - 2 * (E2 G s : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE2z : (∑ w ∈ s, (deg G s w : ℤ)) = (E2 G s : ℤ) := by
      unfold E2; push_cast; rfl
    have hsqz : (∑ w ∈ s, (deg G s w : ℤ) ^ 2) = ((∑ w ∈ s, (deg G s w) ^ 2 : ℕ) : ℤ) := by
      push_cast; rfl
    have he2nz : (∑ w ∈ s, (E2 G (nonNbr G s w) : ℤ)) =
        ((∑ w ∈ s, E2 G (nonNbr G s w) : ℕ) : ℤ) := by
      push_cast; rfl
    have hidz : ((∑ w ∈ s, E2 G (nonNbr G s w) : ℕ) : ℤ) +
        2 * ((∑ w ∈ s, (deg G s w) ^ 2 : ℕ) : ℤ) =
        (s.card : ℤ) * (E2 G s : ℤ) + (T6 G s : ℤ) := by
      exact_mod_cast hid
    rw [hE2z, hsqz, he2nz]
    push_cast
    linarith
  rw [hRHS, hs] at hsum
  interval_cases d <;> norm_num [weight, fBMin] at hsum ⊢ <;> omega

lemma local_bound_all {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V} (h4 : CF G s 4) (h4c : CF Gᶜ s 4) {d : ℕ}
    (hdlo : 7 ≤ d) (hdhi : d ≤ 12) (hs : s.card = 24 - d) :
    (d : ℤ) * weight d ≤ (T6 G s : ℤ) - 2 * (E2 G s : ℤ) := by
  by_cases h10 : d ≤ 10
  · exact local_bound_formulaB G h4 h4c hdlo h10 hs
  · have hA := T6_sub_two_E2_formulaA G h4c
    rw [hs] at hA
    have hd1112 : d = 11 ∨ d = 12 := by omega
    rcases hd1112 with rfl | rfl <;> norm_num [weight] at hA ⊢ <;> omega

end LocalFourFour

section GlobalDoubleCounting

variable (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]

lemma sum_T6_nonNbr_eq (h4 : G.CliqueFree 4) :
    ∑ x : Fin 25, T6 G (nonNbr G univ x) +
      3 * ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
            G.degree u * (G.neighborFinset u ∩ G.neighborFinset v).card =
    ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
      (25 * (G.neighborFinset u ∩ G.neighborFinset v).card +
        3 * ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) := by
  let tri : Fin 25 → Fin 25 → Fin 25 → Prop := fun u v w => G.Adj u v ∧ G.Adj u w ∧ G.Adj v w
  have hLHS1 : ∑ x : Fin 25, T6 G (nonNbr G univ x) =
      ∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (univ \ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w)).card else 0 := by
    have hstep1 : ∀ x : Fin 25, T6 G (nonNbr G univ x) =
        ∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
          if (u ∈ nonNbr G univ x ∧ v ∈ nonNbr G univ x ∧ w ∈ nonNbr G univ x ∧ tri u v w) then 1 else 0 := by
      intro x
      have hM : T6 G (nonNbr G univ x) = ∑ u ∈ nonNbr G univ x, ∑ v ∈ nonNbr G univ x,
          ∑ w ∈ nonNbr G univ x, if tri u v w then 1 else 0 := by
        unfold T6 E2 deg
        refine sum_congr rfl fun u hu => ?_
        have hstepB : ∑ v ∈ nbr G (nonNbr G univ x) u, (nbr G (nbr G (nonNbr G univ x) u) v).card =
            ∑ v ∈ nbr G (nonNbr G univ x) u, ∑ w ∈ nonNbr G univ x, if tri u v w then 1 else 0 := by
          refine sum_congr rfl fun v hv => ?_
          have huv : G.Adj u v := (mem_nbr.mp hv).2
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1
          ext w
          simp only [mem_filter, mem_nbr, tri]
          exact ⟨fun ⟨⟨hwM, huw⟩, hvw⟩ => ⟨hwM, huv, huw, hvw⟩,
            fun ⟨hwM, _, huw, hvw⟩ => ⟨⟨hwM, huw⟩, hvw⟩⟩
        rw [hstepB]
        refine Finset.sum_subset (nbr_subset G (nonNbr G univ x) u) fun v hv hvn => ?_
        have hna : ¬ G.Adj u v := fun h => hvn (mem_nbr.mpr ⟨hv, h⟩)
        exact Finset.sum_eq_zero fun w _ => by simp [tri, hna]
      rw [hM]
      have hsubM : nonNbr G univ x ⊆ univ := subset_univ _
      have hu_eq : ∑ u ∈ nonNbr G univ x, ∑ v ∈ nonNbr G univ x, ∑ w ∈ nonNbr G univ x,
            (if tri u v w then 1 else 0) =
          ∑ u ∈ nonNbr G univ x, ∑ v : Fin 25, ∑ w : Fin 25,
            if (u ∈ nonNbr G univ x ∧ v ∈ nonNbr G univ x ∧ w ∈ nonNbr G univ x ∧ tri u v w) then 1 else 0 := by
        refine sum_congr rfl fun u hu => ?_
        have hv_eq : ∑ v ∈ nonNbr G univ x, ∑ w ∈ nonNbr G univ x, (if tri u v w then 1 else 0) =
            ∑ v ∈ nonNbr G univ x, ∑ w : Fin 25,
              if (u ∈ nonNbr G univ x ∧ v ∈ nonNbr G univ x ∧ w ∈ nonNbr G univ x ∧ tri u v w) then 1 else 0 := by
          refine sum_congr rfl fun v hv => ?_
          have hw_eq : ∑ w ∈ nonNbr G univ x, (if tri u v w then 1 else 0) =
              ∑ w ∈ nonNbr G univ x,
                if (u ∈ nonNbr G univ x ∧ v ∈ nonNbr G univ x ∧ w ∈ nonNbr G univ x ∧ tri u v w) then 1 else 0 :=
            sum_congr rfl fun w hw => if_congr (by simp [hu, hv, hw]) rfl rfl
          rw [hw_eq]
          exact Finset.sum_subset hsubM fun w _ hwn => by simp [hwn]
        rw [hv_eq]
        exact Finset.sum_subset hsubM fun v _ hvn => Finset.sum_eq_zero fun w _ => by simp [hvn]
      rw [hu_eq]
      exact Finset.sum_subset hsubM fun u _ hun =>
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by simp [hun]
    rw [sum_congr rfl (fun x _ => hstep1 x)]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases htri : tri u v w
    · simp only [htri, and_true, if_true]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, SimpleGraph.mem_neighborFinset,
        mem_nonNbr, not_or]
      constructor
      · rintro ⟨⟨_, hnxu⟩, ⟨_, hnxv⟩, ⟨_, hnxw⟩⟩
        exact ⟨⟨fun h => hnxu h.symm, fun h => hnxv h.symm⟩, fun h => hnxw h.symm⟩
      · rintro ⟨⟨hnu, hnv⟩, hnw⟩
        have hux : u ≠ x := fun h => hnv (h ▸ htri.1.symm)
        have hvx : v ≠ x := fun h => hnu (h ▸ htri.1)
        have hwx : w ≠ x := fun h => hnu (h ▸ htri.2.1)
        exact ⟨⟨hux, fun h => hnu h.symm⟩,
          ⟨hvx, fun h => hnv h.symm⟩,
          ⟨hwx, fun h => hnw h.symm⟩⟩
    · simp [htri]
  have hpoint : ∀ u v w : Fin 25, tri u v w →
      (univ \ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w)).card +
        G.degree u + G.degree v + G.degree w =
      25 + (G.neighborFinset u ∩ G.neighborFinset v).card +
        (G.neighborFinset u ∩ G.neighborFinset w).card +
        (G.neighborFinset v ∩ G.neighborFinset w).card := by
    intro u v w htri
    have hdisj : Disjoint (G.neighborFinset u ∩ G.neighborFinset w)
        (G.neighborFinset v ∩ G.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      have hzu : G.Adj u z := (G.mem_neighborFinset u z).mp (mem_inter.mp h1).1
      have hzw : G.Adj w z := (G.mem_neighborFinset w z).mp (mem_inter.mp h1).2
      have hzv : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_inter.mp h2).1
      have h3cl : G.IsNClique 3 {u, v, w} := SimpleGraph.is3Clique_triple_iff.mpr htri
      apply h4 (insert z {u, v, w})
      apply h3cl.insert
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hzu.symm
      · exact hzv.symm
      · exact hzw.symm
    have hdist : (G.neighborFinset u ∪ G.neighborFinset v) ∩ G.neighborFinset w =
        (G.neighborFinset u ∩ G.neighborFinset w) ∪ (G.neighborFinset v ∩ G.neighborFinset w) :=
      union_inter_distrib_right _ _ _
    have h1 := card_union_add_card_inter (G.neighborFinset u ∪ G.neighborFinset v) (G.neighborFinset w)
    have h2 := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    have h3 := card_sdiff_add_card_eq_card
      (subset_univ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w))
    rw [hdist, card_union_of_disjoint hdisj] at h1
    rw [card_univ, Fintype.card_fin] at h3
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
    omega
  have hsum_eq :
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (univ \ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w)).card else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree u else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree v else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree w else 0) =
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then 25 else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset u ∩ G.neighborFinset v).card else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset u ∩ G.neighborFinset w).card else 0) +
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset v ∩ G.neighborFinset w).card else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    by_cases htri : tri u v w
    · simp only [if_pos htri]
      exact hpoint u v w htri
    · simp [htri]
  have hinner_tri : ∀ (f : Fin 25 → Fin 25 → ℕ),
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then f u v else 0) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        f u v * (G.neighborFinset u ∩ G.neighborFinset v).card := by
    intro f
    refine sum_congr rfl fun u _ => ?_
    have h1 : ∀ v : Fin 25,
        (∑ w : Fin 25, if tri u v w then f u v else 0) =
          if G.Adj u v then f u v * (G.neighborFinset u ∩ G.neighborFinset v).card else 0 := by
      intro v
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        have h2 : ∀ w : Fin 25, (if tri u v w then f u v else 0) =
            if (G.Adj u w ∧ G.Adj v w) then f u v else 0 := fun w =>
          if_congr (by simp only [tri, huv, true_and]) rfl rfl
        rw [sum_congr rfl fun w _ => h2 w, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
        rw [show univ.filter (fun w => G.Adj u w ∧ G.Adj v w) =
            G.neighborFinset u ∩ G.neighborFinset v by
          ext w
          simp only [mem_filter, mem_univ, true_and, mem_inter, SimpleGraph.mem_neighborFinset]]
      · rw [if_neg huv]
        exact Finset.sum_eq_zero fun w _ => if_neg (fun h => huv h.1)
    rw [sum_congr rfl (fun v _ => h1 v), ← sum_filter]
    have hfilt : univ.filter (G.Adj u) = G.neighborFinset u := by
      ext v; simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    rw [hfilt]
  have hsym_v :
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree v else 0) =
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree u else 0) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    exact if_congr ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ rfl rfl
  have hsym_w :
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree w else 0) =
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, if tri u v w then G.degree u else 0) := by
    calc ∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25, (if tri u v w then G.degree w else 0)
        = ∑ u : Fin 25, ∑ w : Fin 25, ∑ v : Fin 25, (if tri u v w then G.degree w else 0) := by
          refine sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ w : Fin 25, ∑ u : Fin 25, ∑ v : Fin 25, (if tri u v w then G.degree w else 0) :=
          Finset.sum_comm
      _ = ∑ w : Fin 25, ∑ u : Fin 25, ∑ v : Fin 25, (if tri w u v then G.degree w else 0) := by
          refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          exact if_congr ⟨fun h => ⟨h.2.1.symm, h.2.2.symm, h.1⟩,
            fun h => ⟨h.2.2, h.1.symm, h.2.1.symm⟩⟩ rfl rfl
  have hsym_uw :
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset u ∩ G.neighborFinset w).card else 0) =
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset u ∩ G.neighborFinset v).card else 0) := by
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl
  have hsym_vw :
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset v ∩ G.neighborFinset w).card else 0) =
      (∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
        if tri u v w then (G.neighborFinset u ∩ G.neighborFinset v).card else 0) := by
    calc ∑ u : Fin 25, ∑ v : Fin 25, ∑ w : Fin 25,
          (if tri u v w then (G.neighborFinset v ∩ G.neighborFinset w).card else 0)
        = ∑ v : Fin 25, ∑ u : Fin 25, ∑ w : Fin 25,
          (if tri u v w then (G.neighborFinset v ∩ G.neighborFinset w).card else 0) :=
          Finset.sum_comm
      _ = ∑ v : Fin 25, ∑ w : Fin 25, ∑ u : Fin 25,
          (if tri u v w then (G.neighborFinset v ∩ G.neighborFinset w).card else 0) := by
          refine sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin 25, ∑ w : Fin 25, ∑ u : Fin 25,
          (if tri v w u then (G.neighborFinset v ∩ G.neighborFinset w).card else 0) := by
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
          exact if_congr ⟨fun h => ⟨h.2.2, h.1.symm, h.2.1.symm⟩,
            fun h => ⟨h.2.1.symm, h.2.2.symm, h.1⟩⟩ rfl rfl
  rw [← hLHS1, hsym_v, hsym_w, hsym_uw, hsym_vw] at hsum_eq
  rw [hinner_tri (fun u _ => G.degree u), hinner_tri (fun _ _ => 25),
    hinner_tri (fun u v => (G.neighborFinset u ∩ G.neighborFinset v).card)] at hsum_eq
  have hsq : ∀ u : Fin 25, ∀ v ∈ G.neighborFinset u,
      (G.neighborFinset u ∩ G.neighborFinset v).card *
        (G.neighborFinset u ∩ G.neighborFinset v).card =
      ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2 := fun _ _ _ => (sq _).symm
  have hcomb :
      (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        25 * (G.neighborFinset u ∩ G.neighborFinset v).card) +
      3 * (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        (25 * (G.neighborFinset u ∩ G.neighborFinset v).card +
          3 * ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
  have hsq_sum :
      (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        (G.neighborFinset u ∩ G.neighborFinset v).card *
          (G.neighborFinset u ∩ G.neighborFinset v).card) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset u ∩ G.neighborFinset v).card) ^ 2 :=
    sum_congr rfl fun u _ => sum_congr rfl fun v hv => hsq u v hv
  rw [hsq_sum] at hsum_eq
  omega

lemma edge_ineq_decide :
    ∀ d1 ∈ Finset.Icc (7 : ℕ) 12, ∀ d2 ∈ Finset.Icc (7 : ℕ) 12, ∀ t ∈ Finset.Icc (0 : ℕ) 4,
      d1 ≤ t + 9 → d2 ≤ t + 9 → (t ≤ 3 ∨ (d1 = 12 ∧ d2 = 12 ∧ t ≤ 4)) →
      (46 - 3 * ((d1 : ℤ) + (d2 : ℤ))) * (t : ℤ) - 4 * (25 - (d1 : ℤ) - (d2 : ℤ)) + 6 * (t : ℤ) ^ 2 ≤
        weight d1 + weight d2 := by
  decide

lemma edge_ineq (d1 d2 t : ℕ) (h1lo : 7 ≤ d1) (h1hi : d1 ≤ 12)
    (h2lo : 7 ≤ d2) (h2hi : d2 ≤ 12)
    (htlo1 : d1 ≤ t + 9) (htlo2 : d2 ≤ t + 9)
    (hthi : t ≤ 3 ∨ (d1 = 12 ∧ d2 = 12 ∧ t ≤ 4)) :
    (46 - 3 * ((d1 : ℤ) + (d2 : ℤ))) * (t : ℤ) - 4 * (25 - (d1 : ℤ) - (d2 : ℤ)) + 6 * (t : ℤ) ^ 2 ≤
      weight d1 + weight d2 :=
  edge_ineq_decide d1 (Finset.mem_Icc.mpr ⟨h1lo, h1hi⟩) d2 (Finset.mem_Icc.mpr ⟨h2lo, h2hi⟩)
    t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, by omega⟩) htlo1 htlo2 hthi

end GlobalDoubleCounting

end R45H4Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2.H4 := by
  intro G _ h4 h5 a b hab hab4 hext
  open Finset SimpleGraph R45H4Proof in
  have h12 : ∀ c d, G.Adj c d → 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card →
      12 ≤ G.degree c ∧ 12 ≤ G.degree d := fun c d hcd hcd4 =>
    ⟨(hext c d hcd hcd4).1, (hext c d hcd hcd4).2.1⟩
  have hdeg_le12 : ∀ v : Fin 25, G.degree v ≤ 12 := no_deg_thirteen G h4 h5 h12
  have hdeg_ge7 : ∀ v : Fin 25, 7 ≤ G.degree v := deg_ge_seven G h4 h5
  have hda : G.degree a = 12 := le_antisymm (hdeg_le12 a) (h12 a b hab hab4).1
  have hloc_le : ∀ x : Fin 25,
      (G.degree x : ℤ) * weight (G.degree x) ≤
        (T6 G (nonNbr G univ x) : ℤ) - 2 * (E2 G (nonNbr G univ x) : ℤ) := by
    intro x
    have hcard : (nonNbr G univ x).card = 24 - G.degree x := by
      have htot := card_nbr_add_card_nonNbr G (mem_univ x)
      rw [nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at htot
      omega
    exact local_bound_all G (CF_of_cliqueFree h4 _)
      (CF_compl_nonNbr (mem_univ x) (CF_of_cliqueFree h5 univ))
      (hdeg_ge7 x) (hdeg_le12 x) hcard
  have hloc_strict :
      (G.degree a : ℤ) * weight (G.degree a) <
        (T6 G (nonNbr G univ a) : ℤ) - 2 * (E2 G (nonNbr G univ a) : ℤ) := by
    have hcard : (nonNbr G univ a).card = 12 := by
      have htot := card_nbr_add_card_nonNbr G (mem_univ a)
      rw [nbr_univ_eq, SimpleGraph.card_neighborFinset_eq_degree, hda, card_univ, Fintype.card_fin] at htot
      omega
    have hst := T6_sub_two_E2_twelve_strict G hcard
      (CF_compl_nonNbr (mem_univ a) (CF_of_cliqueFree h5 univ))
    rw [hda]
    norm_num [weight]
    omega
  have hLHS_strict :
      ∑ x : Fin 25, 2 * ((G.degree x : ℤ) * weight (G.degree x)) <
        ∑ x : Fin 25, 2 * ((T6 G (nonNbr G univ x) : ℤ) - 2 * (E2 G (nonNbr G univ x) : ℤ)) :=
    Finset.sum_lt_sum (fun x _ => by have := hloc_le x; omega) ⟨a, mem_univ a, by omega⟩
  have hE2_glob := sum_E2_nonNbr_eq G (univ : Finset (Fin 25))
  have hT6_glob := sum_T6_nonNbr_eq G h4
  have hswap : ∀ (f : Fin 25 → Fin 25 → ℤ),
      (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, f u v) =
      (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, f v u) := by
    intro f
    have h1 : ∀ g : Fin 25 → Fin 25 → ℤ,
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, g u v) =
        ∑ u : Fin 25, ∑ v : Fin 25, if G.Adj u v then g u v else 0 := by
      intro g
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]
      have hfilt : univ.filter (G.Adj u) = G.neighborFinset u := by
        ext v; simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      rw [hfilt]
    rw [h1 f, h1 (fun u v => f v u), Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => if_congr (G.adj_comm v u) rfl rfl
  have hW_edge :
      ∑ x : Fin 25, 2 * ((G.degree x : ℤ) * weight (G.degree x)) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, (weight (G.degree u) + weight (G.degree v)) := by
    have hu : ∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, weight (G.degree u) =
        ∑ u : Fin 25, (G.degree u : ℤ) * weight (G.degree u) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hv : ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, weight (G.degree v) =
        ∑ u : Fin 25, (G.degree u : ℤ) * weight (G.degree u) := by
      rw [hswap (fun _ v => weight (G.degree v)), hu]
    simp only [sum_add_distrib, hu, hv, ← Finset.mul_sum]
    ring
  have hE2_edge :
      4 * ∑ x : Fin 25, (E2 G (nonNbr G univ x) : ℤ) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        (100 - 4 * ((G.degree u : ℤ) + (G.degree v : ℤ)) +
          4 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
    have h1 : E2 G (univ : Finset (Fin 25)) =
        ∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, 1 := by
      unfold E2
      refine sum_congr rfl fun u _ => ?_
      rw [deg_univ_eq, sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : ∑ u : Fin 25, (deg G univ u) ^ 2 =
        ∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, G.degree u := by
      refine sum_congr rfl fun u _ => ?_
      rw [deg_univ_eq, sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
    have h3 : T6 G (univ : Finset (Fin 25)) =
        ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, (G.neighborFinset u ∩ G.neighborFinset v).card := by
      unfold T6 E2 deg
      refine sum_congr rfl fun u _ => ?_
      rw [nbr_univ_eq]
      refine sum_congr rfl fun v _ => ?_
      rw [show nbr G (G.neighborFinset u) v = G.neighborFinset u ∩ G.neighborFinset v by
        ext w; simp only [mem_nbr, mem_inter, SimpleGraph.mem_neighborFinset]]
    rw [card_univ, Fintype.card_fin, h1, h2, h3] at hE2_glob
    have hdu : (∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ)) =
        ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ) :=
      hswap (fun u _ => (G.degree u : ℤ))
    have hz : (∑ x : Fin 25, (E2 G (nonNbr G univ x) : ℤ)) +
        2 * (∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ)) =
        25 * (∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, (1 : ℤ)) +
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
      exact_mod_cast hE2_glob
    simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
    have h100 : (∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, (100 : ℤ)) =
        100 * (∑ u : Fin 25, ∑ _v ∈ G.neighborFinset u, (1 : ℤ)) := by
      simp only [Finset.mul_sum, mul_one]
    rw [h100, ← hdu]
    linarith
  have hT6_edge :
      2 * ∑ x : Fin 25, (T6 G (nonNbr G univ x) : ℤ) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        (50 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) -
          3 * ((G.degree u : ℤ) + (G.degree v : ℤ)) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) +
          6 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2) := by
    have hdu : (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (G.degree u : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) =
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (G.degree v : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
      rw [hswap (fun u v => (G.degree u : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ))]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [inter_comm]
    have hz : (∑ x : Fin 25, (T6 G (nonNbr G univ x) : ℤ)) +
        3 * (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (G.degree u : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) =
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (25 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) +
            3 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2)) := by
      exact_mod_cast hT6_glob
    have hsplit :
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          3 * ((G.degree u : ℤ) + (G.degree v : ℤ)) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) =
        6 * (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (G.degree u : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
      have hexp : ∀ u : Fin 25, ∀ v ∈ G.neighborFinset u,
          3 * ((G.degree u : ℤ) + (G.degree v : ℤ)) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) =
          3 * ((G.degree u : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) +
          3 * ((G.degree v : ℤ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
        intro u v _; ring
      have h3 : ∀ f : Fin 25 → Fin 25 → ℤ,
          (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, 3 * f u v) =
          3 * ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, f u v := fun f => by
        simp only [Finset.mul_sum]
      rw [sum_congr rfl fun u _ => sum_congr rfl fun v hv => hexp u v hv]
      simp only [sum_add_distrib]
      rw [h3, h3, ← hdu]
      ring
    have hrhs_split :
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (50 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) -
            3 * ((G.degree u : ℤ) + (G.degree v : ℤ)) *
              ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) +
            6 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2)) =
        2 * (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          (25 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) +
            3 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2)) -
        (∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
          3 * ((G.degree u : ℤ) + (G.degree v : ℤ)) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ)) := by
      simp only [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [hrhs_split, hsplit]
    linarith
  have hRHS_eq :
      ∑ x : Fin 25, 2 * ((T6 G (nonNbr G univ x) : ℤ) - 2 * (E2 G (nonNbr G univ x) : ℤ)) =
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        ((46 - 3 * ((G.degree u : ℤ) + (G.degree v : ℤ))) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) -
          4 * (25 - (G.degree u : ℤ) - (G.degree v : ℤ)) +
          6 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2) := by
    have hL : ∑ x : Fin 25, 2 * ((T6 G (nonNbr G univ x) : ℤ) - 2 * (E2 G (nonNbr G univ x) : ℤ)) =
        2 * ∑ x : Fin 25, (T6 G (nonNbr G univ x) : ℤ) -
        4 * ∑ x : Fin 25, (E2 G (nonNbr G univ x) : ℤ) := by
      simp only [mul_sub, sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hL, hT6_edge, hE2_edge, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => by ring
  have hedge_le :
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u,
        ((46 - 3 * ((G.degree u : ℤ) + (G.degree v : ℤ))) *
            ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) -
          4 * (25 - (G.degree u : ℤ) - (G.degree v : ℤ)) +
          6 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℤ) ^ 2) ≤
      ∑ u : Fin 25, ∑ v ∈ G.neighborFinset u, (weight (G.degree u) + weight (G.degree v)) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have htlo1 := common_ge_deg_sub_nine G h4 h5 huv
    have htlo2 : G.degree v ≤ (G.neighborFinset u ∩ G.neighborFinset v).card + 9 := by
      rw [inter_comm]; exact common_ge_deg_sub_nine G h4 h5 huv.symm
    have hthi : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3 ∨
        (G.degree u = 12 ∧ G.degree v = 12 ∧ (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 4) := by
      have hle4 := common_le_four G h4 h5 huv
      by_cases h3 : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3
      · exact Or.inl h3
      · have hge4 : 4 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
        obtain ⟨hu12, hv12⟩ := h12 u v huv hge4
        exact Or.inr ⟨le_antisymm (hdeg_le12 u) hu12, le_antisymm (hdeg_le12 v) hv12, hle4⟩
    exact edge_ineq (G.degree u) (G.degree v) (G.neighborFinset u ∩ G.neighborFinset v).card
      (hdeg_ge7 u) (hdeg_le12 u) (hdeg_ge7 v) (hdeg_le12 v) htlo1 htlo2 hthi
  rw [hW_edge, hRHS_eq] at hLHS_strict
  linarith
