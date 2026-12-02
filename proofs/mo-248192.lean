import OMAStatements.S_mo_248192
import Mathlib

namespace OMA.S_mo_248192

/-- Sum of the two colors of a node. -/
def wt {c : ℕ} (v : Node c) : ℕ := ∑ x ∈ v.1, (x : ℕ)

/-- Two distinct nodes are adjacent iff their colors have the same sum. -/
def sumGraph (c : ℕ) : SimpleGraph (Node c) where
  Adj u v := u ≠ v ∧ wt u = wt v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sumGraph_adj {c : ℕ} (u v : Node c) :
    (sumGraph c).Adj u v ↔ u ≠ v ∧ wt u = wt v := Iff.rfl

theorem sumGraph_rainbow (c : ℕ) : Rainbow (sumGraph c) := by
  intro v x y hvx hvy hxy
  rw [sumGraph_adj] at hvx hvy
  have hw : wt x = wt y := hvx.2.symm.trans hvy.2
  obtain ⟨a, b, hab, hx⟩ := Finset.card_eq_two.mp x.2
  obtain ⟨a', b', hab', hy⟩ := Finset.card_eq_two.mp y.2
  unfold wt at hw
  rw [hx, hy, Finset.sum_pair hab, Finset.sum_pair hab'] at hw
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [hx] at hzx
  rw [hy] at hzy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzx hzy
  apply hxy
  apply Subtype.ext
  rw [hx, hy]
  rcases hzx with h1 | h1 <;> rcases hzy with h2 | h2
  · have e1 : a = a' := h1.symm.trans h2
    have e2 : b = b' := Fin.ext (by rw [e1] at hw; omega)
    rw [e1, e2]
  · have e1 : a = b' := h1.symm.trans h2
    have e2 : b = a' := Fin.ext (by rw [e1] at hw; omega)
    rw [e1, e2, Finset.pair_comm]
  · have e1 : b = a' := h1.symm.trans h2
    have e2 : a = b' := Fin.ext (by rw [e1] at hw; omega)
    rw [e1, e2, Finset.pair_comm]
  · have e1 : b = b' := h1.symm.trans h2
    have e2 : a = a' := Fin.ext (by rw [e1] at hw; omega)
    rw [e1, e2]

/-- A color of a node. -/
def pick {c : ℕ} (x : Node c) : Fin c :=
  x.1.min' (Finset.card_pos.mp (by rw [x.2]; norm_num))

theorem pick_mem {c : ℕ} (x : Node c) : pick x ∈ x.1 := Finset.min'_mem _ _

theorem upper (c : ℕ) (G : SimpleGraph (Node c)) (hG : Rainbow G) :
    G.edgeSet.ncard ≤ c ^ 3 := by
  classical
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, G.degree v ≤ c := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h := Finset.card_le_card_of_injOn (s := G.neighborFinset v)
      (t := (Finset.univ : Finset (Fin c))) pick (fun _ _ => Finset.mem_univ _) (by
        intro x hx y hy hxy
        by_contra hne
        have hx' : G.Adj v x := by simpa using hx
        have hy' : G.Adj v y := by simpa using hy
        have hd := hG v x y hx' hy' hne
        exact Finset.disjoint_left.mp hd (pick_mem x) (hxy ▸ pick_mem y))
    simpa using h
  have hcard : Fintype.card (Node c) ≤ c ^ 2 := by
    have h := Fintype.card_finset_len (α := Fin c) 2
    have h' : Fintype.card (Node c) = c.choose 2 := by
      rw [← Fintype.card_fin c]
      convert h using 1
      simp
    rw [h']
    exact Nat.choose_le_pow c 2
  have hsum : ∑ v, G.degree v ≤ Fintype.card (Node c) * c := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Node c)) (fun v => G.degree v) c
      (fun v _ => hdeg v)
    simpa using this
  have h3 : 2 * G.edgeFinset.card ≤ c ^ 2 * c := by
    rw [← h2]
    exact hsum.trans (Nat.mul_le_mul_right c hcard)
  rw [h1]
  have : c ^ 2 * c = c ^ 3 := by ring
  omega

/-- The node `{i, 2q + s - i}`. -/
def nd (c q : ℕ) (h : 3 * q ≤ c) (i s : Fin q) : Node c :=
  ⟨{⟨i, by have := i.isLt; omega⟩, ⟨2 * q + s - i, by have := i.isLt; have := s.isLt; omega⟩},
    by
      rw [Finset.card_pair]
      intro he
      have := congrArg Fin.val he
      have := i.isLt
      simp only at *
      omega⟩

theorem wt_nd (c q : ℕ) (h : 3 * q ≤ c) (i s : Fin q) : wt (nd c q h i s) = 2 * q + s := by
  unfold wt nd
  have hi := i.isLt
  rw [Finset.sum_pair]
  · simp only
    omega
  · intro he
    have := congrArg Fin.val he
    simp only at this
    omega

theorem nd_inj (c q : ℕ) (h : 3 * q ≤ c) (i s i' s' : Fin q)
    (he : nd c q h i s = nd c q h i' s') : i = i' ∧ s = s' := by
  have hw := congrArg wt he
  rw [wt_nd, wt_nd] at hw
  have hs : s = s' := Fin.ext (by omega)
  refine ⟨?_, hs⟩
  have hm : (⟨i, by have := i.isLt; omega⟩ : Fin c) ∈ (nd c q h i' s').1 := by
    rw [← he]
    simp [nd]
  have hi := i.isLt
  have hi' := i'.isLt
  simp only [nd, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hm
  rcases hm with hm | hm
  · exact Fin.ext hm
  · omega

theorem lower (c q : ℕ) (h : 3 * q ≤ c) :
    q * q * (q - 1) ≤ 2 * (sumGraph c).edgeSet.ncard := by
  classical
  have h1 : (sumGraph c).edgeSet.ncard = (sumGraph c).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 := (sumGraph c).sum_degrees_eq_twice_card_edges
  rw [h1, ← h2]
  have hdeg : ∀ i s : Fin q, q - 1 ≤ (sumGraph c).degree (nd c q h i s) := by
    intro i s
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((Finset.univ : Finset (Fin q)).erase i).image (fun j => nd c q h j s) ⊆
        (sumGraph c).neighborFinset (nd c q h i s) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      rw [SimpleGraph.mem_neighborFinset, sumGraph_adj]
      refine ⟨fun he => ?_, ?_⟩
      · exact (Finset.ne_of_mem_erase hj) (nd_inj c q h i s j s he).1.symm
      · rw [wt_nd, wt_nd]
    have hc : (((Finset.univ : Finset (Fin q)).erase i).image (fun j => nd c q h j s)).card
        = q - 1 := by
      rw [Finset.card_image_of_injective _ (fun j j' he => (nd_inj c q h j s j' s he).1)]
      simp
    rw [← hc]
    exact Finset.card_le_card hsub
  have himg : ∑ v ∈ (Finset.univ : Finset (Fin q × Fin q)).image
      (fun p => nd c q h p.1 p.2), (sumGraph c).degree v
      = ∑ p : Fin q × Fin q, (sumGraph c).degree (nd c q h p.1 p.2) := by
    rw [Finset.sum_image]
    intro p _ p' _ he
    have := nd_inj c q h p.1 p.2 p'.1 p'.2 he
    exact Prod.ext this.1 this.2
  have hle : ∑ p : Fin q × Fin q, (sumGraph c).degree (nd c q h p.1 p.2) ≤
      ∑ v, (sumGraph c).degree v := by
    rw [← himg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hge : q * q * (q - 1) ≤ ∑ p : Fin q × Fin q, (sumGraph c).degree (nd c q h p.1 p.2) := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin q × Fin q))
      (fun p => (sumGraph c).degree (nd c q h p.1 p.2)) (q - 1) (fun p _ => hdeg p.1 p.2)
    simpa using this
  exact hge.trans hle

end OMA.S_mo_248192

theorem OMA.solution : type_of% @OMA.S_mo_248192.main := by
  refine ⟨1 / 256, 1, by norm_num, by norm_num, 6, ?_⟩
  intro c hc
  refine ⟨?_, ?_⟩
  · intro G hG
    have := OMA.S_mo_248192.upper c G hG
    have h' : ((G.edgeSet.ncard : ℕ) : ℝ) ≤ ((c ^ 3 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  · refine ⟨OMA.S_mo_248192.sumGraph c, OMA.S_mo_248192.sumGraph_rainbow c, ?_⟩
    have h3 : 3 * (c / 3) ≤ c := Nat.mul_div_le c 3
    have hl := OMA.S_mo_248192.lower c (c / 3) h3
    obtain ⟨r, hr⟩ : ∃ r, c / 3 = r + 2 := ⟨c / 3 - 2, by omega⟩
    rw [hr] at hl
    have hc4 : c ≤ 4 * (r + 2) := by omega
    have hpow : c ^ 3 ≤ (4 * (r + 2)) ^ 3 := Nat.pow_le_pow_left hc4 3
    have hq : (r + 2) * (r + 2) * (r + 2) ≤ 2 * ((r + 2) * (r + 2) * (r + 2 - 1)) := by
      have : r + 2 ≤ 2 * (r + 2 - 1) := by omega
      calc (r + 2) * (r + 2) * (r + 2) ≤ (r + 2) * (r + 2) * (2 * (r + 2 - 1)) :=
            Nat.mul_le_mul_left _ this
        _ = 2 * ((r + 2) * (r + 2) * (r + 2 - 1)) := by ring
    have hfin : c ^ 3 ≤ 256 * (OMA.S_mo_248192.sumGraph c).edgeSet.ncard := by
      have e : (4 * (r + 2)) ^ 3 = 64 * ((r + 2) * (r + 2) * (r + 2)) := by ring
      omega
    have h' : ((c ^ 3 : ℕ) : ℝ) ≤ ((256 * (OMA.S_mo_248192.sumGraph c).edgeSet.ncard : ℕ) : ℝ) := by
      exact_mod_cast hfin
    push_cast at h'
    linarith
