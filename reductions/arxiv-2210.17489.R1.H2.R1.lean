import OMAReductions.R_arxiv_2210_17489_R1
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

-- Reduction arxiv-2210.17489.R1.H2.R1 of step arxiv-2210.17489.R1.H2
-- Credit: @Carson1903
--
-- Proves:
--   1. Monotonicity of HasCliqueFactor (graphPower G r) r under spanning subgraphs,
--      reducing to minimally 2-connected graphs (deleting any edge breaks 2-connectivity).
--   2. Diameter bound for 2-connected graphs: 2 * G.dist u v <= n via BFS layers
--      (every intermediate layer has cardinality >= 2 since no single vertex separates u from v).
--   3. All diameter <= r cases (including all n = 2r for every r >= 5) via uniform block partition.
-- Remaining hypotheses (for minimally 2-connected G with diameter > r and 3r <= n):
--   H1: the first open case r = 5 (15 <= n, 5 | n).
--   H2: the higher cases r >= 6 (3r <= n, r | n).

namespace OMA.R_arxiv_2210_17489_R1_H2_R1

open OMA.S_arxiv_2210_17489

private lemma exists_walk_of_le {n : ℕ} {H G : SimpleGraph (Fin n)} (hle : H ≤ G)
    {u v : Fin n} (p : H.Walk u v) : ∃ q : G.Walk u v, q.length = p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨SimpleGraph.Walk.cons (hle hab) q, by simp [hq]⟩

private lemma hasCliqueFactor_mono {n r : ℕ} {H G : SimpleGraph (Fin n)}
    (hle : H ≤ G) (hcf : HasCliqueFactor (graphPower H r) r) :
    HasCliqueFactor (graphPower G r) r := by
  obtain ⟨P, hP⟩ := hcf
  refine ⟨P, fun s hs => ?_⟩
  obtain ⟨hcard, hcl⟩ := hP s hs
  refine ⟨hcard, fun u hu v hv huv => ?_⟩
  rcases hcl hu hv huv with ⟨hne, hdir⟩
  refine ⟨hne, ?_⟩
  rcases hdir with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨q, hq⟩ := exists_walk_of_le hle p
    exact Or.inl ⟨q, hq ▸ hp⟩
  · obtain ⟨q, hq⟩ := exists_walk_of_le hle p
    exact Or.inr ⟨q, hq ▸ hp⟩

private lemma exists_minimal_twoConnected_aux {n : ℕ} :
    ∀ (k : ℕ) (S : Finset (Fin n × Fin n)) (G : SimpleGraph (Fin n)),
      IsTwoConnected G →
      (∀ u v : Fin n, G.Adj u v → (u, v) ∈ S) →
      S.card ≤ k →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ IsTwoConnected H ∧
        ∀ u v : Fin n, H.Adj u v → ¬ IsTwoConnected (H.deleteEdges {s(u, v)}) := by
  intro k
  induction k with
  | zero =>
    intro S G h2c hS hcard
    refine ⟨G, le_rfl, h2c, ?_⟩
    intro u v huv _
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨(u, v), hS u v huv⟩
    omega
  | succ k ih =>
    intro S G h2c hS hcard
    by_cases hmin : ∀ u v : Fin n, G.Adj u v → ¬ IsTwoConnected (G.deleteEdges {s(u, v)})
    · exact ⟨G, le_rfl, h2c, hmin⟩
    · push Not at hmin
      obtain ⟨u, v, huv, h2c'⟩ := hmin
      let G' := G.deleteEdges {s(u, v)}
      have hle' : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hmem : (u, v) ∈ S := hS u v huv
      have hS' : ∀ a b : Fin n, G'.Adj a b → (a, b) ∈ S.erase (u, v) := by
        intro a b hab
        refine Finset.mem_erase.mpr ⟨?_, hS a b (hle' hab)⟩
        intro heq
        have ha : a = u := congrArg Prod.fst heq
        have hb : b = v := congrArg Prod.snd heq
        subst ha; subst hb
        exact ((SimpleGraph.deleteEdges_adj.mp hab).2) (Set.mem_singleton _)
      have hcard' : (S.erase (u, v)).card ≤ k := by
        have := Finset.card_erase_add_one hmem
        omega
      obtain ⟨H, hHG', h2cH, hminH⟩ := ih (S.erase (u, v)) G' h2c' hS' hcard'
      exact ⟨H, hHG'.trans hle', h2cH, hminH⟩

private lemma exists_minimal_twoConnected {n : ℕ} (G : SimpleGraph (Fin n))
    (h2c : IsTwoConnected G) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ IsTwoConnected H ∧
      ∀ u v : Fin n, H.Adj u v → ¬ IsTwoConnected (H.deleteEdges {s(u, v)}) :=
  exists_minimal_twoConnected_aux (Finset.univ : Finset (Fin n × Fin n)).card
    Finset.univ G h2c (fun _ _ _ => Finset.mem_univ _) le_rfl

private lemma exists_mem_support_dist_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (u : Fin n) {a b : Fin n} (q : G.Walk a b) (i : ℕ)
    (ha : G.dist u a ≤ i) (hb : i ≤ G.dist u b) :
    ∃ y ∈ q.support, G.dist u y = i := by
  induction q with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, by omega⟩
  | @cons x y z hxy _ ih =>
    by_cases hxi : G.dist u x = i
    · exact ⟨x, SimpleGraph.Walk.start_mem_support _, hxi⟩
    · have hstep : G.dist u y ≤ G.dist u x + 1 := by
        obtain ⟨px, hpx⟩ := (hconn u x).exists_walk_length_eq_dist
        have h := SimpleGraph.dist_le
          (px.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil))
        simpa [SimpleGraph.Walk.length_append, hpx] using h
      obtain ⟨w, hw, hwd⟩ := ih (by omega) hb
      exact ⟨w, List.mem_cons_of_mem x hw, hwd⟩

private lemma exists_walk_avoiding {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}
    {a b : {w : Fin n // w ≠ x}} (q : (G.induce {w : Fin n | w ≠ x}).Walk a b) :
    ∃ p : G.Walk a.val b.val, ∀ w ∈ p.support, w ≠ x := by
  induction q with
  | @nil u =>
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ u.property
  | @cons y z t hyz _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨SimpleGraph.Walk.cons hyz p, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact y.property
    · exact hp w hw

private lemma two_mul_dist_le_of_twoConnected {n : ℕ} {G : SimpleGraph (Fin n)}
    (h2c : IsTwoConnected G) (u v : Fin n) :
    2 * G.dist u v ≤ n := by
  classical
  have hn3 : 3 ≤ n := h2c.1
  have hconn : G.Connected := h2c.2.1
  set d := G.dist u v with hd_def
  by_cases hd2 : d < 2
  · omega
  push Not at hd2
  let L : ℕ → Finset (Fin n) := fun i => Finset.univ.filter (fun w : Fin n => G.dist u w = i)
  have hL0 : 1 ≤ (L 0).card :=
    Finset.card_pos.mpr ⟨u, by simp [L]⟩
  have hLd : 1 ≤ (L d).card :=
    Finset.card_pos.mpr ⟨v, by simp [L, hd_def]⟩
  have hLmid : ∀ i ∈ Finset.Ico 1 d, 2 ≤ (L i).card := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    obtain ⟨x, _, hxd⟩ := exists_mem_support_dist_eq hconn u p i
      (by simp) (by rw [← hd_def]; omega)
    have hux : u ≠ x := by
      intro h; subst h; simp at hxd; omega
    have hvx : v ≠ x := by
      intro h; subst h; omega
    have hconn_x : (G.induce {w : Fin n | w ≠ x}).Connected := h2c.2.2 x
    obtain ⟨q_ind⟩ := hconn_x ⟨u, hux⟩ ⟨v, hvx⟩
    obtain ⟨q, hq_avoid⟩ := exists_walk_avoiding q_ind
    obtain ⟨y, hy_supp, hyd⟩ := exists_mem_support_dist_eq hconn u q i
      (by simp) (by rw [← hd_def]; omega)
    have hyx : y ≠ x := hq_avoid y hy_supp
    have hsub : ({x, y} : Finset (Fin n)) ⊆ L i := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp [L, hxd]
      · simp [L, hyd]
    have hcard_pair : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hyx.symm
    have hle := Finset.card_le_card hsub
    omega
  have hdisj : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ hij
    change Disjoint (L i) (L j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (hwi.symm.trans hwj)
  have hsum_le : ∑ i ∈ Finset.range (d + 1), (L i).card ≤ n := by
    have h1 : ((Finset.range (d + 1)).biUnion L).card =
        ∑ i ∈ Finset.range (d + 1), (L i).card :=
      Finset.card_biUnion hdisj
    have h2 : ((Finset.range (d + 1)).biUnion L).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hsplit1 : ∑ i ∈ Finset.range (d + 1), (L i).card =
      (∑ i ∈ Finset.range d, (L i).card) + (L d).card :=
    Finset.sum_range_succ _ d
  have hsplit2 : ∑ i ∈ Finset.range d, (L i).card =
      (L 0).card + ∑ i ∈ Finset.Ico 1 d, (L i).card := by
    have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
  have hmid_lb : 2 * (d - 1) ≤ ∑ i ∈ Finset.Ico 1 d, (L i).card := by
    have h := Finset.sum_le_sum hLmid
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h
    omega
  omega

private lemma hasCliqueFactor_of_diam_le {n r : ℕ} (G : SimpleGraph (Fin n))
    (hr : 0 < r) (hrn : r ∣ n)
    (hdiam : ∀ u v : Fin n, ∃ p : G.Walk u v, p.length ≤ r) :
    HasCliqueFactor (graphPower G r) r := by
  classical
  obtain ⟨q, hnq⟩ := hrn
  let block : Fin q → Finset (Fin n) := fun j =>
    Finset.univ.image fun t : Fin r =>
      ⟨j.val * r + t.val, by
        have hj : j.val + 1 ≤ q := j.isLt
        have ht : t.val < r := t.isLt
        nlinarith⟩
  have hblock_card : ∀ j : Fin q, (block j).card = r := by
    intro j
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 h
      have hval : j.val * r + t1.val = j.val * r + t2.val := congrArg Fin.val h
      exact Fin.ext (by omega)
  have hblock_div : ∀ (j : Fin q) (x : Fin n), x ∈ block j → x.val / r = j.val := by
    intro j x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    have ht : t.val < r := t.isLt
    dsimp only
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt ht, add_zero]
  have hblock_inj : Function.Injective block := by
    intro j1 j2 h
    let x : Fin n := ⟨j1.val * r + 0, by
      have hj : j1.val + 1 ≤ q := j1.isLt
      nlinarith⟩
    have hx1 : x ∈ block j1 := Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩
    have hx2 : x ∈ block j2 := h ▸ hx1
    have h1 := hblock_div j1 x hx1
    have h2 := hblock_div j2 x hx2
    exact Fin.ext (h1.symm.trans h2)
  refine ⟨⟨Finset.univ.image block, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp ht
    have hj : j1 ≠ j2 := fun h => hst (congrArg block h)
    change Disjoint (block j1) (block j2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hblock_div j1 x hx1
    have h2 := hblock_div j2 x hx2
    exact hj (Fin.ext (h1.symm.trans h2))
  · ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    have hdiv_lt : x.val / r < q := by
      have hx : x.val < r * q := hnq ▸ x.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)
    refine ⟨block ⟨x.val / r, hdiv_lt⟩, ⟨⟨x.val / r, hdiv_lt⟩, rfl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨⟨x.val % r, Nat.mod_lt x.val hr⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    have hmod := Nat.div_add_mod x.val r
    linarith
  · intro hbot
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbot
    have hc := hblock_card j
    rw [hj] at hc
    simp at hc
    omega
  · intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨hblock_card j, ?_⟩
    intro u _ v _ huv
    exact ⟨huv, Or.inl (hdiam u v)⟩

/-- First open case r = 5: minimally 2-connected graphs of order n >= 15 (5 | n) and diameter > 5. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsTwoConnected G →
    (∀ u v : Fin n, G.Adj u v → ¬ IsTwoConnected (G.deleteEdges {s(u, v)})) →
    15 ≤ n → 5 ∣ n →
    (∃ u v : Fin n, ∀ p : G.Walk u v, 5 < p.length) →
    HasCliqueFactor (graphPower G 5) 5

/-- General open case r >= 6: minimally 2-connected graphs of order n >= 3r (r | n) and diameter > r. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
    IsTwoConnected G →
    (∀ u v : Fin n, G.Adj u v → ¬ IsTwoConnected (G.deleteEdges {s(u, v)})) →
    6 ≤ r → 3 * r ≤ n → r ∣ n →
    (∃ u v : Fin n, ∀ p : G.Walk u v, r < p.length) →
    HasCliqueFactor (graphPower G r) r

theorem main : H1 → H2 → OMA.R_arxiv_2210_17489_R1.H2 := by
  intro h1 h2 n r G h2c hr5 hrn_lt hrn_dvd
  obtain ⟨H, hHG, h2cH, hminH⟩ := exists_minimal_twoConnected G h2c
  apply hasCliqueFactor_mono hHG
  by_cases hdiam : ∀ u v : Fin n, ∃ p : H.Walk u v, p.length ≤ r
  · exact hasCliqueFactor_of_diam_le H (by omega) hrn_dvd hdiam
  · push Not at hdiam
    obtain ⟨u, v, huv⟩ := hdiam
    obtain ⟨p, hp⟩ := (h2cH.2.1 u v).exists_walk_length_eq_dist
    have hgt : r < H.dist u v := hp ▸ huv p
    have h2d : 2 * H.dist u v ≤ n := two_mul_dist_le_of_twoConnected h2cH u v
    obtain ⟨q, hnq⟩ := hrn_dvd
    have hq3 : 3 ≤ q := by nlinarith
    have hn3r : 3 * r ≤ n := by nlinarith
    by_cases hr_eq : r = 5
    · subst hr_eq
      exact h1 n H h2cH hminH (by omega) ⟨q, hnq⟩ ⟨u, v, huv⟩
    · exact h2 n r H h2cH hminH (by omega) hn3r ⟨q, hnq⟩ ⟨u, v, huv⟩

end OMA.R_arxiv_2210_17489_R1_H2_R1
