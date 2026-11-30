import OMAStatements.S_mo_248192
import Mathlib

open OMA.S_mo_248192

private theorem upper (c : ℕ) (G : SimpleGraph (Node c)) (hG : Rainbow G) :
    (G.edgeSet.ncard : ℝ) ≤ 1 * (c : ℝ) ^ 3 := by
  classical
  have hdeg : ∀ v, 2 * G.degree v ≤ c := by
    intro v
    have hd : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y → Disjoint x.1 y.1 := by
      intro x hx y hy hxy
      rw [SimpleGraph.mem_neighborFinset] at hx hy
      exact hG v x y hx hy hxy
    have h1 := Finset.card_biUnion (s := G.neighborFinset v) (t := fun x => x.1) hd
    have h2 : ((G.neighborFinset v).biUnion fun x => x.1).card ≤ c := by
      simpa using Finset.card_le_univ ((G.neighborFinset v).biUnion fun x => x.1)
    have h3 : ∑ u ∈ G.neighborFinset v, (u.1).card = 2 * G.degree v := by
      rw [Finset.sum_congr rfl (fun u _ => u.2)]
      simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hV : Fintype.card (Node c) = c.choose 2 := by
    simp [Node, Fintype.card_finset_len]
  have hle : 2 * ∑ v, G.degree v ≤ Fintype.card (Node c) * c := by
    rw [Finset.mul_sum]
    calc ∑ v, 2 * G.degree v ≤ ∑ _v : Node c, c := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
  have hch : c.choose 2 ≤ c ^ 2 := by
    rw [Nat.choose_two_right]
    calc c * (c - 1) / 2 ≤ c * (c - 1) := Nat.div_le_self _ _
      _ ≤ c * c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = c ^ 2 := (sq c).symm
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have key : 4 * G.edgeSet.ncard ≤ c ^ 3 := by
    rw [hE]
    have := Nat.mul_le_mul_right c hch
    rw [hV] at hle
    nlinarith
  have : (4:ℝ) * G.edgeSet.ncard ≤ (c:ℝ) ^ 3 := by exact_mod_cast key
  have h0 : (0:ℝ) ≤ G.edgeSet.ncard := by positivity
  nlinarith


private def nd (c M : ℕ) (hM : 0 < M) (hc : 2 * M ≤ c) (a b : ℕ) : Node c :=
  ⟨{⟨a % M, by have := Nat.mod_lt a hM; omega⟩, ⟨M + b % M, by have := Nat.mod_lt b hM; omega⟩}, by
    rw [Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp only at this
    have := Nat.mod_lt a hM
    omega⟩

private theorem nd_inj {c M : ℕ} {hM : 0 < M} {hc : 2 * M ≤ c} {a b a' b' : ℕ}
    (ha : a < M) (hb : b < M) (ha' : a' < M) (hb' : b' < M)
    (h : nd c M hM hc a b = nd c M hM hc a' b') : a = a' ∧ b = b' := by
  have h1 := congrArg Subtype.val h
  simp only [nd] at h1
  have m1 : (⟨a % M, by have := Nat.mod_lt a hM; omega⟩ : Fin c) ∈
      ({⟨a' % M, by have := Nat.mod_lt a' hM; omega⟩, ⟨M + b' % M, by have := Nat.mod_lt b' hM; omega⟩} : Finset (Fin c)) := by
    rw [← h1]; simp
  have m2 : (⟨M + b % M, by have := Nat.mod_lt b hM; omega⟩ : Fin c) ∈
      ({⟨a' % M, by have := Nat.mod_lt a' hM; omega⟩, ⟨M + b' % M, by have := Nat.mod_lt b' hM; omega⟩} : Finset (Fin c)) := by
    rw [← h1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at m1 m2
  omega

private def GG (c M : ℕ) (hM : 0 < M) (hc : 2 * M ≤ c) : SimpleGraph (Node c) where
  Adj x y := x ≠ y ∧ ∃ a b a' b' : ℕ, a < M ∧ b < M ∧ a' < M ∧ b' < M ∧ a + b = a' + b' ∧
    x = nd c M hM hc a b ∧ y = nd c M hM hc a' b'
  symm := ⟨fun x y h => by
    obtain ⟨hne, a, b, a', b', h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨hne.symm, a', b', a, b, h3, h4, h1, h2, h5.symm, h7, h6⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private theorem GG_rainbow (c M : ℕ) (hM : 0 < M) (hc : 2 * M ≤ c) : Rainbow (GG c M hM hc) := by
  rintro v x y ⟨_, a1, b1, a2, b2, h1, h2, h3, h4, h5, rfl, rfl⟩ ⟨_, a3, b3, a4, b4, k1, k2, k3, k4, k5, hv, rfl⟩ hxy
  obtain ⟨rfl, rfl⟩ := nd_inj h1 h2 k1 k2 hv
  have hne : a2 ≠ a4 := by
    rintro rfl
    exact hxy (by rw [show b2 = b4 by omega])
  have hne' : b2 ≠ b4 := by omega
  simp only [nd, Finset.disjoint_insert_right, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt k3, Nat.mod_eq_of_lt k4]
  omega

private theorem GG_edges (c q : ℕ) (hq : 0 < q) (hc : 8 * q ≤ c) :
    q ^ 3 ≤ (GG c (4 * q) (by omega) (by omega)).edgeSet.ncard := by
  classical
  set M := 4 * q
  let T : Finset (ℕ × ℕ × ℕ) := Finset.Ico q (2 * q) ×ˢ Finset.range q ×ˢ Finset.range q
  let f : ℕ × ℕ × ℕ → Sym2 (Node c) := fun t =>
    s(nd c M (by omega) (by omega) t.1 t.2.2, nd c M (by omega) (by omega) t.2.1 (t.1 + t.2.2 - t.2.1))
  have hT : T.card = q ^ 3 := by simp [T, Finset.card_product, show 2 * q - q = q by omega]; ring
  have hinj : Set.InjOn f T := by
    rintro ⟨a, a', b⟩ ht ⟨e, e', g⟩ hs heq
    simp only [T, Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_range, Set.mem_Ico,
      Set.mem_Iio] at ht hs
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := nd_inj (by omega) (by omega) (by omega) (by omega) h1
      obtain ⟨rfl, -⟩ := nd_inj (by omega) (by omega) (by omega) (by omega) h2
      rfl
    · obtain ⟨h, -⟩ := nd_inj (by omega) (by omega) (by omega) (by omega) h1
      omega
  have hsub : (↑(T.image f) : Set (Sym2 (Node c))) ⊆ (GG c M (by omega) (by omega)).edgeSet := by
    intro e he
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at he
    obtain ⟨⟨a, a', b⟩, ht, rfl⟩ := he
    simp only [T, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at ht
    simp only [f, SimpleGraph.mem_edgeSet]
    refine ⟨fun h => ?_, a, b, a', a + b - a', by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
    have := nd_inj (by omega) (by omega) (by omega) (by omega) h
    omega
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hT] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_248192.main := by
  refine ⟨1 / 4096, 1, by norm_num, by norm_num, 16, fun c hc => ⟨fun G hG => upper c G hG, ?_⟩⟩
  set q := c / 8 with hqdef
  have hq : 0 < q := by omega
  have hc8 : 8 * q ≤ c := by omega
  have h16 : c ≤ 16 * q := by omega
  refine ⟨GG c (4 * q) (by omega) (by omega), GG_rainbow _ _ _ _, ?_⟩
  have he := GG_edges c q hq hc8
  have h1 : (c : ℝ) ≤ 16 * q := by exact_mod_cast h16
  have h2 : (c : ℝ) ^ 3 ≤ (16 * q) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : ((q : ℝ)) ^ 3 ≤ (GG c (4 * q) (by omega) (by omega)).edgeSet.ncard := by exact_mod_cast he
  nlinarith

