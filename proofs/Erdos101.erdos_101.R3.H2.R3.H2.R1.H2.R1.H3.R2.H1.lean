import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
# Anchor-Pencil Bound for Anchor-Disjoint Four-Point Triangles
(`Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R2.H1`)

Double-counts incidences between `T \ B` and anchor-spanned lines (`2 * (T \ B).card ≤ B.card ^ 2`),
bounds `B`-avoiding four-point lines `G` via point-line degree `≤ (T.card - 1) / 3`
(`24 * G.card ≤ B.card ^ 2 * T.card`), and injects vertex-pointed triangles `(s, z)` into
`Pairs_G ×ˢ T` (`3 * Δ.card ≤ 6 * G.card * T.card`) to conclude `12 * Δ.card ≤ B.card ^ 2 * T.card ^ 2`.
-/

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  classical
  rw [filter_card_eq_ncard]
  exact hL.2

private lemma line_through_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_cap_four {T : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  classical
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply hnc (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

private lemma three_line_deg_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hpS : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  classical
  let Ap := A.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hfib_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ap) : (fib L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hp_in, four_points_card (hA L hLA)]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hLA₁, hpL₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hLA₂, hpL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    apply Finset.disjoint_left.mpr
    intro q hq₁ hq₂
    obtain ⟨hqp, hqS₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hqS₂⟩ := Finset.mem_erase.mp hq₂
    have e1 := line_through_four (hA L₁ hLA₁) hpL₁ (Finset.mem_filter.mp hqS₁).2 hqp.symm
    have e2 := line_through_four (hA L₂ hLA₂) hpL₂ (Finset.mem_filter.mp hqS₂).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : Ap.biUnion fib ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
  calc
    3 * Ap.card = ∑ L ∈ Ap, (fib L).card := by
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ap.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hpS

private lemma bipartite_inc_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (R : α → β → Prop) [DecidableRel R] :
    ∑ u ∈ U, (V.filter (fun v => R u v)).card = ∑ v ∈ V, (U.filter (fun u => R u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    have hdiv : 2 * ((m + 1) * m / 2) ≤ (m + 1) * m := Nat.mul_div_le ((m + 1) * m) 2
    nlinarith

private lemma anchor_nonanchor_bound {T B : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hW : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) :
    2 * (T \ B).card ≤ B.card ^ 2 := by
  let M_B : Finset (AffineSubspace ℝ ℝ²) :=
    (B.powersetCard 2).image (fun e : Finset ℝ² => affineSpan ℝ (e : Set ℝ²))
  have hMB_card : M_B.card ≤ B.card.choose 2 :=
    (Finset.card_image_le).trans (by simp)
  have hpair_mem {u v : ℝ²} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
      line[ℝ, u, v] ∈ M_B := by
    refine Finset.mem_image.mpr ⟨{u, v}, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · exact hxu ▸ hu
      · exact (Finset.mem_singleton.mp hxv) ▸ hv
    · simp
  have hp_deg : ∀ p ∈ T \ B, 2 ≤ (M_B.filter (fun L => p ∈ L)).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, c₁, hc, d, hd, _, hab, hcd, hLne, hp1, hp2⟩ := hW p hp
    have h1 : line[ℝ, a, b] ∈ M_B.filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hpair_mem ha hb hab, hp1⟩
    have h2 : line[ℝ, c₁, d] ∈ M_B.filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hpair_mem hc hd hcd, hp2⟩
    have hsub : ({line[ℝ, a, b], line[ℝ, c₁, d]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
        M_B.filter (fun L => p ∈ L) := by
      intro L hL
      rcases Finset.mem_insert.mp hL with hLa | hLc
      · exact hLa ▸ h1
      · exact (Finset.mem_singleton.mp hLc) ▸ h2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hLne] at hle
    exact hle
  have hL_cap : ∀ L ∈ M_B, ((T \ B).filter (fun p => p ∈ L)).card ≤ 2 := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨heB, he2⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hspan_eq : affineSpan ℝ (({u, v} : Finset ℝ²) : Set ℝ²) = line[ℝ, u, v] := by simp
    rw [hspan_eq]
    have huB : u ∈ B := heB (Finset.mem_insert_self u {v})
    have hvB : v ∈ B := heB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    let F1 := (T \ B).filter (fun p => p ∈ line[ℝ, u, v])
    have hdisj : Disjoint F1 ({u, v} : Finset ℝ²) := by
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      have hpnotB : p ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2
      rcases Finset.mem_insert.mp hp2 with hpu | hpv
      · exact hpnotB (hpu ▸ huB)
      · exact hpnotB ((Finset.mem_singleton.mp hpv) ▸ hvB)
    have hunion_sub : F1 ∪ ({u, v} : Finset ℝ²) ⊆ T.filter (fun p => p ∈ line[ℝ, u, v]) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨hpTB, hpL⟩ := Finset.mem_filter.mp hp1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpTB).1, hpL⟩
      · rcases Finset.mem_insert.mp hp2 with hpu | hpv
        · rw [hpu]
          exact Finset.mem_filter.mpr ⟨hBT huB, left_mem_affineSpan_pair ℝ u v⟩
        · rw [Finset.mem_singleton.mp hpv]
          exact Finset.mem_filter.mpr ⟨hBT hvB, right_mem_affineSpan_pair ℝ u v⟩
    have hcard_le := (Finset.card_le_card hunion_sub).trans (line_cap_four hnc u v)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv] at hcard_le
    change F1.card ≤ 2
    omega
  have hsum : 2 * (T \ B).card ≤ 2 * M_B.card := by
    calc
      2 * (T \ B).card = ∑ _p ∈ T \ B, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ T \ B, (M_B.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hp_deg
      _ = ∑ L ∈ M_B, ((T \ B).filter (fun p => p ∈ L)).card :=
          bipartite_inc_eq (T \ B) M_B (fun p L => p ∈ L)
      _ ≤ ∑ _L ∈ M_B, 2 := Finset.sum_le_sum hL_cap
      _ = 2 * M_B.card := by simp [mul_comm]
  exact hsum.trans ((Nat.mul_le_mul_left 2 hMB_card).trans (two_mul_choose_two_le_sq B.card))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  classical
  intro T B W hnc hBT hW
  have h2TB : 2 * (T \ B).card ≤ B.card ^ 2 := anchor_nonanchor_bound hnc hBT hW
  let G : Finset (AffineSubspace ℝ ℝ²) :=
    (T.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ a ∈ B, a ∉ L)
  have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun _ hL => (Finset.mem_filter.mp hL).2.1
  have hG_pts : ∀ L ∈ G, ((T \ B).filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨_, hL4, hnoB⟩ := Finset.mem_filter.mp hL
    have heq : (T \ B).filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hpT, _⟩, hpL⟩ => ⟨hpT, hpL⟩,
        fun ⟨hpT, hpL⟩ => ⟨⟨hpT, fun hpB => hnoB p hpB hpL⟩, hpL⟩⟩
    rw [heq]
    exact four_points_card hL4
  have h4G : 4 * G.card = ∑ p ∈ T \ B, (G.filter (fun L => p ∈ L)).card := by
    calc
      4 * G.card = ∑ L ∈ G, ((T \ B).filter (fun p => p ∈ L)).card := by
        rw [Finset.sum_congr rfl hG_pts, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ T \ B, (G.filter (fun L => p ∈ L)).card :=
          (bipartite_inc_eq (T \ B) G (fun p L => p ∈ L)).symm
  have h12G : 12 * G.card ≤ (T \ B).card * T.card := by
    calc
      12 * G.card = 3 * (4 * G.card) := by ring
      _ = ∑ p ∈ T \ B, 3 * (G.filter (fun L => p ∈ L)).card := by
          rw [h4G, Finset.mul_sum]
      _ ≤ ∑ _p ∈ T \ B, T.card := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpT : p ∈ T := (Finset.mem_sdiff.mp hp).1
          exact (three_line_deg_bound hG4 hpT).trans (Nat.sub_le T.card 1)
      _ = (T \ B).card * T.card := by simp
  have h24G : 24 * G.card ≤ B.card ^ 2 * T.card := by
    calc
      24 * G.card = 2 * (12 * G.card) := by ring
      _ ≤ 2 * ((T \ B).card * T.card) := Nat.mul_le_mul_left 2 h12G
      _ = (2 * (T \ B).card) * T.card := by ring
      _ ≤ B.card ^ 2 * T.card := Nat.mul_le_mul_right T.card h2TB
  let Δ := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let I_Δ := (Δ ×ˢ T).filter (fun sz => sz.2 ∈ sz.1)
  have hI_card : I_Δ.card = 3 * Δ.card := by
    have hsum_eq : I_Δ.card = ∑ s ∈ Δ, (T.filter (fun z => z ∈ s)).card := by
      dsimp only [I_Δ]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    rw [hsum_eq]
    have h3 : ∀ s ∈ Δ, (T.filter (fun z => z ∈ s)).card = 3 := by
      intro s hs
      obtain ⟨hsT, hs3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
      have hfs : T.filter (fun z => z ∈ s) = s := by
        ext z
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hz => ⟨hsT hz, hz⟩⟩
      rw [hfs, hs3]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  let Pairs_G := G.biUnion (fun L => (T.filter (fun p => p ∈ L)).powersetCard 2)
  have hPairs_card : Pairs_G.card ≤ 6 * G.card := by
    calc
      Pairs_G.card ≤ ∑ L ∈ G, ((T.filter (fun p => p ∈ L)).powersetCard 2).card :=
        Finset.card_biUnion_le
      _ = ∑ _L ∈ G, 6 := by
        refine Finset.sum_congr rfl (fun L hL => ?_)
        rw [Finset.card_powersetCard, four_points_card (hG4 L hL)]
        decide
      _ = 6 * G.card := by simp [mul_comm]
  let φ : Finset ℝ² × ℝ² → Finset ℝ² × ℝ² := fun sz => (sz.1.erase sz.2, sz.2)
  have hmaps : Set.MapsTo φ (I_Δ : Set (Finset ℝ² × ℝ²))
      ((Pairs_G ×ˢ T : Finset (Finset ℝ² × ℝ²)) : Set (Finset ℝ² × ℝ²)) := by
    intro ⟨s, z⟩ hsz
    obtain ⟨hsz_prod, hzs⟩ := Finset.mem_filter.mp hsz
    obtain ⟨hsΔ, hzT⟩ := Finset.mem_product.mp hsz_prod
    obtain ⟨hs3_mem, _, _, hs_sides⟩ := Finset.mem_filter.mp hsΔ
    obtain ⟨hsT, hs3⟩ := Finset.mem_powersetCard.mp hs3_mem
    have her2 : (s.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem hzs, hs3]
    obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp her2
    have hx_er : x ∈ s.erase z := hxy_eq ▸ Finset.mem_insert_self x {y}
    have hy_er : y ∈ s.erase z := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxs : x ∈ s := Finset.mem_of_mem_erase hx_er
    have hys : y ∈ s := Finset.mem_of_mem_erase hy_er
    have hxT : x ∈ T := hsT hxs
    have hyT : y ∈ T := hsT hys
    obtain ⟨hL4, hLnoB, _⟩ := hs_sides x hxs y hys hxy
    have hLG : line[ℝ, x, y] ∈ G := by
      refine Finset.mem_filter.mpr ⟨?_, hL4, hLnoB⟩
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hxT, hyT, hxy⟩, rfl⟩
    have her_mem : s.erase z ∈ Pairs_G := by
      refine Finset.mem_biUnion.mpr ⟨line[ℝ, x, y], hLG, ?_⟩
      rw [hxy_eq]
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with hux | huy
      · rw [hux]; exact Finset.mem_filter.mpr ⟨hxT, left_mem_affineSpan_pair ℝ x y⟩
      · rw [Finset.mem_singleton.mp huy]
        exact Finset.mem_filter.mpr ⟨hyT, right_mem_affineSpan_pair ℝ x y⟩
    exact Finset.mem_product.mpr ⟨her_mem, hzT⟩
  have hinj : Set.InjOn φ (I_Δ : Set (Finset ℝ² × ℝ²)) := by
    intro ⟨s₁, z₁⟩ h1 ⟨s₂, z₂⟩ h2 heq
    have hz1 : z₁ ∈ s₁ := (Finset.mem_filter.mp h1).2
    have hz2 : z₂ ∈ s₂ := (Finset.mem_filter.mp h2).2
    have hzeq : z₁ = z₂ := congrArg Prod.snd heq
    have hereq : s₁.erase z₁ = s₂.erase z₂ := congrArg Prod.fst heq
    subst hzeq
    have hs_eq : s₁ = s₂ := by
      rw [← Finset.insert_erase hz1, ← Finset.insert_erase hz2, hereq]
    exact Prod.ext hs_eq rfl
  have h3Δ : 3 * Δ.card ≤ 6 * G.card * T.card := by
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    rw [hI_card, Finset.card_product] at hle
    exact hle.trans (Nat.mul_le_mul_right T.card hPairs_card)
  change 12 * Δ.card ≤ B.card ^ 2 * T.card ^ 2
  have h12Δ : 12 * Δ.card ≤ (24 * G.card) * T.card := by nlinarith
  have hbound : (24 * G.card) * T.card ≤ (B.card ^ 2 * T.card) * T.card :=
    Nat.mul_le_mul_right T.card h24G
  nlinarith
