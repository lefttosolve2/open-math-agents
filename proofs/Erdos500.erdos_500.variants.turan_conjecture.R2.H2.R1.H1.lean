import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1

/-!
Proof of `Erdos500.erdos_500.variants.turan_conjecture.R2.H2.R1.H1`.

We establish all three structural link-graph and codegree bounds for any `K_4^(3)`-free
`3`-uniform hypergraph `H` on `Fin n`:

1. **Link-edge bijection**: for each `v : Fin n`, `e ↦ insert v e` is a bijection from
   `linkEdges H v` to `H.filter (v ∈ ·)`, and double-counting incidences `v ∈ e` yields
   `3 * H.card = ∑ v, (linkEdges H v).card`.
2. **Tetrahedron-free link-triangle exclusion**: any `t ∈ linkTri H v` and `t ∈ H.filter (v ∉ ·)`
   would make `S = insert v t` a `4`-vertex clique (`S.powersetCard 3 ⊆ H`), impossible. Since
   both finsets lie inside `(univ.erase v).powersetCard 3` of cardinality `(n - 1).choose 3`,
   adding `H.filter (v ∈ ·)` gives `H.card + (linkTri H v).card ≤ (n - 1).choose 3 + (linkEdges H v).card`.
3. **Codegree-to-density ceiling**: double-counting pairs `p ⊆ e ∈ H` of size `2` gives
   `3 * H.card ≤ ∑ p ∈ univ.powersetCard 2, codeg(p)`, and multiplying by `3` yields
   `9 * H.card ≤ 2 * n * n.choose 2`.
-/

namespace OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1_H1

open Finset

private lemma card_linkEdges_eq_filter {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) (v : Fin n) :
    ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
      (fun e => v ∉ e ∧ insert v e ∈ H)).card =
      (H.filter (fun e => v ∈ e)).card := by
  refine Finset.card_bij (fun e _ => insert v e) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter] at he ⊢
    exact ⟨he.2.2, mem_insert_self v e⟩
  · intro e₁ he₁ e₂ he₂ hEq
    simp only [mem_filter] at he₁ he₂
    have := congrArg (fun s => s.erase v) hEq
    simpa [erase_insert he₁.2.1, erase_insert he₂.2.1] using this
  · intro s hs
    simp only [mem_filter] at hs
    refine ⟨s.erase v, ?_, insert_erase hs.2⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, notMem_erase v s, by rw [insert_erase hs.2]; exact hs.1⟩
    rw [card_erase_of_mem hs.2, hunif s hs.1]

private lemma link_edge_double_count {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) :
    3 * H.card =
      ∑ v : Fin n,
        ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
          (fun e => v ∉ e ∧ insert v e ∈ H)).card := by
  have h1 : ∀ v : Fin n,
      ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
        (fun e => v ∉ e ∧ insert v e ∈ H)).card =
      ∑ e ∈ H, if v ∈ e then 1 else 0 := by
    intro v
    rw [card_linkEdges_eq_filter H hunif v, card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ H, (∑ v : Fin n, if v ∈ e then 1 else 0) = 3 := by
    intro e he
    rw [← card_filter]
    have hfilt : (Finset.univ.filter (fun v : Fin n => v ∈ e)) = e := by
      ext v; simp
    rw [hfilt, hunif e he]
  rw [Finset.sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma link_triangle_exclusion {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3)
    (hfree : ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H)
    (v : Fin n) :
    H.card +
      ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter
        (fun t => v ∉ t ∧ ∀ e ∈ t.powersetCard 2, insert v e ∈ H)).card ≤
      (n - 1).choose 3 +
        ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
          (fun e => v ∉ e ∧ insert v e ∈ H)).card := by
  let H_in := H.filter (fun e => v ∈ e)
  let H_out := H.filter (fun e => v ∉ e)
  let T_v := (Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter
    (fun t => v ∉ t ∧ ∀ e ∈ t.powersetCard 2, insert v e ∈ H)
  have hpart : H.card = H_in.card + H_out.card := by
    have := Finset.card_filter_add_card_filter_not (s := H) (p := fun e => v ∈ e)
    dsimp only [H_in, H_out]
    omega
  have hdisj : Disjoint H_out T_v := by
    rw [Finset.disjoint_left]
    intro t ht_out ht_tri
    simp only [H_out, T_v, mem_filter, mem_powersetCard] at ht_out ht_tri
    apply hfree
    refine ⟨insert v t, ?_, ?_⟩
    · rw [card_insert_of_notMem ht_out.2, ht_tri.1.2]
    · intro f hf
      rw [mem_powersetCard] at hf
      by_cases hvf : v ∈ f
      · have hsub : f.erase v ⊆ t := by
          intro x hx
          have hxf := hf.1 (mem_of_mem_erase hx)
          rcases mem_insert.mp hxf with hxv | hxt
          · rw [hxv] at hx; exact absurd hx (notMem_erase v f)
          · exact hxt
        have hcard2 : (f.erase v).card = 2 := by
          rw [card_erase_of_mem hvf, hf.2]
        have hins := ht_tri.2.2 (f.erase v) ⟨hsub, hcard2⟩
        rwa [insert_erase hvf] at hins
      · have hsub : f ⊆ t := by
          intro x hx
          rcases mem_insert.mp (hf.1 hx) with rfl | hxt
          · exact absurd hx hvf
          · exact hxt
        have heq : f = t := Finset.eq_of_subset_of_card_le hsub (by rw [hf.2, ht_tri.1.2])
        rw [heq]
        exact ht_out.1
  have hunion_sub : H_out ∪ T_v ⊆ (Finset.univ.erase v).powersetCard 3 := by
    intro t ht
    rw [mem_powersetCard]
    rcases mem_union.mp ht with ht | ht
    · simp only [H_out, mem_filter] at ht
      refine ⟨fun x hx => mem_erase.mpr ⟨fun h => ht.2 (h ▸ hx), mem_univ x⟩, hunif t ht.1⟩
    · simp only [T_v, mem_filter, mem_powersetCard] at ht
      refine ⟨fun x hx => mem_erase.mpr ⟨fun h => ht.2.1 (h ▸ hx), mem_univ x⟩, ht.1.2⟩
  have hbound : H_out.card + T_v.card ≤ (n - 1).choose 3 := by
    calc H_out.card + T_v.card
        = (H_out ∪ T_v).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ ((Finset.univ.erase v).powersetCard 3).card := Finset.card_le_card hunion_sub
      _ = (Finset.univ.erase v).card.choose 3 := Finset.card_powersetCard 3 _
      _ = (n - 1).choose 3 := by
          rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hin_eq : ((Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter
      (fun e => v ∉ e ∧ insert v e ∈ H)).card = H_in.card := card_linkEdges_eq_filter H hunif v
  change H.card + T_v.card ≤ (n - 1).choose 3 + _
  omega

private lemma codegree_density_bound {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3)
    (hcodeg : ∀ x y : Fin n, x ≠ y →
      3 * (Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)).card ≤ 2 * n) :
    9 * H.card ≤ 2 * n * n.choose 2 := by
  have hpair_count :
      3 * H.card =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (H.filter (fun e => p ⊆ e)).card := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ H,
        (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, if p ⊆ e then 1 else 0) = 3 := by
      intro e he
      rw [← card_filter]
      have hfilt :
          ((Finset.univ : Finset (Fin n)).powersetCard 2).filter (fun p => p ⊆ e) =
            e.powersetCard 2 := by
        ext p
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨subset_univ _, hc⟩, hsub⟩⟩
      rw [hfilt, Finset.card_powersetCard, hunif e he]
      decide
    rw [Finset.sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]
  have hpair_le : ∀ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      3 * (H.filter (fun e => p ⊆ e)).card ≤ 2 * n := by
    intro p hp
    rw [mem_powersetCard] at hp
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp.2
    have hinj : (H.filter (fun e => ({x, y} : Finset (Fin n)) ⊆ e)).card ≤
        (Finset.univ.filter (fun z : Fin n => ({x, y, z} : Finset (Fin n)) ∈ H)).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => if h : (e \ {x, y}).Nonempty then h.choose else x) ?_ ?_
      · intro e he
        simp only [mem_coe, mem_filter] at he ⊢
        have hdiff_card : (e \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset he.2, hunif e he.1, Finset.card_pair hxy]
        have hne : (e \ {x, y}).Nonempty := Finset.card_pos.mp (by omega)
        simp only [dif_pos hne, mem_univ, true_and]
        have hz_mem : hne.choose ∈ e \ {x, y} := hne.choose_spec
        have heq : ({x, y, hne.choose} : Finset (Fin n)) = e := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with hux | huy | huz
            · rw [hux]; exact he.2 (mem_insert_self x {y})
            · rw [huy]; exact he.2 (mem_insert_of_mem (mem_singleton_self y))
            · rw [huz]; exact (mem_sdiff.mp hz_mem).1
          · rw [hunif e he.1]
            have hzx : hne.choose ≠ x := fun h =>
              (mem_sdiff.mp hz_mem).2 (by rw [h]; exact mem_insert_self x {y})
            have hzy : hne.choose ≠ y := fun h =>
              (mem_sdiff.mp hz_mem).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self y))
            have h1 : x ∉ ({y, hne.choose} : Finset (Fin n)) := by
              simp [hxy, hzx.symm]
            have h2 : y ∉ ({hne.choose} : Finset (Fin n)) := by
              simp [hzy.symm]
            rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]
        rw [heq]
        exact he.1
      · intro e₁ he₁ e₂ he₂ hEq
        simp only [mem_coe, mem_filter] at he₁ he₂
        have hd1 : (e₁ \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset he₁.2, hunif e₁ he₁.1, Finset.card_pair hxy]
        have hd2 : (e₂ \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset he₂.2, hunif e₂ he₂.1, Finset.card_pair hxy]
        have hne1 : (e₁ \ {x, y}).Nonempty := Finset.card_pos.mp (by omega)
        have hne2 : (e₂ \ {x, y}).Nonempty := Finset.card_pos.mp (by omega)
        simp only [dif_pos hne1, dif_pos hne2] at hEq
        have he1_eq : e₁ = insert hne1.choose {x, y} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd1
          have hcz : hne1.choose = z := by simpa [hz] using hne1.choose_spec
          have hu := Finset.sdiff_union_of_subset he₁.2
          rw [hz, singleton_union, ← hcz] at hu
          exact hu.symm
        have he2_eq : e₂ = insert hne2.choose {x, y} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd2
          have hcz : hne2.choose = z := by simpa [hz] using hne2.choose_spec
          have hu := Finset.sdiff_union_of_subset he₂.2
          rw [hz, singleton_union, ← hcz] at hu
          exact hu.symm
        rw [he1_eq, he2_eq, hEq]
    calc 3 * (H.filter (fun e => ({x, y} : Finset (Fin n)) ⊆ e)).card
        ≤ 3 * (Finset.univ.filter (fun z : Fin n => ({x, y, z} : Finset (Fin n)) ∈ H)).card :=
          Nat.mul_le_mul_left 3 hinj
      _ ≤ 2 * n := hcodeg x y hxy
  calc 9 * H.card
      = 3 * (3 * H.card) := by ring
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          3 * (H.filter (fun e => p ⊆ e)).card := by
        rw [hpair_count, Finset.mul_sum]
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (2 * n) :=
        Finset.sum_le_sum hpair_le
    _ = ((Finset.univ : Finset (Fin n)).powersetCard 2).card * (2 * n) := by
        rw [sum_const, smul_eq_mul]
    _ = 2 * n * n.choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_comm]

end OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1.H1 := by
  intro n H hunif hfree
  exact ⟨
    OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1_H1.link_edge_double_count H hunif,
    OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1_H1.link_triangle_exclusion H hunif hfree,
    OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1_H1.codegree_density_bound H hunif
  ⟩
