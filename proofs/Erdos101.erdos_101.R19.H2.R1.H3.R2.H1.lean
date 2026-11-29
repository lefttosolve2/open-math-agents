import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Triangle removal for the shadow graph of a linear family of four-point blocks. -/

open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2.H1 := by
  classical
  intro ε he
  let d := triangleRemovalBound ε
  have hd : 0 < d := triangleRemovalBound_pos he
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / d)
  refine ⟨d / 2, half_pos hd, N, ?_⟩
  intro P L B hn dense blocks linear
  let S (f : ℝ × ℝ) := univ.filter fun x : ↥P => x.val ∈ B f
  have four (f) (hf : f ∈ L) : (S f).card = 4 := by
    have h : (S f).image Subtype.val = B f := by
      ext x
      simp [S]
      exact fun hx => (blocks f hf).1 hx
    rw [← card_image_of_injective _ Subtype.val_injective, h, (blocks f hf).2]
  have common {f g} (hf : f ∈ L) (hg : g ∈ L) (ne : f ≠ g)
      {x y : ↥P} (xf : x ∈ S f) (xg : x ∈ S g) (yf : y ∈ S f) (yg : y ∈ S g) : x = y :=
    Subtype.ext (card_le_one.mp (linear f hf g hg ne) _ (mem_inter.mpr
      ⟨(mem_filter.mp xf).2, (mem_filter.mp xg).2⟩) _ (mem_inter.mpr
      ⟨(mem_filter.mp yf).2, (mem_filter.mp yg).2⟩))
  have pick (k : ℕ) (hk : k ≤ 4) :
      ∃ t : (ℝ × ℝ) → Finset ↥P, ∀ f ∈ L, t f ⊆ S f ∧ (t f).card = k := by
    refine ⟨fun f => if h : f ∈ L then (exists_subset_card_eq
      (show k ≤ (S f).card by rwa [four f h])).choose else ∅, ?_⟩
    intro f hf
    simp only [dif_pos hf]
    exact (exists_subset_card_eq (show k ≤ (S f).card by rwa [four f hf])).choose_spec
  have inj {t : (ℝ × ℝ) → Finset ↥P} {k : ℕ} (hk : 1 < k)
      (ht : ∀ f ∈ L, t f ⊆ S f ∧ (t f).card = k) : Set.InjOn t L := by
    intro f hf g hg eq
    by_contra ne
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ((ht f hf).2 ▸ hk : 1 < (t f).card)
    exact hxy (common hf hg ne ((ht f hf).1 hx) ((ht g hg).1 (eq ▸ hx))
      ((ht f hf).1 hy) ((ht g hg).1 (eq ▸ hy)))
  obtain ⟨p,hp⟩ := pick 2 (by decide)
  have pairs : L.card ≤ P.card ^ 2 := by
    have sub : L.image p ⊆ univ.powersetCard 2 := by
      intro t ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _, (hp f hf).2⟩
    have h := card_le_card sub
    rw [card_image_of_injOn (inj (by decide : 1 < 2) hp), card_powersetCard,
      card_univ, Fintype.card_coe] at h
    exact h.trans (Nat.choose_le_pow ..)
  let edge (x y : ℝ × ℝ) := ∃ f ∈ L, x ∈ B f ∧ y ∈ B f
  let G : SimpleGraph ↥P :=
    { Adj := fun x y => x ≠ y ∧ edge x.val y.val
      symm := ⟨fun _ _ ⟨ne,f,hf,hx,hy⟩ => ⟨ne.symm,f,hf,hy,hx⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨t,ht⟩ := pick 3 (by decide)
  have far : G.FarFromTriangleFree ε := by
    apply farFromTriangleFree_of_disjoint_triangles (L.image t)
    · intro s hs
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
      apply mem_cliqueFinset_iff.mpr
      refine ⟨?_, (ht f hf).2⟩
      intro x hx y hy ne
      exact ⟨ne,f,hf,(mem_filter.mp ((ht f hf).1 hx)).2,(mem_filter.mp ((ht f hf).1 hy)).2⟩
    · intro a ha b hb ne
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
      intro x hx y hy
      exact common hf hg (fun e => ne (congrArg t e)) ((ht f hf).1 hx.1)
        ((ht g hg).1 hx.2) ((ht f hf).1 hy.1) ((ht g hg).1 hy.2)
    · simpa [card_image_of_injOn (inj (by decide : 1 < 3) ht)] using dense
  let bad := L.biUnion fun f => (S f).powersetCard 3
  have badSize : bad.card ≤ 4 * L.card := calc
    _ ≤ ∑ f ∈ L, ((S f).powersetCard 3).card := card_biUnion_le
    _ = ∑ _ ∈ L, 4 := sum_congr rfl fun f hf => by rw [card_powersetCard, four f hf]; decide
    _ = _ := by simp [mul_comm]
  let out := (P ×ˢ (P ×ˢ P)).filter fun v =>
    edge v.1 v.2.1 ∧ edge v.2.1 v.2.2 ∧ edge v.2.2 v.1 ∧
    ¬ ∃ f ∈ L, v.1 ∈ B f ∧ v.2.1 ∈ B f ∧ v.2.2 ∈ B f
  let verts (v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Finset ↥P :=
    univ.filter fun x => x.val ∈ ({v.1,v.2.1,v.2.2} : Finset _)
  have cover : G.cliqueFinset 3 ⊆ bad ∪ out.image verts := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    by_cases inside : ∃ f ∈ L, x.val ∈ B f ∧ y.val ∈ B f ∧ z.val ∈ B f
    · obtain ⟨f,hf,hx,hy,hz⟩ := inside
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨f,hf,mem_powersetCard.mpr ⟨?_, (mem_cliqueFinset_iff.mp hs).2⟩⟩
      intro w hw
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    · apply mem_union_right
      refine mem_image.mpr ⟨(x.val,y.val,z.val), mem_filter.mpr ⟨?_,xy.2,yz.2,(G.adj_symm xz).2,inside⟩, ?_⟩
      · exact mem_product.mpr ⟨x.property,mem_product.mpr ⟨y.property,z.property⟩⟩
      · ext w
        simp only [verts, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.val_inj]
  have cnt := (card_le_card cover).trans (card_union_le ..)
  have bound : (G.cliqueFinset 3).card ≤ 4 * P.card ^ 2 + out.card := by
    have hi : (out.image verts).card ≤ out.card := card_image_le
    omega
  have all : d * (P.card : ℝ)^3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    simpa [d] using far.le_card_cliqueFinset
  have err : 8 ≤ d * P.card := by
    have h := hN.trans (show (N : ℝ) ≤ P.card by exact_mod_cast hn)
    simpa [mul_comm] using (div_le_iff₀ hd).mp h
  have realBound : ((G.cliqueFinset 3).card : ℝ) ≤ 4 * (P.card : ℝ)^2 + out.card := by
    exact_mod_cast bound
  change d / 2 * (P.card : ℝ)^3 ≤ out.card
  nlinarith [mul_le_mul_of_nonneg_right err (sq_nonneg (P.card : ℝ))]
