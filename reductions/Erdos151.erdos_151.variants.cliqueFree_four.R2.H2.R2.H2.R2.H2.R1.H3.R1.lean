import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1.H3.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1.H3
-- Credit: @hkalodner

/-!
Structural reduction of the residual threshold-thirteen branch (`62 ≤ n ≤ 64`, `H(n) = 13`)
of Erdős Problem 151 (`K_4`-free).

Inside `main`, we unconditionally discharge:
1. All triangle-avoiding 2-edge-colorable graphs `G` (via `free_of_good_color` and
   `transversal_le_of_free`) and all graphs admitting a 13-vertex set free of big maximal cliques.
2. The universal 4-anchor star-budget weight inequality
   `J.card + (12 - G.degree b) + ∑ x ∈ L, ((12 - G.degree x) + (d b x + r b x - 4)) ≤ 72 - n`
   for every core vertex `b`, independent set `J ⊆ N_C(b)`, and 3-subset `L ⊆ J`.
3. At order `n = 64`, complete elimination of ambient degree-8 core vertices (`9 ≤ G.degree v`
   for every active `v`), local link discharging `2 * t_C(b) ≤ 3 * C.degree b` for every active
   core vertex with `G.degree b ≤ 10`, and the sharp `C.degree a = 9` rigidity profile
   (`2 * t_G(a) = 2 * t_C(a) = 20`, every C-neighbor of `a` is full, and at most one has
   `C.degree ≥ 9`) together with the `C.degree a = 8` profile (`r(a) ≤ 4`).

The remaining open cases are split into `H1` (`n = 64`, equipped with all of the above) and
`H2` (`62 ≤ n ≤ 63`, upgraded with non-2-edge-colorability, no free 13-set, and the star-budget
weight inequality).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H3_R1

private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (hB : k ≤ B.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Bᶜ := by
    intro K hK
    by_contra h
    apply hfree K hK
    intro x hx
    by_contra hxB
    exact h ⟨x, hx, mem_compl.mpr hxB⟩
  have hs : G.cliqueTransversalNumber ≤ Bᶜ.card := csInf_le' ⟨Bᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hs
  omega

private lemma free_of_good_color {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool)
    (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ B : Finset (Fin n), Erdos151.H n ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B) := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl (by rwa [Sym2.eq_swap]))
      (fun h2 => Or.inr (fun ⟨w, hw1, hw2⟩ => h2 ⟨w, hw2, hw1⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨hxy.1, hxz.1, hyz.1⟩
    have cxy : c s(x, y) = true := hxy.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩)
    have cxz : c s(x, z) = true := hxz.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩)
    have cyz : c s(y, z) = true := hyz.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)
    obtain ⟨_, a, ha, b, hb, hab, hcab⟩ := hc {x, y, z} hG3
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · simp [cxy] at hcab
    · simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxy] at hcab
    · exact hab rfl
    · simp [cyz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cyz] at hcab
    · exact hab rfl
  obtain ⟨B, hB⟩ := Erdos151ThresholdTwelve.ThresholdNine.independent_at_threshold n F hF
  refine ⟨B, hB.card_eq.ge, ?_⟩
  intro K hK hKB
  have hK2 : 2 ≤ K.card := hK.2
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
  have hGxy : G.Adj x y := hK.1.1 hx hy hxy
  have hnotF : ¬ F.Adj x y := fun h => hB.isIndepSet (hKB hx) (hKB hy) hxy h
  by_cases htri : ∃ w, G.Adj x w ∧ G.Adj y w
  · by_cases hK3 : 3 ≤ K.card
    · obtain ⟨z, hzK, hzx, hzy⟩ : ∃ z ∈ K, z ≠ x ∧ z ≠ y := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ K := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hpos : 0 < (K \ {x, y}).card := by
          rw [card_sdiff_of_subset hsub, card_pair hxy]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        obtain ⟨hzK, hzN⟩ := mem_sdiff.mp hz
        exact ⟨z, hzK, fun h => hzN (by simp [h]), fun h => hzN (by simp [h])⟩
      have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
        is3Clique_triple_iff.mpr ⟨hGxy, hK.1.1 hx hzK hzx.symm, hK.1.1 hy hzK hzy.symm⟩
      obtain ⟨⟨a, ha, b, hb, hab, hct⟩, _⟩ := hc {x, y, z} hG3
      have haK : a ∈ K := by
        simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hbK : b ∈ K := by
        simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
      have hFab : F.Adj a b := ⟨hK.1.1 haK hbK hab, Or.inl hct⟩
      exact hB.isIndepSet (hKB haK) (hKB hbK) hab hFab
    · obtain ⟨w, hwx, hwy⟩ := htri
      have hKeq : K = {x, y} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        · rw [card_pair hxy]; omega
      have hcl : G.IsClique (↑(insert w K) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [hKeq] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwK : w ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [hKeq] using hwK
      exact this.elim hwx.ne.symm hwy.ne.symm
  · exact hnotF ⟨hGxy, Or.inr htri⟩

private lemma indep_two_of_tf_three {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ L.Adj x y := by
  obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq hS
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := card_eq_three.mp hTc
  have haS : a ∈ S := hTsub (by rw [hTeq]; simp)
  have hbS : b ∈ S := hTsub (by rw [hTeq]; simp)
  have hcS : c ∈ S := hTsub (by rw [hTeq]; simp)
  by_cases h1 : L.Adj a b
  · by_cases h2 : L.Adj a c
    · have h3 : ¬ L.Adj b c := fun h3 => htf {a, b, c} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
      refine ⟨{b, c}, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
        card_pair hbc, ?_⟩
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact L.irrefl hxy
      · exact h3 hxy
      · exact h3 hxy.symm
      · exact L.irrefl hxy
    · refine ⟨{a, c}, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
        card_pair hac, ?_⟩
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact L.irrefl hxy
      · exact h2 hxy
      · exact h2 hxy.symm
      · exact L.irrefl hxy
  · refine ⟨{a, b}, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
      card_pair hab, ?_⟩
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact L.irrefl hxy
    · exact h1 hxy
    · exact h1 hxy.symm
    · exact L.irrefl hxy

private lemma star_budget_certificate_gen {n : ℕ} (G C : SimpleGraph (Fin n))
    (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (B : ℕ) (b : Fin n) (J L : Finset (Fin n))
    (hJ : J ⊆ C.neighborFinset b) (hL : L ⊆ J) (hLc : L.card = 3)
    (hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hbud : let d (x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
      let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
      let q (x : Fin n) := G.degree x - 1 - d x - r x
      1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q x) ≤ B) :
    ∃ (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      Anch.card = 4 ∧ D.card ≤ B ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w) := by
  classical
  let d (x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
  let q (x : Fin n) := G.degree x - 1 - d x - r x
  change 1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q x) ≤ B at hbud
  have htriC : ∀ u v, C.Adj u v → G.Adj u v ∧ ∃ z, G.Adj u z ∧ G.Adj v z := by
    intro u v huv
    have hpos : 0 < (C.neighborFinset u ∩ C.neighborFinset v).card := by
      have := hcommon2 u v huv; omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    obtain ⟨huz, hvz⟩ := mem_inter.mp hz
    exact ⟨hCG huv, z, hCG ((C.mem_neighborFinset u z).mp huz),
      hCG ((C.mem_neighborFinset v z).mp hvz)⟩
  have hJF : ∀ x ∈ J, C.Adj b x := fun x hx => (C.mem_neighborFinset b x).mp (hJ hx)
  have hLF : ∀ x ∈ L, C.Adj b x := fun x hx => hJF x (hL hx)
  have hbL : b ∉ L := fun h => C.irrefl (hLF b h)
  have hJN : J ⊆ G.neighborFinset b := fun x hx =>
    (G.mem_neighborFinset b x).mpr (hCG (hJF x hx))
  let T (x : Fin n) : Finset (Fin n) := insert b (G.neighborFinset b ∩ G.neighborFinset x)
  let X (x : Fin n) : Finset (Fin n) := C.neighborFinset x \ T x
  let Y (x : Fin n) : Finset (Fin n) := G.neighborFinset x \ T x
  have hTcard (x : Fin n) : (T x).card = d x + 1 := by
    have hbn : b ∉ G.neighborFinset b ∩ G.neighborFinset x := fun h =>
      G.notMem_neighborFinset_self b (mem_inter.mp h).1
    rw [card_insert_of_notMem hbn]
  have hTsub (x : Fin n) (hx : x ∈ L) : T x ⊆ G.neighborFinset x := by
    intro z hz
    rcases mem_insert.mp hz with hzb | hz'
    · rw [hzb]; exact (G.mem_neighborFinset x b).mpr (hCG (hLF x hx)).symm
    · exact (mem_inter.mp hz').2
  have hXY (x : Fin n) : X x ⊆ Y x := sdiff_subset_sdiff
    (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))) Subset.rfl
  have hXcard (x : Fin n) (hx : x ∈ L) : 8 ≤ (X x).card + (d x + 1) := by
    have hsub : C.neighborFinset x ⊆ X x ∪ T x := fun z hz => by
      by_cases hzT : z ∈ T x
      · exact mem_union_right _ hzT
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hzT⟩)
    have h8 : 8 ≤ (C.neighborFinset x).card := by
      rw [C.card_neighborFinset_eq_degree]
      exact hdeg8 x ((C.degree_pos_iff_exists_adj x).mpr ⟨b, (hLF x hx).symm⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (X x) (T x)
    rw [hTcard x] at h2
    omega
  have hYcard (x : Fin n) (hx : x ∈ L) : (Y x).card = G.degree x - 1 - d x := by
    rw [card_sdiff_of_subset (hTsub x hx), G.card_neighborFinset_eq_degree, hTcard x]
    omega
  have hK_ex (x : Fin n) (hx : x ∈ L) :
      ∃ K ⊆ X x, K.card = r x ∧ ∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v := by
    have htfX : (G.induce (X x : Set (Fin n))).CliqueFree 3 := by
      intro t ht
      obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp ht
      have hxu : G.Adj x u.val := hCG ((C.mem_neighborFinset x u.val).mp (mem_sdiff.mp u.property).1)
      have hxv : G.Adj x v.val := hCG ((C.mem_neighborFinset x v.val).mp (mem_sdiff.mp v.property).1)
      have hxw : G.Adj x w.val := hCG ((C.mem_neighborFinset x w.val).mp (mem_sdiff.mp w.property).1)
      apply hG4 ({x, u.val, v.val, w.val} : Finset (Fin n))
      refine ⟨?_, ?_⟩
      · intro a ha b' hb' hab
        simp only [mem_coe, mem_insert, mem_singleton] at ha hb'
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
        all_goals first | exact (hab rfl).elim | exact hxu | exact hxu.symm | exact hxv | exact hxv.symm | exact hxw | exact hxw.symm | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hvw | exact hvw.symm
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hvw.ne]
        · simp [huv.ne, huw.ne]
        · simp [hxu.ne, hxv.ne, hxw.ne]
    by_cases hd4 : d x ≤ 4
    · have h3 : 3 ≤ (X x).card := by have := hXcard x hx; omega
      have h3' : 3 ≤ (univ : Finset (X x)).card := by simpa using h3
      obtain ⟨K', _, hK'c, hK'i⟩ := indep_two_of_tf_three (G.induce (X x : Set (Fin n))) htfX univ h3'
      refine ⟨K'.image Subtype.val, ?_, ?_, ?_⟩
      · intro z hz; obtain ⟨u, _, rfl⟩ := mem_image.mp hz; exact u.property
      · rw [card_image_of_injective _ Subtype.val_injective, hK'c]; simp [r, hd4]
      · intro u hu v hv huv
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
        exact hK'i u' hu' v' hv' huv
    · by_cases hd6 : d x ≤ 6
      · have h1 : 1 ≤ (X x).card := by have := hXcard x hx; omega
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (X x).card)
        refine ⟨{u}, singleton_subset_iff.mpr hu, by simp [r, hd4, hd6], ?_⟩
        intro y hy z hz hyz
        rw [mem_singleton.mp hy, mem_singleton.mp hz] at hyz
        exact G.irrefl hyz
      · exact ⟨∅, empty_subset _, by simp [r, hd4, hd6], fun _ h => (notMem_empty _ h).elim⟩
  let K (x : Fin n) : Finset (Fin n) := if hx : x ∈ L then (hK_ex x hx).choose else ∅
  have hKsub (x : Fin n) (hx : x ∈ L) : K x ⊆ X x := by simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.1
  have hKcard (x : Fin n) (hx : x ∈ L) : (K x).card = r x := by simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.2.1
  have hKind (x : Fin n) (hx : x ∈ L) : ∀ u ∈ K x, ∀ v ∈ K x, ¬ G.Adj u v := by
    simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.2.2
  let Anch : Finset (Fin n) := insert b L
  let I (w : Fin n) : Finset (Fin n) := if w = b then J else insert b (K w)
  let D : Finset (Fin n) := insert b ((G.neighborFinset b) \ (J \ L)) ∪ L.biUnion (fun x => Y x \ K x)
  refine ⟨Anch, D, I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hbL, hLc]
  · calc D.card
        ≤ (insert b ((G.neighborFinset b) \ (J \ L))).card + (L.biUnion (fun x => Y x \ K x)).card :=
            card_union_le _ _
      _ ≤ (1 + ((G.neighborFinset b) \ (J \ L)).card) + ∑ x ∈ L, (Y x \ K x).card := by
            have hbnot : b ∉ (G.neighborFinset b) \ (J \ L) := fun h =>
              G.notMem_neighborFinset_self b (mem_sdiff.mp h).1
            rw [card_insert_of_notMem hbnot, add_comm 1]
            exact Nat.add_le_add_left (card_biUnion_le) _
      _ = 1 + ((G.neighborFinset b) \ (J \ L)).card + ∑ x ∈ L, q x := by
            congr 1
            refine sum_congr rfl fun x hx => ?_
            rw [card_sdiff_of_subset ((hKsub x hx).trans (hXY x)), hYcard x hx, hKcard x hx]
      _ ≤ B := hbud
  · intro w hw
    rcases mem_insert.mp hw with rfl | hwL
    · exact mem_union_left _ (mem_insert_self _ _)
    · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hJN (hL hwL), ?_⟩))
      intro h; exact (mem_sdiff.mp h).2 hwL
  · intro w hw y hwy hyI
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hyI
      refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, ?_⟩))
      intro h; exact hyI (mem_sdiff.mp h).1
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert, not_or] at hyI
      obtain ⟨hyb, hyK⟩ := hyI
      by_cases hyNb : y ∈ G.neighborFinset b
      · have hyNotJ : y ∉ J := fun hyJ => hJind w (hL hwL) y hyJ hwy
        refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hyNb, fun h => hyNotJ (mem_sdiff.mp h).1⟩))
      · refine mem_union_right _ (mem_biUnion.mpr ⟨w, hwL, mem_sdiff.mpr ⟨mem_sdiff.mpr
          ⟨(G.mem_neighborFinset w y).mpr hwy, ?_⟩, hyK⟩⟩)
        intro hyT
        rcases mem_insert.mp hyT with rfl | hyI'
        · exact hyb rfl
        · exact hyNb (mem_inter.mp hyI').1
  · intro w hw y hyI
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hyI
      exact htriC w y (hJF y hyI)
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert] at hyI
      rcases hyI with rfl | hyK
      · exact htriC w y (hLF w hwL).symm
      · exact htriC w y ((C.mem_neighborFinset w y).mp (mem_sdiff.mp (hKsub w hwL hyK)).1)
  · intro w hw u hu v hv huv
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hu hv
      exact hJind u hu v hv huv
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert] at hu hv
      rcases hu with rfl | huK <;> rcases hv with rfl | hvK
      · exact G.irrefl huv
      · have hvX := hKsub w hwL hvK
        exact (mem_sdiff.mp hvX).2 (mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset u v).mpr huv, (G.mem_neighborFinset w v).mpr
            (hCG ((C.mem_neighborFinset w v).mp (mem_sdiff.mp hvX).1))⟩))
      · have huX := hKsub w hwL huK
        exact (mem_sdiff.mp huX).2 (mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset v u).mpr huv.symm, (G.mem_neighborFinset w u).mpr
            (hCG ((C.mem_neighborFinset w u).mp (mem_sdiff.mp huX).1))⟩))
      · exact hKind w hwL u huK v hvK huv
  · intro w hw x hx hwx
    rcases mem_insert.mp hw with hwb | hwL <;> rcases mem_insert.mp hx with hxb | hxL
    · rw [hwb, hxb] at hwx; exact (G.irrefl hwx).elim
    · rw [hwb]; simp only [I, ↓reduceIte]; exact hL hxL
    · have hwnb : w ≠ b := fun h => hbL (h ▸ hwL)
      rw [hxb]; simp only [I, hwnb, ↓reduceIte]; exact mem_insert_self _ _
    · exact (hJind w (hL hwL) x (hL hxL) hwx).elim

private lemma common2_of_two_common {n : ℕ} (C : SimpleGraph (Fin n))
    (h2 : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) :
    ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card := by
  intro a b hab
  obtain ⟨w, z, hwz, hwa, hwb, hza, hzb⟩ := h2 a b hab
  have hsub : ({w, z} : Finset (Fin n)) ⊆ C.neighborFinset a ∩ C.neighborFinset b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨(C.mem_neighborFinset a x).mpr hwa.symm, (C.mem_neighborFinset b x).mpr hwb.symm⟩
    · exact mem_inter.mpr ⟨(C.mem_neighborFinset a x).mpr hza.symm, (C.mem_neighborFinset b x).mpr hzb.symm⟩
  simpa [card_pair hwz] using card_le_card hsub

private lemma star_weight_bound {n : ℕ} (hn62 : 62 ≤ n) (hn65 : n < 65)
    (G C : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (hno4 : ¬ ∃ (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      Anch.card = 4 ∧ D.card + 36 ≤ n ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w))
    (b : Fin n) (J L : Finset (Fin n))
    (hJ : J ⊆ C.neighborFinset b) (hL : L ⊆ J) (hLc : L.card = 3)
    (hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    J.card + (12 - G.degree b) +
      ∑ x ∈ L, ((12 - G.degree x) +
        ((G.neighborFinset b ∩ G.neighborFinset x).card +
          (if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 4 then 2
           else if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 6 then 1 else 0) - 4)) ≤ 72 - n := by
  classical
  let d (x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
  let q (x : Fin n) := G.degree x - 1 - d x - r x
  let w (x : Fin n) := (12 - G.degree x) + (d x + r x - 4)
  have hgt : n - 36 < 1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q x) := by
    by_contra! hle
    obtain ⟨Anch, D, I, hAc, hDc, hAD, hcov, htri, hind, hint⟩ :=
      star_budget_certificate_gen G C hG4 hCG hdeg8 hcommon2 (n - 36) b J L hJ hL hLc hJind hle
    exact hno4 ⟨Anch, D, I, hAc, by omega, hAD, hcov, htri, hind, hint⟩
  have hJN : J ⊆ G.neighborFinset b := fun x hx =>
    (G.mem_neighborFinset b x).mpr (hCG ((C.mem_neighborFinset b x).mp (hJ hx)))
  have hJLsub : J \ L ⊆ G.neighborFinset b := sdiff_subset.trans hJN
  have hdiff : ((G.neighborFinset b) \ (J \ L)).card = G.degree b - (J.card - 3) := by
    rw [card_sdiff_of_subset hJLsub, G.card_neighborFinset_eq_degree, card_sdiff_of_subset hL, hLc]
  have hterm (x : Fin n) (hx : x ∈ L) : q x + w x = 7 := by
    have hbx : C.Adj b x := (C.mem_neighborFinset b x).mp (hJ (hL hx))
    have hxpos : 0 < C.degree x := (C.degree_pos_iff_exists_adj x).mpr ⟨b, hbx.symm⟩
    have hx12 : G.degree x ≤ 12 := hdeg12 x
    have hx8 : 8 ≤ G.degree x := by
      have hsub : C.neighborFinset x ⊆ G.neighborFinset x := fun z hz =>
        (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))
      have hc := card_le_card hsub
      rw [C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      exact (hdeg8 x hxpos).trans hc
    have hdbx : 2 ≤ d x := by
      have hsub : C.neighborFinset b ∩ C.neighborFinset x ⊆ G.neighborFinset b ∩ G.neighborFinset x :=
        inter_subset_inter
          (fun z hz => (G.mem_neighborFinset b z).mpr (hCG ((C.mem_neighborFinset b z).mp hz)))
          (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz)))
      exact (hcommon2 b x hbx).trans (card_le_card hsub)
    have hdbx_ub : d x + 1 ≤ G.degree x := by
      have hsub : insert b (G.neighborFinset b ∩ G.neighborFinset x) ⊆ G.neighborFinset x := by
        intro z hz
        rcases mem_insert.mp hz with hzb | hz'
        · rw [hzb]; exact (G.mem_neighborFinset x b).mpr (hCG hbx).symm
        · exact (mem_inter.mp hz').2
      have hbn : b ∉ G.neighborFinset b ∩ G.neighborFinset x := fun h =>
        G.notMem_neighborFinset_self b (mem_inter.mp h).1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hbn, G.card_neighborFinset_eq_degree] at hc
      exact hc
    change (G.degree x - 1 - d x - r x) + ((12 - G.degree x) + (d x + r x - 4)) = 7
    by_cases hd4 : d x ≤ 4
    · simp only [r, hd4, ↓reduceIte]; omega
    · by_cases hd6 : d x ≤ 6
      · simp only [r, hd4, hd6, ↓reduceIte]; omega
      · simp only [r, hd4, hd6, ↓reduceIte]; omega
  have hsum : (∑ x ∈ L, q x) + (∑ x ∈ L, w x) = 21 := by
    rw [← sum_add_distrib]
    calc (∑ x ∈ L, (q x + w x)) = ∑ _x ∈ L, 7 := sum_congr rfl hterm
      _ = 21 := by simp [hLc]
  have hJ3 : 3 ≤ J.card := hLc ▸ card_le_card hL
  have hJleG : J.card ≤ G.degree b := by
    simpa [G.card_neighborFinset_eq_degree] using card_le_card hJN
  have hb12 : G.degree b ≤ 12 := hdeg12 b
  rw [hdiff] at hgt
  change J.card + (12 - G.degree b) + ∑ x ∈ L, w x ≤ 72 - n
  omega

private lemma deg_ge_nine_at_64 (G C : SimpleGraph (Fin 64))
    (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (htri20 : ∀ v, 0 < C.degree v →
      20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card)
    (hw : ∀ (b : Fin 64) (J L : Finset (Fin 64)),
      J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (12 - G.degree b) +
        ∑ x ∈ L, ((12 - G.degree x) +
          ((G.neighborFinset b ∩ G.neighborFinset x).card +
            (if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 4 then 2
             else if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 6 then 1 else 0) - 4)) ≤ 8)
    (b : Fin 64) (hbpos : 0 < C.degree b) : 9 ≤ G.degree b := by
  classical
  have hCsubG : C.neighborFinset b ⊆ G.neighborFinset b := fun z hz =>
    (G.mem_neighborFinset b z).mpr (hCG ((C.mem_neighborFinset b z).mp hz))
  have hb8G : 8 ≤ G.degree b := by
    have hc := card_le_card hCsubG
    rw [C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
    exact (hdeg8 b hbpos).trans hc
  by_contra hlt
  have hbG8 : G.degree b = 8 := by omega
  have hbC8 : C.degree b = 8 := by
    have hc := card_le_card hCsubG
    rw [C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
    have := hdeg8 b hbpos
    omega
  have hNeq : C.neighborFinset b = G.neighborFinset b :=
    eq_of_subset_of_card_le hCsubG (by rw [C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hbC8, hbG8])
  let U := C.neighborFinset b
  have hUcard : U.card = 8 := by rw [C.card_neighborFinset_eq_degree, hbC8]
  -- Link of b in G (and C) is triangle-free
  have htfG : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
    intro x hx y hy z hz hxy hxz hyz
    have hbx := hCG ((C.mem_neighborFinset b x).mp hx)
    have hby := hCG ((C.mem_neighborFinset b y).mp hy)
    have hbz := hCG ((C.mem_neighborFinset b z).mp hz)
    apply hG4 ({b, x, y, z} : Finset (Fin 64))
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe, mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      all_goals first | exact (hij rfl).elim | exact hbx | exact hbx.symm | exact hby | exact hby.symm | exact hbz | exact hbz.symm | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hyz.ne]
      · simp [hxy.ne, hxz.ne]
      · simp [hbx.ne, hby.ne, hbz.ne]
  let dG (x : Fin 64) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let dC (x : Fin 64) := (U.filter (C.Adj x)).card
  have hdC_le_dG (x : Fin 64) : dC x ≤ dG x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzU, hxz⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨hCsubG hzU, (G.mem_neighborFinset x z).mpr (hCG hxz)⟩
  let w (x : Fin 64) := (12 - G.degree x) +
    (dG x + (if dG x ≤ 4 then 2 else if dG x ≤ 6 then 1 else 0) - 4)
  have hw_ge1 (x : Fin 64) (h3 : 3 ≤ dC x) : 1 ≤ w x := by
    have := hdC_le_dG x
    dsimp only [w]
    split_ifs <;> omega
  have hw_ge2 (x : Fin 64) (h4 : 4 ≤ dC x) : 2 ≤ w x := by
    have := hdC_le_dG x
    dsimp only [w]
    split_ifs <;> omega
  -- Every independent 3-set L ⊆ U has ∑ x ∈ L, w x ≤ 1, and no independent 5-set exists in U
  have hind_bound : ∀ J L : Finset (Fin 64), J ⊆ U → L ⊆ J → L.card = 3 →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card + ∑ x ∈ L, w x ≤ 4 := by
    intro J L hJ hL hLc hJind
    have h : J.card + (12 - G.degree b) + ∑ x ∈ L, w x ≤ 8 := hw b J L hJ hL hLc hJind
    rw [hbG8] at h
    omega
  -- Step 1: No x ∈ U can have (U.filter (G.Adj x)).card ≥ 4
  have hmaxG3 : ∀ x ∈ U, (U.filter (G.Adj x)).card ≤ 3 := by
    intro x hxU
    by_contra! h4
    let Nx := U.filter (G.Adj x)
    have h4' : 4 ≤ Nx.card := h4
    have hNxInd : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ G.Adj u v := fun u hu v hv huv =>
      htfG x hxU u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv
    by_cases h5 : 5 ≤ Nx.card
    · obtain ⟨L, hLsub, hLc⟩ := exists_subset_card_eq (by omega : 3 ≤ Nx.card)
      have := hind_bound Nx L (filter_subset _ _) hLsub hLc hNxInd
      omega
    · have hNx4 : Nx.card = 4 := by omega
      -- Remaining 3 vertices R = (U \ Nx).erase x are triangle-free, so have an independent pair {y, z}
      let R := (U \ Nx).erase x
      have hxNotNx : x ∉ Nx := fun h => G.irrefl (mem_filter.mp h).2
      have hRcard : R.card = 3 := by
        rw [card_erase_of_mem (mem_sdiff.mpr ⟨hxU, hxNotNx⟩),
            card_sdiff_of_subset (filter_subset _ _), hUcard, hNx4]
      have htfR : (G.induce (R : Set (Fin 64))).CliqueFree 3 := by
        intro t ht
        obtain ⟨u, v, z, huv, huz, hvz, _⟩ := is3Clique_iff.mp ht
        exact htfG u.val (mem_sdiff.mp (mem_of_mem_erase u.property)).1
          v.val (mem_sdiff.mp (mem_of_mem_erase v.property)).1
          z.val (mem_sdiff.mp (mem_of_mem_erase z.property)).1 huv huz hvz
      obtain ⟨P', _, hP'c, hP'i⟩ := indep_two_of_tf_three (G.induce (R : Set (Fin 64))) htfR univ (by simpa using hRcard.ge)
      let P := P'.image Subtype.val
      have hPsub : P ⊆ R := fun z hz => by obtain ⟨u, _, rfl⟩ := mem_image.mp hz; exact u.property
      have hPc : P.card = 2 := by rw [card_image_of_injective _ Subtype.val_injective, hP'c]
      have hxNotP : x ∉ P := fun h => (mem_erase.mp (hPsub h)).1 rfl
      let L := insert x P
      have hLsub : L ⊆ U := insert_subset hxU (hPsub.trans ((erase_subset _ _).trans sdiff_subset))
      have hLc : L.card = 3 := by rw [card_insert_of_notMem hxNotP, hPc]
      have hLind : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huP <;> rcases mem_insert.mp hv with rfl | hvP
        · exact G.irrefl huv
        · exact (mem_sdiff.mp (mem_of_mem_erase (hPsub hvP))).2
            (mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase (hPsub hvP))).1, huv⟩)
        · exact (mem_sdiff.mp (mem_of_mem_erase (hPsub huP))).2
            (mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase (hPsub huP))).1, huv.symm⟩)
        · obtain ⟨u', hu', rfl⟩ := mem_image.mp huP
          obtain ⟨v', hv', rfl⟩ := mem_image.mp hvP
          exact hP'i u' hu' v' hv' huv
      have hdGx4 : 4 ≤ dG x := by
        have hsub : Nx ⊆ G.neighborFinset b ∩ G.neighborFinset x := by
          intro z hz; exact mem_inter.mpr ⟨hCsubG (mem_filter.mp hz).1, (G.mem_neighborFinset x z).mpr (mem_filter.mp hz).2⟩
        have hc : Nx.card ≤ dG x := card_le_card hsub
        omega
      have hwx2 : 2 ≤ w x := by dsimp only [w]; split_ifs <;> omega
      have hbd := hind_bound L L hLsub Subset.rfl hLc hLind
      have hle : w x ≤ ∑ z ∈ L, w z := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
      omega
  -- Step 2: At least 4 vertices of U have dC x = 3 (hence dG x = 3 and w x ≥ 1)
  have hmaxC3 : ∀ x ∈ U, dC x ≤ 3 := fun x hx =>
    (card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans (hmaxG3 x hx)
  let H := U.filter (fun x => dC x = 3)
  have hH4 : 4 ≤ H.card := by
    have hsum : ∑ x ∈ U, dC x ≤ 2 * U.card + H.card := by
      have hpt : ∀ x ∈ U, dC x ≤ 2 + if dC x = 3 then 1 else 0 := fun x hx => by
        have := hmaxC3 x hx; split_ifs <;> omega
      calc ∑ x ∈ U, dC x ≤ ∑ x ∈ U, (2 + if dC x = 3 then 1 else 0) := sum_le_sum hpt
        _ = (∑ _x ∈ U, 2) + ∑ x ∈ U, (if dC x = 3 then 1 else 0) := sum_add_distrib
        _ = 2 * U.card + H.card := by rw [sum_const, smul_eq_mul, mul_comm, ← card_filter]
    have h20 : 20 ≤ ∑ x ∈ U, dC x := htri20 b hbpos
    rw [hUcard] at hsum
    omega
  -- Helper: any two non-adjacent x, y ∈ H with a common G-neighbor in U yield a contradiction
  have hno_common_indep : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ G.Adj x y →
      (U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card = 0 := by
    intro x hxH y hyH hxy hnotadj
    by_contra hpos
    have hne : 0 < (U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card := Nat.pos_of_ne_zero hpos
    let Nx := U.filter (G.Adj x)
    let Ny := U.filter (G.Adj y)
    have hxU : x ∈ U := (mem_filter.mp hxH).1
    have hyU : y ∈ U := (mem_filter.mp hyH).1
    have hInter_pos : 1 ≤ (Nx ∩ Ny).card := by
      have hEq : Nx ∩ Ny = U.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
        ext z; simp only [Nx, Ny, mem_inter, mem_filter]; tauto
      rw [hEq]; omega
    have hUnion_le : (Nx ∪ Ny).card ≤ 5 := by
      have h1 := card_union_add_card_inter Nx Ny
      have h2 : Nx.card ≤ 3 := hmaxG3 x hxU
      have h3 : Ny.card ≤ 3 := hmaxG3 y hyU
      omega
    have hForb_le : (insert x (insert y (Nx ∪ Ny))).card ≤ 7 := by
      have h1 := card_insert_le x (insert y (Nx ∪ Ny))
      have h2 := card_insert_le y (Nx ∪ Ny)
      omega
    have hRem_pos : 0 < (U \ insert x (insert y (Nx ∪ Ny))).card := by
      have := card_sdiff_add_card_inter U (insert x (insert y (Nx ∪ Ny)))
      have := card_le_card (inter_subset_right (s₁ := U) (s₂ := insert x (insert y (Nx ∪ Ny))))
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hRem_pos
    obtain ⟨hzU, hzNot⟩ := mem_sdiff.mp hz
    simp only [mem_insert, mem_union, Nx, Ny, mem_filter, not_or] at hzNot
    obtain ⟨hzx, hzy, hnxz, hnyz⟩ := hzNot
    have hnxz' : ¬ G.Adj x z := fun h => hnxz ⟨hzU, h⟩
    have hnyz' : ¬ G.Adj y z := fun h => hnyz ⟨hzU, h⟩
    let L : Finset (Fin 64) := {x, y, z}
    have hLsub : L ⊆ U := by
      intro u hu; simp only [L, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hLc : L.card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, Ne.symm hzx]), card_pair (Ne.symm hzy)]
    have hLind : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v := by
      intro u hu v hv huv
      simp only [L, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact G.irrefl huv
      · exact hnotadj huv
      · exact hnxz' huv
      · exact hnotadj huv.symm
      · exact G.irrefl huv
      · exact hnyz' huv
      · exact hnxz' huv.symm
      · exact hnyz' huv.symm
      · exact G.irrefl huv
    have hbd := hind_bound L L hLsub Subset.rfl hLc hLind
    have hsumL : ∑ u ∈ L, w u = w x + w y + w z := by
      rw [show L = insert x (insert y {z}) from rfl,
          sum_insert (by simp [hxy, Ne.symm hzx]), sum_pair (Ne.symm hzy)]
      omega
    have hwx1 : 1 ≤ w x := hw_ge1 x (by rw [(mem_filter.mp hxH).2])
    have hwy1 : 1 ≤ w y := hw_ge1 y (by rw [(mem_filter.mp hyH).2])
    omega
  -- Step 3: Pick an independent pair {x, y} in H (since |H| ≥ 4 and triangle-free)
  have htfH : (G.induce (H : Set (Fin 64))).CliqueFree 3 := by
    intro t ht
    obtain ⟨u, v, z, huv, huz, hvz, _⟩ := is3Clique_iff.mp ht
    exact htfG u.val (mem_filter.mp u.property).1 v.val (mem_filter.mp v.property).1
      z.val (mem_filter.mp z.property).1 huv huz hvz
  obtain ⟨P', _, hP'c, hP'i⟩ := indep_two_of_tf_three (G.induce (H : Set (Fin 64))) htfH univ (by simpa using (by omega : 3 ≤ H.card))
  obtain ⟨x', y', hxy', hP'eq⟩ := card_eq_two.mp hP'c
  let x := x'.val; let y := y'.val
  have hxH : x ∈ H := x'.property
  have hyH : y ∈ H := y'.property
  have hxU : x ∈ U := (mem_filter.mp hxH).1
  have hyU : y ∈ U := (mem_filter.mp hyH).1
  have hxy : x ≠ y := Subtype.val_injective.ne hxy'
  have hnotxy : ¬ G.Adj x y := hP'i x' (by rw [hP'eq]; simp) y' (by rw [hP'eq]; simp)
  let Nx := U.filter (G.Adj x)
  let Ny := U.filter (G.Adj y)
  have hNx3 : Nx.card = 3 := by
    have h1 : dC x ≤ Nx.card := card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
    have h2 : Nx.card ≤ 3 := hmaxG3 x hxU
    have h3 := (mem_filter.mp hxH).2
    omega
  have hNy3 : Ny.card = 3 := by
    have h1 : dC y ≤ Ny.card := card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
    have h2 : Ny.card ≤ 3 := hmaxG3 y hyU
    have h3 := (mem_filter.mp hyH).2
    omega
  have hDisj : Disjoint Nx Ny := by
    rw [disjoint_iff_inter_eq_empty]
    apply card_eq_zero.mp
    have hEq : Nx ∩ Ny = U.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
      ext z; simp only [Nx, Ny, mem_inter, mem_filter]; tauto
    rw [hEq]
    exact hno_common_indep x hxH y hyH hxy hnotxy
  -- U = {x, y} ∪ Nx ∪ Ny
  have hPart : insert x (insert y (Nx ∪ Ny)) = U := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hxU (insert_subset hyU (union_subset (filter_subset _ _) (filter_subset _ _)))
    · have hxNot : x ∉ insert y (Nx ∪ Ny) := by
        simp only [mem_insert, mem_union, Nx, Ny, mem_filter, not_or]
        exact ⟨hxy, fun h => G.irrefl h.2, fun h => hnotxy h.2.symm⟩
      have hyNot : y ∉ Nx ∪ Ny := by
        simp only [mem_union, Nx, Ny, mem_filter, not_or]
        exact ⟨fun h => hnotxy h.2, fun h => G.irrefl h.2⟩
      rw [card_insert_of_notMem hxNot, card_insert_of_notMem hyNot,
          card_union_of_disjoint hDisj, hNx3, hNy3, hUcard]
  -- Pick two distinct vertices u, v ∈ H \ {x, y}; both lie in Nx ∪ Ny
  have hHrem : 2 ≤ (H \ {x, y}).card := by
    have hsub : ({x, y} : Finset (Fin 64)) ⊆ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, card_pair hxy]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (H \ {x, y}).card)
  have huH : u ∈ H := (mem_sdiff.mp hu).1
  have hvH : v ∈ H := (mem_sdiff.mp hv).1
  have hux : u ≠ x := fun h => (mem_sdiff.mp hu).2 (by simp [h])
  have huy : u ≠ y := fun h => (mem_sdiff.mp hu).2 (by simp [h])
  have hvx : v ≠ x := fun h => (mem_sdiff.mp hv).2 (by simp [h])
  have hvy : v ≠ y := fun h => (mem_sdiff.mp hv).2 (by simp [h])
  have huIn : u ∈ Nx ∪ Ny := by
    have huU : u ∈ U := (mem_filter.mp huH).1
    rw [← hPart] at huU
    simp only [mem_insert, hux, huy, false_or] at huU
    exact huU
  -- In either case (u ∈ Nx or u ∈ Ny), u has ≥ 2 neighbors in the opposite set, sharing a common neighbor with y (or x)!
  rcases mem_union.mp huIn with huNx | huNy
  · -- u ∈ Nx: u is not adjacent to y, and u has degree 3 in U; since Nx is independent and x is only 1 neighbor,
    -- u has a neighbor in Ny, which is a common neighbor of u and y!
    have hnotuy : ¬ G.Adj u y := fun h =>
      (disjoint_left.mp hDisj huNx) (mem_filter.mpr ⟨(mem_filter.mp huH).1, h.symm⟩)
    have hNu3 : (U.filter (G.Adj u)).card = 3 := by
      have h1 : dC u ≤ (U.filter (G.Adj u)).card :=
        card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
      have h2 := hmaxG3 u (mem_filter.mp huH).1
      have h3 := (mem_filter.mp huH).2
      omega
    have hNuSub : U.filter (G.Adj u) ⊆ insert x Ny := by
      intro z hz
      obtain ⟨hzU, huz⟩ := mem_filter.mp hz
      rw [← hPart] at hzU
      rcases mem_insert.mp hzU with rfl | hz'
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hz' with rfl | hz''
        · exact (hnotuy huz).elim
        · rcases mem_union.mp hz'' with hzNx | hzNy
          · exact (htfG x hxU u (mem_filter.mp huH).1 z (mem_filter.mp hzNx).1
              (mem_filter.mp huNx).2 (mem_filter.mp hzNx).2 huz).elim
          · exact mem_insert_of_mem hzNy
    have hNuNy : 0 < (U.filter (fun z => G.Adj u z ∧ G.Adj y z)).card := by
      have hsub : (U.filter (G.Adj u)).erase x ⊆ U.filter (fun z => G.Adj u z ∧ G.Adj y z) := by
        intro z hz
        obtain ⟨hzx, hz'⟩ := mem_erase.mp hz
        have hzIns := hNuSub hz'
        have hzNy : z ∈ Ny := (mem_insert.mp hzIns).resolve_left hzx
        exact mem_filter.mpr ⟨(mem_filter.mp hz').1, (mem_filter.mp hz').2, (mem_filter.mp hzNy).2⟩
      have hxNu : x ∈ U.filter (G.Adj u) := mem_filter.mpr ⟨hxU, (mem_filter.mp huNx).2.symm⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hxNu, hNu3] at hc
      omega
    have hzero := hno_common_indep u huH y hyH huy hnotuy
    omega
  · have hnotux : ¬ G.Adj u x := fun h =>
      (disjoint_right.mp hDisj huNy) (mem_filter.mpr ⟨(mem_filter.mp huH).1, h.symm⟩)
    have hNu3 : (U.filter (G.Adj u)).card = 3 := by
      have h1 : dC u ≤ (U.filter (G.Adj u)).card :=
        card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
      have h2 := hmaxG3 u (mem_filter.mp huH).1
      have h3 := (mem_filter.mp huH).2
      omega
    have hNuSub : U.filter (G.Adj u) ⊆ insert y Nx := by
      intro z hz
      obtain ⟨hzU, huz⟩ := mem_filter.mp hz
      rw [← hPart] at hzU
      rcases mem_insert.mp hzU with rfl | hz'
      · exact (hnotux huz).elim
      · rcases mem_insert.mp hz' with rfl | hz''
        · exact mem_insert_self _ _
        · rcases mem_union.mp hz'' with hzNx | hzNy
          · exact mem_insert_of_mem hzNx
          · exact (htfG y hyU u (mem_filter.mp huH).1 z (mem_filter.mp hzNy).1
              (mem_filter.mp huNy).2 (mem_filter.mp hzNy).2 huz).elim
    have hNuNx : 0 < (U.filter (fun z => G.Adj u z ∧ G.Adj x z)).card := by
      have hsub : (U.filter (G.Adj u)).erase y ⊆ U.filter (fun z => G.Adj u z ∧ G.Adj x z) := by
        intro z hz
        obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
        have hzIns := hNuSub hz'
        have hzNx : z ∈ Nx := (mem_insert.mp hzIns).resolve_left hzy
        exact mem_filter.mpr ⟨(mem_filter.mp hz').1, (mem_filter.mp hz').2, (mem_filter.mp hzNx).2⟩
      have hyNu : y ∈ U.filter (G.Adj u) := mem_filter.mpr ⟨hyU, (mem_filter.mp huNy).2.symm⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hyNu, hNu3] at hc
      omega
    have hzero := hno_common_indep u huH x hxH hux hnotux
    omega

private lemma deg_le_ten_tri_bound_at_64 (G C : SimpleGraph (Fin 64))
    (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (hw : ∀ (b : Fin 64) (J L : Finset (Fin 64)),
      J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (12 - G.degree b) +
        ∑ x ∈ L, ((12 - G.degree x) +
          ((G.neighborFinset b ∩ G.neighborFinset x).card +
            (if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 4 then 2
             else if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 6 then 1 else 0) - 4)) ≤ 8)
    (b : Fin 64) (hb10 : G.degree b ≤ 10) :
    (∑ u ∈ C.neighborFinset b, ((C.neighborFinset b).filter (C.Adj u)).card) ≤ 3 * C.degree b := by
  classical
  let U := C.neighborFinset b
  let cd (u : Fin 64) := (C.neighborFinset b ∩ C.neighborFinset u).card
  have hcd_eq (u : Fin 64) : (U.filter (C.Adj u)).card = cd u := by
    congr 1; ext z; simp [U, SimpleGraph.mem_neighborFinset]
  let dG (x : Fin 64) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let w (x : Fin 64) := (12 - G.degree x) +
    (dG x + (if dG x ≤ 4 then 2 else if dG x ≤ 6 then 1 else 0) - 4)
  have hcle (x : Fin 64) : cd x ≤ dG x :=
    card_le_card (inter_subset_inter
      (fun z hz => (G.mem_neighborFinset b z).mpr (hCG ((C.mem_neighborFinset b z).mp hz)))
      (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))))
  have hw_ge1 (x : Fin 64) (h3 : 3 ≤ cd x) : 1 ≤ w x := by
    have := hcle x; dsimp only [w]; split_ifs <;> omega
  have hlocal : ∀ u ∈ U, 4 ≤ cd u →
      2 * (cd u - 3) ≤ ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd z = 2)).card := by
    intro u hu h4
    let J := C.neighborFinset b ∩ C.neighborFinset u
    have hJsub : J ⊆ U := inter_subset_left
    have hbu : C.Adj b u := (C.mem_neighborFinset b u).mp hu
    have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hbx := hCG ((C.mem_neighborFinset b x).mp (mem_inter.mp hx).1)
      have hux := hCG ((C.mem_neighborFinset u x).mp (mem_inter.mp hx).2)
      have hby := hCG ((C.mem_neighborFinset b y).mp (mem_inter.mp hy).1)
      have huy := hCG ((C.mem_neighborFinset u y).mp (mem_inter.mp hy).2)
      have hbuG := hCG hbu
      apply hG4 ({b, u, x, y} : Finset (Fin 64))
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        simp only [mem_coe, mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
        all_goals first | exact (hij rfl).elim | exact hbuG | exact hbuG.symm | exact hbx | exact hbx.symm | exact hby | exact hby.symm | exact hux | exact hux.symm | exact huy | exact huy.symm | exact hxy | exact hxy.symm
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hxy.ne]
        · simp [hux.ne, huy.ne]
        · simp [hbuG.ne, hbx.ne, hby.ne]
    let P := J.filter (fun z => 3 ≤ cd z)
    have hsplit : J.card = (J.filter (fun z => cd z = 2)).card + P.card := by
      have hdis : Disjoint (J.filter (fun z => cd z = 2)) P :=
        disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [← card_union_of_disjoint hdis]
      congr 1; ext z
      simp only [mem_union, mem_filter, P]
      constructor
      · intro hz
        have h2 : 2 ≤ cd z := hcommon2 b z ((C.mem_neighborFinset b z).mp (hJsub hz))
        by_cases hEq2 : cd z = 2
        · exact Or.inl ⟨hz, hEq2⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hPbound : J.card + min 3 P.card ≤ 6 := by
      have hJge4 : 4 ≤ J.card := h4
      obtain ⟨P0, hP0sub, hP0card⟩ := exists_subset_card_eq (min_le_right 3 P.card)
      have hrem : 3 - min 3 P.card ≤ (J \ P0).card := by
        rw [card_sdiff_of_subset (hP0sub.trans (filter_subset _ _)), hP0card]; omega
      obtain ⟨Q0, hQ0sub, hQ0card⟩ := exists_subset_card_eq hrem
      let L := P0 ∪ Q0
      have hdis : Disjoint P0 Q0 := disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hQ0sub hx2)).2 hx1
      have hLsub : L ⊆ J := union_subset (hP0sub.trans (filter_subset _ _)) (hQ0sub.trans sdiff_subset)
      have hLcard : L.card = 3 := by rw [card_union_of_disjoint hdis, hP0card, hQ0card]; omega
      have hbd : J.card + (12 - G.degree b) + ∑ x ∈ L, w x ≤ 8 := hw b J L hJsub hLsub hLcard hJind
      have hsum_ge : min 3 P.card ≤ ∑ x ∈ L, w x := by
        rw [sum_union hdis]
        have hsP : P0.card ≤ ∑ x ∈ P0, w x := by
          calc P0.card = ∑ _x ∈ P0, 1 := by simp
            _ ≤ ∑ x ∈ P0, w x := sum_le_sum fun x hx => hw_ge1 x (mem_filter.mp (hP0sub hx)).2
        omega
      omega
    change 2 * (J.card - 3) ≤ (J.filter (fun z => cd z = 2)).card
    omega
  let Low := U.filter (fun u => cd u = 2)
  let High := U.filter (fun u => 4 ≤ cd u)
  have h1 : (∑ u ∈ High, 2 * (cd u - 3)) ≤
      ∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd z = 2)).card :=
    sum_le_sum fun u hu => hlocal u (mem_filter.mp hu).1 (mem_filter.mp hu).2
  have h2 : (∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd z = 2)).card) =
      ∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd u)).card := by
    have hL : (∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd z = 2)).card) =
        ∑ u ∈ High, ∑ z ∈ Low, if C.Adj u z then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun u _ => ?_
      have hEq : (C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd z = 2) =
          Low.filter (C.Adj u) := by
        ext z; simp only [Low, U, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
      rw [hEq, card_filter]
    have hR : (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd u)).card) =
        ∑ z ∈ Low, ∑ u ∈ High, if C.Adj z u then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun z _ => ?_
      have hEq : (C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd u) =
          High.filter (C.Adj z) := by
        ext u; simp only [High, U, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
      rw [hEq, card_filter]
    rw [hL, hR, sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => by simp [C.adj_comm]
  have h3 : (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd u)).card) ≤ 2 * Low.card := by
    calc _ ≤ ∑ z ∈ Low, cd z := sum_le_sum fun z _ => card_le_card (filter_subset _ _)
      _ = ∑ _z ∈ Low, 2 := sum_congr rfl fun z hz => (mem_filter.mp hz).2
      _ = 2 * Low.card := by simp [mul_comm]
  have h4 : (∑ u ∈ U, cd u) + Low.card = 3 * C.degree b + ∑ u ∈ High, (cd u - 3) := by
    have hpt (u : Fin 64) (hu : u ∈ U) :
        cd u + (if cd u = 2 then 1 else 0) = 3 + (if 4 ≤ cd u then cd u - 3 else 0) := by
      have h2u : 2 ≤ cd u := hcommon2 b u ((C.mem_neighborFinset b u).mp hu)
      split_ifs <;> omega
    have hs := sum_congr rfl hpt
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
        C.card_neighborFinset_eq_degree, ← card_filter, ← sum_filter] at hs
    exact hs
  have hsum2 : ∑ u ∈ High, 2 * (cd u - 3) = 2 * ∑ u ∈ High, (cd u - 3) := by rw [mul_sum]
  rw [sum_congr rfl fun u _ => hcd_eq u]
  change ∑ u ∈ U, cd u ≤ 3 * C.degree b
  omega

/-- Residual order `n = 64` case of threshold-thirteen (`H(64) = 13`), upgraded with
non-2-edge-colorability, no free 13-set, ambient degree `≥ 9` on the core, the universal
star-budget weight inequality (`≤ 8`), local discharging `2 * t_C(b) ≤ 3 * C.degree b` for
`G.degree b ≤ 10`, and the sharp `C.degree a ∈ {8, 9}` profiles for full core vertices. -/
def H1 : Prop :=
  Erdos151.H 64 = 13 → Erdos151.H 63 < Erdos151.H 64 →
  ∀ G : SimpleGraph (Fin 64), G.CliqueFree 4 → (∀ v, G.degree v ≤ 12) →
  (¬ ∃ B : Finset (Fin 64), 13 ≤ B.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ (K ⊆ B)) →
  (¬ ∃ c : Sym2 (Fin 64) → Bool, ∀ t : Finset (Fin 64), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
  (∃ C : SimpleGraph (Fin 64),
    let tC v := ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card
    let tG v := ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card
    C ≤ G ∧ (∃ u v, C.Adj u v) ∧
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v ∧ 9 ≤ G.degree v ∧ 20 ≤ tC v) ∧
    (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
    3 * (∑ v : Fin 64, C.degree v) ≤ ∑ v : Fin 64, tC v ∧
    (∃ v, 0 < C.degree v ∧ G.degree v = 12) ∧ (∃ u, 0 < C.degree u ∧ G.degree u ≤ 11) ∧
    (∀ b, 0 < C.degree b → G.degree b ≤ 10 → tC b ≤ 3 * C.degree b) ∧
    (∀ a, 0 < C.degree a → G.degree a = 12 → C.degree a ≤ 9 ∧
      (C.degree a = 9 → tG a = 20 ∧ tC a = 20 ∧
        (∀ u ∈ C.neighborFinset a, G.degree u = 12) ∧ (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 1) ∧
      (C.degree a = 8 → tG a + 2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
        (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 28 ∧
        ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card ≤ 4)) ∧
    (∀ (b : Fin 64) (J L : Finset (Fin 64)), J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 → (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      let d x := (G.neighborFinset b ∩ G.neighborFinset x).card
      J.card + (12 - G.degree b) + ∑ x ∈ L, ((12 - G.degree x) + (d x + (if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0) - 4)) ≤ 8)) →
  G.cliqueTransversalNumber ≤ 64 - Erdos151.H 64

/-- Residual orders `62 ≤ n ≤ 63` of threshold-thirteen (`H(n) = 13`), upgraded with
non-2-edge-colorability, no free 13-set, and the universal star-budget weight inequality
(`≤ 72 - n`). -/
def H2 : Prop :=
  ∀ n, 62 ≤ n → n < 64 → Erdos151.H n = 13 → Erdos151.H (n - 1) < Erdos151.H n →
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → (∀ v, G.degree v ≤ 12) →
  (¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ (K ⊆ B)) →
  (¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
  (∃ C : SimpleGraph (Fin n), C ≤ G ∧ (∃ u v, C.Adj u v) ∧
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
    (∀ v, 0 < C.degree v → 20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ∧
    (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
    3 * (∑ v : Fin n, C.degree v) ≤ ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card ∧
    (∃ v, 0 < C.degree v ∧ G.degree v = 12) ∧ (63 ≤ n → ∃ u, 0 < C.degree u ∧ G.degree u ≤ 11) ∧
    (∀ a, 0 < C.degree a → G.degree a = 12 →
      (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) + 7 * C.degree a +
        2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card + (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 340 - 4 * n ∧
      C.degree a ≤ 10 ∧ (63 ≤ n → C.degree a ≤ 9)) ∧
    (∀ (b : Fin n) (J L : Finset (Fin n)), J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 → (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (12 - G.degree b) + ∑ x ∈ L, ((12 - G.degree x) + ((G.neighborFinset b ∩ G.neighborFinset x).card +
        (if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 4 then 2 else if (G.neighborFinset b ∩ G.neighborFinset x).card ≤ 6 then 1 else 0) - 4)) ≤ 72 - n)) →
  G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1.H3 := by
  classical
  intro hH1 hH2 n hn62 hn65 hH13 hjump G hG4 hdeg12 hCore
  by_cases hfree13 : ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)
  · obtain ⟨B, hBc, hBf⟩ := hfree13
    exact transversal_le_of_free G B (by omega) hBf
  by_cases hcol : ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  · obtain ⟨c, hc⟩ := hcol
    obtain ⟨B, hBc, hBf⟩ := free_of_good_color G c hc
    exact transversal_le_of_free G B hBc hBf
  obtain ⟨C, hCG, hneC, hdeg8, htri20, h2c, hsey, hex12, hmix, hprof, hno4⟩ := hCore
  have hcommon2 := common2_of_two_common C h2c
  have hstar := star_weight_bound hn62 hn65 G C hG4 hCG hdeg12 hdeg8 hcommon2 hno4
  by_cases hn64 : n = 64
  · subst hn64
    apply hH1 hH13 hjump G hG4 hdeg12 hfree13 hcol
    refine ⟨C, hCG, hneC, fun v hv => ⟨hdeg8 v hv, deg_ge_nine_at_64 G C hG4 hCG hdeg8 htri20 hstar v hv, htri20 v hv⟩,
      h2c, hsey, hex12, hmix (by omega),
      fun b _ hb10 => deg_le_ten_tri_bound_at_64 G C hG4 hCG hcommon2 hstar b hb10,
      ?_, hstar⟩
    intro a haC ha12
    refine ⟨(hprof a haC ha12).2.2 (by omega), ?_, ?_⟩
    · intro ha9
      dsimp only
      have hp := (hprof a haC ha12).1
      have hsub : C.neighborFinset a ⊆ G.neighborFinset a := fun u hu =>
        (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
      have hCleG : (∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) ≤
          ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
        (sum_le_sum fun u _ => card_le_card (fun z hz =>
          mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans
          (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
      have h20 := htri20 a haC
      have h2G_even : Even (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) := by
        let L := G.induce (G.neighborSet a)
        have hsum_eq : (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) =
            ∑ u : G.neighborSet a, L.degree u := by
          rw [← sum_attach (G.neighborFinset a)]
          refine sum_bij (fun u _ => (⟨u.val, (G.mem_neighborFinset a u.val).mp u.property⟩ : G.neighborSet a))
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun u _ => ⟨⟨u.val, (G.mem_neighborFinset a u.val).mpr u.property⟩, mem_attach _ _, rfl⟩)
            (fun u _ => ?_)
          rw [← L.card_neighborFinset_eq_degree]
          refine card_bij (fun z hz => (⟨z, (G.mem_neighborFinset a z).mp (mem_filter.mp hz).1⟩ : G.neighborSet a))
            (fun z hz => (L.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
            (fun _ _ _ _ h => Subtype.mk.inj h)
            (fun z hz => ⟨z.val, mem_filter.mpr ⟨(G.mem_neighborFinset a z.val).mpr z.property, (L.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
        rw [hsum_eq, L.sum_degrees_eq_twice_card_edges]
        exact ⟨L.edgeFinset.card, by ring⟩
      obtain ⟨k, hk⟩ := h2G_even
      have h2G20 : ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card = 20 := by omega
      have hr0 : ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card = 0 := by omega
      refine ⟨h2G20, by omega, ?_, by omega⟩
      intro u hu
      have hnot : u ∉ (C.neighborFinset a).filter (fun u => G.degree u < 12) := by
        rw [card_eq_zero.mp hr0]; exact notMem_empty u
      have hge12 : ¬ (G.degree u < 12) := fun hlt => hnot (mem_filter.mpr ⟨hu, hlt⟩)
      have hle12 := hdeg12 u
      omega
    · intro ha8
      dsimp only
      have hp := (hprof a haC ha12).1
      have hsub : C.neighborFinset a ⊆ G.neighborFinset a := fun u hu =>
        (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
      have hCleG : (∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) ≤
          ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
        (sum_le_sum fun u _ => card_le_card (fun z hz =>
          mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans
          (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
      have h20 := htri20 a haC
      refine ⟨by omega, by omega⟩
  · apply hH2 n hn62 (by omega) hH13 hjump G hG4 hdeg12 hfree13 hcol
    exact ⟨C, hCG, hneC, hdeg8, htri20, h2c, hsey, hex12, hmix, hprof, hstar⟩

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H3_R1
