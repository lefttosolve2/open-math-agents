import OMAStatements.S_mo_432230
import Mathlib

open OMA.S_mo_432230

namespace HB432230

open SimpleGraph Finset

lemma tree_uniq {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a c w : V} (hac : G.Adj a c)
    (haw : G.Adj a w) (W : G.Walk c w) (ha : a ∉ W.support) : c = w := by
  classical
  have hB := W.bypass_isPath
  have hB' : a ∉ W.bypass.support := fun h => ha (W.support_bypass_subset_support h)
  have P1 : (Walk.cons hac W.bypass).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hB, hB'⟩
  have P2 : (Walk.cons haw Walk.nil : G.Walk a w).IsPath := by
    rw [Walk.cons_isPath_iff]
    simp [haw.ne]
  have := hG.path_unique ⟨_, P1⟩ ⟨_, P2⟩
  have hl := congrArg (fun p : G.Path a w => p.1.length) this
  simp only [Walk.length_cons, Walk.length_nil] at hl
  exact Walk.eq_of_length_eq_zero (p := W.bypass) (by omega)

variable {V : Type*} [Fintype V]

lemma mem_sn {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) :
    v ∈ spineNeighborhood p ↔ v ∈ p.support ∨ ∃ u ∈ p.support, G.Adj u v := by
  unfold spineNeighborhood
  simp

lemma key [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card + p.support.toFinset.card =
      2 + ∑ v ∈ p.support.toFinset, G.degree v := by
  induction p with
  | nil =>
    rename_i a
    have e : spineNeighborhood (Walk.nil : G.Walk a a) = insert a (G.neighborFinset a) := by
      ext v
      simp [mem_sn, mem_neighborFinset, eq_comm]
    rw [e, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
    simp
    omega
  | cons h q ih =>
    rename_i a c b
    rw [Walk.cons_isPath_iff] at hp
    have e : spineNeighborhood (Walk.cons h q) = insert a (G.neighborFinset a) ∪ spineNeighborhood q := by
      ext v
      simp only [mem_sn, Walk.support_cons, List.mem_cons, mem_union, mem_insert, mem_neighborFinset,
        exists_eq_or_imp]
      tauto
    have i : insert a (G.neighborFinset a) ∩ spineNeighborhood q = {a, c} := by
      ext w
      simp only [mem_inter, mem_insert, mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hw | hw, hwq⟩
        · exact Or.inl hw
        · right
          by_cases hwa : w = a
          · exact absurd hwa (G.ne_of_adj hw).symm
          rw [mem_sn] at hwq
          rcases hwq with hwq | ⟨u, hu, huw⟩
          · refine tree_uniq hG h hw (q.takeUntil w hwq) (fun ha => hp.2 ?_) |>.symm
            exact q.support_takeUntil_subset_support hwq ha
          · refine tree_uniq hG h hw ((q.takeUntil u hu).concat huw) (fun ha => ?_) |>.symm
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | ha
            · exact hp.2 (q.support_takeUntil_subset_support hu ha)
            · exact hwa ha.symm
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rw [mem_sn]
          exact Or.inr ⟨_, q.start_mem_support, h.symm⟩
        · refine ⟨Or.inr h, ?_⟩
          rw [mem_sn]
          exact Or.inl q.start_mem_support
    have hu := card_union_add_card_inter (insert a (G.neighborFinset a)) (spineNeighborhood q)
    rw [← e, i, card_pair (G.ne_of_adj h),
      card_insert_of_notMem (show a ∉ G.neighborFinset a by simp), card_neighborFinset_eq_degree] at hu
    have ih' := ih hp.1
    rw [Walk.support_cons, List.toFinset_cons, card_insert_of_notMem (by simpa using hp.2),
      sum_insert (by simpa using hp.2)]
    omega

lemma conn {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (G.induce (spineNeighborhood p : Set V)).Connected := by
  apply induce_connected_of_patches a (by rw [mem_coe, mem_sn]; exact Or.inl p.start_mem_support)
  intro v hv
  rw [mem_coe, mem_sn] at hv
  rcases hv with hv | ⟨u, hu, huv⟩
  · refine ⟨{x | x ∈ p.support}, ?_, p.start_mem_support, hv,
      p.connected_induce_support.preconnected _ _⟩
    intro x hx
    rw [mem_coe, mem_sn]
    exact Or.inl hx
  · refine ⟨{x | x ∈ p.support} ∪ {u, v}, ?_, Or.inl p.start_mem_support, Or.inr (by simp),
      (induce_union_connected p.connected_induce_support.preconnected
        (induce_pair_connected_of_adj huv).preconnected ⟨u, hu, by simp⟩).preconnected _ _⟩
    intro x hx
    rw [mem_coe, mem_sn]
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | rfl | rfl
    · exact Or.inl hx
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, huv⟩

lemma cat {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsCaterpillarSet G (spineNeighborhood p) :=
  ⟨⟨conn p, hG.induce _⟩, a, b, p, hp, fun v hv => (mem_sn p v).2 (Or.inl hv), subset_refl _⟩

lemma pw_eq {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ [DecidableEq V], pathWeight G p.support.toFinset = (spineNeighborhood p).card := by
  intro _
  classical
  have := key hG p hp
  unfold pathWeight
  convert (show 2 + ∑ v ∈ p.support.toFinset, G.degree v - p.support.toFinset.card =
    (spineNeighborhood p).card by omega)

lemma catEq {G : SimpleGraph V} (hG : G.IsTree) : caterpillarDistance G = weightedPathFormula G := by
  classical
  unfold caterpillarDistance weightedPathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨-, a, b, p, hp, -, hsub⟩ := hs
    calc s.card ≤ (spineNeighborhood p).card := card_le_card hsub
      _ = pathWeight G p.support.toFinset := (pw_eq hG.IsAcyclic p hp).symm
      _ ≤ _ := le_sup (by simp only [mem_filter, mem_univ, true_and]; exact ⟨a, b, p, hp, rfl⟩)
  · apply Finset.sup_le
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨a, b, p, hp, rfl⟩ := hs
    rw [pw_eq hG.IsAcyclic p hp]
    exact le_sup (by simp only [mem_filter, mem_univ, true_and]; exact cat hG.IsAcyclic p hp)

lemma deg_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (v : V)
    {i1 : Fintype (G.neighborSet v)} {i2 : Fintype (G'.neighborSet (φ v))} :
    G'.degree (φ v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  symm
  exact Fintype.card_congr (φ.toEquiv.subtypeEquiv (fun w => by
    simp only [mem_neighborSet]
    exact (φ.map_adj_iff).symm))

lemma pw_map {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (s : Finset V) : pathWeight G' (s.map φ.toEquiv.toEmbedding) = pathWeight G s := by
  unfold pathWeight
  rw [card_map, sum_map]
  congr 2
  apply sum_congr rfl
  intro v _
  exact deg_iso φ v

lemma supp_map {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') {a b : V} (p : G.Walk a b) :
    (p.map φ.toHom).support.toFinset = p.support.toFinset.map φ.toEquiv.toEmbedding := by
  ext x
  simp only [List.mem_toFinset, Walk.support_map, List.mem_map, mem_map_equiv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    exact φ.symm_apply_apply y
  · intro h
    exact ⟨_, h, by simp⟩

lemma wpf_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') : weightedPathFormula G = weightedPathFormula G' := by
  classical
  unfold weightedPathFormula
  rw [Fintype.card_congr φ.toEquiv]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨a, b, p, hp, rfl⟩ := hs
    rw [← pw_map φ, ← supp_map φ p]
    exact le_sup (by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨φ a, φ b, p.map φ.toHom, Walk.map_isPath_of_injective φ.injective hp, rfl⟩)
  · apply Finset.sup_le
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨a, b, p, hp, rfl⟩ := hs
    rw [← pw_map φ.symm, ← supp_map φ.symm p]
    exact le_sup (by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨φ.symm a, φ.symm b, p.map φ.symm.toHom,
        Walk.map_isPath_of_injective φ.symm.injective hp, rfl⟩)

lemma delete_eq {n : ℕ} (T : LabelledTree n) :
    deletion (Quotient.mk'' T : FreeTree n) = weightedPathFormula T.val := by
  unfold deletion
  have h := Quotient.mk_out' (s₁ := MulAction.orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨σ, hσ⟩ := h
  rw [catEq (Quotient.out (Quotient.mk'' T : FreeTree n)).property, ← hσ]
  exact wpf_iso (SimpleGraph.Iso.comap σ.symm T.val)

lemma aut_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    automorphisms (σ • T) = automorphisms T := by
  unfold automorphisms
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.card_map_of_injective (MulAut.conj σ).injective

lemma fiber_sum {n : ℕ} {i : Fintype (LabelledTree n)} [DecidableEq (FreeTree n)] (t : FreeTree n) :
    ∑ T ∈ univ.filter (fun T : LabelledTree n => (Quotient.mk'' T : FreeTree n) = t),
      (automorphisms T : ℚ) = (n.factorial : ℚ) := by
  classical
  set x := Quotient.out t with hx
  have hfib : ∀ T : LabelledTree n, (Quotient.mk'' T : FreeTree n) = t ↔
      T ∈ MulAction.orbit (Equiv.Perm (Fin n)) x := by
    intro T
    rw [← MulAction.orbitRel_apply, ← Quotient.out_eq' t, Quotient.eq'']
  have hsum : ∀ T ∈ univ.filter (fun T : LabelledTree n => (Quotient.mk'' T : FreeTree n) = t),
      (automorphisms T : ℚ) = automorphisms x := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and, hfib] at hT
    obtain ⟨σ, rfl⟩ := hT
    rw [aut_eq]
  rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun T : LabelledTree n => (Quotient.mk'' T : FreeTree n) = t)).card =
      (MulAction.orbit (Equiv.Perm (Fin n)) x).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext T
    simp [hfib]
  rw [hcard, ← MulAction.index_stabilizer]
  have := Subgroup.card_mul_index (MulAction.stabilizer (Equiv.Perm (Fin n)) x)
  rw [Nat.card_perm, Nat.card_fin] at this
  unfold automorphisms
  rw [← this]
  push_cast
  ring

lemma wsum {n : ℕ} {i : Fintype (LabelledTree n)} {j : Fintype (FreeTree n)} (F : FreeTree n → ℚ) :
    ∑ T : LabelledTree n, (automorphisms T : ℚ) * F (Quotient.mk'' T) =
      ∑ t : FreeTree n, (n.factorial : ℚ) * F t := by
  classical
  rw [← sum_fiberwise univ (fun T : LabelledTree n => (Quotient.mk'' T : FreeTree n))]
  apply sum_congr rfl
  intro t _
  rw [← fiber_sum t, sum_mul]
  apply sum_congr rfl
  intro T hT
  simp only [mem_filter, mem_univ, true_and] at hT
  rw [hT]

lemma final_eq {n : ℕ} {i : Fintype (LabelledTree n)} {j : Fintype (FreeTree n)}
    (F G : FreeTree n → ℚ) :
    (∑ T : LabelledTree n, (automorphisms T : ℚ) * F (Quotient.mk'' T)) /
      (∑ T : LabelledTree n, (automorphisms T : ℚ) * G (Quotient.mk'' T)) =
    (∑ t, F t) / (∑ t, G t) := by
  rw [wsum, wsum, ← mul_sum, ← mul_sum, mul_div_mul_left _ _ (by positivity)]

end HB432230

open HB432230 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  intro n _ b
  classical
  unfold freeMean weightedMean
  simp only [← delete_eq]
  rw [sum_filter, sum_filter, sum_filter, card_filter, Nat.cast_sum]
  have hL : ∀ T : LabelledTree n, (if b = false ∨ 0 < deletion (Quotient.mk'' T : FreeTree n) then
      (automorphisms T : ℚ) * (deletion (Quotient.mk'' T : FreeTree n) : ℚ) else 0) =
      automorphisms T * (if b = false ∨ 0 < deletion (Quotient.mk'' T : FreeTree n) then
      (deletion (Quotient.mk'' T : FreeTree n) : ℚ) else 0) := fun T => by split_ifs <;> simp
  have hL2 : ∀ T : LabelledTree n, (if b = false ∨ 0 < deletion (Quotient.mk'' T : FreeTree n) then
      (automorphisms T : ℚ) else 0) =
      automorphisms T * (if b = false ∨ 0 < deletion (Quotient.mk'' T : FreeTree n) then
      (1 : ℚ) else 0) := fun T => by split_ifs <;> simp
  simp only [hL, hL2]
  rw [final_eq (fun t => if b = false ∨ 0 < deletion t then (deletion t : ℚ) else 0)
    (fun t => if b = false ∨ 0 < deletion t then (1 : ℚ) else 0)]
  push_cast
  rfl
