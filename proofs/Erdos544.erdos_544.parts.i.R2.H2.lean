import OMAReductions.R_Erdos544_erdos_544_parts_i_R2

open SimpleGraph

namespace OMA.R_Erdos544_erdos_544_parts_i_R2

private lemma ramsey_three_exists : ∀ l : ℕ, ∃ N : ℕ,
    ∀ C : SimpleGraph (Fin N), (completeGraph (Fin 3)).IsContained C ∨
      (completeGraph (Fin l)).IsContained Cᶜ := by
  intro l
  induction l with
  | zero =>
    refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun {a} => a.elim0⟩⟩⟩
  | succ l ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨(l + 1) + M + 1, fun C => ?_⟩
    classical
    let v : Fin ((l + 1) + M + 1) := 0
    let nbrs : Finset (Fin ((l + 1) + M + 1)) := Finset.univ.filter (fun u => C.Adj v u)
    let nonnbrs : Finset (Fin ((l + 1) + M + 1)) := Finset.univ.filter (fun u => u ≠ v ∧ ¬ C.Adj v u)
    have hpart : nbrs.card + nonnbrs.card + 1 = (l + 1) + M + 1 := by
      have hdisj1 : Disjoint nbrs nonnbrs := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2
      have hdisj2 : Disjoint (nbrs ∪ nonnbrs) {v} := by
        rw [Finset.disjoint_right]
        intro u hu
        rw [Finset.mem_singleton] at hu
        subst u
        simp [nbrs, nonnbrs]
      have hunion : (nbrs ∪ nonnbrs) ∪ {v} = Finset.univ := by
        ext u
        by_cases huv : u = v <;> by_cases hadj : C.Adj v u <;> simp [nbrs, nonnbrs, huv, hadj]
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    by_cases hbig : l + 1 ≤ nbrs.card
    · by_cases hadj_nbr : ∃ x ∈ nbrs, ∃ y ∈ nbrs, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hadj_nbr
        left
        have hvx : C.Adj v x := (Finset.mem_filter.mp hx).2
        have hvy : C.Adj v y := (Finset.mem_filter.mp hy).2
        refine ⟨⟨⟨![v, x, y], ?_⟩, ?_⟩⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          · exact hvx
          · exact hvy
          · exact hvx.symm
          · exact hxy
          · exact hvy.symm
          · exact hxy.symm
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          · exact (hvx.ne hij).elim
          · exact (hvy.ne hij).elim
          · exact (hvx.symm.ne hij).elim
          · exact (hxy.ne hij).elim
          · exact (hvy.symm.ne hij).elim
          · exact (hxy.symm.ne hij).elim
      · push Not at hadj_nbr
        right
        obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hbig
        let e := s.equivFinOfCardEq hs_card
        refine ⟨⟨⟨fun i => (e.symm i).1, ?_⟩, ?_⟩⟩
        · intro i j hij
          have hi : (e.symm i).1 ∈ nbrs := hs_sub (e.symm i).2
          have hj : (e.symm j).1 ∈ nbrs := hs_sub (e.symm j).2
          have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
          exact ⟨hne, hadj_nbr _ hi _ hj⟩
        · intro i j hval
          exact e.symm.injective (Subtype.ext hval)
    · have hM_le : M ≤ nonnbrs.card := by omega
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hM_le
      let e := s.equivFinOfCardEq hs_card
      let C' : SimpleGraph (Fin M) := C.comap (fun i => (e.symm i).1)
      have hinj : Function.Injective (fun i : Fin M => (e.symm i).1) :=
        fun i j h => e.symm.injective (Subtype.ext h)
      rcases hM C' with hC' | hC'
      · rcases hC' with ⟨emb⟩
        left
        refine ⟨⟨⟨fun i => (e.symm (emb i)).1, ?_⟩, ?_⟩⟩
        · intro i j hij
          exact emb.toHom.map_rel hij
        · intro i j h
          exact emb.injective (hinj h)
      · rcases hC' with ⟨emb⟩
        right
        refine ⟨⟨⟨Fin.cons v (fun i => (e.symm (emb i)).1), ?_⟩, ?_⟩⟩
        · intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j' =>
              have hj' : (e.symm (emb j')).1 ∈ nonnbrs := hs_sub (e.symm (emb j')).2
              have hprop := (Finset.mem_filter.mp hj').2
              exact ⟨hprop.1.symm, hprop.2⟩
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              have hi' : (e.symm (emb i')).1 ∈ nonnbrs := hs_sub (e.symm (emb i')).2
              have hprop := (Finset.mem_filter.mp hi').2
              exact ⟨hprop.1, fun h => hprop.2 h.symm⟩
            | succ j' =>
              have hne : i' ≠ j' := fun h => hij (by subst h; rfl)
              have hadj : C'ᶜ.Adj (emb i') (emb j') := emb.toHom.map_rel hne
              have hne_v : (e.symm (emb i')).1 ≠ (e.symm (emb j')).1 :=
                hinj.ne (emb.injective.ne hne)
              exact ⟨hne_v, fun h => hadj.2 h⟩
        · intro i j h
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
              simp at h
              have hj' : (e.symm (emb j')).1 ∈ nonnbrs := hs_sub (e.symm (emb j')).2
              exact ((Finset.mem_filter.mp hj').2.1 h.symm).elim
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              simp at h
              have hi' : (e.symm (emb i')).1 ∈ nonnbrs := hs_sub (e.symm (emb i')).2
              exact ((Finset.mem_filter.mp hi').2.1 h).elim
            | succ j' =>
              simp at h
              exact congrArg Fin.succ (emb.injective h)

private lemma lt_classicalRamsey_of_witness {n k : ℕ} (G : SimpleGraph (Fin n))
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) : n < classicalRamsey 3 k := by
  by_contra hle
  push Not at hle
  set S : Set ℕ := { m : ℕ | ∀ (C : SimpleGraph (Fin m)),
    (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ }
  have hS_ne : S.Nonempty := ramsey_three_exists k
  have hmem : classicalRamsey 3 k ∈ S := Nat.sInf_mem hS_ne
  let C : SimpleGraph (Fin (classicalRamsey 3 k)) := G.comap (Fin.castLE hle)
  have hcast_inj : Function.Injective (Fin.castLE hle) := Fin.castLE_injective hle
  rcases hmem C with hC | hC
  · rcases hC with ⟨emb⟩
    apply h3 (Finset.univ.map ⟨fun i => Fin.castLE hle (emb i),
      fun i j h => emb.injective (hcast_inj h)⟩)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (by subst h; rfl)
      exact emb.toHom.map_rel hij
    · simp
  · rcases hC with ⟨emb⟩
    apply hk (Finset.univ.map ⟨fun i => Fin.castLE hle (emb i),
      fun i j h => emb.injective (hcast_inj h)⟩)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (by subst h; rfl)
      have hadj : Cᶜ.Adj (emb i) (emb j) := emb.toHom.map_rel hij
      exact ⟨hxy, fun h => hadj.2 h⟩
    · simp

private lemma triangle_inl_inl_inr {o r : ℕ} {G : SimpleGraph (Fin o ⊕ Fin r)}
    (htri : G.CliqueFree 3) {x y : Fin o} {a : Fin r}
    (hxy : G.Adj (.inl x) (.inl y)) (hxa : G.Adj (.inl x) (.inr a)) (hya : G.Adj (.inl y) (.inr a)) :
    False := by
  have hne : (.inl x : Fin o ⊕ Fin r) ≠ .inl y := hxy.ne
  apply htri ({.inl x, .inl y, .inr a} : Finset (Fin o ⊕ Fin r))
  refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, hne, Sum.inl_ne_inr, Sum.inl_ne_inr, rfl⟩⟩
  intro p hp q hq hpq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (hpq rfl).elim
  · exact hxy
  · exact hxa
  · exact hxy.symm
  · exact (hpq rfl).elim
  · exact hya
  · exact hxa.symm
  · exact hya.symm
  · exact (hpq rfl).elim

end OMA.R_Erdos544_erdos_544_parts_i_R2

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2.H2 := by
  intro k o r G htri hsmall hind hsep
  let V' := Fin o ⊕ (Fin (r + 1) ⊕ Fin (r + 1))
  let conn (x : Fin o) (i : Fin (r + 1)) : Prop :=
    ∃ hi : (i : ℕ) < r, G.Adj (.inl x) (.inr ⟨i, hi⟩)
  let adj' : V' → V' → Prop
    | .inl x, .inl y => G.Adj (.inl x) (.inl y)
    | .inl x, .inr (.inl i) => conn x i
    | .inl x, .inr (.inr j) => conn x j
    | .inr (.inl i), .inl x => conn x i
    | .inr (.inr j), .inl x => conn x j
    | .inr (.inl i), .inr (.inr j) => i ≠ j ∨ ((i : ℕ) = r ∧ (j : ℕ) = r)
    | .inr (.inr j), .inr (.inl i) => i ≠ j ∨ ((i : ℕ) = r ∧ (j : ℕ) = r)
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inr _), .inr (.inr _) => False
  let G' : SimpleGraph V' :=
    { Adj := adj'
      symm := ⟨by
        intro u v h
        rcases u with x | (i | j) <;> rcases v with y | (i' | j') <;>
          simp only [adj'] at h ⊢ <;> first | exact h.symm | exact h⟩
      loopless := ⟨by
        intro u h
        rcases u with x | (i | j) <;> simp only [adj'] at h <;>
          exact G.loopless.irrefl (.inl x) h⟩ }
  have hG'_tri : G'.CliqueFree 3 := by
    have tri_o_A_B : ∀ (x : Fin o) (i j : Fin (r + 1)),
        conn x i → conn x j → (i ≠ j ∨ ((i : ℕ) = r ∧ (j : ℕ) = r)) → False := by
      rintro x i j ⟨hi, hxi⟩ ⟨hj, hxj⟩ (hne | ⟨hir, _⟩)
      · have heq : (⟨↑i, hi⟩ : Fin r) = ⟨↑j, hj⟩ := hsep x _ _ hxi hxj
        exact hne (Fin.ext (Fin.mk.inj heq))
      · omega
    intro t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have hcl := ht.isClique
    have hadj_uv : G'.Adj u v := hcl (by simp) (by simp) huv
    have hadj_uw : G'.Adj u w := hcl (by simp) (by simp) huw
    have hadj_vw : G'.Adj v w := hcl (by simp) (by simp) hvw
    rcases u with x | (i₁ | j₁) <;> rcases v with y | (i₂ | j₂) <;> rcases w with z | (i₃ | j₃) <;>
      simp only [G', adj'] at hadj_uv hadj_uw hadj_vw <;>
      try contradiction
    · have hxy : (.inl x : Fin o ⊕ Fin r) ≠ .inl y := hadj_uv.ne
      have hxz : (.inl x : Fin o ⊕ Fin r) ≠ .inl z := hadj_uw.ne
      have hyz : (.inl y : Fin o ⊕ Fin r) ≠ .inl z := hadj_vw.ne
      apply htri ({.inl x, .inl y, .inl z} : Finset (Fin o ⊕ Fin r))
      refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hadj_uv
      · exact hadj_uw
      · exact hadj_uv.symm
      · exact (hpq rfl).elim
      · exact hadj_vw
      · exact hadj_uw.symm
      · exact hadj_vw.symm
      · exact (hpq rfl).elim
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_uv hadj_uw.2 hadj_vw.2
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_uv hadj_uw.2 hadj_vw.2
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_uw hadj_uv.2 hadj_vw.2
    · exact tri_o_A_B x i₂ j₃ hadj_uv hadj_uw hadj_vw
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_uw hadj_uv.2 hadj_vw.2
    · exact tri_o_A_B x i₃ j₂ hadj_uw hadj_uv hadj_vw
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_vw hadj_uv.2 hadj_uw.2
    · exact tri_o_A_B y i₁ j₃ hadj_uv hadj_vw hadj_uw
    · exact tri_o_A_B z i₁ j₂ hadj_uw hadj_vw hadj_uv
    · exact OMA.R_Erdos544_erdos_544_parts_i_R2.triangle_inl_inl_inr htri
        hadj_vw hadj_uv.2 hadj_uw.2
    · exact tri_o_A_B y i₃ j₁ hadj_vw hadj_uv hadj_uw
    · exact tri_o_A_B z i₂ j₁ hadj_vw hadj_uw hadj_uv
  have hG'_ind : G'ᶜ.CliqueFree (k + 1) := by
    intro s hs
    classical
    let s₀ : Finset (Fin o) := s.preimage Sum.inl (Sum.inl_injective.injOn)
    let sA : Finset (Fin (r + 1)) :=
      s.preimage (fun i => Sum.inr (Sum.inl i)) ((Sum.inr_injective.comp Sum.inl_injective).injOn)
    let sB : Finset (Fin (r + 1)) :=
      s.preimage (fun j => Sum.inr (Sum.inr j)) ((Sum.inr_injective.comp Sum.inr_injective).injOn)
    have hs_card : s.card = s₀.card + sA.card + sB.card := by
      have h0 : s₀.image Sum.inl = s.filter (fun v => ∃ x, v = Sum.inl x) := by
        ext v; simp [s₀, Finset.mem_image, Finset.mem_preimage]; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x, rfl⟩
        · rintro ⟨hv, x, rfl⟩; exact ⟨x, hv, rfl⟩
      have hA : sA.image (fun i => Sum.inr (Sum.inl i)) =
          s.filter (fun v => ∃ i, v = Sum.inr (Sum.inl i)) := by
        ext v; simp [sA, Finset.mem_image, Finset.mem_preimage]; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
        · rintro ⟨hv, i, rfl⟩; exact ⟨i, hv, rfl⟩
      have hB : sB.image (fun j => Sum.inr (Sum.inr j)) =
          s.filter (fun v => ∃ j, v = Sum.inr (Sum.inr j)) := by
        ext v; simp [sB, Finset.mem_image, Finset.mem_preimage]; constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩
        · rintro ⟨hv, j, rfl⟩; exact ⟨j, hv, rfl⟩
      have hunion : s = s₀.image Sum.inl ∪
          (sA.image (fun i => Sum.inr (Sum.inl i)) ∪ sB.image (fun j => Sum.inr (Sum.inr j))) := by
        ext v; rw [Finset.mem_union, Finset.mem_union, h0, hA, hB]
        rcases v with x | (i | j) <;> simp
      have hd1 : Disjoint (s₀.image Sum.inl)
          (sA.image (fun i => Sum.inr (Sum.inl i)) ∪ sB.image (fun j => Sum.inr (Sum.inr j))) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [h0] at hv1
        rw [Finset.mem_union, hA, hB] at hv2
        obtain ⟨_, x, rfl⟩ := Finset.mem_filter.mp hv1
        rcases hv2 with hv2 | hv2
        · obtain ⟨_, i, h⟩ := Finset.mem_filter.mp hv2; cases h
        · obtain ⟨_, j, h⟩ := Finset.mem_filter.mp hv2; cases h
      have hd2 : Disjoint (sA.image (fun i => (Sum.inr (Sum.inl i) : V')))
          (sB.image (fun j => (Sum.inr (Sum.inr j) : V'))) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [hA] at hv1; rw [hB] at hv2
        obtain ⟨_, i, rfl⟩ := Finset.mem_filter.mp hv1
        obtain ⟨_, j, h⟩ := Finset.mem_filter.mp hv2
        cases h
      have hinjA : Function.Injective (fun i : Fin (r + 1) => (Sum.inr (Sum.inl i) : V')) :=
        Sum.inr_injective.comp Sum.inl_injective
      have hinjB : Function.Injective (fun j : Fin (r + 1) => (Sum.inr (Sum.inr j) : V')) :=
        Sum.inr_injective.comp Sum.inr_injective
      conv_lhs => rw [hunion]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_image_of_injective s₀ Sum.inl_injective,
        Finset.card_image_of_injective sA hinjA,
        Finset.card_image_of_injective sB hinjB]
      ring
    let U : Finset (Fin r) := Finset.univ.filter (fun a => ∀ x ∈ s₀, ¬ G.Adj (.inl x) (.inr a))
    have hU_lt : s₀.card + U.card < k := by
      by_contra hge
      push Not at hge
      let T : Finset (Fin o ⊕ Fin r) := s₀.image Sum.inl ∪ U.image Sum.inr
      have hT_card : T.card = s₀.card + U.card := by
        have hd : Disjoint (s₀.image Sum.inl) (U.image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨a, _, h⟩ := Finset.mem_image.mp hv2
          cases h
        rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq (hT_card ▸ hge)
      apply hsmall T'
      refine ⟨?_, hT'_card⟩
      intro p hp q hq hpq
      have hpT := hT'_sub hp
      have hqT := hT'_sub hq
      refine ⟨hpq, ?_⟩
      simp only [T, Finset.mem_union, Finset.mem_image] at hpT hqT
      rcases hpT with ⟨x, hx, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hqT with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩
      · have hxy : (.inl x : V') ≠ .inl y := fun h => hpq (by cases h; rfl)
        have hx' : (.inl x : V') ∈ s := Finset.mem_preimage.mp hx
        have hy' : (.inl y : V') ∈ s := Finset.mem_preimage.mp hy
        exact (hs.isClique hx' hy' hxy).2
      · exact (Finset.mem_filter.mp hb).2 x hx
      · exact fun h => (Finset.mem_filter.mp ha).2 y hy h.symm
      · exact hind a b
    have hsA_le : sA.card ≤ U.card + 1 := by
      let sA_lt := sA.filter (fun i : Fin (r + 1) => i.1 < r)
      have hsA_split : sA.card ≤ sA_lt.card + 1 := by
        have hsub : sA ⊆ sA_lt ∪ {Fin.last r} := by
          intro i hi
          by_cases h : i.1 < r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext (by rw [Fin.val_last]; omega)))
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) |>.trans (by simp)
      have hsA_lt_le : sA_lt.card ≤ U.card := by
        have hsub : sA_lt.image Fin.val ⊆ U.image Fin.val := by
          intro n hn
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
          have hi' := Finset.mem_filter.mp hi
          refine Finset.mem_image.mpr ⟨⟨i.1, hi'.2⟩, ?_, rfl⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx hadj
          have hx' : (.inl x : V') ∈ s := Finset.mem_preimage.mp hx
          have hi_s : (.inr (.inl i) : V') ∈ s := by simpa [sA] using hi'.1
          exact (hs.isClique hx' hi_s Sum.inl_ne_inr).2 ⟨hi'.2, hadj⟩
        rw [← Finset.card_image_of_injective sA_lt Fin.val_injective,
          ← Finset.card_image_of_injective U Fin.val_injective]
        exact Finset.card_le_card hsub
      omega
    have hsB_le : sB.card ≤ U.card + 1 := by
      let sB_lt := sB.filter (fun j : Fin (r + 1) => j.1 < r)
      have hsB_split : sB.card ≤ sB_lt.card + 1 := by
        have hsub : sB ⊆ sB_lt ∪ {Fin.last r} := by
          intro j hj
          by_cases h : j.1 < r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext (by rw [Fin.val_last]; omega)))
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) |>.trans (by simp)
      have hsB_lt_le : sB_lt.card ≤ U.card := by
        have hsub : sB_lt.image Fin.val ⊆ U.image Fin.val := by
          intro n hn
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
          have hj' := Finset.mem_filter.mp hj
          refine Finset.mem_image.mpr ⟨⟨j.1, hj'.2⟩, ?_, rfl⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx hadj
          have hx' : (.inl x : V') ∈ s := Finset.mem_preimage.mp hx
          have hj_s : (.inr (.inr j) : V') ∈ s := by simpa [sB] using hj'.1
          exact (hs.isClique hx' hj_s Sum.inl_ne_inr).2 ⟨hj'.2, hadj⟩
        rw [← Finset.card_image_of_injective sB_lt Fin.val_injective,
          ← Finset.card_image_of_injective U Fin.val_injective]
        exact Finset.card_le_card hsub
      omega
    by_cases hA_ne : sA.Nonempty
    · by_cases hB_ne : sB.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hA_ne
        obtain ⟨j₀, hj₀⟩ := hB_ne
        have hi₀_s : (.inr (.inl i₀) : V') ∈ s := by simpa [sA] using hi₀
        have hj₀_s : (.inr (.inr j₀) : V') ∈ s := by simpa [sB] using hj₀
        have hadj0 : ¬ G'.Adj (.inr (.inl i₀)) (.inr (.inr j₀)) :=
          (hs.isClique hi₀_s hj₀_s (fun h => by cases h)).2
        simp only [G', adj', not_or, not_and] at hadj0
        have hij0 : i₀ = j₀ := not_ne_iff.mp hadj0.1
        have hi0_lt : i₀.1 < r := by
          have := hadj0.2
          omega
        have hsA_1 : sA = {i₀} := by
          ext i
          refine ⟨fun hi => ?_, fun hi => by rw [Finset.mem_singleton.mp hi]; exact hi₀⟩
          have hi_s : (.inr (.inl i) : V') ∈ s := by simpa [sA] using hi
          have hadj : ¬ G'.Adj (.inr (.inl i)) (.inr (.inr j₀)) :=
            (hs.isClique hi_s hj₀_s (fun h => by cases h)).2
          simp only [G', adj', not_or] at hadj
          exact Finset.mem_singleton.mpr ((not_ne_iff.mp hadj.1).trans hij0.symm)
        have hsB_1 : sB = {j₀} := by
          ext j
          refine ⟨fun hj => ?_, fun hj => by rw [Finset.mem_singleton.mp hj]; exact hj₀⟩
          have hj_s : (.inr (.inr j) : V') ∈ s := by simpa [sB] using hj
          have hadj : ¬ G'.Adj (.inr (.inl i₀)) (.inr (.inr j)) :=
            (hs.isClique hi₀_s hj_s (fun h => by cases h)).2
          simp only [G', adj', not_or] at hadj
          exact Finset.mem_singleton.mpr ((not_ne_iff.mp hadj.1).symm.trans hij0)
        have hU_ge1 : 1 ≤ U.card := by
          refine Finset.card_pos.mpr ⟨⟨i₀.1, hi0_lt⟩, ?_⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx hadj
          have hx' : (.inl x : V') ∈ s := Finset.mem_preimage.mp hx
          exact (hs.isClique hx' hi₀_s Sum.inl_ne_inr).2 ⟨hi0_lt, hadj⟩
        have hcA : sA.card = 1 := by rw [hsA_1, Finset.card_singleton]
        have hcB : sB.card = 1 := by rw [hsB_1, Finset.card_singleton]
        have htot : s.card = k + 1 := hs.card_eq
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
        have hcB : sB.card = 0 := by rw [hB_ne, Finset.card_empty]
        have htot : s.card = k + 1 := hs.card_eq
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hA_ne
      have hcA : sA.card = 0 := by rw [hA_ne, Finset.card_empty]
      have htot : s.card = k + 1 := hs.card_eq
      omega
  have hcard : Fintype.card V' = o + 2 * r + 2 := by
    simp [V', Fintype.card_sum, Fintype.card_fin]
    omega
  let e : V' ≃ Fin (o + 2 * r + 2) := Fintype.equivFinOfCardEq hcard
  let G'' : SimpleGraph (Fin (o + 2 * r + 2)) := G'.comap e.symm
  apply OMA.R_Erdos544_erdos_544_parts_i_R2.lt_classicalRamsey_of_witness G''
  · intro t ht
    apply hG'_tri (t.map e.symm.toEmbedding)
    refine ⟨?_, by simp [ht.card_eq]⟩
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact ht.isClique hx hy (fun h => huv (by subst h; rfl))
  · intro t ht
    apply hG'_ind (t.map e.symm.toEmbedding)
    refine ⟨?_, by simp [ht.card_eq]⟩
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (by subst h; rfl)
    exact ⟨huv, fun h => (ht.isClique hx hy hxy).2 h⟩
