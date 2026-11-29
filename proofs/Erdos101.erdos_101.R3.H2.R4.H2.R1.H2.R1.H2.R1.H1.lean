import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1

/-! Extract a rectangle by taking independent subsets in the row and column conflict graphs. -/
open EuclideanGeometry
open scoped Classical

private lemma free_subset {α : Type*} [DecidableEq α] (k s : ℕ) (w : α → Finset α)
    (S : Finset α) (hw : ∀ x ∈ S, (w x).card ≤ k ∧ x ∉ w x)
    (hn : s * (2*k+1) ≤ S.card) :
    ∃ T ⊆ S, T.card = s ∧ ∀ x ∈ T, Disjoint T (w x) := by
  classical
  induction s generalizing S with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ s ih =>
    let incoming := fun x => S.filter (fun y => x ∈ w y)
    have hsum : (∑ x ∈ S, (incoming x).card) ≤ S.card * k := by
      calc
        _ = ∑ y ∈ S, (S.filter (fun x => x ∈ w y)).card := by
          simp only [incoming, Finset.card_filter]
          rw [Finset.sum_comm]
        _ ≤ ∑ _y ∈ S, k := Finset.sum_le_sum fun y hy =>
          (Finset.card_le_card (show S.filter (fun x => x ∈ w y) ⊆ w y from
            fun x hx => (Finset.mem_filter.mp hx).2)).trans (hw y hy).1
        _ = _ := by simp
    have hpos : 0 < S.card := by rw [Nat.succ_mul] at hn; omega
    obtain ⟨x,hx,hsmall⟩ : ∃ x ∈ S, (incoming x).card ≤ k := by
      by_contra! h
      have hh := Finset.sum_le_sum (s := S) (f := fun _ => k+1) (g := fun x => (incoming x).card) h
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_add, Nat.mul_one] at hh
      omega
    let bad := insert x (w x ∪ incoming x)
    have hb : bad.card ≤ 2*k+1 := by
      have h₁ := Finset.card_insert_le x (w x ∪ incoming x)
      have h₂ := Finset.card_union_le (w x) (incoming x)
      have := (hw x hx).1
      dsimp [bad]
      omega
    have hrem : s*(2*k+1) ≤ (S \ bad).card := by
      have := Finset.le_card_sdiff bad S
      rw [Nat.succ_mul] at hn
      omega
    obtain ⟨T,hT,hc,ht⟩ := ih (S \ bad) (fun y hy => hw y (Finset.mem_sdiff.mp hy).1) hrem
    have good : ∀ y ∈ T, y ≠ x ∧ y ∉ w x ∧ x ∉ w y := by
      intro y hy
      have ⟨hys, hbad⟩ := Finset.mem_sdiff.mp (hT hy)
      simpa [bad, incoming, hys] using hbad
    have hxT : x ∉ T := fun h => (good x h).1 rfl
    refine ⟨insert x T, Finset.insert_subset hx (hT.trans Finset.sdiff_subset),
      by simp [hxT,hc], ?_⟩
    intro y hy
    apply Finset.disjoint_left.mpr
    intro z hz
    rcases Finset.mem_insert.mp hy with e | hyT
    · subst y
      rcases Finset.mem_insert.mp hz with e | hzT
      · subst z
        exact (hw x hx).2
      · exact (good z hzT).2.1
    · rcases Finset.mem_insert.mp hz with e | hzT
      · subst z
        exact (good y hyT).2.2
      · exact Finset.disjoint_left.mp (ht y hyT) hzT

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro s
  by_cases hs : s = 0
  · subst s
    refine ⟨0, ?_⟩
    intros
    exact ⟨∅, by simp, ∅, by simp, ∅, by simp, by simp⟩
  let n := s*5
  let m := s*(2*(s*2)+1)
  refine ⟨max n (2^n*m+1), ?_⟩
  intro V B hVB f g hfg hp hg A hA C hC _ ha hc edges
  obtain ⟨S,hSA,hSn⟩ := Finset.exists_subset_card_eq ((le_max_left _ _).trans ha)
  have wit : ∀ a ∈ S, ∀ b ∈ C, ∃ W : Finset ℝ², W.card ≤ 2 ∧ a ∉ W ∧ b ∉ W ∧
      ∃ p ∈ V, f p = line[ℝ,a,b] ∧ ∃ u ∈ W, ∃ v ∈ W, u ∈ B ∧ v ∈ B ∧ u ≠ v ∧
        g p = line[ℝ,u,v] := by
    intro a has b hbc
    obtain ⟨p,hpv,hpf⟩ := Finset.mem_image.mp (edges a (hSA has) b hbc)
    obtain ⟨u,hu,v,hv,huv,hpg⟩ := hg _ (Finset.mem_image_of_mem g hpv)
    have avoid (x : ℝ²) (hx : x ∈ B) (hl : x ∈ line[ℝ,a,b]) : x ∉ ({u,v} : Finset ℝ²) := by
      intro h
      have hpl := hpf ▸ (hp p hpv).1
      have hpq := hpg ▸ (hp p hpv).2
      have hne : p ≠ x := fun e => Finset.disjoint_left.mp hVB hpv (e ▸ hx)
      have hxq : x ∈ line[ℝ,u,v] := by
        rcases Finset.mem_insert.mp h with rfl | h
        · exact left_mem_affineSpan_pair _ _ _
        · rw [Finset.mem_singleton.mp h]
          exact right_mem_affineSpan_pair _ _ _
      have he := (affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hl hne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hpq hxq hne)
      exact Finset.disjoint_left.mp hfg (Finset.mem_image_of_mem f hpv)
        ((hpf.trans (he.trans hpg.symm)).symm ▸ Finset.mem_image_of_mem g hpv)
    refine ⟨{u,v}, by simp [huv], avoid a (hA (hSA has)) (left_mem_affineSpan_pair _ _ _),
      avoid b (hC hbc) (right_mem_affineSpan_pair _ _ _), p,hpv,hpf,u,by simp,v,by simp,hu,hv,huv,hpg⟩
  choose! W hW using wit
  have row : ∀ b ∈ C, ∃ X ⊆ S, X.card = s ∧ ∀ a ∈ X, Disjoint X (W a b) := by
    intro b hb
    exact free_subset 2 s (fun a => W a b) S
      (fun a h => ⟨(hW a h b hb).1,(hW a h b hb).2.1⟩) (by simpa [hSn,n])
  choose! rows hr using row
  have hcnt : S.powerset.card * m ≤ C.card := by
    rw [Finset.card_powerset,hSn]
    omega
  obtain ⟨X,hXS,hF⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun b hb => Finset.mem_powerset.mpr (hr b hb).1) S.powerset_nonempty hcnt
  let F := C.filter (fun b => rows b = X)
  have hFpos : F.Nonempty := by
    have hm : 0 < m := Nat.mul_pos (Nat.pos_of_ne_zero hs) (Nat.succ_pos _)
    exact Finset.card_pos.mp (hm.trans_le hF)
  obtain ⟨b₀,hb₀⟩ := hFpos
  have facts (b) (hb : b ∈ F) : X.card = s ∧ ∀ a ∈ X, Disjoint X (W a b) := by
    obtain ⟨hbc,he⟩ := Finset.mem_filter.mp hb
    simpa [← he] using (hr b hbc).2
  have hx := (facts b₀ hb₀).1
  let U := fun b => X.biUnion (fun a => W a b)
  have hsub := Finset.mem_powerset.mp hXS
  obtain ⟨Y,hY,hy,hfree⟩ := free_subset (s*2) s U F (by
    intro b hb
    have hbc := (Finset.mem_filter.mp hb).1
    constructor
    · rw [← hx]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun a ha => (hW a (hsub ha) b hbc).1
    · intro h
      obtain ⟨a,ha,hw⟩ := Finset.mem_biUnion.mp h
      exact (hW a (hsub ha) b hbc).2.2.1 hw) hF
  refine ⟨X,hsub.trans hSA,Y,hY.trans (Finset.filter_subset _ _),B \ (X ∪ Y),
    Finset.sdiff_subset, ?_,hx.ge,hy.ge,?_⟩
  · exact Finset.disjoint_left.mpr fun x h h' => (Finset.mem_sdiff.mp h').2 h
  intro a ha b hb
  obtain ⟨p,hp,he,u,hu,v,hv,huB,hvB,huv,hg⟩ :=
    (hW a (hsub ha) b (Finset.mem_filter.mp (hY hb)).1).2.2.2
  have keep (z) (hz : z ∈ W a b) (hB : z ∈ B) : z ∈ B \ (X ∪ Y) := by
    refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp ((facts b (hY hb)).2 a ha) h hz
    · exact Finset.disjoint_left.mp (hfree b hb) h (Finset.mem_biUnion.mpr ⟨a,ha,hz⟩)
  exact ⟨p,hp,he,u,keep u hu huB,v,keep v hv hvB,huv,hg⟩
