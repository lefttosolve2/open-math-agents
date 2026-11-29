import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1
import Mathlib

namespace OMA.Proof_Erdos101_R7_ThreeCuts

open scoped Classical

private def buildBlocksGo (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) :
    List ℝ → List (List ℝ)
  | [] => [cur]
  | y :: ys =>
    if curW + w y ≤ M then
      buildBlocksGo M w (cur ++ [y]) (curW + w y) ys
    else
      cur :: buildBlocksGo M w [y] (w y) ys

private def buildBlocks (M : ℕ) (w : ℝ → ℕ) : List ℝ → List (List ℝ)
  | [] => []
  | y :: ys => buildBlocksGo M w [y] (w y) ys

private lemma buildBlocksGo_flatten (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) (L : List ℝ) :
    (buildBlocksGo M w cur curW L).flatten = cur ++ L := by
  induction L generalizing cur curW with
  | nil => simp [buildBlocksGo]
  | cons y ys ih =>
    unfold buildBlocksGo
    split_ifs
    · rw [ih]; simp [List.append_assoc]
    · simp [ih]

private lemma buildBlocks_flatten (M : ℕ) (w : ℝ → ℕ) (L : List ℝ) :
    (buildBlocks M w L).flatten = L := by
  cases L with
  | nil => simp [buildBlocks]
  | cons y ys => simpa [buildBlocks] using buildBlocksGo_flatten M w [y] (w y) ys

private lemma buildBlocksGo_nonempty (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) (L : List ℝ)
    (hcur : cur ≠ []) :
    ∀ b ∈ buildBlocksGo M w cur curW L, b ≠ [] := by
  induction L generalizing cur curW with
  | nil =>
    intro b hb
    simp [buildBlocksGo] at hb
    rwa [hb]
  | cons y ys ih =>
    unfold buildBlocksGo
    split_ifs
    · exact ih _ _ (by simp)
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hcur
      · exact ih [y] (w y) (by simp) b hb

private lemma buildBlocks_nonempty (M : ℕ) (w : ℝ → ℕ) (L : List ℝ) :
    ∀ b ∈ buildBlocks M w L, b ≠ [] := by
  cases L with
  | nil => intro b hb; simp [buildBlocks] at hb
  | cons y ys => exact buildBlocksGo_nonempty M w [y] (w y) ys (by simp)

private lemma buildBlocksGo_light (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) (L : List ℝ)
    (hcurW : (cur.map w).sum = curW) (hcurL : cur.length = 1 ∨ curW ≤ M) :
    ∀ b ∈ buildBlocksGo M w cur curW L, b.length = 1 ∨ (b.map w).sum ≤ M := by
  induction L generalizing cur curW with
  | nil =>
    intro b hb
    simp [buildBlocksGo] at hb
    subst hb
    rcases hcurL with h | h
    · exact Or.inl h
    · exact Or.inr (hcurW.trans_le h)
  | cons y ys ih =>
    unfold buildBlocksGo
    split_ifs with hle
    · apply ih (cur ++ [y]) (curW + w y)
      · simp [hcurW]
      · exact Or.inr hle
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rcases hcurL with h | h
        · exact Or.inl h
        · exact Or.inr (hcurW.trans_le h)
      · exact ih [y] (w y) (by simp) (Or.inl rfl) b hb

private lemma buildBlocks_light (M : ℕ) (w : ℝ → ℕ) (L : List ℝ) :
    ∀ b ∈ buildBlocks M w L, b.length = 1 ∨ (b.map w).sum ≤ M := by
  cases L with
  | nil => intro b hb; simp [buildBlocks] at hb
  | cons y ys => exact buildBlocksGo_light M w [y] (w y) ys (by simp) (Or.inl rfl)

private lemma buildBlocksGo_head_ge (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) (L : List ℝ)
    (hcurW : (cur.map w).sum = curW) :
    ∃ b rest, buildBlocksGo M w cur curW L = b :: rest ∧ curW ≤ (b.map w).sum := by
  induction L generalizing cur curW with
  | nil => exact ⟨cur, [], by simp [buildBlocksGo], hcurW.ge⟩
  | cons y ys ih =>
    unfold buildBlocksGo
    split_ifs
    · obtain ⟨b, rest, heq, hge⟩ := ih (cur ++ [y]) (curW + w y) (by simp [hcurW])
      exact ⟨b, rest, heq, le_trans (Nat.le_add_right _ _) hge⟩
    · exact ⟨cur, buildBlocksGo M w [y] (w y) ys, rfl, hcurW.ge⟩

private lemma buildBlocksGo_adj (M : ℕ) (w : ℝ → ℕ) (cur : List ℝ) (curW : ℕ) (L : List ℝ)
    (hcurW : (cur.map w).sum = curW) :
    ∀ i (hi : i + 1 < (buildBlocksGo M w cur curW L).length),
      M < (((buildBlocksGo M w cur curW L)[i]'(by omega)).map w).sum +
          (((buildBlocksGo M w cur curW L)[i + 1]'hi).map w).sum := by
  induction L generalizing cur curW with
  | nil => intro i hi; simp [buildBlocksGo] at hi
  | cons y ys ih =>
    unfold buildBlocksGo
    split_ifs with hle
    · exact ih (cur ++ [y]) (curW + w y) (by simp [hcurW])
    · intro i hi
      cases i with
      | zero =>
        obtain ⟨b, rest, heq, hge⟩ := buildBlocksGo_head_ge M w [y] (w y) ys (by simp)
        simp only [heq, List.getElem_cons_zero, List.getElem_cons_succ]
        omega
      | succ i' =>
        have hi' : i' + 1 < (buildBlocksGo M w [y] (w y) ys).length := by
          simp only [List.length_cons] at hi; omega
        simpa only [List.getElem_cons_succ] using ih [y] (w y) (by simp) i' hi'

private lemma buildBlocks_adj (M : ℕ) (w : ℝ → ℕ) (L : List ℝ) :
    ∀ i (hi : i + 1 < (buildBlocks M w L).length),
      M < (((buildBlocks M w L)[i]'(by omega)).map w).sum +
          (((buildBlocks M w L)[i + 1]'hi).map w).sum := by
  cases L with
  | nil => intro i hi; simp [buildBlocks] at hi
  | cons y ys =>
    unfold buildBlocks
    exact buildBlocksGo_adj M w [y] (w y) ys (by simp)

private lemma length_blocks_le (M : ℕ) (w : ℝ → ℕ) :
    ∀ (B : List (List ℝ)),
      (∀ i (hi : i + 1 < B.length),
        M < ((B[i]'(by omega)).map w).sum + ((B[i + 1]'hi).map w).sum) →
      (B.length / 2) * (M + 1) ≤ (B.flatten.map w).sum
  | [], _ => by simp
  | [_], _ => by simp
  | b0 :: b1 :: bs, hadj => by
    have h01 : M < (b0.map w).sum + (b1.map w).sum := hadj 0 (by simp)
    have hsub : ∀ i (hi : i + 1 < bs.length),
        M < ((bs[i]'(by omega)).map w).sum + ((bs[i + 1]'hi).map w).sum := fun i hi => by
      have h := hadj (i + 2) (by simp; omega)
      simpa using h
    have hih := length_blocks_le M w bs hsub
    have hlen : (b0 :: b1 :: bs).length / 2 = bs.length / 2 + 1 := by simp; omega
    rw [hlen, List.flatten_cons, List.flatten_cons, List.map_append, List.map_append,
      List.sum_append, List.sum_append]
    nlinarith

private lemma sorted_blocks_lt : ∀ {B : List (List ℝ)}, B.flatten.Pairwise (· < ·) →
    ∀ {i j : ℕ} (hi : i < B.length) (hj : j < B.length), i < j →
    ∀ {a b : ℝ}, a ∈ B[i]'hi → b ∈ B[j]'hj → a < b
  | [], _, _, _, hi, _, _, _, _, _, _ => by simp at hi
  | c :: cs, hsort, i, j, hi, hj, hij, a, b, ha, hb => by
    rw [List.flatten_cons, List.pairwise_append] at hsort
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hb' : b ∈ cs.flatten := List.mem_flatten.mpr ⟨cs[j']'(by simpa using hj),
          List.getElem_mem _, hb⟩
        exact hsort.2.2 a ha b hb'
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact sorted_blocks_lt hsort.2.1 (by simpa using hi) (by simpa using hj) (by omega) ha hb

private lemma nodup_of_mem_flatten_nodup {B : List (List ℝ)} (hnd : B.flatten.Nodup)
    {b : List ℝ} (hb : b ∈ B) : b.Nodup := by
  induction B with
  | nil => cases hb
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hnd.1
    · exact ih hnd.2.1 hb

private lemma sum_toFinset_of_nodup (w : ℝ → ℕ) : ∀ {l : List ℝ}, l.Nodup →
    ∑ y ∈ l.toFinset, w y = (l.map w).sum
  | [], _ => by simp
  | y :: ys, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1),
      sum_toFinset_of_nodup w hnd.2, List.map_cons, List.sum_cons]

private lemma getElem_fin_congr {B : List (List ℝ)} {K : ℕ} (hBK : B.length = K)
    {i j : Fin K} (h : i = j) :
    B[i.val]'(hBK ▸ i.isLt) = B[j.val]'(hBK ▸ j.isLt) := by
  subst h; rfl

private lemma midpoint_cut {B : List (List ℝ)} (hB_lt : B.flatten.Pairwise (· < ·))
    (hB_ne : ∀ b ∈ B, b ≠ []) {i j : Fin B.length} (hij : i < j) :
    ∃ m : ℝ, (∀ y ∈ B[i.val], y < m) ∧ (∀ z ∈ B[j.val], m < z) := by
  have hi_ne : B[i.val].toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hB_ne B[i.val] (List.getElem_mem i.isLt))
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  have hj_ne : B[j.val].toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hB_ne B[j.val] (List.getElem_mem j.isLt))
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  let a := B[i.val].toFinset.max' hi_ne
  let b := B[j.val].toFinset.min' hj_ne
  have hab : a < b := sorted_blocks_lt hB_lt i.isLt j.isLt hij
    (List.mem_toFinset.mp (Finset.max'_mem _ hi_ne))
    (List.mem_toFinset.mp (Finset.min'_mem _ hj_ne))
  refine ⟨(a + b) / 2, fun y hy => ?_, fun z hz => ?_⟩
  · have hya : y ≤ a := Finset.le_max' _ y (List.mem_toFinset.mpr hy)
    linarith
  · have hbz : b ≤ z := Finset.min'_le _ z (List.mem_toFinset.mpr hz)
    linarith

private lemma bad_edges_bound {V I : Type} {W : Finset V} {F : Finset I} {E : I → Finset V}
    {M K : ℕ} (v₀ : V) (blk : V → Fin K) (Vblk : Fin K → Finset V)
    (hVblk_def : ∀ k, Vblk k = W.filter fun v => blk v = k)
    (hVblk_le : ∀ k : Fin K, (Vblk k).card ≤ M)
    (hsum_Vblk : ∑ k : Fin K, (Vblk k).card = W.card)
    (hEW : ∀ i ∈ F, E i ⊆ W)
    (hlin : ∀ i ∈ F, ∀ j ∈ F, ∀ p ∈ E i, ∀ q ∈ E i, p ≠ q → p ∈ E j → q ∈ E j → i = j) :
    ((F.filter fun i => ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q).card : ℝ) ≤
      (M : ℝ) * (W.card : ℝ) := by
  let Fbad := F.filter fun i => ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q
  let pick : I → V × V := fun i =>
    if h : ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q then
      let p := Classical.choose h
      let hp := Classical.choose_spec h
      let q := Classical.choose hp.2
      (p, q)
    else (v₀, v₀)
  have hpick : ∀ i ∈ Fbad, (pick i).1 ∈ E i ∧ (pick i).2 ∈ E i ∧
      (pick i).1 ≠ (pick i).2 ∧ blk (pick i).1 = blk (pick i).2 := by
    intro i hi
    have hex : ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q := (Finset.mem_filter.mp hi).2
    have hdef : pick i = (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2) := by
      simp [pick, hex]
    rw [hdef]
    have hp := Classical.choose_spec hex
    have hq := Classical.choose_spec hp.2
    exact ⟨hp.1, hq.1, hq.2.1, hq.2.2⟩
  have hinj : Set.InjOn pick (Fbad : Set I) := by
    intro i hi j hj heq
    have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
    have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
    obtain ⟨hp1, hq1, hne1, _⟩ := hpick i hi
    obtain ⟨hp2, hq2, _, _⟩ := hpick j hj
    have e1 : (pick i).1 = (pick j).1 := congrArg Prod.fst heq
    have e2 : (pick i).2 = (pick j).2 := congrArg Prod.snd heq
    exact hlin i hiF j hjF (pick i).1 hp1 (pick i).2 hq1 hne1 (e1 ▸ hp2) (e2 ▸ hq2)
  have hsub : Fbad.image pick ⊆ Finset.univ.biUnion (fun k : Fin K => Vblk k ×ˢ Vblk k) := by
    intro uv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huv
    have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
    obtain ⟨hp, hq, _, hblk⟩ := hpick i hi
    refine Finset.mem_biUnion.mpr ⟨blk (pick i).1, Finset.mem_univ _, ?_⟩
    rw [hVblk_def]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hEW i hiF hp, rfl⟩,
       Finset.mem_filter.mpr ⟨hEW i hiF hq, hblk.symm⟩⟩
  have hnat : Fbad.card ≤ M * W.card := by
    calc
      Fbad.card = (Fbad.image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.biUnion (fun k : Fin K => Vblk k ×ˢ Vblk k)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ k : Fin K, (Vblk k ×ˢ Vblk k).card := Finset.card_biUnion_le
      _ = ∑ k : Fin K, (Vblk k).card * (Vblk k).card := by
        simp only [Finset.card_product]
      _ ≤ ∑ k : Fin K, M * (Vblk k).card :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hVblk_le k)
      _ = M * ∑ k : Fin K, (Vblk k).card := (Finset.mul_sum _ _ _).symm
      _ = M * W.card := by rw [hsum_Vblk]
  exact_mod_cast hnat

end OMA.Proof_Erdos101_R7_ThreeCuts

section
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1.H1 := by
  intro η hη
  set K₀ : ℕ := 2 * (⌈2 / η⌉₊ + 1) + 1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K₀ := by positivity
  refine ⟨η / (2 * (2 : ℝ) ^ K₀), by positivity, ⌈16 / η⌉₊ + 1, ?_⟩
  intro V I W F x E hWN hFcard hfib hE hlin
  set n : ℕ := W.card
  have hn_pos : 0 < n := by
    have : 1 ≤ ⌈16 / η⌉₊ + 1 := Nat.succ_pos _
    omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set M : ℕ := ⌊(η / 2) * (n : ℝ)⌋₊
  have hM_le : (M : ℝ) ≤ (η / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hM_gt : (η / 2) * (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4_le_M : 4 ≤ M := by
    have h1 : 16 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈16 / η⌉₊ ≤ n by omega))
    have h2 : (8 : ℝ) ≤ (η / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hη] at h1; linarith
    have h3 : (4 : ℝ) ≤ (η / 2) * (n : ℝ) := by linarith
    exact Nat.le_floor h3
  let X : Finset ℝ := W.image x
  let L : List ℝ := X.sort (· ≤ ·)
  let w : ℝ → ℕ := fun y => (W.filter fun v => x v = y).card
  let B : List (List ℝ) := OMA.Proof_Erdos101_R7_ThreeCuts.buildBlocks M w L
  have hL_nodup : L.Nodup := X.sort_nodup (· ≤ ·)
  have hL_sorted_le : L.Pairwise (· ≤ ·) := X.pairwise_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    have h1 := List.pairwise_iff_getElem.mp hL_sorted_le
    have h2 := List.pairwise_iff_getElem.mp hL_nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
  have hB_flat : B.flatten = L := OMA.Proof_Erdos101_R7_ThreeCuts.buildBlocks_flatten M w L
  have hB_lt : B.flatten.Pairwise (· < ·) := hB_flat.symm ▸ hL_lt
  have hB_nd : B.flatten.Nodup := hB_flat.symm ▸ hL_nodup
  have hB_ne : ∀ b ∈ B, b ≠ [] := OMA.Proof_Erdos101_R7_ThreeCuts.buildBlocks_nonempty M w L
  have hB_sum_w : (B.flatten.map w).sum = n := by
    rw [hB_flat, ← OMA.Proof_Erdos101_R7_ThreeCuts.sum_toFinset_of_nodup w hL_nodup]
    have hto : L.toFinset = X := by ext y; simp [L]
    rw [hto]
    dsimp only [w, X, n]
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨x v, ⟨v, hv, rfl⟩, hv, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hB_len_le : B.length ≤ K₀ := by
    have hlen := OMA.Proof_Erdos101_R7_ThreeCuts.length_blocks_le M w B
      (OMA.Proof_Erdos101_R7_ThreeCuts.buildBlocks_adj M w L)
    rw [hB_sum_w] at hlen
    have hlenR : ((B.length / 2 : ℕ) : ℝ) * ((M : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hlen
    have h1 : ((B.length / 2 : ℕ) : ℝ) * ((η / 2) * (n : ℝ)) ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hM_gt.le (Nat.cast_nonneg (B.length / 2))
      linarith
    have h2 : ((B.length / 2 : ℕ) : ℝ) ≤ 2 / η := by
      have h3 : ((B.length / 2 : ℕ) : ℝ) * (η / 2) ≤ 1 := by nlinarith
      rw [le_div_iff₀ hη]; linarith
    have h3 : B.length / 2 ≤ ⌈2 / η⌉₊ := by
      have h4 : ((B.length / 2 : ℕ) : ℝ) ≤ (⌈2 / η⌉₊ : ℝ) := h2.trans (Nat.le_ceil _)
      exact_mod_cast h4
    dsimp only [K₀]; omega
  have hv_mem_B : ∀ v ∈ W, ∃ k : Fin B.length, x v ∈ B[k.val] := by
    intro v hv
    have hxL : x v ∈ B.flatten := by
      rw [hB_flat]
      exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem x hv)
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hxL
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    exact ⟨⟨k, hk⟩, hxb⟩
  have hB_pos : 0 < B.length := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hn_pos
    obtain ⟨k, _⟩ := hv_mem_B v hv
    exact Nat.pos_of_ne_zero (fun h => by have := k.isLt; omega)
  let blk : V → Fin B.length := fun v =>
    if hv : v ∈ W then Classical.choose (hv_mem_B v hv) else ⟨0, hB_pos⟩
  have hblk_mem : ∀ v ∈ W, x v ∈ B[(blk v).val] := fun v hv => by
    have hspec := Classical.choose_spec (hv_mem_B v hv)
    have heq : blk v = Classical.choose (hv_mem_B v hv) := dif_pos hv
    rwa [OMA.Proof_Erdos101_R7_ThreeCuts.getElem_fin_congr rfl heq]
  let Vblk : Fin B.length → Finset V := fun k => W.filter fun v => blk v = k
  have hVblk_card : ∀ k : Fin B.length, (Vblk k).card = (B[k.val].map w).sum := by
    intro k
    have hnd : B[k.val].Nodup :=
      OMA.Proof_Erdos101_R7_ThreeCuts.nodup_of_mem_flatten_nodup hB_nd (List.getElem_mem k.isLt)
    rw [← OMA.Proof_Erdos101_R7_ThreeCuts.sum_toFinset_of_nodup w hnd]
    dsimp only [w, Vblk]
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨hv, hbk⟩
        have hmem := hblk_mem v hv
        rw [OMA.Proof_Erdos101_R7_ThreeCuts.getElem_fin_congr rfl hbk] at hmem
        exact ⟨x v, hmem, hv, rfl⟩
      · rintro ⟨y, hy, hv, hxy⟩
        refine ⟨hv, ?_⟩
        by_contra hne
        have hne_val : (blk v).val ≠ k.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · have := OMA.Proof_Erdos101_R7_ThreeCuts.sorted_blocks_lt hB_lt
            (blk v).isLt k.isLt hlt (hblk_mem v hv) hy
          linarith
        · have := OMA.Proof_Erdos101_R7_ThreeCuts.sorted_blocks_lt hB_lt
            k.isLt (blk v).isLt hgt hy (hblk_mem v hv)
          linarith
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hVblk_le : ∀ k : Fin B.length, (Vblk k).card ≤ M := by
    intro k
    rw [hVblk_card k]
    rcases OMA.Proof_Erdos101_R7_ThreeCuts.buildBlocks_light M w L B[k.val]
      (List.getElem_mem k.isLt) with h1 | hle
    · obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
      rw [hy]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (hfib y).trans h4_le_M
    · exact hle
  have hsum_Vblk : ∑ k : Fin B.length, (Vblk k).card = n := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin B.length)) Vblk := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext v; simp [Vblk]
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp hn_pos
  have hbad := OMA.Proof_Erdos101_R7_ThreeCuts.bad_edges_bound v₀ blk Vblk (fun _ => rfl)
    hVblk_le hsum_Vblk (fun i hi => (hE i hi).1) hlin
  let Fbad := F.filter fun i => ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q
  let Fgood := F.filter fun i => ¬ ∃ p ∈ E i, ∃ q ∈ E i, p ≠ q ∧ blk p = blk q
  have hFgood_card : (η / 2) * (n : ℝ) ^ 2 ≤ (Fgood.card : ℝ) := by
    have hadd : Fbad.card + Fgood.card = F.card :=
      Finset.card_filter_add_card_filter_not _
    have haddR : (Fbad.card : ℝ) + (Fgood.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hadd
    have hMn : (M : ℝ) * (n : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hgood_card4 : ∀ i ∈ Fgood, ((E i).image blk).card = 4 := by
    intro i hi
    obtain ⟨hiF, hnobad⟩ := Finset.mem_filter.mp hi
    rw [Finset.card_image_of_injOn]
    · exact (hE i hiF).2
    · intro p hp q hq hblk
      by_contra hne
      exact hnobad ⟨p, hp, q, hq, hne, hblk⟩
  let P4 : Finset (Finset (Fin B.length)) := (Finset.univ : Finset (Fin B.length)).powersetCard 4
  let bucket : Finset (Fin B.length) → Finset I := fun s =>
    Fgood.filter fun i => (E i).image blk = s
  have hsum_buck : ∑ s ∈ P4, (bucket s).card = Fgood.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, bucket, Finset.mem_filter, P4, Finset.mem_powersetCard]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        exact ⟨(E i).image blk, ⟨Finset.subset_univ _, hgood_card4 i hi⟩, hi, rfl⟩
    · intro s₁ _ s₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hFgood_pos : 0 < Fgood.card := by
    have hposR : (0 : ℝ) < (Fgood.card : ℝ) := lt_of_lt_of_le (by positivity) hFgood_card
    exact_mod_cast hposR
  have hP4_ne : P4.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hFgood_pos
    exact ⟨(E i₀).image blk, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hgood_card4 i₀ hi₀⟩⟩
  obtain ⟨s₀, hs₀P4, hs₀max⟩ := Finset.exists_max_image P4 (fun s => (bucket s).card) hP4_ne
  have hs₀_card_eq : s₀.card = 4 := (Finset.mem_powersetCard.mp hs₀P4).2
  have hs₀_bucket_card : η / (2 * (2 : ℝ) ^ K₀) * (n : ℝ) ^ 2 ≤ ((bucket s₀).card : ℝ) := by
    have hP4_le : P4.card ≤ 2 ^ K₀ := by
      have h1 : P4 ⊆ (Finset.univ : Finset (Fin B.length)).powerset := fun s hs =>
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
      have h2 : P4.card ≤ 2 ^ B.length := by
        calc
          P4.card ≤ ((Finset.univ : Finset (Fin B.length)).powerset).card := Finset.card_le_card h1
          _ = 2 ^ (Finset.univ : Finset (Fin B.length)).card := Finset.card_powerset _
          _ = 2 ^ B.length := by simp
      exact h2.trans (Nat.pow_le_pow_right (by norm_num) hB_len_le)
    have hP4_leR : (P4.card : ℝ) ≤ (2 : ℝ) ^ K₀ := by exact_mod_cast hP4_le
    have hsum_le : (Fgood.card : ℝ) ≤ (P4.card : ℝ) * ((bucket s₀).card : ℝ) := by
      have h1 : Fgood.card ≤ P4.card * (bucket s₀).card := by
        calc
          Fgood.card = ∑ s ∈ P4, (bucket s).card := hsum_buck.symm
          _ ≤ ∑ _s ∈ P4, (bucket s₀).card := Finset.sum_le_sum fun s hs => hs₀max s hs
          _ = P4.card * (bucket s₀).card := by simp
      exact_mod_cast h1
    have h2 : (η / 2) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ K₀ * ((bucket s₀).card : ℝ) :=
      hFgood_card.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hP4_leR (Nat.cast_nonneg _)))
    have h3 : η / (2 * (2 : ℝ) ^ K₀) * (n : ℝ) ^ 2 = ((η / 2) * (n : ℝ) ^ 2) / (2 : ℝ) ^ K₀ := by
      field_simp [hpow_pos.ne']
    rw [h3, div_le_iff₀ hpow_pos]
    linarith
  let L₀ : List (Fin B.length) := s₀.sort (· ≤ ·)
  have hL₀_len : L₀.length = 4 := by
    rw [Finset.length_sort, hs₀_card_eq]
  have hL₀_lt : L₀.Pairwise (· < ·) := by
    have h1 := List.pairwise_iff_getElem.mp (s₀.pairwise_sort (· ≤ ·))
    have h2 := List.pairwise_iff_getElem.mp (s₀.sort_nodup (· ≤ ·))
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
  let k0 : Fin B.length := L₀[0]'(by omega)
  let k1 : Fin B.length := L₀[1]'(by omega)
  let k2 : Fin B.length := L₀[2]'(by omega)
  let k3 : Fin B.length := L₀[3]'(by omega)
  have hL₀_pw := List.pairwise_iff_getElem.mp hL₀_lt
  have hk01 : k0 < k1 := hL₀_pw 0 1 (by omega) (by omega) (by omega)
  have hk12 : k1 < k2 := hL₀_pw 1 2 (by omega) (by omega) (by omega)
  have hk23 : k2 < k3 := hL₀_pw 2 3 (by omega) (by omega) (by omega)
  obtain ⟨a, ha1, ha2⟩ := OMA.Proof_Erdos101_R7_ThreeCuts.midpoint_cut hB_lt hB_ne hk01
  obtain ⟨b, hb1, hb2⟩ := OMA.Proof_Erdos101_R7_ThreeCuts.midpoint_cut hB_lt hB_ne hk12
  obtain ⟨c, hc1, hc2⟩ := OMA.Proof_Erdos101_R7_ThreeCuts.midpoint_cut hB_lt hB_ne hk23
  have hab : a < b := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hB_ne B[k1.val] (List.getElem_mem k1.isLt))
    exact (ha2 y hy).trans (hb1 y hy)
  have hbc : b < c := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hB_ne B[k2.val] (List.getElem_mem k2.isLt))
    exact (hb2 y hy).trans (hc1 y hy)
  have hmem_s₀ : ∀ idx (hidx : idx < 4), L₀[idx]'(by omega) ∈ s₀ := fun idx hidx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hL₀_len ▸ hidx))
  have hT_sub : bucket s₀ ⊆ F := fun i hi => by
    have hi1 : i ∈ Fgood := (Finset.mem_filter.mp hi).1
    exact (Finset.mem_filter.mp hi1).1
  refine ⟨a, b, c, hab, hbc, bucket s₀, hT_sub, hs₀_bucket_card, ?_⟩
  intro i hi
  have hiF : i ∈ F := hT_sub hi
  have himg : (E i).image blk = s₀ := (Finset.mem_filter.mp hi).2
  have hex_k : ∀ k ∈ s₀, ∃ p ∈ E i, x p ∈ B[k.val] := by
    intro k hk
    rw [← himg] at hk
    obtain ⟨p, hpE, hpk⟩ := Finset.mem_image.mp hk
    have hmem := hblk_mem p ((hE i hiF).1 hpE)
    rw [OMA.Proof_Erdos101_R7_ThreeCuts.getElem_fin_congr rfl hpk] at hmem
    exact ⟨p, hpE, hmem⟩
  obtain ⟨p, hpE, hpx⟩ := hex_k k0 (hmem_s₀ 0 (by omega))
  obtain ⟨q, hqE, hqx⟩ := hex_k k1 (hmem_s₀ 1 (by omega))
  obtain ⟨r, hrE, hrx⟩ := hex_k k2 (hmem_s₀ 2 (by omega))
  obtain ⟨s, hsE, hsx⟩ := hex_k k3 (hmem_s₀ 3 (by omega))
  exact ⟨⟨p, hpE, ha1 _ hpx⟩,
         ⟨q, hqE, (ha2 _ hqx).le, hb1 _ hqx⟩,
         ⟨r, hrE, (hb2 _ hrx).le, hc1 _ hrx⟩,
         ⟨s, hsE, (hc2 _ hsx).le⟩⟩

end
