import OMAStatements.S_arxiv_2404_05963
import Mathlib

section
open Finset OMA.S_arxiv_2404_05963

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private noncomputable def nb (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) := by classical exact univ.filter (G.Adj u)
private lemma mem_nb {u x : Fin n} : x ∈ nb G u ↔ G.Adj u x := by classical simp [nb]

private lemma no_layer {s : ℕ} (hs3 : 3 ≤ s) (hsn : s + 3 ≤ n) :
    ∃ X : Finset (Fin n), X.card = s ∧ ¬ IsMinimalFort G X := by
  by_contra! hcon
  have hsmall (T : Finset (Fin n)) (hT : T.card < s) (hTf : IsFort G T) : False := by
    obtain ⟨X, hTX, -, hXc⟩ := exists_subsuperset_card_eq (s := T) (t := univ) (n := s) (subset_univ _) hT.le (by simp; omega)
    exact (hcon X hXc).2 T (Finset.ssubset_iff_subset_ne.2 ⟨hTX, by rintro rfl; omega⟩) hTf
  have twins {a b : Fin n} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → (G.Adj x a ↔ G.Adj x b)) : False :=
    hsmall {a, b} (card_le_two.trans_lt (by omega)) ⟨⟨a, by simp⟩, fun x hx ⟨u, ⟨hu, hxu⟩, huniq⟩ => by
      simp only [mem_insert, mem_singleton, not_or] at hx hu
      rcases hu with rfl | rfl
      · exact hab ((huniq b ⟨by simp, (h x hx.1 hx.2).1 hxu⟩).symm)
      · exact hab (huniq a ⟨by simp, (h x hx.1 hx.2).2 hxu⟩)⟩
  have hdeg (u : Fin n) : n - s + 1 ≤ (nb G u).card := by
    by_contra! hlt
    have hu : u ∉ nb G u := fun h => G.irrefl (mem_nb.1 h)
    rcases (nb G u).eq_empty_or_nonempty with hN | ⟨w, hw⟩
    · exact hsmall {u} (by simp; omega) ⟨⟨u, by simp⟩, fun v _ ⟨z, ⟨hz, hvz⟩, _⟩ => by
        rw [mem_singleton.1 hz] at hvz; have : v ∈ nb G u := mem_nb.2 hvz.symm; simp [hN] at this⟩
    · set R := univ \ insert u (nb G u)
      obtain ⟨R', hR'R, hR'c⟩ := exists_subset_card_eq (s := R) (n := s - 1) (by rw [card_univ_sdiff, card_insert_of_notMem hu, Fintype.card_fin]; omega)
      have hwR : w ∉ R' := fun h => by have := hR'R h; simp [R, hw] at this
      exact (hcon (insert w R') (by rw [card_insert_of_notMem hwR, hR'c]; omega)).1.2 u
        (fun h => (mem_insert.1 h).elim (fun e => hu (e ▸ hw)) fun h' => by have := hR'R h'; simp [R] at this)
        ⟨w, ⟨mem_insert_self _ _, mem_nb.1 hw⟩, fun z ⟨hz, huz⟩ => (mem_insert.1 hz).elim id fun h' =>
          absurd (mem_nb.2 huz) (by have := hR'R h'; simp [R] at this; exact this.2)⟩
  obtain ⟨S, -, hSc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s - 1) (by simp; omega)
  have hex : ∃ u, u ∉ S ∧ ∃! z, z ∈ S ∧ G.Adj u z := by
    by_contra h; exact hsmall S (by omega) ⟨card_pos.1 (by omega), fun x hx hx1 => h ⟨x, hx, hx1⟩⟩
  obtain ⟨u, huS, v, ⟨hvS, huv⟩, hvuniq⟩ := hex
  set Sh := univ \ insert u S
  have hShc : Sh.card = n - s := by rw [card_univ_sdiff, card_insert_of_notMem huS, Fintype.card_fin, hSc]; omega
  have hNu : nb G u = insert v Sh := eq_of_subset_of_card_le (fun x hx => by
    have hux := mem_nb.1 hx; simp only [mem_insert, Sh, mem_sdiff, mem_univ, true_and, not_or]
    by_cases hxS : x ∈ S; · exact .inl (hvuniq x ⟨hxS, hux⟩)
    · exact .inr ⟨fun e => G.irrefl (e ▸ hux), hxS⟩) ((card_insert_le _ _).trans (by rw [hShc]; exact hdeg u))
  by_cases hc1 : ∃ w ∈ Sh, ∀ y ∈ S, G.Adj w y → y = v
  · obtain ⟨w, hwSh, hwv⟩ := hc1
    have hwu : w ≠ u := by simp only [Sh, mem_sdiff, mem_univ, mem_insert, true_and, not_or] at hwSh; exact hwSh.1
    have hNw : nb G w = insert v (insert u (Sh.erase w)) := eq_of_subset_of_card_le (fun y hy => by
      have hwy := mem_nb.1 hy; simp only [mem_insert, mem_erase, Sh, mem_sdiff, mem_univ, true_and, not_or]
      by_cases hyS : y ∈ S; · exact .inl (hwv y hyS hwy)
      · by_cases hyu : y = u; · exact .inr (.inl hyu)
        · exact .inr (.inr ⟨fun e => G.irrefl (e ▸ hwy), hyu, hyS⟩))
      (by have := card_insert_le v (insert u (Sh.erase w)); have := card_insert_le u (Sh.erase w); have := card_erase_of_mem hwSh; have := hdeg w; omega)
    exact twins hwu.symm fun x hxu hxw => by rw [G.adj_comm x u, G.adj_comm x w, ← mem_nb, ← mem_nb, hNu, hNw]; simp only [mem_insert, mem_erase]; tauto
  push Not at hc1
  by_cases hc2 : ∀ y ∈ S, ¬ G.Adj v y
  · have hNv : nb G v = insert u Sh := eq_of_subset_of_card_le (fun y hy => by
      have hvy := mem_nb.1 hy; simp only [mem_insert, Sh, mem_sdiff, mem_univ, true_and, not_or]
      by_cases hyu : y = u; · exact .inl hyu
      · exact .inr ⟨hyu, fun hyS => hc2 y hyS hvy⟩) ((card_insert_le _ _).trans (by rw [hShc]; exact hdeg v))
    exact twins (show u ≠ v from fun h => huS (by rw [h]; exact hvS)) fun x hxu hxv => by rw [G.adj_comm x u, G.adj_comm x v, ← mem_nb, ← mem_nb, hNu, hNv]; simp only [mem_insert]; tauto
  push Not at hc2; obtain ⟨y0, hy0S, hvy0⟩ := hc2
  have hnu {F : Finset (Fin n)} {x a b : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b) : ¬ ∃! z, z ∈ F ∧ G.Adj x z :=
    fun ⟨z, _, hz⟩ => hab ((hz a ⟨ha, hxa⟩).trans (hz b ⟨hb, hxb⟩).symm)
  exact hsmall (insert u (S.erase v)) (by have := card_insert_le u (S.erase v); have := card_erase_of_mem hvS; omega)
    ⟨⟨u, mem_insert_self _ _⟩, fun x hx => by
      simp only [mem_insert, mem_erase, not_or, not_and] at hx
      by_cases hxv : x = v
      · subst hxv; exact hnu (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.2 ⟨(G.ne_of_adj hvy0).symm, hy0S⟩)) (fun h => huS (h ▸ hy0S)) huv.symm hvy0
      · have hxSh : x ∈ Sh := by simp [Sh, hx.1, hx.2 hxv]
        obtain ⟨y, hyS, hxy, hyv⟩ := hc1 x hxSh
        exact hnu (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.2 ⟨hyv, hyS⟩)) (fun h => huS (h ▸ hyS)) (mem_nb.1 (hNu ▸ mem_insert_of_mem hxSh)).symm hxy⟩

private lemma card_lt_layer {M : Finset (Finset (Fin n))} {k : ℕ} (hsub : ∀ F ∈ M, F.card = k) {X : Finset (Fin n)} (hX : X.card = k) (hXM : X ∉ M) :
    M.card < n.choose k := by
  have h2 := card_le_card (show M ⊆ (powersetCard k (univ : Finset (Fin n))).erase X from
    fun F hF => mem_erase.2 ⟨fun h => hXM (h ▸ hF), mem_powersetCard.2 ⟨subset_univ _, hsub F hF⟩⟩)
  rw [card_erase_of_mem (mem_powersetCard.2 ⟨subset_univ _, hX⟩), card_powersetCard, card_univ, Fintype.card_fin] at h2
  have := Nat.choose_pos (hX ▸ show X.card ≤ n by simpa using card_le_univ X); omega

private lemma shadow_gt {k : ℕ} (hn : n = 2 * k + 1) {B : Finset (Finset (Fin n))}
    (hB : ∀ s ∈ B, s.card = k + 1) (hne : B.Nonempty) {Y : Finset (Fin n)} (hY : Y.card = k + 1) (hYB : Y ∉ B) :
    B.card < (shadow B).card := by
  classical
  have hspec : ∃ t ∈ shadow B, ∃ x, x ∉ t ∧ insert x t ∉ B := by
    by_contra! hcon
    have key : ∀ m, ∀ s ∈ B, ∀ Z : Finset (Fin n), Z.card = k + 1 → (Z \ s).card = m → Z ∈ B := fun m => by
      induction m with
      | zero => intro s hs Z hZ h0; rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0; rwa [eq_of_subset_of_card_le h0 (by rw [hB s hs, hZ])]
      | succ m ih =>
        intro s hs Z hZ hm
        obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (Z \ s).card)
        have hsz : (s \ Z).card = (Z \ s).card := by
          have h1 := card_sdiff_add_card_inter s Z; have h2 := card_sdiff_add_card_inter Z s; rw [inter_comm] at h2; have := hB s hs; omega
        obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (s \ Z).card)
        rw [mem_sdiff] at ha hb
        refine ih (insert b (s.erase a)) (hcon (s.erase a) (mem_shadow_iff.2 ⟨s, hs, a, ha.1, rfl⟩) b fun h => hb.2 (mem_of_mem_erase h)) Z hZ ?_
        have hset : Z \ insert b (s.erase a) = (Z \ s).erase b := by
          ext x; simp only [mem_sdiff, mem_insert, mem_erase]
          exact ⟨fun ⟨hxZ, hx⟩ => by push Not at hx; exact ⟨hx.1, hxZ, fun hxs => hx.2 (fun hxa => ha.2 (hxa ▸ hxZ)) hxs⟩, fun ⟨hxb, hxZ, hxs⟩ => ⟨hxZ, fun h => h.elim hxb fun h' => hxs h'.2⟩⟩
        rw [hset, card_erase_of_mem (mem_sdiff.2 hb)]; omega
    obtain ⟨s0, hs0⟩ := hne; exact hYB (key _ s0 hs0 Y hY rfl)
  obtain ⟨t0, ht0, x0, hx0t, hx0B⟩ := hspec
  have hsh (t : Finset (Fin n)) (ht : t ∈ shadow B) : t.card = k := by obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 ht; rw [card_erase_of_mem ha, hB s hs]; simp
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := shadow B) (r := fun s t => t ⊆ s)
  have h1 : B.card * (k + 1) ≤ ∑ s ∈ B, ((shadow B).bipartiteAbove (fun s t => t ⊆ s) s).card :=
    card_nsmul_le_sum _ _ _ fun s hs =>
      (hB s hs).symm.trans_le <| (card_image_of_injOn s.erase_injOn).symm.trans_le <| card_le_card fun t ht => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 ht; rw [mem_bipartiteAbove]; exact ⟨mem_shadow_iff.2 ⟨s, hs, a, ha, rfl⟩, erase_subset _ _⟩
  have hR (t : Finset (Fin n)) (ht : t ∈ shadow B) : (B.bipartiteBelow (fun s t => t ⊆ s) t).card ≤ k + 1 :=
    (card_le_card (show B.bipartiteBelow (fun s t => t ⊆ s) t ⊆ (univ \ t).image (insert · t) from fun s hs => by
      rw [mem_bipartiteBelow] at hs; obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.2 ⟨hs.2, by rw [hsh t ht, hB s hs.1]⟩
      exact mem_image.2 ⟨x, by simpa using hx, rfl⟩)).trans (card_image_le.trans (by rw [card_univ_sdiff, Fintype.card_fin, hsh t ht]; omega))
  have hR0 : (B.bipartiteBelow (fun s t => t ⊆ s) t0).card < k + 1 :=
    (card_le_card (show B.bipartiteBelow (fun s t => t ⊆ s) t0 ⊆ ((univ \ t0).erase x0).image (insert · t0) from fun s hs => by
      rw [mem_bipartiteBelow] at hs; obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.2 ⟨hs.2, by rw [hsh t0 ht0, hB s hs.1]⟩
      exact mem_image.2 ⟨x, mem_erase.2 ⟨fun h => hx0B (h ▸ hs.1), mem_sdiff.2 ⟨mem_univ _, hx⟩⟩, rfl⟩)).trans_lt
      (card_image_le.trans_lt (by rw [card_erase_of_mem (by simpa using hx0t), card_univ_sdiff, Fintype.card_fin, hsh t0 ht0]; omega))
  have h2 : ∑ t ∈ shadow B, (B.bipartiteBelow (fun s t => t ⊆ s) t).card < (shadow B).card * (k + 1) :=
    (sum_lt_sum hR ⟨t0, ht0, hR0⟩).trans_eq (by rw [sum_const, smul_eq_mul])
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (hdc ▸ h2))

theorem main_proof : type_of% @OMA.S_arxiv_2404_05963.main := fun n hn G => by
  classical
  set M := (univ : Finset (Finset (Fin n))).filter (IsMinimalFort G)
  rw [show {F : Finset (Fin n) | IsMinimalFort G F} = (M : Set (Finset (Fin n))) by ext; simp [M], Set.ncard_coe_finset]
  have hanti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n))) := fun F1 h1 F2 h2 hne hsub => by
    simp only [M, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2; exact h2.2 F1 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) h1.1
  by_cases hsm : ∃ F ∈ M, n.choose F.card < n.choose (n / 2)
  · obtain ⟨F, hF, hlt⟩ := hsm
    have hlym := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hanti; simp only [Fintype.card_fin] at hlym
    have hpos : (0 : ℚ) < n.choose (n / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
    have hsum : (M.card : ℚ) * (n.choose (n / 2) : ℚ)⁻¹ < ∑ s ∈ M, ((n.choose s.card : ℚ))⁻¹ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum (fun s _ => inv_anti₀ (by exact_mod_cast Nat.choose_pos (show s.card ≤ n by simpa using card_le_univ s)) (by exact_mod_cast Nat.choose_le_middle _ _))
        ⟨F, hF, inv_strictAnti₀ (by exact_mod_cast Nat.choose_pos (show F.card ≤ n by simpa using card_le_univ F)) (by exact_mod_cast hlt)⟩
    have h2 : (M.card : ℚ) * (n.choose (n / 2) : ℚ)⁻¹ < 1 := hsum.trans_le hlym
    rw [mul_inv_lt_iff₀ hpos, one_mul] at h2; exact_mod_cast h2
  push Not at hsm
  have hsz (F : Finset (Fin n)) (hF : F ∈ M) : F.card = n / 2 ∨ F.card = n - n / 2 := by
    have key (r : ℕ) (hr : r < n / 2) : n.choose r < n.choose (n / 2) := lt_of_lt_of_le (by
      have heq := Nat.choose_succ_right_eq n r; have hpos := Nat.choose_pos (show r ≤ n by omega)
      by_contra! hle; have := (Nat.mul_le_mul_right (r + 1) hle).trans_lt (Nat.mul_lt_mul_of_pos_left (show r + 1 < n - r by omega) hpos); omega) (Nat.choose_le_middle (r + 1) n)
    by_contra! h; have hle : F.card ≤ n := by simpa using card_le_univ F
    have hlt : n.choose F.card < n.choose (n / 2) := (lt_or_gt_of_ne h.1).elim (key _) fun hg => by rw [← Nat.choose_symm hle]; exact key _ (by omega)
    exact hlt.not_ge (hsm F hF)
  have hnotM {X : Finset (Fin n)} (hX : ¬ IsMinimalFort G X) : X ∉ M := fun h => hX (mem_filter.1 h).2
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨X, hX, hXm⟩ := no_layer (G := G) (s := n / 2) (by omega) (by omega)
    exact card_lt_layer (fun F hF => by rcases hsz F hF with h | h <;> omega) hX (hnotM hXm)
  · rw [show n / 2 = k by omega]
    obtain ⟨X, hX, hXm⟩ := no_layer (G := G) (s := k) (by omega) (by omega)
    obtain ⟨Y, hY, hYm⟩ := no_layer (G := G) (s := k + 1) (by omega) (by omega)
    set A := M.filter (·.card = k); set B := M.filter (¬ ·.card = k)
    have hMAB : A.card + B.card = M.card := card_filter_add_card_filter_not _
    have hBsz (s : Finset (Fin n)) (hs : s ∈ B) : s.card = k + 1 := by
      rcases hsz s (mem_filter.1 hs).1 with h | h
      · exact absurd (by omega : s.card = k) (mem_filter.1 hs).2
      · omega
    rcases B.eq_empty_or_nonempty with hB0 | hBne
    · rw [hB0, card_empty, add_zero] at hMAB; rw [← hMAB]
      exact card_lt_layer (fun F hF => (mem_filter.1 hF).2) hX fun h => hnotM hXm (mem_filter.1 h).1
    · have hshsub : shadow B ⊆ powersetCard k (univ : Finset (Fin n)) := fun t ht => by
        obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 ht; exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem ha, hBsz s hs]; simp⟩
      have hAle := card_le_card (show A ⊆ powersetCard k (univ : Finset (Fin n)) \ shadow B from fun t ht =>
        mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 ht).2⟩, fun htB => by
          obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 htB
          exact hanti (mem_coe.2 (mem_filter.1 ht).1) (mem_coe.2 (mem_filter.1 hs).1) (s.erase_ssubset ha).ne (erase_subset a s)⟩)
      have hsd := card_sdiff_add_card_eq_card hshsub; have hshle := card_le_card hshsub
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hsd hshle
      have hBlt := shadow_gt hk hBsz hBne hY fun h => hnotM hYm (mem_filter.1 h).1
      omega

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05963.main := main_proof
