import OMAStatements.S_mo_236203

namespace Mo236203Proof

open OMA.S_mo_236203

/-- The set of indices in `1..n` where `f` equals `v`. -/
private def fiber (f : ℕ → ℕ) (n v : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x => f x = v)

/-- The set of indices in `1..n` where `Pos f x = k`. -/
private def level (f : ℕ → ℕ) (n k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x => Pos f x = k)

/-- The set of values `v` occurring at least `k` times in `1..n`. -/
private def valsAtLeast (f : ℕ → ℕ) (n k : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).image f).filter (fun v => k ≤ (fiber f n v).card)

/-- `Pos f` is injective on any fiber of `f`: if `f x = f y` and `Pos f x = Pos f y`, then `x = y`. -/
private lemma eq_of_f_eq_of_pos_eq (f : ℕ → ℕ) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hf : f x = f y) (hp : Pos f x = Pos f y) : x = y := by
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx hf.symm hp.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : (Finset.Icc 1 x).filter (fun z => f z = f x) ⊂
      (Finset.Icc 1 y).filter (fun z => f z = f y) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
      exact ⟨⟨hz.1.1, le_trans hz.1.2 (le_of_lt hlt)⟩, hz.2.trans hf⟩
    · intro heq
      have hy_mem : y ∈ (Finset.Icc 1 y).filter (fun z => f z = f y) := by
        simp [hy]
      rw [← heq] at hy_mem
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy_mem
      omega
  have hcard := Finset.card_lt_card hsub
  change Pos f x < Pos f y at hcard
  omega

/-- If `v` appears at least `k` times (`k ≥ 1`) in `1..n`, then there is a unique `x ∈ 1..n`
with `f x = v` and `Pos f x = k`. -/
private lemma exists_in_fiber_pos_eq (f : ℕ → ℕ) {n v k : ℕ} (hk : 1 ≤ k)
    (hcard : k ≤ (fiber f n v).card) :
    ∃ x ∈ Finset.Icc 1 n, f x = v ∧ Pos f x = k := by
  induction n with
  | zero =>
    have : fiber f 0 v = ∅ := by simp [fiber]
    rw [this] at hcard
    simp at hcard
    omega
  | succ m ih =>
    by_cases hm : k ≤ (fiber f m v).card
    · obtain ⟨x, hx, hfx, hpx⟩ := ih hm
      refine ⟨x, ?_, hfx, hpx⟩
      simp only [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, Nat.le_succ_of_le hx.2⟩
    · have hfn : f (m + 1) = v := by
        by_contra hne
        have heq : fiber f (m + 1) v = fiber f m v := by
          ext z
          simp only [fiber, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hfz⟩
            refine ⟨⟨h1, ?_⟩, hfz⟩
            have : z ≠ m + 1 := fun h => hne (h ▸ hfz)
            omega
          · rintro ⟨⟨h1, h2⟩, hfz⟩
            exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, hfz⟩
        rw [heq] at hcard
        exact hm hcard
      have hcard_succ : (fiber f (m + 1) v).card = (fiber f m v).card + 1 := by
        have hdisj : m + 1 ∉ fiber f m v := by
          simp [fiber]
        have hins : fiber f (m + 1) v = insert (m + 1) (fiber f m v) := by
          ext z
          simp only [fiber, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hfz⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨h1, Nat.lt_succ_iff.mp hlt⟩, hfz⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hfz⟩)
            · exact ⟨⟨Nat.succ_pos _, le_rfl⟩, hfn⟩
            · exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, hfz⟩
        rw [hins, Finset.card_insert_of_notMem hdisj]
      have hpos_eq : Pos f (m + 1) = (fiber f (m + 1) v).card := by
        simp [Pos, fiber, hfn]
      refine ⟨m + 1, by simp, hfn, ?_⟩
      omega

/-- The cardinality of `level f n k` equals the cardinality of `valsAtLeast f n k` (for `k ≥ 1`). -/
private lemma card_level_eq_card_valsAtLeast (f : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    (level f n k).card = (valsAtLeast f n k).card := by
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    simp only [level, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [valsAtLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    have hsub : (Finset.Icc 1 x).filter (fun z => f z = f x) ⊆ fiber f n (f x) := by
      intro z hz
      simp only [fiber, Finset.mem_filter, Finset.mem_Icc] at hz ⊢
      exact ⟨⟨hz.1.1, le_trans hz.1.2 hx.1.2⟩, hz.2⟩
    have hle := Finset.card_le_card hsub
    change Pos f x ≤ (fiber f n (f x)).card at hle
    omega
  · intro x hx y hy hxy
    simp only [level, Finset.mem_filter, Finset.mem_Icc] at hx hy
    exact eq_of_f_eq_of_pos_eq f hx.1.1 hy.1.1 hxy (hx.2.trans hy.2.symm)
  · intro v hv
    simp only [valsAtLeast, Finset.mem_filter] at hv
    obtain ⟨x, hx, hfx, hpx⟩ := exists_in_fiber_pos_eq f hk hv.2
    refine ⟨x, ?_, hfx⟩
    simp only [level, Finset.mem_filter]
    exact ⟨hx, hpx⟩

/-- `Pos (Pos f) n` equals the number of values occurring at least `Pos f n` times in `1..n`. -/
private lemma pos_pos_eq_card_valsAtLeast (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Pos (Pos f) n = (valsAtLeast f n (Pos f n)).card := by
  have hk : 1 ≤ Pos f n := by
    have hmem : n ∈ (Finset.Icc 1 n).filter (fun x => f x = f n) := by simp [hn]
    exact Finset.card_pos.mpr ⟨n, hmem⟩
  change (level f n (Pos f n)).card = (valsAtLeast f n (Pos f n)).card
  exact card_level_eq_card_valsAtLeast f n (Pos f n) hk

/-- For `k ≥ 1`, `valsAtLeast f n k` is antitone in `k`. -/
private lemma valsAtLeast_anti (f : ℕ → ℕ) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    valsAtLeast f n k ⊆ valsAtLeast f n j := by
  intro v hv
  simp only [valsAtLeast, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, le_trans hjk hv.2⟩

/-- For `k = Pos f n`, `valsAtLeast f n (k + 1)` has strictly smaller cardinality than
`valsAtLeast f n k`, because `f n` lies in the latter but not the former. -/
private lemma card_valsAtLeast_succ_lt (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (valsAtLeast f n (Pos f n + 1)).card < (valsAtLeast f n (Pos f n)).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨valsAtLeast_anti f n (Nat.le_succ _), ?_⟩
  intro heq
  have hmem : f n ∈ valsAtLeast f n (Pos f n) := by
    simp only [valsAtLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    refine ⟨⟨n, ⟨hn, le_rfl⟩, rfl⟩, ?_⟩
    simp [Pos, fiber]
  rw [← heq] at hmem
  simp only [valsAtLeast, Finset.mem_filter] at hmem
  have hcard : (fiber f n (f n)).card = Pos f n := rfl
  omega

/-- Main theorem: `Pos (Pos (Pos f)) n = Pos f n` for all `f : ℕ → ℕ` and `n ≥ 1`. -/
private lemma main_proof (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    Pos (Pos (Pos f)) n = Pos f n := by
  set k := Pos f n
  set m := Pos (Pos f) n
  have hk : 1 ≤ k := by
    have hmem : n ∈ (Finset.Icc 1 n).filter (fun x => f x = f n) := by simp [hn]
    exact Finset.card_pos.mpr ⟨n, hmem⟩
  have hm : m = (valsAtLeast f n k).card := pos_pos_eq_card_valsAtLeast f hn
  have hm_pos : 1 ≤ m := by
    have hmem : n ∈ (Finset.Icc 1 n).filter (fun x => Pos f x = Pos f n) := by simp [hn]
    exact Finset.card_pos.mpr ⟨n, hmem⟩
  -- `Pos (Pos (Pos f)) n` is the cardinality of `level (Pos f) n m`.
  -- By `card_level_eq_card_valsAtLeast` applied to `Pos f`, it equals `(valsAtLeast (Pos f) n m).card`.
  have hstep1 : Pos (Pos (Pos f)) n = (valsAtLeast (Pos f) n m).card := by
    change (level (Pos f) n m).card = (valsAtLeast (Pos f) n m).card
    exact card_level_eq_card_valsAtLeast (Pos f) n m hm_pos
  rw [hstep1]
  -- Show `valsAtLeast (Pos f) n m = Finset.Icc 1 k`.
  have hset : valsAtLeast (Pos f) n m = Finset.Icc 1 k := by
    ext j
    simp only [valsAtLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, ⟨hx1, hxn⟩, rfl⟩, hcard_ge⟩
      have hpx_pos : 1 ≤ Pos f x := by
        have hmem : x ∈ (Finset.Icc 1 x).filter (fun z => f z = f x) := by simp [hx1]
        exact Finset.card_pos.mpr ⟨x, hmem⟩
      refine ⟨hpx_pos, ?_⟩
      by_contra hgt
      have hge_succ : k + 1 ≤ Pos f x := by omega
      have hcard_eq : (fiber (Pos f) n (Pos f x)).card = (valsAtLeast f n (Pos f x)).card :=
        card_level_eq_card_valsAtLeast f n (Pos f x) hpx_pos
      have hle1 : (valsAtLeast f n (Pos f x)).card ≤ (valsAtLeast f n (k + 1)).card :=
        Finset.card_le_card (valsAtLeast_anti f n hge_succ)
      have hlt2 : (valsAtLeast f n (k + 1)).card < (valsAtLeast f n k).card :=
        card_valsAtLeast_succ_lt f hn
      omega
    · rintro ⟨hj1, hjk⟩
      have hle_vals : (valsAtLeast f n k).card ≤ (valsAtLeast f n j).card :=
        Finset.card_le_card (valsAtLeast_anti f n hjk)
      have hcard_j : (fiber (Pos f) n j).card = (valsAtLeast f n j).card :=
        card_level_eq_card_valsAtLeast f n j hj1
      have hnonempty : (fiber (Pos f) n j).Nonempty := by
        rw [← Finset.card_pos, hcard_j]
        omega
      obtain ⟨x, hx⟩ := hnonempty
      simp only [fiber, Finset.mem_filter, Finset.mem_Icc] at hx
      refine ⟨⟨x, hx.1, hx.2⟩, ?_⟩
      omega
  rw [hset]
  simp

end Mo236203Proof

theorem OMA.solution : type_of% @OMA.S_mo_236203.main :=
  Mo236203Proof.main_proof
