import OMAStatements.S_mo_236203

namespace OMA.Mo236203

open Finset OMA.S_mo_236203

lemma pos_def (f : ℕ → ℕ) (n : ℕ) :
    Pos f n = ((Icc 1 n).filter (fun x => f x = f n)).card := rfl

lemma pos_pos (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Pos f n := by
  rw [pos_def]
  exact card_pos.mpr ⟨n, by simp [hn]⟩

lemma pos_mono (f : ℕ → ℕ) {x y : ℕ} (hxy : x ≤ y) (hf : f x = f y) : Pos f x ≤ Pos f y := by
  rw [pos_def, pos_def]
  apply card_le_card
  intro z hz
  simp only [mem_filter, mem_Icc] at hz ⊢
  exact ⟨⟨hz.1.1, hz.1.2.trans hxy⟩, hz.2.trans hf⟩

lemma pos_strict (f : ℕ → ℕ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hf : f x = f y) :
    Pos f x < Pos f y := by
  rw [pos_def, pos_def]
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, hz.1.2.trans hxy.le⟩, hz.2.trans hf⟩
  · have hy : y ∈ (Icc 1 y).filter (fun z => f z = f y) := by simp; omega
    have := h hy
    simp only [mem_filter, mem_Icc] at this
    omega

lemma pos_inj (f : ℕ → ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hf : f x = f y)
    (hp : Pos f x = Pos f y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hp (pos_strict f hx h hf).ne
  · exact h
  · exact absurd hp.symm (pos_strict f hy h hf.symm).ne

lemma exists_earlier (f : ℕ → ℕ) {x : ℕ} (hx : 1 ≤ x) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ Pos f x) : ∃ y, 1 ≤ y ∧ y ≤ x ∧ f y = f x ∧ Pos f y = j := by
  have hcard : (Icc 1 (Pos f x)).card ≤ ((Icc 1 x).filter (fun z => f z = f x)).card := by
    rw [Nat.card_Icc, pos_def]; omega
  obtain ⟨y, hyS, hy⟩ := surj_on_of_inj_on_of_card_le (s := (Icc 1 x).filter (fun z => f z = f x))
    (t := Icc 1 (Pos f x)) (fun z _ => Pos f z)
    (fun z hz => by
      simp only [mem_filter, mem_Icc] at hz
      exact mem_Icc.mpr ⟨pos_pos f hz.1.1, pos_mono f hz.1.2 hz.2⟩)
    (fun a b ha hb hab => by
      simp only [mem_filter, mem_Icc] at ha hb
      exact pos_inj f ha.1.1 hb.1.1 (ha.2.trans hb.2.symm) hab)
    hcard j (mem_Icc.mpr ⟨hj1, hjk⟩)
  simp only [mem_filter, mem_Icc] at hyS
  exact ⟨y, hyS.1.1, hyS.1.2, hyS.2, hy.symm⟩

/-- The `j`-th occurrence of the value at `x`, for `1 ≤ j ≤ Pos f x`. -/
noncomputable def earlier (f : ℕ → ℕ) (x j : ℕ) : ℕ :=
  if h : 1 ≤ x ∧ 1 ≤ j ∧ j ≤ Pos f x then (exists_earlier f h.1 h.2.1 h.2.2).choose else 0

lemma earlier_spec (f : ℕ → ℕ) {x j : ℕ} (hx : 1 ≤ x) (hj1 : 1 ≤ j) (hjk : j ≤ Pos f x) :
    1 ≤ earlier f x j ∧ earlier f x j ≤ x ∧ f (earlier f x j) = f x ∧
      Pos f (earlier f x j) = j := by
  rw [earlier, dif_pos ⟨hx, hj1, hjk⟩]
  exact (exists_earlier f hx hj1 hjk).choose_spec

/-- More positions reach a lower occurrence count. -/
lemma count_le (f : ℕ → ℕ) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (N : ℕ) :
    ((Icc 1 N).filter (fun x => Pos f x = k)).card ≤
      ((Icc 1 N).filter (fun y => Pos f y = j)).card := by
  refine card_le_card_of_injOn (fun x => earlier f x j) (fun x hx => ?_) (fun a ha b hb hab => ?_)
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
    obtain ⟨h1, h2, _, h4⟩ := earlier_spec f hx.1.1 hj1 (hx.2 ▸ hjk)
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨h1, h2.trans hx.1.2⟩, h4⟩
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    obtain ⟨_, _, ha3, _⟩ := earlier_spec f ha.1.1 hj1 (ha.2 ▸ hjk)
    obtain ⟨_, _, hb3, _⟩ := earlier_spec f hb.1.1 hj1 (hb.2 ▸ hjk)
    simp only at hab
    exact pos_inj f ha.1.1 hb.1.1 (ha3.symm.trans (hab ▸ hb3)) (ha.2.trans hb.2.symm)

/-- Positions with a higher count need earlier positions with a lower count. -/
lemma count_le_pred (f : ℕ → ℕ) {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k < j) (N : ℕ) :
    ((Icc 1 N).filter (fun x => Pos f x = j)).card ≤
      ((Icc 1 (N - 1)).filter (fun y => Pos f y = k)).card := by
  refine card_le_card_of_injOn (fun x => earlier f x k) (fun x hx => ?_) (fun a ha b hb hab => ?_)
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
    obtain ⟨h1, h2, h3, h4⟩ := earlier_spec f hx.1.1 hk1 (hx.2 ▸ hkj.le)
    have hne : earlier f x k ≠ x := by
      intro he; rw [he] at h4; omega
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨h1, by omega⟩, h4⟩
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    obtain ⟨_, _, ha3, _⟩ := earlier_spec f ha.1.1 hk1 (ha.2 ▸ hkj.le)
    obtain ⟨_, _, hb3, _⟩ := earlier_spec f hb.1.1 hk1 (hb.2 ▸ hkj.le)
    simp only at hab
    exact pos_inj f ha.1.1 hb.1.1 (ha3.symm.trans (hab ▸ hb3)) (ha.2.trans hb.2.symm)

lemma count_mono (φ : ℕ → ℕ) (c : ℕ) {N M : ℕ} (h : N ≤ M) :
    ((Icc 1 N).filter (fun y => φ y = c)).card ≤ ((Icc 1 M).filter (fun y => φ y = c)).card := by
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_Icc] at hy ⊢
  exact ⟨⟨hy.1.1, hy.1.2.trans h⟩, hy.2⟩

lemma count_succ (φ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((Icc 1 n).filter (fun y => φ y = φ n)).card =
      ((Icc 1 (n - 1)).filter (fun y => φ y = φ n)).card + 1 := by
  have e : Icc 1 n = insert n (Icc 1 (n - 1)) := by
    ext y; simp only [mem_insert, mem_Icc]; omega
  rw [e, filter_insert, if_pos rfl, card_insert_of_notMem]
  simp only [mem_filter, mem_Icc, not_and]
  intro h; omega

theorem main' (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : Pos (Pos (Pos f)) n = Pos f n := by
  set g := Pos f with hg
  have hk1 : 1 ≤ g n := pos_pos f hn
  have hm1 : 1 ≤ Pos g n := pos_pos g hn
  rw [pos_def (Pos g)]
  have hcardk : (Icc 1 (g n)).card = g n := by rw [Nat.card_Icc]; omega
  rw [← hcardk]
  refine card_bij (fun x _ => g x) (fun x hx => ?_) (fun a ha b hb hab => ?_) (fun j hj => ?_)
  · -- `g x` lies in `[1, g n]`
    simp only [mem_filter, mem_Icc] at hx
    refine mem_Icc.mpr ⟨pos_pos f hx.1.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : Pos g x ≤ ((Icc 1 (x - 1)).filter (fun y => g y = g n)).card := by
      rw [pos_def]
      exact count_le_pred f hk1 hlt x
    have h2 := count_mono g (g n) (show x - 1 ≤ n - 1 by omega)
    have h3 := count_succ g hn
    rw [← pos_def] at h3
    omega
  · -- injectivity
    simp only [mem_filter, mem_Icc] at ha hb
    exact pos_inj g ha.1.1 hb.1.1 hab (ha.2.trans hb.2.symm)
  · -- surjectivity
    simp only [mem_Icc] at hj
    have hcount : Pos g n ≤ ((Icc 1 n).filter (fun y => g y = j)).card := by
      rw [pos_def]
      exact count_le f hj.1 hj.2 n
    have hne : ((Icc 1 n).filter (fun y => g y = j)).Nonempty := by
      rw [← card_pos]; omega
    set y₀ := ((Icc 1 n).filter (fun y => g y = j)).max' hne with hy₀
    have hy₀mem := max'_mem _ hne
    rw [← hy₀] at hy₀mem
    simp only [mem_filter, mem_Icc] at hy₀mem
    have hle : ((Icc 1 n).filter (fun y => g y = j)).card ≤ Pos g y₀ := by
      rw [pos_def, hy₀mem.2]
      apply card_le_card
      intro z hz
      have hzle : z ≤ y₀ := le_max' _ z hz
      simp only [mem_filter, mem_Icc] at hz ⊢
      exact ⟨⟨hz.1.1, hzle⟩, hz.2⟩
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_earlier g hy₀mem.1.1 hm1 (hcount.trans hle)
    refine ⟨x, ?_, ?_⟩
    · simp only [mem_filter, mem_Icc]
      exact ⟨⟨hx1, hx2.trans hy₀mem.1.2⟩, hx4⟩
    · rw [hx3, hy₀mem.2]

end OMA.Mo236203

open OMA.Mo236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := fun f n hn => main' f n hn
