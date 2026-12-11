import OMAStatements.S_mo_236203
import Mathlib

/-!
# Proof of mo-236203

Proves `Pos (Pos (Pos f)) n = Pos f n` for every `f : ℕ → ℕ` and `n ≥ 1`.
For any `n`, `Pos f n` equals the fiber count `cnt n f (f n)`, and the fiber of
`Pos f` at `k ≥ 1` bijects via `x ↦ f x` with `{v ∈ f([1, n]) | k ≤ cnt n f v}`.
Applying this duality twice shows `Pos (Pos (Pos f)) n` counts `k ≥ 1` whose
conjugate count is at least `Pos (Pos f) n`, which are precisely `1 ≤ k ≤ Pos f n`.
-/

open OMA.S_mo_236203

private def cnt (n : ℕ) (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun x => f x = v)).card

private lemma cnt_pos_of_mem {n x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (f : ℕ → ℕ) :
    1 ≤ cnt n f (f x) :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxn⟩, rfl⟩⟩

private lemma exists_pos_eq_of_le_cnt (f : ℕ → ℕ) (n v k : ℕ) (hk : 1 ≤ k)
    (hge : k ≤ cnt n f v) :
    ∃ x, x ∈ Finset.Icc 1 n ∧ f x = v ∧ Pos f x = k := by
  let S := (Finset.Icc 1 n).filter (fun x => f x = v)
  have hk_lt : k - 1 < S.card := by
    change k - 1 < cnt n f v
    omega
  let x := S.orderIsoOfFin rfl ⟨k - 1, hk_lt⟩
  refine ⟨x.val, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2, ?_⟩
  unfold Pos
  rw [(Finset.mem_filter.mp x.2).2]
  have heq : (Finset.Icc 1 x.val).filter (fun y => f y = v) =
      S.filter (fun y => y ≤ x.val) := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    have hx_le : x.val ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).2
    omega
  rw [heq]
  have hbij : (S.filter (fun y => y ≤ x.val)).card =
      (Finset.Iic (⟨k - 1, hk_lt⟩ : Fin S.card)).card := by
    refine Finset.card_bij
      (fun y hy => (S.orderIsoOfFin rfl).symm ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_Iic, ← (S.orderIsoOfFin rfl).le_iff_le,
        (S.orderIsoOfFin rfl).apply_symm_apply]
      exact hy.2
    · intro y₁ _ y₂ _ h
      exact Subtype.ext_iff.mp ((S.orderIsoOfFin rfl).symm.injective h)
    · intro i hi
      rw [Finset.mem_Iic] at hi
      refine ⟨(S.orderIsoOfFin rfl i).val,
        Finset.mem_filter.mpr ⟨(S.orderIsoOfFin rfl i).2, (S.orderIsoOfFin rfl).monotone hi⟩, ?_⟩
      rw [Subtype.coe_eta, (S.orderIsoOfFin rfl).symm_apply_apply]
  rw [hbij, Fin.card_Iic]
  dsimp
  omega

private lemma pos_pos_eq_card_ge (f : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    cnt n (Pos f) k =
      (((Finset.Icc 1 n).image f).filter (fun v => k ≤ cnt n f v)).card := by
  unfold cnt
  symm
  classical
  refine Finset.card_bij
    (fun v hv => if h : ∃ x, x ∈ Finset.Icc 1 n ∧ f x = v ∧ Pos f x = k
      then Nat.find h else 0) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_image] at hv
    have hex : ∃ x, x ∈ Finset.Icc 1 n ∧ f x = v ∧ Pos f x = k :=
      exists_pos_eq_of_le_cnt f n v k hk hv.2
    rw [dif_pos hex]
    have hspec := Nat.find_spec hex
    exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.2⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_filter, Finset.mem_image] at hv₁ hv₂
    have hex₁ := exists_pos_eq_of_le_cnt f n v₁ k hk hv₁.2
    have hex₂ := exists_pos_eq_of_le_cnt f n v₂ k hk hv₂.2
    rw [dif_pos hex₁, dif_pos hex₂] at heq
    have h1 := (Nat.find_spec hex₁).2.1
    have h2 := (Nat.find_spec hex₂).2.1
    rw [← h1, ← h2, heq]
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    have hex : ∃ y, y ∈ Finset.Icc 1 n ∧ f y = f x ∧ Pos f y = k :=
      ⟨x, Finset.mem_Icc.mpr hx.1, rfl, hx.2⟩
    refine ⟨f x, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨x, Finset.mem_Icc.mpr hx.1, rfl⟩, ?_⟩
      have hsub : (Finset.Icc 1 x).filter (fun y => f y = f x) ⊆
          (Finset.Icc 1 n).filter (fun y => f y = f x) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hx.1.2)
      have hle := Finset.card_le_card hsub
      change Pos f x ≤ cnt n f (f x) at hle
      rwa [hx.2] at hle
    · rw [dif_pos hex]
      set y := Nat.find hex
      have hy := Nat.find_spec hex
      have hy_icc := Finset.mem_Icc.mp hy.1
      by_contra hne
      rcases lt_trichotomy y x with hyx | heq_yx | hxy
      · have hsub : (Finset.Icc 1 y).filter (fun z => f z = f x) ⊆
            (Finset.Icc 1 x).filter (fun z => f z = f x) :=
          Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (le_of_lt hyx))
        have hss : (Finset.Icc 1 y).filter (fun z => f z = f x) ⊂
            (Finset.Icc 1 x).filter (fun z => f z = f x) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx.1.1, le_rfl⟩, rfl⟩, ?_⟩
          simp [Finset.mem_filter, Finset.mem_Icc]
          omega
        have hlt := Finset.card_lt_card hss
        change cnt y f (f x) < Pos f x at hlt
        rw [← hy.2.1] at hlt
        change Pos f y < Pos f x at hlt
        rw [hy.2.2, hx.2] at hlt
        exact lt_irrefl _ hlt
      · exact hne heq_yx
      · have hsub : (Finset.Icc 1 x).filter (fun z => f z = f x) ⊆
            (Finset.Icc 1 y).filter (fun z => f z = f x) :=
          Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (le_of_lt hxy))
        have hss : (Finset.Icc 1 x).filter (fun z => f z = f x) ⊂
            (Finset.Icc 1 y).filter (fun z => f z = f x) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_icc.1, le_rfl⟩, hy.2.1⟩, ?_⟩
          simp [Finset.mem_filter, Finset.mem_Icc]
          omega
        have hlt := Finset.card_lt_card hss
        change Pos f x < cnt y f (f x) at hlt
        rw [← hy.2.1] at hlt
        change Pos f x < Pos f y at hlt
        rw [hy.2.2, hx.2] at hlt
        exact lt_irrefl _ hlt

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  let g := Pos f
  let k₀ := Pos f n
  have hk₀_pos : 1 ≤ k₀ := cnt_pos_of_mem hn le_rfl f
  let m := Pos g n
  have hm_pos : 1 ≤ m := cnt_pos_of_mem hn le_rfl g
  have h1 : Pos (Pos g) n =
      (((Finset.Icc 1 n).image g).filter (fun k => m ≤ cnt n g k)).card := by
    change cnt n (Pos g) (Pos g n) = _
    exact pos_pos_eq_card_ge g n m hm_pos
  rw [h1]
  have heq : ((Finset.Icc 1 n).image g).filter (fun k => m ≤ cnt n g k) = Finset.Icc 1 k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hmk⟩
      have hx_pos : 1 ≤ g x := cnt_pos_of_mem hx.1 le_rfl f
      refine ⟨hx_pos, ?_⟩
      by_contra hgt
      have hlt : k₀ < g x := lt_of_not_ge hgt
      have hm_val : m = (((Finset.Icc 1 n).image f).filter (fun v => k₀ ≤ cnt n f v)).card :=
        pos_pos_eq_card_ge f n k₀ hk₀_pos
      have hgk_val : cnt n g (g x) =
          (((Finset.Icc 1 n).image f).filter (fun v => g x ≤ cnt n f v)).card :=
        pos_pos_eq_card_ge f n (g x) hx_pos
      have hss : ((Finset.Icc 1 n).image f).filter (fun v => g x ≤ cnt n f v) ⊂
          ((Finset.Icc 1 n).image f).filter (fun v => k₀ ≤ cnt n f v) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f n, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩, le_rfl⟩
          · rw [Finset.mem_filter]
            intro hc
            have hle : g x ≤ k₀ := hc.2
            omega
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, le_of_lt (lt_of_lt_of_le hlt hv.2)⟩
      have hcard_lt := Finset.card_lt_card hss
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx_icc, _, hx_pos⟩ := exists_pos_eq_of_le_cnt f n (f n) k hk.1 hk.2
        exact ⟨x, Finset.mem_Icc.mp hx_icc, hx_pos⟩
      · rw [pos_pos_eq_card_ge f n k hk.1]
        have hm_val : m = (((Finset.Icc 1 n).image f).filter (fun v => k₀ ≤ cnt n f v)).card :=
          pos_pos_eq_card_ge f n k₀ hk₀_pos
        rw [hm_val]
        refine Finset.card_le_card fun v hv => ?_
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, le_trans hk.2 hv.2⟩
  rw [heq, Nat.card_Icc]
  omega
