import OMAStatements.S_mo_236203
import Mathlib

namespace P236203
open OMA.S_mo_236203 Finset

def cnt (f : ℕ → ℕ) (n v : ℕ) : ℕ := ((Icc 1 n).filter (fun x => f x = v)).card

theorem pos_eq (f : ℕ → ℕ) (n : ℕ) : Pos f n = cnt f n (f n) := rfl

theorem cnt_mono (f : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) (v : ℕ) : cnt f m v ≤ cnt f n v := by
  unfold cnt
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

theorem cnt_succ (f : ℕ → ℕ) (m v : ℕ) :
    cnt f (m+1) v = cnt f m v + (if f (m+1) = v then 1 else 0) := by
  unfold cnt
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl

theorem cnt_zero (f : ℕ → ℕ) (v : ℕ) : cnt f 0 v = 0 := by simp [cnt]

theorem pos_pos (f : ℕ → ℕ) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Pos f x := by
  unfold Pos
  apply card_pos.mpr
  exact ⟨x, by simp [hx]⟩

theorem pos_strict (f : ℕ → ℕ) {x y : ℕ} (hxy : x < y) (hf : f x = f y) : Pos f x < Pos f y := by
  rw [pos_eq, pos_eq, hf]
  have h1 := cnt_mono f (show x ≤ y - 1 by omega) (f y)
  have h2 := cnt_succ f (y - 1) (f y)
  rw [show y - 1 + 1 = y by omega] at h2
  simp only [if_true] at h2
  omega

theorem L1 (f : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    ((Icc 1 n).filter (fun x => Pos f x = k)).card =
      (((Icc 1 n).image f).filter (fun v => k ≤ cnt f n v)).card := by
  apply card_bij (fun x _ => f x)
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    simp only [mem_filter, mem_image, mem_Icc]
    refine ⟨⟨x, ⟨hx.1.1, hx.1.2⟩, rfl⟩, ?_⟩
    rw [← hx.2, pos_eq]
    exact cnt_mono f hx.1.2 _
  · intro x hx y hy hxy
    simp only [mem_filter, mem_Icc] at hx hy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := pos_strict f h hxy; omega
    · have := pos_strict f h hxy.symm; omega
  · intro v hv
    simp only [mem_filter, mem_image, mem_Icc] at hv
    obtain ⟨⟨x0, hx0, rfl⟩, hkv⟩ := hv
    have hex : ∃ m, k ≤ cnt f m (f x0) := ⟨n, hkv⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m, k ≤ cnt f m (f x0) ∧ ∀ j < m, ¬ k ≤ cnt f j (f x0) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hmn : m ≤ n := by
      by_contra h; exact hmin n (by omega) hkv
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, cnt_zero] at hm; omega
    have hlt := hmin (m - 1) (by omega)
    have h2 := cnt_succ f (m - 1) (f x0)
    rw [show m - 1 + 1 = m by omega] at h2
    by_cases hfm : f m = f x0
    · refine ⟨m, ?_, hfm⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨hm1, hmn⟩, ?_⟩
      rw [pos_eq, hfm]
      rw [if_pos hfm] at h2
      omega
    · rw [if_neg hfm] at h2; omega

theorem D_anti (f : ℕ → ℕ) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (((Icc 1 n).image f).filter (fun v => b ≤ cnt f n v)).card ≤
      (((Icc 1 n).image f).filter (fun v => a ≤ cnt f n v)).card := by
  apply card_le_card
  intro v hv; simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hab.trans hv.2⟩

theorem D_strict (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (((Icc 1 n).image f).filter (fun v => Pos f n + 1 ≤ cnt f n v)).card <
      (((Icc 1 n).image f).filter (fun v => Pos f n ≤ cnt f n v)).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨f n, ?_, ?_⟩
    · simp only [mem_filter, mem_image, mem_Icc]
      exact ⟨⟨n, ⟨hn, le_rfl⟩, rfl⟩, by rw [pos_eq]⟩
    · simp [pos_eq]
  · intro v hv; simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩

end P236203

open P236203 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  show ((Icc 1 n).filter (fun x => OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) x =
    OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) n)).card = OMA.S_mo_236203.Pos f n
  have hK : 1 ≤ OMA.S_mo_236203.Pos f n := pos_pos f hn
  have hj : 1 ≤ OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) n := pos_pos _ hn
  rw [L1 (OMA.S_mo_236203.Pos f) n _ hj]
  have hD : ∀ k', 1 ≤ k' → cnt (OMA.S_mo_236203.Pos f) n k' =
      (((Icc 1 n).image f).filter (fun v => k' ≤ cnt f n v)).card :=
    fun k' hk' => L1 f n k' hk'
  have hjD : OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) n =
      (((Icc 1 n).image f).filter (fun v => OMA.S_mo_236203.Pos f n ≤ cnt f n v)).card := by
    rw [pos_eq]; exact hD _ hK
  have hset : ((Icc 1 n).image (OMA.S_mo_236203.Pos f)).filter
      (fun k' => OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) n ≤ cnt (OMA.S_mo_236203.Pos f) n k') =
      Icc 1 (OMA.S_mo_236203.Pos f n) := by
    ext k'
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hle⟩
      have h1 : 1 ≤ OMA.S_mo_236203.Pos f x := pos_pos f hx.1
      refine ⟨h1, ?_⟩
      by_contra hgt
      rw [hD _ h1, hjD] at hle
      have h3 := D_anti f n (show OMA.S_mo_236203.Pos f n + 1 ≤ OMA.S_mo_236203.Pos f x by omega)
      have h4 := D_strict f n hn
      omega
    · rintro ⟨h1, h2⟩
      have hle : OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f) n ≤ cnt (OMA.S_mo_236203.Pos f) n k' := by
        rw [hD _ h1, hjD]; exact D_anti f n h2
      refine ⟨?_, hle⟩
      have hp : 0 < cnt (OMA.S_mo_236203.Pos f) n k' := by omega
      unfold cnt at hp
      obtain ⟨x, hx⟩ := card_pos.mp hp
      simp only [mem_filter, mem_Icc] at hx
      exact ⟨x, hx.1, hx.2⟩
  rw [hset, Nat.card_Icc]
  omega
