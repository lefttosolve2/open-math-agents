import OMAStatements.S_mo_236203
import Mathlib

/-!
Write cnt f v n for the number of x in [1, n] with f x = v, so Pos f n = cnt f (f n) n.
Let g = Pos f and h = Pos g. Basic facts for any function: cnt grows by one exactly at hits,
it is strictly increasing along hits, and it takes every value between 1 and cnt f v n at some
hit (discrete intermediate values). For g = Pos f the level counts decrease: the points of level
i + 1 up to n map injectively to points of level i up to n - 1 (send x to the earlier occurrence
of f x that is its i-th). With k = g n and j = h n = cnt g k n, the points x <= n with h x = j are
then in bijection with the levels 1..k via x ↦ g x, so Pos h n = k.
-/

namespace OMA.P236203

open OMA.S_mo_236203

def cnt (f : ℕ → ℕ) (v n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun x => f x = v)).card

theorem pos_eq (f : ℕ → ℕ) (n : ℕ) : Pos f n = cnt f (f n) n := rfl

theorem cnt_succ (f : ℕ → ℕ) (v n : ℕ) :
    cnt f v (n + 1) = cnt f v n + if f (n + 1) = v then 1 else 0 := by
  unfold cnt
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem cnt_mono (f : ℕ → ℕ) (v : ℕ) {x n : ℕ} (h : x ≤ n) : cnt f v x ≤ cnt f v n := by
  unfold cnt
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc le_rfl h

theorem cnt_strict (f : ℕ → ℕ) (v : ℕ) {x y : ℕ} (h : x < y) (hy : f y = v) :
    cnt f v x < cnt f v y := by
  obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
  rw [cnt_succ, if_pos hy]
  have := cnt_mono f v (by omega : x ≤ m)
  omega

theorem cnt_ivt (f : ℕ → ℕ) (v j : ℕ) (hj : 1 ≤ j) :
    ∀ n, j ≤ cnt f v n → ∃ x ∈ Finset.Icc 1 n, f x = v ∧ cnt f v x = j := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [cnt] at h
    omega
  | succ n ih =>
    intro h
    by_cases h2 : j ≤ cnt f v n
    · obtain ⟨x, hx, h3, h4⟩ := ih h2
      refine ⟨x, ?_, h3, h4⟩
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · rw [cnt_succ] at h
      split_ifs at h with h5
      · refine ⟨n + 1, ?_, h5, ?_⟩
        · rw [Finset.mem_Icc]
          omega
        · rw [cnt_succ, if_pos h5]
          omega
      · omega

theorem pos_ge_one (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Pos f n := by
  rw [pos_eq]
  unfold cnt
  apply Finset.card_pos.mpr
  exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩⟩

/-- Level i + 1 up to n injects into level i up to n - 1. -/
theorem anti (f : ℕ → ℕ) (i n : ℕ) (hi : 1 ≤ i) :
    cnt (Pos f) (i + 1) n ≤ cnt (Pos f) i (n - 1) := by
  have hex : ∀ x ∈ (Finset.Icc 1 n).filter (fun x => Pos f x = i + 1),
      ∃ y, y ∈ Finset.Icc 1 x ∧ f y = f x ∧ cnt f (f x) y = i := by
    intro x hx
    rw [Finset.mem_filter, pos_eq] at hx
    exact cnt_ivt f (f x) i hi x (by omega)
  choose! φ hφ using hex
  unfold cnt
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    have hx' := hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx'
    obtain ⟨h1, h2, h3⟩ := hφ x hx
    have hxi := hx'.2
    rw [pos_eq] at hxi
    have hne : φ x ≠ x := by
      intro he
      rw [he] at h3
      omega
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    rw [Finset.mem_Icc] at h1 hx'
    refine ⟨⟨h1.1, by omega⟩, ?_⟩
    rw [pos_eq, h2]
    exact h3
  · intro x1 hx1 x2 hx2 he
    obtain ⟨a1, b1, c1⟩ := hφ x1 hx1
    obtain ⟨a2, b2, c2⟩ := hφ x2 hx2
    rw [Finset.mem_coe, Finset.mem_filter, pos_eq] at hx1 hx2
    have hf : f x1 = f x2 := by rw [← b1, ← b2, he]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := cnt_strict f (f x2) hlt rfl
      rw [hf] at hx1
      omega
    · have := cnt_strict f (f x1) hlt rfl
      rw [← hf] at hx2
      omega

theorem anti_le (f : ℕ → ℕ) (i n : ℕ) (hi : 1 ≤ i) :
    cnt (Pos f) (i + 1) n ≤ cnt (Pos f) i n :=
  le_trans (anti f i n hi) (cnt_mono _ _ (by omega))

theorem anti_d (f : ℕ → ℕ) (i n : ℕ) (hi : 1 ≤ i) :
    ∀ d, cnt (Pos f) (i + d) n ≤ cnt (Pos f) i n := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have := anti_le f (i + d) n (by omega)
    rw [← add_assoc]
    omega

theorem key (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : Pos (Pos (Pos f)) n = Pos f n := by
  have hk1 : 1 ≤ Pos f n := pos_ge_one f n hn
  have hjk : Pos (Pos f) n = cnt (Pos f) (Pos f n) n := pos_eq (Pos f) n
  have hj1 : 1 ≤ Pos (Pos f) n := pos_ge_one (Pos f) n hn
  have hlow : cnt (Pos f) (Pos f n + 1) n < Pos (Pos f) n := by
    have h1 := anti f (Pos f n) n hk1
    have h2 : cnt (Pos f) (Pos f n) n = cnt (Pos f) (Pos f n) (n - 1) + 1 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      subst hm
      rw [cnt_succ, if_pos rfl]
      simp
    omega
  generalize hk : Pos f n = k at hk1 hjk hlow
  generalize hj : Pos (Pos f) n = j at hjk hj1 hlow
  rw [pos_eq (Pos (Pos f)) n, hj]
  unfold cnt
  trans (Finset.Icc 1 k).card
  · apply Finset.card_bij (fun x _ => Pos f x)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_Icc]
      refine ⟨pos_ge_one f x hx.1.1, ?_⟩
      by_contra hgt
      push Not at hgt
      have e1 : Pos (Pos f) x = cnt (Pos f) (Pos f x) x := pos_eq (Pos f) x
      have e2 := cnt_mono (Pos f) (Pos f x) hx.1.2
      have e3 := anti_d f (k + 1) n (by omega) (Pos f x - (k + 1))
      rw [show k + 1 + (Pos f x - (k + 1)) = Pos f x by omega] at e3
      omega
    · intro x1 hx1 x2 hx2 he
      rw [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      have e1 : Pos (Pos f) x1 = cnt (Pos f) (Pos f x1) x1 := pos_eq (Pos f) x1
      have e2 : Pos (Pos f) x2 = cnt (Pos f) (Pos f x2) x2 := pos_eq (Pos f) x2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := cnt_strict (Pos f) (Pos f x2) hlt rfl
        rw [he] at e1
        omega
      · have := cnt_strict (Pos f) (Pos f x1) hlt rfl
        rw [← he] at e2
        omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have e3 := anti_d f i n hi.1 (k - i)
      rw [show i + (k - i) = k by omega] at e3
      obtain ⟨x, hx, h1, h2⟩ := cnt_ivt (Pos f) i j hj1 n (by omega)
      refine ⟨x, ?_, h1⟩
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      rw [pos_eq (Pos f) x, h1, h2]
  · simp

end OMA.P236203

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  exact OMA.P236203.key f n hn
