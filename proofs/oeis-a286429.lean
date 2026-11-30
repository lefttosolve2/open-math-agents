import OMAStatements.S_oeis_a286429
import Mathlib

namespace OMA.P286429

open OMA.S_oeis_a286429 Finset
open scoped Pointwise

lemma mem_square {a b : ℤ} {p : Cell} :
    p ∈ square a b ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ a ≤ p.2 ∧ p.2 ≤ b := by
  simp only [square, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma mem_halo_of {S : Finset Cell} {a b : ℤ} (hy : (a, b) ∈ S) {x1 x2 : ℤ}
    (h1 : a - 1 ≤ x1) (h2 : x1 ≤ a + 1) (h3 : b - 1 ≤ x2) (h4 : x2 ≤ b + 1) :
    (x1, x2) ∈ halo S := by
  unfold halo
  rw [Finset.mem_add]
  refine ⟨(a, b), hy, (x1 - a, x2 - b), ?_, ?_⟩
  · rw [mem_square]
    simp only
    omega
  · simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring

lemma mem_halo_iff {S : Finset Cell} {x : Cell} :
    x ∈ halo S ↔ ∃ y ∈ S, y.1 - 1 ≤ x.1 ∧ x.1 ≤ y.1 + 1 ∧ y.2 - 1 ≤ x.2 ∧ x.2 ≤ y.2 + 1 := by
  constructor
  · intro h
    unfold halo at h
    rw [Finset.mem_add] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    rw [mem_square] at hz
    refine ⟨y, hy, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · rintro ⟨⟨y1, y2⟩, hy, h1, h2, h3, h4⟩
    obtain ⟨x1, x2⟩ := x
    exact mem_halo_of hy h1 h2 h3 h4

lemma extreme (I : Finset Cell) (hI : I.Nonempty) :
    ∃ a b c d : ℤ, (a, b) ∈ I ∧ (c, d) ∈ I ∧ (∀ x y, (x, y) ∈ I → x ≤ a) ∧
      (∀ y, (a, y) ∈ I → y ≤ b) ∧ (∀ x y, (x, y) ∈ I → c ≤ x) ∧
      (∀ y, (c, y) ∈ I → d ≤ y) := by
  obtain ⟨p, hp, hpmax⟩ := I.exists_max_image Prod.fst hI
  obtain ⟨p', hp', hp'max⟩ := (I.filter (fun q => q.1 = p.1)).exists_max_image Prod.snd
    ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  obtain ⟨q, hq, hqmin⟩ := I.exists_min_image Prod.fst hI
  obtain ⟨q', hq', hq'min⟩ := (I.filter (fun r => r.1 = q.1)).exists_min_image Prod.snd
    ⟨q, Finset.mem_filter.2 ⟨hq, rfl⟩⟩
  rw [Finset.mem_filter] at hp' hq'
  refine ⟨p'.1, p'.2, q'.1, q'.2, hp'.1, hq'.1, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [hp'.2]
    exact hpmax (x, y) hxy
  · intro y hy
    exact hp'max (p'.1, y) (Finset.mem_filter.2 ⟨hy, hp'.2⟩)
  · intro x y hxy
    rw [hq'.2]
    exact hqmin (x, y) hxy
  · intro y hy
    exact hq'min (q'.1, y) (Finset.mem_filter.2 ⟨hy, hq'.2⟩)

lemma eight (I : Finset Cell) (hI : I.Nonempty) : 8 ≤ (halo I \ I).card := by
  obtain ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4⟩ := extreme I hI
  have hca : c ≤ a := h1 _ _ hcd
  have hdb : c = a → d ≤ b := fun h => h2 d (h ▸ hcd)
  have hsub : ({(a+1, b-1), (a+1, b), (a+1, b+1), (a, b+1), (c-1, d-1), (c-1, d), (c-1, d+1),
      (c, d-1)} : Finset Cell) ⊆ halo I \ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_sdiff]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mem_halo_of hab (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h1 _ _ h; omega⟩
    · exact ⟨mem_halo_of hab (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h1 _ _ h; omega⟩
    · exact ⟨mem_halo_of hab (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h1 _ _ h; omega⟩
    · exact ⟨mem_halo_of hab (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h2 _ h; omega⟩
    · exact ⟨mem_halo_of hcd (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h3 _ _ h; omega⟩
    · exact ⟨mem_halo_of hcd (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h3 _ _ h; omega⟩
    · exact ⟨mem_halo_of hcd (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h3 _ _ h; omega⟩
    · exact ⟨mem_halo_of hcd (by omega) (by omega) (by omega) (by omega),
        fun h => by have := h4 _ h; omega⟩
  have hcard : ({(a+1, b-1), (a+1, b), (a+1, b+1), (a, b+1), (c-1, d-1), (c-1, d), (c-1, d+1),
      (c, d-1)} : Finset Cell).card = 8 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    all_goals omega
  rw [← hcard]
  exact Finset.card_le_card hsub

lemma inside_sub_board (n : ℕ) : inside n ⊆ board n := by
  intro p hp
  simp only [inside, board, mem_square] at *
  omega

lemma island_bound {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell} (hT : Terrain n h)
    (hI : Island n H h I W) : 9 ≤ H := by
  have h8 := eight I hI.land
  have hW : 8 ≤ W.card := h8.trans (Finset.card_le_card hI.surround)
  have hWb : W ⊆ board n := hI.waterInterior.trans (inside_sub_board n)
  have hinj : Set.InjOn h W := hT.inj.mono (Finset.coe_subset.2 hWb)
  have hmaps : ∀ w ∈ W, h w ∈ Finset.Icc 1 (H - 1) := by
    intro w hw
    have r := hT.range w (hWb hw)
    have := hI.wet w hw
    rw [Finset.mem_Icc]
    omega
  have := Finset.card_le_card_of_injOn h hmaps hinj
  simp only [Nat.card_Icc] at this
  omega

lemma island_n {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell} (hI : Island n H h I W) : 4 ≤ n := by
  obtain ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4⟩ := extreme I hI.land
  have hca : c ≤ a := h1 _ _ hcd
  have hx : (a+1, b) ∈ halo I \ I := Finset.mem_sdiff.2
    ⟨mem_halo_of hab (by omega) (by omega) (by omega) (by omega),
      fun h => by have := h1 _ _ h; omega⟩
  have hy : (c-1, d) ∈ halo I \ I := Finset.mem_sdiff.2
    ⟨mem_halo_of hcd (by omega) (by omega) (by omega) (by omega),
      fun h => by have := h3 _ _ h; omega⟩
  have hx' := hI.waterInterior (hI.surround hx)
  have hy' := hI.waterInterior (hI.surround hy)
  simp only [inside, mem_square] at hx' hy'
  omega

lemma elev_le (n : ℕ) : ∀ v ∈ elevations n, v ≤ (n+1)^2 - 9 := by
  rintro v (rfl | ⟨h, H, I, W, hT, hI, p, hp, rfl⟩)
  · exact Nat.zero_le _
  · have h9 := island_bound hT hI
    have hpb : p ∈ board n := inside_sub_board n (hI.landInterior hp)
    have := (hT.range p hpb).2
    omega

lemma highest_small (n : ℕ) (hn : n < 4) : highest n = 0 := by
  have : elevations n = {0} := by
    ext v
    constructor
    · rintro (rfl | ⟨h, H, I, W, hT, hI, -⟩)
      · exact Set.mem_singleton 0
      · exact absurd (island_n hI) (by omega)
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact Or.inl rfl
  unfold highest
  rw [this, csSup_singleton]

/-! The construction. -/

def base (p : Cell) : ℤ := if p.2 ≤ p.1 then p.1 * p.1 + p.2 else p.2 * p.2 + p.2 + 1 + p.1

def tbl : List ℕ := [9, 10, 0, 11, 12, 1, 13, 8, 2, 14, 3, 4, 5, 15, 6, 7]

def piT (x : ℕ) : ℕ := if x < 16 then tbl.getD x 0 else x

noncomputable def hgt (n : ℕ) (p : Cell) : ℕ :=
  piT (Equiv.swap 6 ((n + 1) ^ 2 - 1) (base p).toNat) + 1

def ring8 : Finset Cell := {(1,1), (1,2), (1,3), (2,3), (3,3), (3,2), (3,1), (2,1)}

lemma tbl_lt : ∀ x < 16, tbl.getD x 0 < 16 := by decide

lemma tbl_inj : ∀ x < 16, ∀ y < 16, tbl.getD x 0 = tbl.getD y 0 → x = y := by decide

lemma piT_lt {x M : ℕ} (hx : x < M) (hM : 16 ≤ M) : piT x < M := by
  unfold piT
  split_ifs with h
  · have := tbl_lt x h
    omega
  · exact hx

lemma piT_inj {x y : ℕ} (h : piT x = piT y) : x = y := by
  unfold piT at h
  split_ifs at h with hx hy hy
  · exact tbl_inj x hx y hy h
  · have := tbl_lt x hx
    omega
  · have := tbl_lt y hy
    omega
  · exact h

lemma sq_unique {x y v : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx1 : x * x ≤ v)
    (hx2 : v < (x + 1) * (x + 1)) (hy1 : y * y ≤ v) (hy2 : v < (y + 1) * (y + 1)) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := mul_self_le_mul_self (by linarith : (0:ℤ) ≤ x + 1) (by linarith : x + 1 ≤ y)
    linarith
  · exact h
  · have := mul_self_le_mul_self (by linarith : (0:ℤ) ≤ y + 1) (by linarith : y + 1 ≤ x)
    linarith

lemma base_inj {i j k l : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h : base (i, j) = base (k, l)) : i = k ∧ j = l := by
  unfold base at h
  simp only at h
  split_ifs at h with h1 h2 h2
  · have e : i = k := sq_unique (v := i * i + j) hi hk (by linarith) (by linarith)
      (by linarith) (by linarith)
    subst e
    exact ⟨rfl, by linarith⟩
  · have e : i = l := sq_unique (v := i * i + j) hi hl (by linarith) (by linarith)
      (by linarith) (by linarith)
    subst e
    exfalso
    linarith
  · have e : j = k := sq_unique (v := j * j + j + 1 + i) hj hk (by linarith) (by linarith)
      (by linarith) (by linarith)
    subst e
    exfalso
    linarith
  · have e : j = l := sq_unique (v := j * j + j + 1 + i) hj hl (by linarith) (by linarith)
      (by linarith) (by linarith)
    subst e
    exact ⟨by linarith, rfl⟩

lemma base_nonneg {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) : 0 ≤ base (i, j) := by
  unfold base
  simp only
  split_ifs <;> positivity

lemma base_lt {n : ℕ} {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hin : i ≤ n) (hjn : j ≤ n) :
    base (i, j) < ((n + 1) ^ 2 : ℕ) := by
  unfold base
  simp only
  push_cast
  split_ifs with h
  · nlinarith
  · nlinarith

lemma big (n : ℕ) (hn : 4 ≤ n) : 25 ≤ (n + 1) ^ 2 := by nlinarith

lemma hgt_eq (n : ℕ) (hn : 4 ≤ n) (p : Cell) (k : ℕ) (hb : base p = k) (hk : k < 16)
    (hk6 : k ≠ 6) : hgt n p = tbl.getD k 0 + 1 := by
  have h25 := big n hn
  unfold hgt
  have e1 : (base p).toNat = k := by rw [hb]; simp
  rw [e1, Equiv.swap_apply_of_ne_of_ne hk6 (by omega)]
  unfold piT
  rw [if_pos hk]

lemma hgt_c (n : ℕ) (hn : 4 ≤ n) : hgt n (2, 2) = (n + 1) ^ 2 := by
  have h25 := big n hn
  unfold hgt
  have e1 : (base (2, 2)).toNat = 6 := by
    have e0 : base (2, 2) = ((6 : ℕ) : ℤ) := by norm_num [base]
    rw [e0, Int.toNat_natCast]
  rw [e1, Equiv.swap_apply_left]
  unfold piT
  rw [if_neg (by omega)]
  omega

lemma terrain (n : ℕ) (hn : 4 ≤ n) : Terrain n (hgt n) where
  range := by
    intro p hp
    obtain ⟨i, j⟩ := p
    simp only [board, mem_square] at hp
    have h25 := big n hn
    have h0 := base_nonneg (i := i) (j := j) (by omega) (by omega)
    have hlt := base_lt (n := n) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega)
    have hx : (base (i, j)).toNat < (n + 1) ^ 2 := by omega
    have hs : Equiv.swap 6 ((n + 1) ^ 2 - 1) (base (i, j)).toNat < (n + 1) ^ 2 := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    have := piT_lt hs (by omega)
    unfold hgt
    omega
  inj := by
    intro p hp q hq hpq
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    simp only [Finset.mem_coe, board, mem_square] at hp hq
    unfold hgt at hpq
    have e1 := piT_inj (by omega : piT (Equiv.swap 6 ((n + 1) ^ 2 - 1) (base (i, j)).toNat) =
      piT (Equiv.swap 6 ((n + 1) ^ 2 - 1) (base (k, l)).toNat))
    have e2 := (Equiv.swap 6 ((n + 1) ^ 2 - 1)).injective e1
    have h0 := base_nonneg (i := i) (j := j) (by omega) (by omega)
    have h0' := base_nonneg (i := k) (j := l) (by omega) (by omega)
    have e3 : base (i, j) = base (k, l) := by omega
    obtain ⟨rfl, rfl⟩ := base_inj (by omega) (by omega) (by omega) (by omega) e3
    rfl

lemma hgt_ring (n : ℕ) (hn : 4 ≤ n) :
    hgt n (1,1) = 1 ∧ hgt n (2,1) = 2 ∧ hgt n (1,2) = 3 ∧ hgt n (3,1) = 4 ∧
    hgt n (3,2) = 5 ∧ hgt n (3,3) = 6 ∧ hgt n (1,3) = 7 ∧ hgt n (2,3) = 8 ∧
    hgt n (0,2) = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgt_eq n hn (1,1) 2 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (2,1) 5 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (1,2) 8 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (3,1) 10 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (3,2) 11 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (3,3) 12 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (1,3) 14 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (2,3) 15 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl
  · rw [hgt_eq n hn (0,2) 7 (by norm_num [base]) (by norm_num) (by norm_num)]; rfl

lemma ring8_sub (n : ℕ) (hn : 4 ≤ n) : ring8 ⊆ inside n := by
  intro p hp
  simp only [ring8, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inside, mem_square] <;> omega

lemma rook (a b c d : ℤ) (h : (a = c ∧ (b + 1 = d ∨ d + 1 = b)) ∨ (b = d ∧ (a + 1 = c ∨ c + 1 = a))) :
    Rook (a, b) (c, d) := h

lemma island (n : ℕ) (hn : 4 ≤ n) : Island n 9 (hgt n) {(2,2)} ring8 where
  land := ⟨(2,2), Finset.mem_singleton_self _⟩
  landInterior := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp only [inside, mem_square]
    omega
  waterInterior := ring8_sub n hn
  landConnected := by
    intro f _ p hp q hq
    rw [Finset.mem_singleton] at hp hq
    rw [hp, hq]
  waterConnected := by
    intro f hf
    have m : ∀ a b : ℤ, (a, b) ∈ ring8 ↔ (a, b) ∈ ring8 := fun _ _ => Iff.rfl
    have e1 : f (1,1) = f (1,2) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e2 : f (1,2) = f (1,3) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e3 : f (1,3) = f (2,3) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e4 : f (2,3) = f (3,3) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e5 : f (3,3) = f (3,2) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e6 : f (3,2) = f (3,1) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have e7 : f (3,1) = f (2,1) := hf _ (by simp [ring8]) _ (by simp [ring8]) (rook _ _ _ _ (by norm_num))
    have all : ∀ p ∈ ring8, f p = f (1,1) := by
      intro p hp
      simp only [ring8, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact e1.symm
      · exact (e1.trans e2).symm
      · exact (e1.trans (e2.trans e3)).symm
      · exact (e1.trans (e2.trans (e3.trans e4))).symm
      · exact (e1.trans (e2.trans (e3.trans (e4.trans e5)))).symm
      · exact (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))).symm
      · exact (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))).symm
    intro p hp q hq
    rw [all p hp, all q hq]
  dry := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [hgt_c n hn]
    have := big n hn
    omega
  wet := by
    intro p hp
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := hgt_ring n hn
    simp only [ring8, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  surround := by
    intro x hx
    rw [Finset.mem_sdiff, mem_halo_iff] at hx
    obtain ⟨⟨y, hy, h1, h2, h3, h4⟩, hne⟩ := hx
    rw [Finset.mem_singleton] at hy
    subst hy
    obtain ⟨x1, x2⟩ := x
    simp only at h1 h2 h3 h4
    rw [Finset.mem_singleton] at hne
    have a1 : 1 ≤ x1 := by omega
    have a2 : x1 ≤ 3 := by omega
    have a3 : 1 ≤ x2 := by omega
    have a4 : x2 ≤ 3 := by omega
    interval_cases x1 <;> interval_cases x2 <;> simp_all [ring8]
  bank := by
    intro p hp q hq _ hqW
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := hgt_ring n hn
    by_contra hlt
    have hT := terrain n hn
    have hb : ring8 ⊆ board n := (ring8_sub n hn).trans (inside_sub_board n)
    have key : ∃ w ∈ ring8, hgt n w = hgt n q := by
      have hge : 1 ≤ hgt n q := by unfold hgt; omega
      have hle : hgt n q ≤ 8 := by omega
      rcases (by omega : hgt n q = 1 ∨ hgt n q = 2 ∨ hgt n q = 3 ∨ hgt n q = 4 ∨
          hgt n q = 5 ∨ hgt n q = 6 ∨ hgt n q = 7 ∨ hgt n q = 8) with e | e | e | e | e | e | e | e
      · exact ⟨(1,1), by simp [ring8], by rw [e, r1]⟩
      · exact ⟨(2,1), by simp [ring8], by rw [e, r2]⟩
      · exact ⟨(1,2), by simp [ring8], by rw [e, r3]⟩
      · exact ⟨(3,1), by simp [ring8], by rw [e, r4]⟩
      · exact ⟨(3,2), by simp [ring8], by rw [e, r5]⟩
      · exact ⟨(3,3), by simp [ring8], by rw [e, r6]⟩
      · exact ⟨(1,3), by simp [ring8], by rw [e, r7]⟩
      · exact ⟨(2,3), by simp [ring8], by rw [e, r8]⟩
    obtain ⟨w, hw, hwq⟩ := key
    have := hT.inj (Finset.mem_coe.2 (hb hw)) (Finset.mem_coe.2 hq) hwq
    subst this
    exact hqW hw
  spill := by
    obtain ⟨-, -, -, -, -, -, -, -, r9⟩ := hgt_ring n hn
    have hs : ((0:ℤ), (2:ℤ)) ∈ board n := by
      simp only [board, mem_square]
      omega
    refine ⟨(1,2), by simp [ring8], (0,2), hs, rook _ _ _ _ (by norm_num), r9, (0,2), ?_,
      Relation.ReflTransGen.refl⟩
    rw [Finset.mem_sdiff]
    refine ⟨hs, ?_⟩
    simp only [inside, mem_square]
    omega

lemma highest_big (n : ℕ) (hn : 4 ≤ n) : highest n = (n + 1) ^ 2 - 9 := by
  unfold highest
  refine IsGreatest.csSup_eq ⟨?_, elev_le n⟩
  refine Or.inr ⟨hgt n, 9, {(2,2)}, ring8, terrain n hn, island n hn, (2,2),
    Finset.mem_singleton_self _, ?_⟩
  rw [hgt_c n hn]

lemma highest_int (m : ℕ) :
    (highest m : ℤ) = if m < 4 then 0 else (m : ℤ) ^ 2 + 2 * m - 8 := by
  split_ifs with h
  · rw [highest_small m h]
    rfl
  · rw [highest_big m (by omega)]
    have : 9 ≤ (m + 1) ^ 2 := by nlinarith
    push_cast [Nat.cast_sub this]
    ring

end OMA.P286429

open OMA.P286429 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286429.main := by
  open OMA.S_oeis_a286429 PowerSeries in
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [highest_int n, if_neg (by omega)]
  · intro n hn
    rw [highest_int n, highest_int (n - 1), highest_int (n - 2), highest_int (n - 3),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have e1 : k + 7 - 1 = k + 6 := by omega
    have e2 : k + 7 - 2 = k + 5 := by omega
    have e3 : k + 7 - 3 = k + 4 := by omega
    rw [e1, e2, e3]
    push_cast
    ring
  · have hL : series highest * (1 - X) ^ 3 =
        series highest - (3 : ℤ) • (series highest * X ^ 1) + (3 : ℤ) • (series highest * X ^ 2) -
          series highest * X ^ 3 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    have hR : (X : PowerSeries ℤ) ^ 4 * (16 - 21 * X + 7 * X ^ 2) =
        (16 : ℤ) • X ^ 4 - (21 : ℤ) • X ^ 5 + (7 : ℤ) • X ^ 6 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [hL, hR]
    ext m
    simp only [map_sub, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, smul_eq_mul, series,
      coeff_mk, mul_ite, mul_one, mul_zero]
    rcases Nat.lt_or_ge m 7 with h | h
    · interval_cases m <;> simp [highest_int]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
      have e1 : k + 7 - 1 = k + 6 := by omega
      have e2 : k + 7 - 2 = k + 5 := by omega
      have e3 : k + 7 - 3 = k + 4 := by omega
      simp only [e1, e2, e3, highest_int]
      split_ifs <;> first | omega | (push_cast; ring)
